import OMAReductions.R_oeis_a141406_R2_H1_R1
open OMA.S_oeis_a141406
namespace Smooth
-- Source: @rongou, proofs/oeis-a141406.R1.H2.R2.H1.lean, product_certificate
theorem product_certificate (A B : ℕ) (pos : 0<A*B) (cop : A.Coprime B) (xs ys : List ℕ)
    (hx : xs.Nodup) (hy : ys.Nodup) (dx : ∀ a∈xs,a∣A) (dy : ∀ b∈ys,b∣B) :
    (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<A*B then a*b else 0)).sum)).sum ≤ S1 (A*B) := by
  let s := xs.toFinset ×ˢ ys.toFinset
  let val (z : ℕ×ℕ) := z.1*z.2
  let f (n : ℕ) := if n*n<A*B then n else 0
  have factors {z : ℕ×ℕ} (h : z∈s) : z.1∣A ∧ z.2∣B := by
    obtain ⟨a,b⟩ := Finset.mem_product.mp h
    exact ⟨dx _ (List.mem_toFinset.mp a),dy _ (List.mem_toFinset.mp b)⟩
  have fst {z : ℕ×ℕ} (h : z∈s) : (val z).gcd A=z.1 := by
    have eq := (cop.symm.coprime_dvd_left (factors h).2).gcd_mul_right_cancel z.1
    exact eq.trans (Nat.gcd_eq_left (factors h).1)
  have inj : Set.InjOn val ↑s := by
    intro z hz w hw eq
    have same := (fst hz).symm.trans ((congrArg (fun v => v.gcd A) eq).trans (fst hw))
    apply Prod.ext same
    have nz := Nat.pos_of_dvd_of_pos (factors hw).1 (by by_contra! h; simp [show A=0 by omega] at pos)
    change z.1*z.2=w.1*w.2 at eq
    rw [same] at eq
    exact Nat.mul_left_cancel nz eq
  have sub : s.image val ⊆ (A*B).divisors := by
    rintro n hn
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hn
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (factors hz).1 (factors hz).2,pos.ne'⟩
  have lower := Finset.sum_le_sum_of_subset_of_nonneg (f:=f) sub (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_image inj,Finset.sum_product] at lower
  simp only [List.sum_toFinset _ hx,List.sum_toFinset _ hy] at lower
  simpa only [S1,Finset.sum_filter,f,val] using lower


def sweep (N : ℕ) : ℕ → List ℕ → List ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | _+1, [], _, _ => 0
  | f+1, x::xs, [], a => x*a + sweep N f xs [] a
  | f+1, x::xs, y::ys, a =>
    if Nat.blt ((x*y)*(x*y)) N then sweep N f (x::xs) ys (a+y)
    else x*a + sweep N f xs (y::ys) a

def score (N : ℕ) (ys : List ℕ) (a x : ℕ) :=
  x*a + (ys.map (fun y => if (x*y)*(x*y) < N then x*y else 0)).sum

lemma sweep_le (N f : ℕ) (xs ys : List ℕ) (a : ℕ) (h : xs.Pairwise (· > ·)) :
    sweep N f xs ys a ≤ (xs.map (score N ys a)).sum := by
  induction f generalizing xs ys a with
  | zero => exact Nat.zero_le _
  | succ f ih =>
    cases xs with
    | nil => simp [sweep]
    | cons x xs =>
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
      cases ys with
      | nil =>
        rw [sweep,List.map_cons,List.sum_cons]
        exact Nat.add_le_add (by simp [score]) (ih xs [] a tail)
      | cons y ys =>
        rw [sweep]
        split_ifs with he
        · refine (ih _ _ _ (List.pairwise_cons.mpr ⟨head,tail⟩)).trans_eq ?_
          apply congrArg List.sum
          refine List.map_congr_left fun z hz => ?_
          have zx : z ≤ x := by
            rcases List.mem_cons.mp hz with rfl|hz
            · exact le_rfl
            · exact (head z hz).le
          have good := (Nat.mul_self_le_mul_self (Nat.mul_le_mul_right y zx)).trans_lt (Nat.blt_eq.mp he)
          simp only [score,List.map_cons,List.sum_cons,if_pos good]
          ring
        · rw [List.map_cons,List.sum_cons]
          exact Nat.add_le_add (Nat.le_add_right _ _) (ih xs _ _ tail)

def descending : List ℕ → Bool
  | [] => true
  | [_] => true
  | a::b::xs => Nat.blt b a && descending (b::xs)
lemma sorted (xs : List ℕ) (h : descending xs = true) : xs.Pairwise (· > ·) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      simp only [descending,Bool.and_eq_true,Nat.blt_eq] at h
      have hp := ih h.2
      refine List.Pairwise.cons ?_ hp
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact h.1
      · exact lt_trans (List.rel_of_pairwise_cons hp hz) h.1

def valid (A : ℕ) (xs : List ℕ) := descending xs && xs.all (fun x => A % x == 0)
def check (A B v : ℕ) (xs ys : List ℕ) :=
  valid A xs && valid B ys && Nat.ble v (sweep (A*B) (xs.length+ys.length) xs ys.reverse 0)

theorem certify (A B v : ℕ) (xs ys : List ℕ) (pos : 0 < A*B) (cop : A.Coprime B)
    (h : check A B v xs ys = true) : v ≤ S1 (A*B) := by
  simp only [check,valid,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,Nat.ble_eq] at h
  obtain ⟨⟨⟨sx,dx⟩,⟨sy,dy⟩⟩,le⟩ := h
  have hx := sorted xs sx
  have hy := sorted ys sy
  have nx : xs.Nodup := hx.imp fun h => Nat.ne_of_gt h
  have ny : ys.Nodup := hy.imp fun h => Nat.ne_of_gt h
  have base := product_certificate A B pos cop xs ys.reverse nx (List.nodup_reverse.mpr ny)
    (fun x hx => Nat.dvd_of_mod_eq_zero (dx x hx))
    (fun y hy => Nat.dvd_of_mod_eq_zero (dy y (List.mem_reverse.mp hy)))
  refine le.trans ((sweep_le _ _ _ _ _ hx).trans ?_)
  unfold score
  simp only [mul_zero,zero_add]
  exact base

def merge : ℕ → List ℕ → List ℕ → List ℕ
  | 0, _, _ => []
  | _+1, [], ys => ys
  | _+1, xs, [] => xs
  | f+1, x::xs, y::ys =>
    if Nat.blt y x then x :: merge f xs (y::ys) else y :: merge f (x::xs) ys

def generate : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p,e)::rest =>
    let l := generate rest
    (List.range e).foldl (fun r j =>
       let v := p^(j+1)
       merge (l.length*(e+1)+1) r (l.map (fun x => v*x))) l

open OMA.R_oeis_a141406_R2
def Goal (k : ℕ) := ∃ B c : ℕ, 0 < B ∧ B.sqrt + 1 ≤ k ∧ c * k ≤ (k / (B.sqrt + 1)) * S1 B ∧
    (∑ d ∈ (k * k).divisors, min d (k * k / d)) + k ≤ 2 * (c * k)

theorem band {B V k : ℕ} (hB : 0 < B) (hlt : B < k*k) (hv : V ≤ S1 B)
    (hupper : S2 (k*k) ≤ (V / k) * k) : Goal k := by
  have hk : 0 < k := by nlinarith
  have hs : B.sqrt + 1 ≤ k := Nat.sqrt_lt'.mpr (by simpa only [sq] using hlt)
  refine ⟨B, V / k, hB, hs, ?_, ?_⟩
  · have hq : 1 ≤ k / (B.sqrt + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa)
    exact (Nat.div_mul_le_self V k).trans (hv.trans (Nat.le_mul_of_pos_left _ hq))
  · rw [← centered_sum k hk]
    exact Nat.mul_le_mul_left 2 hupper

-- Source: @rongou, proofs/oeis-a141406.R1.H2.R2.H1.lean, exact_upper
def factVal : List (ℕ×ℕ) → ℕ
  | [] => 1
  | (p,e)::xs => p^e*factVal xs

def exactSum (cap : ℕ) : List (ℕ×ℕ) → ℕ → ℕ
  | [], t => if t≤cap then t else 0
  | (p,e)::xs,t => if t≤cap then
      ((List.range (2*e+1)).map (fun j => exactSum cap xs (t*p^j))).sum else 0

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem exact_upper (cap : ℕ) (fs : List (ℕ×ℕ)) (pr : ∀ z∈fs, z.1.Prime) (t : ℕ) :
    (∑ d∈(factVal fs*factVal fs).divisors, if t*d≤cap then t*d else 0) ≤ exactSum cap fs t := by
  induction fs generalizing t with
  | nil => simp [factVal,exactSum]
  | cons z xs ih =>
    obtain ⟨p,e⟩ := z
    have hp : p.Prime := pr (p,e) (by simp)
    have hxs : ∀ v∈xs, v.1.Prime := fun v h => pr v (by simp [h])
    by_cases tooBig : cap<t
    · rw [exactSum,if_neg tooBig.not_ge]
      apply Nat.le_zero.mpr
      apply Finset.sum_eq_zero
      intro d hd
      have dt := Nat.le_mul_of_pos_right t (Nat.pos_of_mem_divisors hd)
      simp only [if_neg (by omega : ¬t*d≤cap)]
    · have num : factVal ((p,e)::xs)*factVal ((p,e)::xs)=p^(2*e)*(factVal xs*factVal xs) := by
        simp only [factVal]; rw [two_mul,pow_add]; ring
      rw [num,Nat.divisors_mul,Finset.mul_def,exactSum,if_pos (by omega : t≤cap)]
      let w (d : ℕ) := if t*d≤cap then t*d else 0
      have first := Finset.sum_image_le_of_nonneg (s:= (p^(2*e)).divisors ×ˢ (factVal xs*factVal xs).divisors)
        (g:=fun z : ℕ×ℕ => z.1*z.2) (f:=w) (fun _ _ => Nat.zero_le _)
      apply first.trans
      rw [Finset.sum_product,Nat.sum_divisors_prime_pow hp]
      rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
      apply Finset.sum_le_sum
      intro j _
      simpa only [w,Nat.mul_assoc] using ih hxs (t*p^j)


theorem exact_case (k B V : ℕ) (fs : List (ℕ × ℕ)) (pos : 0 < B) (lt : B < k*k)
    (lower : V ≤ S1 B) (he : factVal fs = k) (pr : ∀ z ∈ fs, z.1.Prime)
    (test : exactSum k fs 1 ≤ (V/k)*k) : Goal k := by
  apply band pos lt lower
  have h := exact_upper k fs pr 1
  rw [he] at h
  simpa only [S2,Nat.mul_self_le_mul_self_iff,Finset.sum_filter,one_mul] using h.trans test

theorem base_4324320 : 101510 ≤ S1 4324320 :=
  certify 2912 1485 101510 (generate [(2,5),(7,1),(13,1)]) (generate [(3,3),(5,1),(11,1)]) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem solved_2520 : Goal 2520 :=
  exact_case 2520 4324320 101510 [(7, 1), (5, 1), (3, 2), (2, 3)] (by decide) (by decide) base_4324320
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem base_17297280 : 255260 ≤ S1 17297280 :=
  certify 18304 945 255260 (generate [(2,7),(11,1),(13,1)]) (generate [(3,3),(5,1),(7,1)]) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem solved_4620 : Goal 4620 :=
  exact_case 4620 17297280 255260 [(11, 1), (7, 1), (5, 1), (3, 1), (2, 2)] (by decide) (by decide) base_17297280
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem base_735134400 : 3925340 ≤ S1 735134400 :=
  certify 126225 5824 3925340 (generate [(3,3),(5,2),(11,1),(17,1)]) (generate [(2,6),(7,1),(13,1)]) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem solved_32760 : Goal 32760 :=
  exact_case 32760 735134400 3925340 [(13, 1), (7, 1), (5, 1), (3, 2), (2, 3)] (by decide) (by decide) base_735134400
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem base_149602080797769600 : 2077188169280 ≤ S1 149602080797769600 :=
  certify 2323656832 64382175 2077188169280 (generate [(2,7),(7,2),(17,1),(19,1),(31,1),(37,1)]) (generate [(3,3),(5,2),(11,1),(13,1),(23,1),(29,1)]) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem solved_465585120 : Goal 465585120 :=
  exact_case 465585120 149602080797769600 2077188169280 [(19, 1), (17, 1), (13, 1), (11, 1), (7, 1), (5, 1), (3, 2), (2, 5)] (by decide) (by decide) base_149602080797769600
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Smooth
namespace DivisorBlock
open Finset

def mass (n x y : ℕ) := ∑ d ∈ n.divisors, min (d*x) (n/d*y)
def low (n x k : ℕ) := ∑ d ∈ n.divisors, if d*x ≤ k then d*x else 0

lemma flip (n x y : ℕ) : mass n x y = mass n y x := by
  unfold mass
  rw [← Nat.sum_div_divisors n (fun d => min (d*y) (n/d*x))]
  refine sum_congr rfl fun d hd => ?_
  rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) (Nat.mem_divisors.mp hd).2, min_comm]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
lemma sides (n x y k : ℕ) (h : n*x*y=k*k) : mass n x y ≤ low n x k + low n y k := by
  unfold mass low
  rw [← Nat.sum_div_divisors n (fun d => if d*y ≤ k then d*y else 0), ← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  have eq : d*x*(n/d*y)=k*k := by
    rw [← h, show d*x*(n/d*y)=d*(n/d)*x*y by ring,
      Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
  split_ifs <;> first | omega | nlinarith

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
lemma dominant (n x y k : ℕ) (h : n*x*y=k*k) (hk : 0<k)
    (hl : mass n x y ≤ 2*low n x k) :
    ∃ a ∈ n.divisors, n*mass n x y ≤ k*mass n (n/a) a := by
  have hn : 0<n := by by_contra! hn; rw [show n=0 by omega] at h; simp at h; omega
  have hx : 0<x := by by_contra! hx; rw [show x=0 by omega] at h; simp at h; omega
  have hy : 0<y := by by_contra! hy; rw [show y=0 by omega] at h; simp at h; omega
  let L := n.divisors.filter (fun d => d*x ≤ k)
  have hL : L.Nonempty := by
    by_contra hz
    have zero : low n x k = 0 := by
      unfold low
      rw [← sum_filter, show n.divisors.filter (fun d => d*x ≤ k) = ∅ from not_nonempty_iff_eq_empty.mp hz, sum_empty]
    have ones : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hn.ne'⟩
    have pos : 0 < mass n x y := by
      apply lt_of_lt_of_le _ (single_le_sum (f := fun d => min (d*x) (n/d*y)) (fun _ _ => Nat.zero_le _) ones)
      simp [hx, Nat.mul_pos hn hy]
    omega
  let a := L.max' hL
  have ha : a ∈ L := max'_mem L hL
  obtain ⟨had, hax⟩ := mem_filter.mp ha
  let t := a*x
  have ht : 0<t := Nat.mul_pos (Nat.pos_of_mem_divisors had) hx
  have ht' : t ≤ k := hax
  have han := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors had)
  have point (d : ℕ) (hd : d ∈ n.divisors) :
      k*k*t*min (d*(n/a)) (n/d*a) + n*t*t*(if d*x ≤ k then d*x else 0) =
      n*t*t*min (d*x) (n/d*y) + n*k*k*(if d*x ≤ k then d*x else 0) := by
    have hdpos := Nat.pos_of_mem_divisors hd
    have hdn := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    have eq : d*x*(n/d*y)=k*k := by rw [← h, show d*x*(n/d*y)=d*(n/d)*x*y by ring, hdn]
    by_cases l : d*x ≤ k
    · have da : d ≤ a := le_max' L d (mem_filter.mpr ⟨hd,l⟩)
      have le : d*(n/a) ≤ n/d*a := by
        rw [mul_comm (n/d)]
        exact Nat.mul_le_mul da (Nat.div_le_div_left da hdpos)
      have le' : d*x ≤ n/d*y := by nlinarith [Nat.mul_self_le_mul_self l, Nat.mul_pos hdpos hx]
      rw [min_eq_left le, min_eq_left le', if_pos l, add_comm, add_right_inj]
      dsimp [t]
      calc k*k*(a*x)*(d*(n/a)) = a*(n/a)*k*k*(d*x) := by ring
           _ = _ := by rw [han]
    · have ad : a ≤ d := le_of_not_gt fun hlt => l ((Nat.mul_le_mul_right x hlt.le).trans hax)
      have le : n/d*a ≤ d*(n/a) := by
        rw [mul_comm (n/d)]
        exact Nat.mul_le_mul ad (Nat.div_le_div_left ad (Nat.pos_of_mem_divisors had))
      have le' : n/d*y ≤ d*x := by nlinarith
      rw [min_eq_right le, min_eq_right le', if_neg l, mul_zero, mul_zero, add_zero, add_zero, ← h]
      dsimp [t]
      ring
  have agg := sum_congr (s₁ := n.divisors) rfl point
  simp only [sum_add_distrib, ← mul_sum] at agg
  change k*k*t*mass n (n/a) a + n*t*t*low n x k =
      n*t*t*mass n x y + n*k*k*low n x k at agg
  refine ⟨a, had, Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos hk ht)⟩
  have e1 := Nat.mul_le_mul_left (n*t*(k-t)) hl
  have e2 := Nat.zero_le (n*(k-t)*(k-t)*low n x k)
  generalize he : k-t = z at e1 e2
  have hz : k = t+z := by omega
  rw [hz] at agg e1 e2 ⊢
  nlinarith only [agg,e1,e2]


lemma peak (n x y k : ℕ) (h : n*x*y=k*k) (hk : 0<k) :
    ∃ a ∈ n.divisors, n*mass n x y ≤ k*mass n (n/a) a := by
  by_cases hl : mass n x y ≤ 2*low n x k
  · exact dominant n x y k h hk hl
  have hs := sides n x y k h
  rw [flip]
  exact dominant n y x k (by rw [mul_right_comm, h]) hk (by rw [flip]; omega)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem block_bound {n m k D M : ℕ} (h : n*m = k*k) (hk : 0<k)
    (hmax : ∀ a ∈ n.divisors, D * mass n (n/a) a ≤ n*M) :
    D * (∑ d ∈ (k*k).divisors, min d (k*k/d)) ≤ k*M*m.divisors.card := by
  have hn : 0<n := Nat.pos_of_mul_pos_right (h.symm ▸ Nat.mul_pos hk hk)
  have hm : 0 < m := Nat.pos_of_mul_pos_left (h.symm ▸ Nat.mul_pos hk hk)
  let f (z : ℕ × ℕ) := z.1 * z.2
  let g (d : ℕ) := min d (k*k/d)
  have sub : (k*k).divisors ⊆ (m.divisors ×ˢ n.divisors).image f := by
    intro d hd
    have hdvd : d ∣ m*n := by rw [mul_comm,h]; exact Nat.dvd_of_mem_divisors hd
    obtain ⟨x,y,hx,hy,heq⟩ := Nat.dvd_mul.mp hdvd
    exact mem_image.mpr ⟨(x,y), mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hx,hm.ne'⟩,
      Nat.mem_divisors.mpr ⟨hy,hn.ne'⟩⟩,heq⟩
  have upper : (∑ d ∈ (k*k).divisors, g d) ≤ ∑ z ∈ m.divisors ×ˢ n.divisors, g (f z) :=
    (sum_le_sum_of_subset sub).trans (sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _))
  refine (Nat.mul_le_mul_left D upper).trans ?_
  rw [sum_product, mul_sum]
  calc
    _ ≤ ∑ _x ∈ m.divisors, k*M := by
      refine sum_le_sum fun x hx => ?_
      have hx' := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hx)
      have he : n*x*(m/x)=k*k := by rw [mul_assoc,hx',h]
      have eq : (∑ d ∈ n.divisors, g (f (x,d))) = mass n x (m/x) := by
        refine sum_congr rfl fun d hd => ?_
        have pos := Nat.mul_pos (Nat.pos_of_mem_divisors hx) (Nat.pos_of_mem_divisors hd)
        have prod : (x*d)*((n/d)*(m/x))=k*k := by
          rw [show (x*d)*((n/d)*(m/x))=d*(n/d)*(x*(m/x)) by ring, hx',
            Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd),h]
        dsimp only [g,f]
        rw [← prod,Nat.mul_div_cancel_left _ pos,mul_comm x d]
      rw [eq]
      obtain ⟨a,ha,cap⟩ := peak n x (m/x) k he hk
      apply Nat.le_of_mul_le_mul_left _ hn
      calc
        _ = D*(n*mass n x (m/x)) := by ring
        _ ≤ D*(k*mass n (n/a) a) := Nat.mul_le_mul_left _ cap
        _ = k*(D*mass n (n/a) a) := by ring
        _ ≤ k*(n*M) := Nat.mul_le_mul_left _ (hmax a ha)
        _ = _ := by ring
    _ = _ := by simp [mul_comm]
end DivisorBlock
namespace DivisorBlock
open OMA.S_oeis_a141406 OMA.R_oeis_a141406_R2
open OMA.R_oeis_a141406_R2_H1_R1

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem from_block {n m k D M C : ℕ} (h : n*m = k*k) (hk : 0 < k) (hd : 0 < D)
    (hmax : ∀ a ∈ n.divisors, D * mass n (n/a) a ≤ n*M)
    (budget : M*m.divisors.card + D ≤ D*(2*C)) :
    S2 (k*k) ≤ C*k := by
  have hcap := block_bound h hk hmax
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  rw [centered_sum k hk]
  apply Nat.le_of_mul_le_mul_left _ hd
  rw [mul_add]
  exact (Nat.add_le_add_right hcap _).trans (by
    calc
      _ = k*(M*m.divisors.card + D) := by ring
      _ ≤ k*(D*(2*C)) := Nat.mul_le_mul_left k budget
      _ = _ := by ring)

end DivisorBlock

namespace DivisorBlock
open Finset

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
lemma tangent (a e : ℕ) : (2*e+1)*(2*a+1)^e*(2*a+3)^a ≤
    (2*a+1)*(2*a+1)^a*(2*a+3)^e := by
  rcases le_total a e with he|he
  · induction e, he using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      have rel : (2*(j+1)+1)*(2*a+1) ≤ (2*j+1)*(2*a+3) := by nlinarith
      rw [pow_succ,pow_succ (2*a+3) j]
      exact (show _ ≤ ((2*j+1)*(2*a+1)^j*(2*a+3)^a)*(2*a+3) from by
        simpa only [mul_assoc,mul_left_comm,mul_comm] using
          Nat.mul_le_mul_right ((2*a+1)^j*(2*a+3)^a) rel).trans ((Nat.mul_le_mul_right (2*a+3) ih).trans_eq (mul_assoc _ _ _))
  · induction he using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ j hj ih =>
      have rel : (2*j+1)*(2*a+3) ≤ (2*(j+1)+1)*(2*a+1) := by nlinarith
      apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*a+3 by omega)
      rw [pow_succ,pow_succ (2*a+3) j] at ih
      refine le_trans ?_ (ih.trans_eq (by ring))
      simpa only [mul_assoc,mul_left_comm,mul_comm] using
        Nat.mul_le_mul_right ((2*a+1)^j*(2*a+3)^a) rel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem balanced (s : Finset ℕ) (f : ℕ → ℕ) (a r : ℕ)
    (h : ∑ x ∈ s, f x ≤ a*s.card+r) (hr : r ≤ s.card) :
    ∏ x ∈ s, (2*f x+1) ≤ (2*a+1)^(s.card-r)*(2*a+3)^r := by
  let A := 2*a+1
  let U := 2*a+3
  let E := ∑ x ∈ s, f x
  let T := ∏ x ∈ s, (2*f x+1)
  let w := s.card
  have pos : 0 < A := by unfold A; omega
  have pu : 0 < U := by unfold U; omega
  have z : T*A^E*(U^a)^w ≤ (A*A^a)^w*U^E := by
    unfold T E w
    rw [← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_const, ← prod_const,
      ← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
    exact Finset.prod_le_prod' fun x _ => tangent a (f x)
  have eq : E+(a*w+r-E) = a*w+r := Nat.add_sub_of_le h
  have hmul := Nat.mul_le_mul z (Nat.pow_le_pow_left (show A ≤ U by unfold A U; omega) (a*w+r-E))
  have nz : 0 < A^(a*w+r) * U^(a*w) := by positivity
  apply Nat.le_of_mul_le_mul_right _ nz
  change T * _ ≤ A^(w-r)*U^r * _
  calc
    _ = T*A^E*(U^a)^w*A^(a*w+r-E) := by
      rw [← pow_mul]
      conv_lhs => arg 2; arg 1; rw [← eq, pow_add]
      ring
    _ ≤ _ := hmul
    _ = (A*A^a)^w*U^(a*w+r) := by rw [mul_assoc, ← pow_add,eq]
    _ = A^(w-r)*U^r * (A^(a*w+r)*U^(a*w)) := by
      rw [mul_pow,← pow_mul,pow_add U, pow_add A]
      conv_lhs => arg 1; arg 1; rw [show A^w=A^(w-r)*A^r by rw [← pow_add,Nat.sub_add_cancel hr]]
      ring

theorem tail_tau (n : ℕ) (hn : n ≠ 0) (a r : ℕ)
    (h : ∑ p ∈ n.primeFactors, n.factorization p ≤ a*n.primeFactors.card+r)
    (hr : r ≤ n.primeFactors.card) :
    (n*n).divisors.card ≤ (2*a+1)^(n.primeFactors.card-r)*(2*a+3)^r := by
  rw [Nat.card_divisors (mul_ne_zero hn hn),Nat.primeFactors_mul hn hn,Finset.union_idempotent]
  simpa only [Nat.factorization_mul hn hn,Finsupp.add_apply, two_mul] using
    balanced n.primeFactors n.factorization a r h hr

end DivisorBlock
namespace DivisorBlock
open Finset

def chain : List ℕ → Prop
  | [] => True
  | [p] => p.Prime
  | p::q::ps => p.Prime ∧ (∀ r : ℕ, r.Prime → p < r → q ≤ r) ∧ chain (q::ps)

def rough (p : ℕ) (s : Finset ℕ) := ∀ q ∈ s, Nat.Prime q ∧ p ≤ q

def lg (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, m => if Nat.blt m p then 0 else lg p n (m/p) + 1

lemma lg_ok (p n m j : ℕ) (h : p^j ≤ m) (h' : m < p^(n+1)) : j ≤ lg p n m := by
  induction n generalizing m j with
  | zero =>
    cases j with
    | zero => exact Nat.zero_le _
    | succ j =>
      have hp : 0 < p := by by_contra! hh; simp [show p=0 by omega] at h'
      exact False.elim ((Nat.pow_le_pow_right hp (Nat.succ_pos j)).not_gt (h.trans_lt h'))
  | succ n ih =>
    cases j with
    | zero => exact Nat.zero_le _
    | succ j =>
      have hp : 0 < p := by by_contra! hh; simp [show p=0 by omega] at h'
      have le : p ≤ m := (show p ≤ p^(j+1) by simpa using Nat.pow_le_pow_right hp (Nat.succ_pos j)).trans h
      rw [lg,if_neg (fun b => le.not_gt (Nat.blt_eq.mp b))]
      rw [pow_succ] at h h'
      exact Nat.succ_le_succ (ih _ j ((Nat.le_div_iff_mul_le hp).mpr h) ((Nat.div_lt_iff_lt_mul hp).mpr h'))

def balancedBound (p m w : ℕ) :=
  let L := lg p 90 m + w
  let a := L / w
  let r := L % w
  (2*a+1)^(w-r)*(2*a+3)^r

def tails (p C : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => false
  | q::qs, m, w =>
    if Nat.blt m q then true else
    Nat.ble (balancedBound p (m/q) (w+1)) C && tails p C qs (m/q) (w+1)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
lemma tails_ok (p C : ℕ) (ps : List ℕ) (m w : ℕ)
    (hp : 0 < p) (hc : chain ps) (ht : tails p C ps m w = true)
    (s : Finset ℕ) (hs : s.Nonempty) (hr : rough (ps.headD 0) s)
    (j : ℕ) (hj : p^j * ∏ i ∈ s, i ≤ m) :
    ∃ z : ℕ, p^j ≤ z ∧ z ≤ m ∧ balancedBound p z (w+s.card) ≤ C := by
  induction ps generalizing m w s with
  | nil => simp [tails] at ht
  | cons q qs ih =>
    let a := s.min' hs
    have ha : a ∈ s := min'_mem s hs
    obtain ⟨pa,qa⟩ := hr a ha
    change q ≤ a at qa
    let t := s.erase a
    have eq : s.card=t.card+1 := (card_erase_add_one ha).symm
    have hprod : p^j * (∏ i ∈ t, i) * a ≤ m := by
      rw [mul_assoc, prod_erase_mul _ _ ha]; exact hj
    have pos : 0 < ∏ i ∈ t, i := prod_pos fun i hi => (hr i (mem_of_mem_erase hi)).1.pos
    have pj := pow_pos hp j
    have am : a ≤ m := (Nat.le_mul_of_pos_left _ (Nat.mul_pos pj pos)).trans hprod
    rw [tails,if_neg (fun b => (qa.trans am).not_gt (Nat.blt_eq.mp b)),Bool.and_eq_true,Nat.ble_eq] at ht
    have hq : 0 < q := by cases qs <;> rw [chain] at hc; exact hc.pos; exact hc.1.pos
    have hd := (Nat.le_div_iff_mul_le hq).mpr ((Nat.mul_le_mul_left _ qa).trans hprod)
    rcases t.eq_empty_or_nonempty with he|he
    · rw [he,prod_empty,mul_one] at hd
      rw [eq,he,card_empty]
      exact ⟨m/q,hd,Nat.div_le_self _ _,ht.1⟩
    cases qs with
    | nil => simp [tails] at ht
    | cons b bs =>
      rw [chain] at hc
      have rt : rough ((b::bs).headD 0) t := by
        intro i hi
        obtain ⟨ne,mem⟩ := mem_erase.mp hi
        have prime := (hr i mem).1
        exact ⟨prime,hc.2.1 _ prime (qa.trans_lt (lt_of_le_of_ne (min'_le s _ mem) ne.symm))⟩
      obtain ⟨z,l,u,g⟩ := ih _ _ hc.2.2 ht.2 t he rt hd
      exact ⟨z,l,u.trans (Nat.div_le_self _ _),by rwa [eq,show w+(t.card+1)=w+1+t.card by omega]⟩

def tau (n : ℕ) := (n*n).divisors.card

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
lemma roughBound (x p m C : ℕ) (ps : List ℕ) (hx : 0 < x) (hne : x ≠ 1)
    (hm : x ≤ m) (small : m < 2^90)
    (hc : chain (p::ps)) (hr : rough p x.primeFactors)
    (ht : tails p C (p::ps) m 0 = true) : tau x ≤ C := by
  have hp : p.Prime := by cases ps <;> rw [chain] at hc; exact hc; exact hc.1
  let s := x.primeFactors
  let j := ∑ q ∈ s, (x.factorization q - 1)
  have hprod : (∏ q ∈ s, q ^ x.factorization q) = x := (Nat.prod_primeFactors_pow_factorization hx.ne').symm
  have hs : s.Nonempty := by
    by_contra! h
    rw [h,prod_empty] at hprod
    exact hne hprod.symm
  have pos (q : ℕ) (hq : q ∈ s) : 0 < x.factorization q := by
    exact Nat.Prime.factorization_pos_of_dvd (hr q hq).1 hx.ne' (Nat.mem_primeFactors.mp hq).2.1
  have hj : p^j * ∏ q ∈ s, q ≤ m := by
    unfold j
    rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    refine le_trans ?_ (hprod.le.trans hm)
    refine prod_le_prod' fun q hq => ?_
    exact (Nat.mul_le_mul_right q (Nat.pow_le_pow_left (hr q hq).2 _)).trans_eq (by
      rw [← pow_succ,Nat.sub_add_cancel (pos q hq)])
  obtain ⟨z,l,u,g⟩ := tails_ok p C (p::ps) m 0 hp.pos hc ht s hs hr j hj
  rw [zero_add] at g
  have jl := lg_ok p 90 z j l ((u.trans_lt small).trans_le
    ((Nat.pow_le_pow_left hp.two_le 90).trans (Nat.pow_le_pow_right hp.pos (by omega))))
  let L := lg p 90 z + s.card
  refine le_trans (tail_tau x hx.ne' (L/s.card) (L%s.card) ?_ (Nat.mod_lt L (card_pos.mpr hs)).le) g
  change (∑ q ∈ s, x.factorization q) ≤ L/s.card * s.card + L%s.card
  rw [mul_comm,Nat.div_add_mod]
  calc
    _ = j + s.card := by
      unfold j
      conv_rhs => rhs; rw [show s.card = ∑ _q ∈ s, (1 : ℕ) by simp]
      rw [← sum_add_distrib]
      exact sum_congr rfl fun q hq => (Nat.sub_add_cancel (pos q hq)).symm
    _ ≤ L := Nat.add_le_add_right jl _

end DivisorBlock
namespace DivisorBlock
open Finset OMA.S_oeis_a141406

lemma tau_mul (a b : ℕ) : tau (a*b) ≤ tau a * tau b := by
  unfold tau
  rw [mul_mul_mul_comm a b a b, Nat.divisors_mul, Finset.mul_def]
  exact card_image_le.trans_eq (card_product _ _)

lemma tau_cop {a b : ℕ} (h : a.Coprime b) : tau (a*b) = tau a * tau b := by
  unfold tau
  rw [mul_mul_mul_comm a b a b]
  simpa only [sq] using (h.pow 2 2).card_divisors_mul

lemma tau_power {p : ℕ} (hp : p.Prime) (e : ℕ) : tau (p^e) = 2*e+1 := by
  unfold tau
  rw [← pow_add,Nat.divisors_prime_pow hp,card_map,card_range,two_mul]

def massCheck (n M : ℕ) (ds : List ℕ) : Bool :=
  Smooth.valid n ds && ds.all fun a =>
    Nat.ble (ds.map (fun d => min (d*(n/a)) (n/d*a))).sum M

structure Block where
  b : ℕ
  M : ℕ
  D : ℕ
  pos : 0 < D
  good : ∀ a ∈ (b*b).divisors, mass (b*b) (b*b/a) a ≤ M
  value : D = b*b*tau b

def make (b M D : ℕ) (ds : List ℕ) (hb : 0 < b) (hd : D=b*b*ds.length)
    (hc : tau b = ds.length) (hp : 0 < D)
    (hm : massCheck (b*b) M ds = true) : Block := by
  refine ⟨b,M,D,hp,?_,by rw [hc,hd]⟩
  simp only [massCheck,Smooth.valid,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,Nat.ble_eq] at hm
  have hn : ds.Nodup := (Smooth.sorted ds hm.1.1).imp fun h => Nat.ne_of_gt h
  have he : ds.toFinset = (b*b).divisors := by
    apply eq_of_subset_of_card_le
    · intro d h
      exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero (hm.1.2 d (List.mem_toFinset.mp h)), (Nat.mul_pos hb hb).ne'⟩
    · rw [List.toFinset_card_of_nodup hn]
      exact hc.le
  unfold mass
  rw [← he]
  intro a ha
  rw [List.sum_toFinset _ hn]
  exact hm.2 a (List.mem_toFinset.mp ha)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
lemma useBlock (r : Block) (k a x t C : ℕ) (hk : 0 < k) (he : a*x=k)
    (ht : tau a ≤ t) (hd : r.b ∣ a) (hg : r.b.Coprime (a/r.b))
    (cap : r.M*t*tau x+r.D ≤ r.D*(2*C)) : S2 (k*k) ≤ C*k := by
  let c := a/r.b
  have eq : r.b*c = a := Nat.mul_div_cancel' hd
  have hpos : 0 < r.b := Nat.pos_of_mul_pos_right (eq.symm ▸ Nat.pos_of_mul_pos_right (he.symm ▸ hk))
  have tn : tau r.b * tau c ≤ t := by rw [← tau_cop hg,eq]; exact ht
  have tp : 0 < tau r.b := Nat.pos_of_mul_pos_left (r.value ▸ r.pos)
  have prod : r.b*r.b*((c*x)*(c*x))=k*k := by rw [← mul_mul_mul_comm,← mul_assoc r.b c x,eq,he]
  apply from_block (D:=r.b*r.b) (M:=r.M) prod hk (Nat.mul_pos hpos hpos)
    (fun d hd => Nat.mul_le_mul_left _ (r.good d hd))
  apply Nat.le_of_mul_le_mul_right _ tp
  calc
    _ = r.M*tau r.b*tau (c*x)+r.D := by rw [r.value]; unfold tau; ring
    _ ≤ r.M*tau r.b*(tau c*tau x)+r.D :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (tau_mul c x)) _
    _ = r.M*(tau r.b*tau c)*tau x+r.D := by ring
    _ ≤ r.M*t*tau x+r.D := Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ tn)) _
    _ ≤ _ := cap
    _ = _ := by rw [r.value]; ring


def unitB : Block := make 1 1 1 [1] (by decide) (by decide) (by simp [tau]) (by decide) (by decide +kernel)

inductive Tree where
  | done (r : Block)
  | fork (cs : List Tree)

def basic := Tree.done unitB

def exceptional (a : ℕ) := a == 2520 || a == 4620 || a == 32760 || a == 465585120

def leaf (lo hi S a t : ℕ) (ps : List ℕ) (r : Block) :=
  let u := r.M*t
  a % r.b == 0 && Nat.gcd r.b (a/r.b) == 1 &&
    (Nat.blt a lo || exceptional a || Nat.ble (u+r.D) (r.D*(2*(S/a)))) &&
    tails (ps.headD 0) ((r.D*(2*(S/hi))-r.D)/u) ps (hi/a) 0

def powers (hi p : ℕ) (f : ℕ → ℕ → Tree → Bool) : ℕ → ℕ → ℕ → List Tree → Bool
  | 0, _, _, _ => false
  | j+1, n, e, cs =>
    if Nat.blt hi n then true else
      f n e (cs.headD basic) && powers hi p f j (n*p) (e+1) cs.tail

def walk (lo hi S : ℕ) : List ℕ → ℕ → ℕ → Tree → Bool
  | [], _, _, _ => false
  | p::ps, a, t, .done r => leaf lo hi S a t (p::ps) r
  | p::ps, a, t, .fork cs =>
    powers hi p (fun n e c => walk lo hi S ps n (t*(2*e+1)) c) 92 a 0 cs

lemma powers_ok (hi p : ℕ) (f : ℕ → ℕ → Tree → Bool) (j n e : ℕ) (cs : List Tree)
    (h : powers hi p f j n e cs = true) (b : ℕ) (hb : n*p^b ≤ hi) (hp : 0 < p) :
    ∃ c, f (n*p^b) (e+b) c = true := by
  induction j generalizing n e cs b with
  | zero => simp [powers] at h
  | succ j ih =>
    have hn := (Nat.le_mul_of_pos_right n (pow_pos hp b)).trans hb
    rw [powers,if_neg (fun h => hn.not_gt (Nat.blt_eq.mp h)),Bool.and_eq_true] at h
    cases b with
    | zero => exact ⟨cs.headD basic,by simpa using h.1⟩
    | succ b =>
      rw [pow_succ',← mul_assoc] at hb ⊢
      rw [show e+b.succ=e+1+b by omega]
      exact ih _ _ _ h.2 _ hb

lemma special (a : ℕ) (h : exceptional a = true) : Smooth.Goal a := by
  simp only [exceptional,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with ((rfl|rfl)|rfl)|rfl
  · exact Smooth.solved_2520
  · exact Smooth.solved_4620
  · exact Smooth.solved_32760
  · exact Smooth.solved_465585120

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
lemma leaf_ok (lo hi S B k a t x p : ℕ) (ps : List ℕ) (r : Block)
    (hb : 0 < B) (hlt : B < k*k) (hv : S ≤ S1 B) (hs : hi ≤ S)
    (hl : lo ≤ k) (hu : k ≤ hi) (small : hi < 2^90) (ha : 0 < a) (hx : 0 < x)
    (he : a*x=k) (ht : tau a ≤ t) (hc : chain (p::ps)) (hr : rough p x.primeFactors)
    (h : leaf lo hi S a t (p::ps) r = true) : Smooth.Goal k := by
  simp only [leaf,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,Nat.blt_eq,Nat.ble_eq] at h
  obtain ⟨⟨⟨d,g⟩,ha'⟩,tail⟩ := h
  have hk : 0 < k := he ▸ Nat.mul_pos ha hx
  by_cases one : x=1
  · subst x
    rw [mul_one] at he
    subst k
    rcases ha' with (bad|sp)|le
    · omega
    · exact special a sp
    apply Smooth.band hb hlt hv
    apply useBlock r a a 1 t _ hk (mul_one _) ht (Nat.dvd_of_mod_eq_zero d) (Nat.coprime_iff_gcd_eq_one.mpr g)
    simpa [tau] using le
  have rem : x ≤ hi/a := (Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm,he];exact hu)
  have upper := roughBound x p (hi/a) _ ps hx one rem ((Nat.div_le_self _ _).trans_lt small) hc hr tail
  have ch : 1 ≤ S/hi := (Nat.le_div_iff_mul_le (hk.trans_le hu)).mpr (by simpa)
  apply Smooth.band hb hlt hv
  refine le_trans ?_ (Nat.mul_le_mul_right k (Nat.div_le_div_left hu hk))
  apply useBlock r k a x t _ hk he ht (Nat.dvd_of_mod_eq_zero d) (Nat.coprime_iff_gcd_eq_one.mpr g)
  have lim : r.M*t*tau x ≤ r.D*(2*(S/hi))-r.D := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ upper).trans (Nat.div_mul_le_self _ _)
  have := Nat.le_mul_of_pos_right r.D (show 0 < 2*(S/hi) by omega)
  omega

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
lemma walk_ok (lo hi S B k : ℕ) (hb : 0 < B) (hlt : B < k*k) (hv : S ≤ S1 B)
    (hs : hi ≤ S) (hl : lo ≤ k) (hu : k ≤ hi) (small : hi < 2^90)
    (ps : List ℕ) (a t x : ℕ) (c : Tree) (ha : 0 < a) (hx : 0 < x)
    (he : a*x=k) (ht : tau a ≤ t) (hc : chain ps) (hr : rough (ps.headD 0) x.primeFactors)
    (h : walk lo hi S ps a t c = true) : Smooth.Goal k := by
  induction ps generalizing a t x c with
  | nil => simp [walk] at h
  | cons p ps ih =>
    cases c with
    | done r => exact leaf_ok lo hi S B k a t x p ps r hb hlt hv hs hl hu small ha hx he ht hc hr h
    | fork cs =>
      rw [walk] at h
      have hp : p.Prime := by cases ps <;> rw [chain] at hc; exact hc; exact hc.1
      let e := x.factorization p
      let y := x / p^e
      have eq : p^e*y=x := Nat.mul_div_cancel' (Nat.ordProj_dvd x p)
      have hy : 0 < y := Nat.pos_of_mul_pos_left (eq.symm ▸ hx)
      have newe : a*p^e*y=k := by rw [mul_assoc,eq,he]
      have nle := (Nat.le_mul_of_pos_right _ hy).trans (newe.le.trans hu)
      obtain ⟨child,chk⟩ := powers_ok _ _ _ _ _ _ _ h e nle hp.pos
      rw [zero_add] at chk
      cases ps with
      | nil => simp [walk] at chk
      | cons q qs =>
        rw [chain] at hc
        have newh : rough ((q::qs).headD 0) y.primeFactors := by
          intro r hr'
          obtain ⟨rp,rd,_⟩ := Nat.mem_primeFactors.mp hr'
          have rx : r ∣ x := by rw [← eq]; exact dvd_mul_of_dvd_right rd _
          have le : p ≤ r := (hr r (Nat.mem_primeFactors.mpr ⟨rp,rx,hx.ne'⟩)).2
          have ne : p ≠ r := by
            intro er
            subst r
            exact Nat.not_dvd_ordCompl hp hx.ne' rd
          exact ⟨rp,hc.2.1 r rp (lt_of_le_of_ne le ne)⟩
        exact ih _ _ y child (Nat.mul_pos ha (pow_pos hp.pos e)) hy newe
          ((tau_mul _ _).trans (Nat.mul_le_mul ht (tau_power hp e).le)) hc.2.2 newh chk

lemma link {p q : ℕ} {ps : List ℕ} (hp : p.Prime)
    (gap : ∀ i : Fin q, Nat.Prime i.val → p < i.val → False)
    (hc : chain (q::ps)) : chain (p::q::ps) := by
  rw [chain]
  exact ⟨hp,fun r pr lt => Classical.byContradiction fun h => gap ⟨r,lt_of_not_ge h⟩ pr lt,hc⟩

def Cover (lo stop : ℕ) := ∀ k : ℕ, lo ≤ k → k < stop → Smooth.Goal k

lemma join {a b c : ℕ} (x : Cover a b) (y : Cover b c) : Cover a c := by
  intro k l u
  rcases lt_or_ge k b with h|h
  · exact x k l h
  · exact y k h u

lemma interval (lo hi S B : ℕ) (ps : List ℕ) (c : Tree) (hb : 0 < B)
    (hlt : B < lo*lo) (hv : S ≤ S1 B) (hs : hi ≤ S) (small : hi < 2^90)
    (hc : chain (2::ps)) (h : walk lo hi S (2::ps) 1 1 c = true) : Cover lo (hi+1) := by
  intro k l u
  have hlt' := hlt.trans_le (Nat.mul_self_le_mul_self l)
  have hk : 0 < k := Nat.pos_of_mul_pos_left (hb.trans hlt')
  exact walk_ok lo hi S B k hb hlt' hv hs l (by omega) small (2::ps) 1 1 k c (by decide) hk
    (one_mul _) (by simp [tau]) hc (fun _ hq => ⟨Nat.prime_of_mem_primeFactors hq,
      (Nat.prime_of_mem_primeFactors hq).two_le⟩) h


lemma viaLists (lo hi S A B : ℕ) (xs ys : List ℕ) (ps : List ℕ) (c : Tree)
    (hp : 0 < A*B) (cop : A.Coprime B) (v : Smooth.check A B S xs ys = true)
    (hlt : A*B < lo*lo) (hs : hi ≤ S) (small : hi < 2^90)
    (hc : chain (2::ps)) (h : walk lo hi S (2::ps) 1 1 c = true) : Cover lo (hi+1) :=
  interval lo hi S (A*B) ps c hp hlt (Smooth.certify A B S xs ys hp cop v) hs small hc h

def z := basic
def f := Tree.fork
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b0 := Tree.done (make 3 15 27 [9,3,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 3) 1)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b1 := Tree.done (make 2 8 12 [4,2,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 2) 1)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b2 := Tree.done (make 9 153 405 [81,27,9,3,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 3) 2)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b3 := Tree.done (make 27 1431 5103 [729,243,81,27,9,3,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 3) 3)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b4 := Tree.done (make 4 40 80 [16,8,4,2,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 2) 2)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b5 := Tree.done (make 25 925 3125 [625,125,25,5,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 5) 2)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b6 := Tree.done (make 36 10722 32400 [1296,648,432,324,216,162,144,108,81,72,54,48,36,27,24,18,16,12,9,8,6,4,3,2,1] (by decide) (by decide +kernel) (by
    change tau (2^2*3^2) = 25
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^2) (3^2)),(tau_power (by decide : Nat.Prime 2) 2),(tau_power (by decide : Nat.Prime 3) 2)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b7 := Tree.done (make 8 176 448 [64,32,16,8,4,2,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 2) 3)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b8 := Tree.done (make 16 736 2304 [256,128,64,32,16,8,4,2,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 2) 4)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b9 := Tree.done (make 48 18828 62208 [2304,1152,768,576,384,288,256,192,144,128,96,72,64,48,36,32,24,18,16,12,9,8,6,4,3,2,1] (by decide) (by decide +kernel) (by
    change tau (2^4*3^1) = 27
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^4) (3^1)),(tau_power (by decide : Nat.Prime 2) 4),(tau_power (by decide : Nat.Prime 3) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b10 := Tree.done (make 32 3008 11264 [1024,512,256,128,64,32,16,8,4,2,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 2) 5)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b11 := Tree.done (make 64 12160 53248 [4096,2048,1024,512,256,128,64,32,16,8,4,2,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 2) 6)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b12 := Tree.done (make 128 48896 245760 [16384,8192,4096,2048,1024,512,256,128,64,32,16,8,4,2,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 2) 7)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b13 := Tree.done (make 256 196096 1114112 [65536,32768,16384,8192,4096,2048,1024,512,256,128,64,32,16,8,4,2,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 2) 8)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b14 := Tree.done (make 14 588 1764 [196,98,49,28,14,7,4,2,1] (by decide) (by decide +kernel) (by
    change tau (2^1*7^1) = 9
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^1) (7^1)),(tau_power (by decide : Nat.Prime 2) 1),(tau_power (by decide : Nat.Prime 7) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b15 := Tree.done (make 10 350 900 [100,50,25,20,10,5,4,2,1] (by decide) (by decide +kernel) (by
    change tau (2^1*5^1) = 9
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^1) (5^1)),(tau_power (by decide : Nat.Prime 2) 1),(tau_power (by decide : Nat.Prime 5) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b16 := Tree.done (make 15 765 2025 [225,75,45,25,15,9,5,3,1] (by decide) (by decide +kernel) (by
    change tau (3^1*5^1) = 9
    rw [tau_cop (by decide +kernel : Nat.Coprime (3^1) (5^1)),(tau_power (by decide : Nat.Prime 3) 1),(tau_power (by decide : Nat.Prime 5) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b17 := Tree.done (make 12 936 2160 [144,72,48,36,24,18,16,12,9,8,6,4,3,2,1] (by decide) (by decide +kernel) (by
    change tau (2^2*3^1) = 15
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^2) (3^1)),(tau_power (by decide : Nat.Prime 2) 2),(tau_power (by decide : Nat.Prime 3) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b18 := Tree.done (make 72 57600 181440 [5184,2592,1728,1296,864,648,576,432,324,288,216,192,162,144,108,96,81,72,64,54,48,36,32,27,24,18,16,12,9,8,6,4,3,2,1] (by decide) (by decide +kernel) (by
    change tau (2^3*3^2) = 35
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^3) (3^2)),(tau_power (by decide : Nat.Prime 2) 3),(tau_power (by decide : Nat.Prime 3) 2)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b19 := Tree.done (make 81 13041 59049 [6561,2187,729,243,81,27,9,3,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 3) 4)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b20 := Tree.done (make 39 3887 13689 [1521,507,169,117,39,13,9,3,1] (by decide) (by decide +kernel) (by
    change tau (3^1*13^1) = 9
    rw [tau_cop (by decide +kernel : Nat.Coprime (3^1) (13^1)),(tau_power (by decide : Nat.Prime 3) 1),(tau_power (by decide : Nat.Prime 13) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b21 := Tree.done (make 80 50720 172800 [6400,3200,1600,1280,800,640,400,320,256,200,160,128,100,80,64,50,40,32,25,20,16,10,8,5,4,2,1] (by decide) (by decide +kernel) (by
    change tau (2^4*5^1) = 27
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^4) (5^1)),(tau_power (by decide : Nat.Prime 2) 4),(tau_power (by decide : Nat.Prime 5) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b22 := Tree.done (make 6 156 324 [36,18,12,9,6,4,3,2,1] (by decide) (by decide +kernel) (by
    change tau (2^1*3^1) = 9
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^1) (3^1)),(tau_power (by decide : Nat.Prime 2) 1),(tau_power (by decide : Nat.Prime 3) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b23 := Tree.done (make 28 3828 11760 [784,392,196,112,98,56,49,28,16,14,8,7,4,2,1] (by decide) (by decide +kernel) (by
    change tau (2^2*7^1) = 15
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^2) (7^1)),(tau_power (by decide : Nat.Prime 2) 2),(tau_power (by decide : Nat.Prime 7) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b24 := Tree.done (make 63 18711 59535 [3969,1323,567,441,189,147,81,63,49,27,21,9,7,3,1] (by decide) (by decide +kernel) (by
    change tau (3^2*7^1) = 15
    rw [tau_cop (by decide +kernel : Nat.Coprime (3^2) (7^1)),(tau_power (by decide : Nat.Prime 3) 2),(tau_power (by decide : Nat.Prime 7) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b25 := Tree.done (make 21 1349 3969 [441,147,63,49,21,9,7,3,1] (by decide) (by decide +kernel) (by
    change tau (3^1*7^1) = 9
    rw [tau_cop (by decide +kernel : Nat.Coprime (3^1) (7^1)),(tau_power (by decide : Nat.Prime 3) 1),(tau_power (by decide : Nat.Prime 7) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b26 := Tree.done (make 512 785408 4980736 [262144,131072,65536,32768,16384,8192,4096,2048,1024,512,256,128,64,32,16,8,4,2,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 2) 9)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b27 := Tree.done (make 18 1659 4860 [324,162,108,81,54,36,27,18,12,9,6,4,3,2,1] (by decide) (by decide +kernel) (by
    change tau (2^1*3^2) = 15
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^1) (3^2)),(tau_power (by decide : Nat.Prime 2) 1),(tau_power (by decide : Nat.Prime 3) 2)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b28 := Tree.done (make 5 35 75 [25,5,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 5) 1)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b29 := Tree.done (make 33 3003 9801 [1089,363,121,99,33,11,9,3,1] (by decide) (by decide +kernel) (by
    change tau (3^1*11^1) = 9
    rw [tau_cop (by decide +kernel : Nat.Coprime (3^1) (11^1)),(tau_power (by decide : Nat.Prime 3) 1),(tau_power (by decide : Nat.Prime 11) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b30 := Tree.done (make 125 23375 109375 [15625,3125,625,125,25,5,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 5) 3)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b31 := Tree.done (make 55 7645 27225 [3025,605,275,121,55,25,11,5,1] (by decide) (by decide +kernel) (by
    change tau (5^1*11^1) = 9
    rw [tau_cop (by decide +kernel : Nat.Coprime (5^1) (11^1)),(tau_power (by decide : Nat.Prime 5) 1),(tau_power (by decide : Nat.Prime 11) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b32 := Tree.done (make 56 21168 65856 [3136,1568,784,448,392,224,196,112,98,64,56,49,32,28,16,14,8,7,4,2,1] (by decide) (by decide +kernel) (by
    change tau (2^3*7^1) = 21
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^3) (7^1)),(tau_power (by decide : Nat.Prime 2) 3),(tau_power (by decide : Nat.Prime 7) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b33 := Tree.done (make 1024 3143680 22020096 [1048576,524288,262144,131072,65536,32768,16384,8192,4096,2048,1024,512,256,128,64,32,16,8,4,2,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 2) 10)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b34 := Tree.done (make 65 10161 38025 [4225,845,325,169,65,25,13,5,1] (by decide) (by decide +kernel) (by
    change tau (5^1*13^1) = 9
    rw [tau_cop (by decide +kernel : Nat.Coprime (5^1) (13^1)),(tau_power (by decide : Nat.Prime 5) 1),(tau_power (by decide : Nat.Prime 13) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b35 := Tree.done (make 40 11440 33600 [1600,800,400,320,200,160,100,80,64,50,40,32,25,20,16,10,8,5,4,2,1] (by decide) (by decide +kernel) (by
    change tau (2^3*5^1) = 21
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^3) (5^1)),(tau_power (by decide : Nat.Prime 2) 3),(tau_power (by decide : Nat.Prime 5) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b36 := Tree.done (make 85 17197 65025 [7225,1445,425,289,85,25,17,5,1] (by decide) (by decide +kernel) (by
    change tau (5^1*17^1) = 9
    rw [tau_cop (by decide +kernel : Nat.Coprime (5^1) (17^1)),(tau_power (by decide : Nat.Prime 5) 1),(tau_power (by decide : Nat.Prime 17) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b37 := Tree.done (make 22 1276 4356 [484,242,121,44,22,11,4,2,1] (by decide) (by decide +kernel) (by
    change tau (2^1*11^1) = 9
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^1) (11^1)),(tau_power (by decide : Nat.Prime 2) 1),(tau_power (by decide : Nat.Prime 11) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b38 := Tree.done (make 49 3185 12005 [2401,343,49,7,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 7) 2)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b39 := Tree.done (make 108 103536 408240 [11664,5832,3888,2916,1944,1458,1296,972,729,648,486,432,324,243,216,162,144,108,81,72,54,48,36,27,24,18,16,12,9,8,6,4,3,2,1] (by decide) (by decide +kernel) (by
    change tau (2^2*3^3) = 35
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^2) (3^3)),(tau_power (by decide : Nat.Prime 2) 2),(tau_power (by decide : Nat.Prime 3) 3)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b40 := Tree.done (make 144 265248 933120 [20736,10368,6912,5184,3456,2592,2304,1728,1296,1152,864,768,648,576,432,384,324,288,256,216,192,162,144,128,108,96,81,72,64,54,48,36,32,27,24,18,16,12,9,8,6,4,3,2,1] (by decide) (by decide +kernel) (by
    change tau (2^4*3^2) = 45
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^4) (3^2)),(tau_power (by decide : Nat.Prime 2) 4),(tau_power (by decide : Nat.Prime 3) 2)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b41 := Tree.done (make 24 4382 12096 [576,288,192,144,96,72,64,48,36,32,24,18,16,12,9,8,6,4,3,2,1] (by decide) (by decide +kernel) (by
    change tau (2^3*3^1) = 21
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^3) (3^1)),(tau_power (by decide : Nat.Prime 2) 3),(tau_power (by decide : Nat.Prime 3) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b42 := Tree.done (make 216 573264 2286144 [46656,23328,15552,11664,7776,5832,5184,3888,2916,2592,1944,1728,1458,1296,972,864,729,648,576,486,432,324,288,243,216,192,162,144,108,96,81,72,64,54,48,36,32,27,24,18,16,12,9,8,6,4,3,2,1] (by decide) (by decide +kernel) (by
    change tau (2^3*3^3) = 49
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^3) (3^3)),(tau_power (by decide : Nat.Prime 2) 3),(tau_power (by decide : Nat.Prime 3) 3)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b43 := Tree.done (make 7 63 147 [49,7,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 7) 1)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b44 := Tree.done (make 225 309705 1265625 [50625,16875,10125,5625,3375,2025,1875,1125,675,625,405,375,225,135,125,81,75,45,27,25,15,9,5,3,1] (by decide) (by decide +kernel) (by
    change tau (3^2*5^2) = 25
    rw [tau_cop (by decide +kernel : Nat.Coprime (3^2) (5^2)),(tau_power (by decide : Nat.Prime 3) 2),(tau_power (by decide : Nat.Prime 5) 2)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b45 := Tree.done (make 243 117855 649539 [59049,19683,6561,2187,729,243,81,27,9,3,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 3) 5)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b46 := Tree.done (make 2048 12578816 96468992 [4194304,2097152,1048576,524288,262144,131072,65536,32768,16384,8192,4096,2048,1024,512,256,128,64,32,16,8,4,2,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 2) 11)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b47 := Tree.done (make 112 97440 338688 [12544,6272,3136,1792,1568,896,784,448,392,256,224,196,128,112,98,64,56,49,32,28,16,14,8,7,4,2,1] (by decide) (by decide +kernel) (by
    change tau (2^4*7^1) = 27
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^4) (7^1)),(tau_power (by decide : Nat.Prime 2) 4),(tau_power (by decide : Nat.Prime 7) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b48 := Tree.done (make 45 9885 30375 [2025,675,405,225,135,81,75,45,27,25,15,9,5,3,1] (by decide) (by decide +kernel) (by
    change tau (3^2*5^1) = 15
    rw [tau_cop (by decide +kernel : Nat.Coprime (3^2) (5^1)),(tau_power (by decide : Nat.Prime 3) 2),(tau_power (by decide : Nat.Prime 5) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b49 := Tree.done (make 88 43648 162624 [7744,3872,1936,968,704,484,352,242,176,121,88,64,44,32,22,16,11,8,4,2,1] (by decide) (by decide +kernel) (by
    change tau (2^3*11^1) = 21
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^3) (11^1)),(tau_power (by decide : Nat.Prime 2) 3),(tau_power (by decide : Nat.Prime 11) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b50 := Tree.done (make 119 31773 127449 [14161,2023,833,289,119,49,17,7,1] (by decide) (by decide +kernel) (by
    change tau (7^1*17^1) = 9
    rw [tau_cop (by decide +kernel : Nat.Coprime (7^1) (17^1)),(tau_power (by decide : Nat.Prime 7) 1),(tau_power (by decide : Nat.Prime 17) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b51 := Tree.done (make 96 77912 304128 [9216,4608,3072,2304,1536,1152,1024,768,576,512,384,288,256,192,144,128,96,72,64,48,36,32,24,18,16,12,9,8,6,4,3,2,1] (by decide) (by decide +kernel) (by
    change tau (2^5*3^1) = 33
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^5) (3^1)),(tau_power (by decide : Nat.Prime 2) 5),(tau_power (by decide : Nat.Prime 3) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b52 := Tree.done (make 75 21075 84375 [5625,1875,1125,625,375,225,125,75,45,25,15,9,5,3,1] (by decide) (by decide +kernel) (by
    change tau (3^1*5^2) = 15
    rw [tau_cop (by decide +kernel : Nat.Coprime (3^1) (5^2)),(tau_power (by decide : Nat.Prime 3) 1),(tau_power (by decide : Nat.Prime 5) 2)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b53 := Tree.done (make 100 62200 250000 [10000,5000,2500,2000,1250,1000,625,500,400,250,200,125,100,80,50,40,25,20,16,10,8,5,4,2,1] (by decide) (by decide +kernel) (by
    change tau (2^2*5^2) = 25
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^2) (5^2)),(tau_power (by decide : Nat.Prime 2) 2),(tau_power (by decide : Nat.Prime 5) 2)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b54 := Tree.done (make 104 57564 227136 [10816,5408,2704,1352,832,676,416,338,208,169,104,64,52,32,26,16,13,8,4,2,1] (by decide) (by decide +kernel) (by
    change tau (2^3*13^1) = 21
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^3) (13^1)),(tau_power (by decide : Nat.Prime 2) 3),(tau_power (by decide : Nat.Prime 13) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b55 := Tree.done (make 432 2834398 11757312 [186624,93312,62208,46656,31104,23328,20736,15552,11664,10368,7776,6912,5832,5184,3888,3456,2916,2592,2304,1944,1728,1458,1296,1152,972,864,768,729,648,576,486,432,384,324,288,256,243,216,192,162,144,128,108,96,81,72,64,54,48,36,32,27,24,18,16,12,9,8,6,4,3,2,1] (by decide) (by decide +kernel) (by
    change tau (2^4*3^3) = 63
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^4) (3^3)),(tau_power (by decide : Nat.Prime 2) 4),(tau_power (by decide : Nat.Prime 3) 3)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b56 := Tree.done (make 51 5967 23409 [2601,867,289,153,51,17,9,3,1] (by decide) (by decide +kernel) (by
    change tau (3^1*17^1) = 9
    rw [tau_cop (by decide +kernel : Nat.Coprime (3^1) (17^1)),(tau_power (by decide : Nat.Prime 3) 1),(tau_power (by decide : Nat.Prime 17) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b57 := Tree.done (make 4096 50323456 419430400 [16777216,8388608,4194304,2097152,1048576,524288,262144,131072,65536,32768,16384,8192,4096,2048,1024,512,256,128,64,32,16,8,4,2,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 2) 12)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b58 := Tree.done (make 208 300768 1168128 [43264,21632,10816,5408,3328,2704,1664,1352,832,676,416,338,256,208,169,128,104,64,52,32,26,16,13,8,4,2,1] (by decide) (by decide +kernel) (by
    change tau (2^4*13^1) = 27
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^4) (13^1)),(tau_power (by decide : Nat.Prime 2) 4),(tau_power (by decide : Nat.Prime 13) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b59 := Tree.done (make 171 101061 438615 [29241,9747,3249,1539,1083,513,361,171,81,57,27,19,9,3,1] (by decide) (by decide +kernel) (by
    change tau (3^2*19^1) = 15
    rw [tau_cop (by decide +kernel : Nat.Coprime (3^2) (19^1)),(tau_power (by decide : Nat.Prime 3) 2),(tau_power (by decide : Nat.Prime 19) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b60 := Tree.done (make 297 461241 1852389 [88209,29403,9801,8019,3267,2673,1089,891,729,363,297,243,121,99,81,33,27,11,9,3,1] (by decide) (by decide +kernel) (by
    change tau (3^3*11^1) = 21
    rw [tau_cop (by decide +kernel : Nat.Coprime (3^3) (11^1)),(tau_power (by decide : Nat.Prime 3) 3),(tau_power (by decide : Nat.Prime 11) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b61 := Tree.done (make 176 222698 836352 [30976,15488,7744,3872,2816,1936,1408,968,704,484,352,256,242,176,128,121,88,64,44,32,22,16,11,8,4,2,1] (by decide) (by decide +kernel) (by
    change tau (2^4*11^1) = 27
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^4) (11^1)),(tau_power (by decide : Nat.Prime 2) 4),(tau_power (by decide : Nat.Prime 11) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b62 := Tree.done (make 8192 201310208 1811939328 [67108864,33554432,16777216,8388608,4194304,2097152,1048576,524288,262144,131072,65536,32768,16384,8192,4096,2048,1024,512,256,128,64,32,16,8,4,2,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 2) 13)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b63 := Tree.done (make 288 1130688 4561920 [82944,41472,27648,20736,13824,10368,9216,6912,5184,4608,3456,3072,2592,2304,1728,1536,1296,1152,1024,864,768,648,576,512,432,384,324,288,256,216,192,162,144,128,108,96,81,72,64,54,48,36,32,27,24,18,16,12,9,8,6,4,3,2,1] (by decide) (by decide +kernel) (by
    change tau (2^5*3^2) = 55
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^5) (3^2)),(tau_power (by decide : Nat.Prime 2) 5),(tau_power (by decide : Nat.Prime 3) 2)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b64 := Tree.done (make 351 616005 2587221 [123201,41067,13689,9477,4563,3159,1521,1053,729,507,351,243,169,117,81,39,27,13,9,3,1] (by decide) (by decide +kernel) (by
    change tau (3^3*13^1) = 21
    rw [tau_cop (by decide +kernel : Nat.Coprime (3^3) (13^1)),(tau_power (by decide : Nat.Prime 3) 3),(tau_power (by decide : Nat.Prime 13) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b65 := Tree.done (make 304 576384 2495232 [92416,46208,23104,11552,5776,4864,2888,2432,1444,1216,722,608,361,304,256,152,128,76,64,38,32,19,16,8,4,2,1] (by decide) (by decide +kernel) (by
    change tau (2^4*19^1) = 27
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^4) (19^1)),(tau_power (by decide : Nat.Prime 2) 4),(tau_power (by decide : Nat.Prime 19) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b66 := Tree.done (make 11 143 363 [121,11,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 11) 1)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b67 := Tree.done (make 121 17545 73205 [14641,1331,121,11,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 11) 2)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b68 := Tree.done (make 864 13207212 57480192 [746496,373248,248832,186624,124416,93312,82944,62208,46656,41472,31104,27648,23328,20736,15552,13824,11664,10368,9216,7776,6912,5832,5184,4608,3888,3456,3072,2916,2592,2304,1944,1728,1536,1458,1296,1152,1024,972,864,768,729,648,576,512,486,432,384,324,288,256,243,216,192,162,144,128,108,96,81,72,64,54,48,36,32,27,24,18,16,12,9,8,6,4,3,2,1] (by decide) (by decide +kernel) (by
    change tau (2^5*3^3) = 77
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^5) (3^3)),(tau_power (by decide : Nat.Prime 2) 5),(tau_power (by decide : Nat.Prime 3) 3)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b69 := Tree.done (make 729 1062153 6908733 [531441,177147,59049,19683,6561,2187,729,243,81,27,9,3,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 3) 6)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b70 := Tree.done (make 117 54171 205335 [13689,4563,1521,1053,507,351,169,117,81,39,27,13,9,3,1] (by decide) (by decide +kernel) (by
    change tau (3^2*13^1) = 15
    rw [tau_cop (by decide +kernel : Nat.Coprime (3^2) (13^1)),(tau_power (by decide : Nat.Prime 3) 2),(tau_power (by decide : Nat.Prime 13) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b71 := Tree.done (make 133 37905 159201 [17689,2527,931,361,133,49,19,7,1] (by decide) (by decide +kernel) (by
    change tau (7^1*19^1) = 9
    rw [tau_cop (by decide +kernel : Nat.Coprime (7^1) (19^1)),(tau_power (by decide : Nat.Prime 7) 1),(tau_power (by decide : Nat.Prime 19) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b72 := Tree.done (make 153 82323 351135 [23409,7803,2601,1377,867,459,289,153,81,51,27,17,9,3,1] (by decide) (by decide +kernel) (by
    change tau (3^2*17^1) = 15
    rw [tau_cop (by decide +kernel : Nat.Coprime (3^2) (17^1)),(tau_power (by decide : Nat.Prime 3) 2),(tau_power (by decide : Nat.Prime 17) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b73 := Tree.done (make 16384 805273600 7784628224 [268435456,134217728,67108864,33554432,16777216,8388608,4194304,2097152,1048576,524288,262144,131072,65536,32768,16384,8192,4096,2048,1024,512,256,128,64,32,16,8,4,2,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 2) 14)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b74 := Tree.done (make 245 205555 900375 [60025,12005,8575,2401,1715,1225,343,245,175,49,35,25,7,5,1] (by decide) (by decide +kernel) (by
    change tau (5^1*7^2) = 15
    rw [tau_cop (by decide +kernel : Nat.Coprime (5^1) (7^2)),(tau_power (by decide : Nat.Prime 5) 1),(tau_power (by decide : Nat.Prime 7) 2)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b75 := Tree.done (make 459 1022383 4424301 [210681,70227,23409,12393,7803,4131,2601,1377,867,729,459,289,243,153,81,51,27,17,9,3,1] (by decide) (by decide +kernel) (by
    change tau (3^3*17^1) = 21
    rw [tau_cop (by decide +kernel : Nat.Coprime (3^3) (17^1)),(tau_power (by decide : Nat.Prime 3) 3),(tau_power (by decide : Nat.Prime 17) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b76 := Tree.done (make 625 585625 3515625 [390625,78125,15625,3125,625,125,25,5,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 5) 4)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b77 := Tree.done (make 32768 3221159936 33285996544 [1073741824,536870912,268435456,134217728,67108864,33554432,16777216,8388608,4194304,2097152,1048576,524288,262144,131072,65536,32768,16384,8192,4096,2048,1024,512,256,128,64,32,16,8,4,2,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 2) 15)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b78 := Tree.done (make 20 2240 6000 [400,200,100,80,50,40,25,20,16,10,8,5,4,2,1] (by decide) (by decide +kernel) (by
    change tau (2^2*5^1) = 15
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^2) (5^1)),(tau_power (by decide : Nat.Prime 2) 2),(tau_power (by decide : Nat.Prime 5) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b79 := Tree.done (make 184 160126 710976 [33856,16928,8464,4232,2116,1472,1058,736,529,368,184,92,64,46,32,23,16,8,4,2,1] (by decide) (by decide +kernel) (by
    change tau (2^3*23^1) = 21
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^3) (23^1)),(tau_power (by decide : Nat.Prime 2) 3),(tau_power (by decide : Nat.Prime 23) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b80 := Tree.done (make 416 1355328 5710848 [173056,86528,43264,21632,13312,10816,6656,5408,3328,2704,1664,1352,1024,832,676,512,416,338,256,208,169,128,104,64,52,32,26,16,13,8,4,2,1] (by decide) (by decide +kernel) (by
    change tau (2^5*13^1) = 33
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^5) (13^1)),(tau_power (by decide : Nat.Prime 2) 5),(tau_power (by decide : Nat.Prime 13) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b81 := Tree.done (make 325 374907 1584375 [105625,21125,8125,4225,1625,845,625,325,169,125,65,25,13,5,1] (by decide) (by decide +kernel) (by
    change tau (5^2*13^1) = 15
    rw [tau_cop (by decide +kernel : Nat.Coprime (5^2) (13^1)),(tau_power (by decide : Nat.Prime 5) 2),(tau_power (by decide : Nat.Prime 13) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b82 := Tree.done (make 368 766168 3656448 [135424,67712,33856,16928,8464,5888,4232,2944,2116,1472,1058,736,529,368,256,184,128,92,64,46,32,23,16,8,4,2,1] (by decide) (by decide +kernel) (by
    change tau (2^4*23^1) = 27
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^4) (23^1)),(tau_power (by decide : Nat.Prime 2) 4),(tau_power (by decide : Nat.Prime 23) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b83 := Tree.done (make 400 1700776 7200000 [160000,80000,40000,32000,20000,16000,10000,8000,6400,5000,4000,3200,2500,2000,1600,1280,1250,1000,800,640,625,500,400,320,256,250,200,160,128,125,100,80,64,50,40,32,25,20,16,10,8,5,4,2,1] (by decide) (by decide +kernel) (by
    change tau (2^4*5^2) = 45
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^4) (5^2)),(tau_power (by decide : Nat.Prime 2) 4),(tau_power (by decide : Nat.Prime 5) 2)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b84 := Tree.done (make 800 8011720 35200000 [640000,320000,160000,128000,80000,64000,40000,32000,25600,20000,16000,12800,10000,8000,6400,5120,5000,4000,3200,2560,2500,2000,1600,1280,1250,1024,1000,800,640,625,512,500,400,320,256,250,200,160,128,125,100,80,64,50,40,32,25,20,16,10,8,5,4,2,1] (by decide) (by decide +kernel) (by
    change tau (2^5*5^2) = 55
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^5) (5^2)),(tau_power (by decide : Nat.Prime 2) 5),(tau_power (by decide : Nat.Prime 5) 2)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b85 := Tree.done (make 65536 12884770816 141733920768 [4294967296,2147483648,1073741824,536870912,268435456,134217728,67108864,33554432,16777216,8388608,4194304,2097152,1048576,524288,262144,131072,65536,32768,16384,8192,4096,2048,1024,512,256,128,64,32,16,8,4,2,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 2) 16)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b86 := Tree.done (make 131072 51539345408 601295421440 [17179869184,8589934592,4294967296,2147483648,1073741824,536870912,268435456,134217728,67108864,33554432,16777216,8388608,4194304,2097152,1048576,524288,262144,131072,65536,32768,16384,8192,4096,2048,1024,512,256,128,64,32,16,8,4,2,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 2) 17)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b87 := Tree.done (make 2187 9563751 71744535 [4782969,1594323,531441,177147,59049,19683,6561,2187,729,243,81,27,9,3,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 3) 7)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b88 := Tree.done (make 6561 86086881 731794257 [43046721,14348907,4782969,1594323,531441,177147,59049,19683,6561,2187,729,243,81,27,9,3,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 3) 8)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b89 := Tree.done (make 262144 206157905920 2542620639232 [68719476736,34359738368,17179869184,8589934592,4294967296,2147483648,1073741824,536870912,268435456,134217728,67108864,33554432,16777216,8388608,4194304,2097152,1048576,524288,262144,131072,65536,32768,16384,8192,4096,2048,1024,512,256,128,64,32,16,8,4,2,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 2) 18)) (by decide) (by decide +kernel))
def rest : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem complete : chain (2::rest) := by
  refine link (by decide) (by decide +kernel) ?_
  refine link (by decide) (by decide +kernel) ?_
  refine link (by decide) (by decide +kernel) ?_
  refine link (by decide) (by decide +kernel) ?_
  refine link (by decide) (by decide +kernel) ?_
  refine link (by decide) (by decide +kernel) ?_
  refine link (by decide) (by decide +kernel) ?_
  refine link (by decide) (by decide +kernel) ?_
  refine link (by decide) (by decide +kernel) ?_
  refine link (by decide) (by decide +kernel) ?_
  refine link (by decide) (by decide +kernel) ?_
  refine link (by decide) (by decide +kernel) ?_
  rw [chain]
  decide
open Smooth
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g0 : Cover 2402 2547 :=
  viaLists 2402 2546 101510 2912 1485 (generate [(2,5),(7,1),(13,1)]) (generate [(3,3),(5,1),(11,1)]) rest (f [f [z,b0],f [b1,f [b1,f [b1,f []],b0],b2,b3,b1,b1],f [b4,f [b0,b0,b5],b6,b4,b4],f [b7,b7,f [b2,f []],b7],f [b8,b9,b2,b3],b10,b11,b12,b13])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g1 : Cover 2547 2685 :=
  viaLists 2547 2684 125213 5265 1232 (generate [(3,4),(5,1),(13,1)]) (generate [(2,4),(7,1),(11,1)]) rest (f [z,f [z,f [z,f [z,b14],b1],b1,b3,z,b1],f [b4,f [b0,b0,b5],b2,b4,b4],f [b7,b7,f [b2,f []],b7],b8,b10,b11,b12])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g2 : Cover 2685 2941 :=
  viaLists 2685 2940 144429 2912 2475 (generate [(2,5),(7,1),(13,1)]) (generate [(3,2),(5,2),(11,1)]) rest (f [f [],f [z,f [z,b15,b1],b1,b3,z,b1],f [b4,f [b0,b16,b5],b2,b4,b4],f [b7,b7,f [b2,f []],b7],b8,b10,b11,b12])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g3 : Cover 2941 3288 :=
  viaLists 2941 3287 163026 5824 1485 (generate [(2,6),(7,1),(13,1)]) (generate [(3,3),(5,1),(11,1)]) rest (f [f [],f [z,f [b1,b15,b1],b2,b3,z,b1],f [b4,f [b0,b16,b5],b2,b4,b4],f [b7,b7,f [b2,f []],b7,b7],b8,b10,b11,b12])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g4 : Cover 3288 3797 :=
  viaLists 3288 3796 193948 8775 1232 (generate [(3,3),(5,2),(13,1)]) (generate [(2,4),(7,1),(11,1)]) rest (f [f [z,z,b2],f [z,f [b1,b15,b1],b2,b3],f [b4,b17,b2,b3,b4],f [b7,b7,b18,b7,b7],b8,b10,b11,b12])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g5 : Cover 3797 4159 :=
  viaLists 3797 4158 232325 5824 2475 (generate [(2,6),(7,1),(13,1)]) (generate [(3,2),(5,2),(11,1)]) rest (f [f [z,z,b2],f [b1,f [b1,b15,b1],b2,b3,b1],f [b4,b17,b2,b3,b4],f [b7,b0,b18,b7,b7],b8,b10,b11,b12,b13])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g6 : Cover 4159 4650 :=
  viaLists 4159 4649 255260 18304 945 (generate [(2,7),(11,1),(13,1)]) (generate [(3,3),(5,1),(7,1)]) rest (f [f [z,z,b2],f [b1,f [b1,b15,b1],b2,b3,b1],f [b4,f [b0,f [b0,f []],b5],b2,b3,b4],f [b7,f [b0,b0,b5],b18,b7,b7],b8,b10,b11,b12,b13])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g7 : Cover 4650 5695 :=
  viaLists 4650 5694 322250 8775 2464 (generate [(3,3),(5,2),(13,1)]) (generate [(2,5),(7,1),(11,1)]) rest (f [f [z,z,b2],f [b1,f [b1,b15,b1,b0],b2,b3,b19],f [b4,f [b0,f [b0,f [f [z,b20]]],b5],b2,b3,b4,b4],f [b7,f [b0,b0,b5],b18,b7,b7],f [b8,b8,f [b2,f [z,b21]],b3],b10,b11,b12,b13])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g8 : Cover 5695 6063 :=
  viaLists 5695 6062 401635 26325 1232 (generate [(3,4),(5,2),(13,1)]) (generate [(2,4),(7,1),(11,1)]) rest (f [f [z,b0,b2],f [b1,b22,b2,b1,b19],f [b4,f [b0,f [b0,f [f []]],b0],b4,b3,b4,b4],b7,b8,b10,b11,b12,b13])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g9 : Cover 6063 6576 :=
  viaLists 6063 6575 453959 25245 1456 (generate [(3,3),(5,1),(11,1),(17,1)]) (generate [(2,4),(7,1),(13,1)]) rest (f [z,f [z,b0,b2,b1,b19],f [z,f [b0,f [z,b23],b0],b6,b3,z,b4],b7,b8,b10,b11,b12,b13])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g10 : Cover 6576 7827 :=
  viaLists 6576 7826 518686 5824 7425 (generate [(2,6),(7,1),(13,1)]) (generate [(3,3),(5,2),(11,1)]) rest (f [f [z,b0,b2],f [b1,b22,f [b1,f [b1,b24],b2],b1,b19],f [b4,f [b0,f [b0,f [f [f [z,b25]]]],b0],b6,b3,b4,b4],f [b7,b7,b2,b3,b7],b8,b10,b11,b12,b13,b26])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g11 : Cover 7827 8574 :=
  viaLists 7827 8573 649856 42075 1456 (generate [(3,2),(5,2),(11,1),(17,1)]) (generate [(2,4),(7,1),(13,1)]) rest (f [f [],f [z,b0,b27,b1,b19],f [b4,f [b0,f [b0,b25],b0],b2,b3,b4,b4],f [b7,b7,b2,b3,b7],b8,b10,b11,b12,b13,b26])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g12 : Cover 8574 10501 :=
  viaLists 8574 10500 755966 25245 2912 (generate [(3,3),(5,1),(11,1),(17,1)]) (generate [(2,5),(7,1),(13,1)]) rest (f [f [z,z,z,b3],f [f [z,b28],b0,b27,b3,b19],f [b4,f [b0,f [f [b0,b29],b25],b0,b30],b6,b3,b4,b4],f [b7,f [b0,f [b0,f [z,b31]],b5],b2,b3,b7,b7],b8,b10,b11,b12,b13,b26])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g13 : Cover 10501 11069 :=
  viaLists 10501 11068 948806 89505 1232 (generate [(3,4),(5,1),(13,1),(17,1)]) (generate [(2,4),(7,1),(11,1)]) rest (f [f [z,z,z,b3],f [b1,b1,b2,b3,b1],f [b4,f [b0,b16,b0,b4],b2,b4,b4],f [b7,f [b0,f [b0,f [f [z,b20]]],b5],b2,b3,b7,b7],b8,b10,b11,b12,z,b26])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g14 : Cover 11069 12126 :=
  viaLists 11069 12125 1081317 42075 2912 (generate [(3,2),(5,2),(11,1),(17,1)]) (generate [(2,5),(7,1),(13,1)]) rest (f [f [z,z,z,b3],f [b1,f [b1,b1,b5,b1],b2,b3,b1],f [b4,b17,b2,b4,b19],f [b7,f [b0,f [b0,f [f []]],b0],b2,b7,b7,b7],b8,b10,b11,b12,b13])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g15 : Cover 12126 13557 :=
  viaLists 12126 13556 1222810 25245 5824 (generate [(3,3),(5,1),(11,1),(17,1)]) (generate [(2,6),(7,1),(13,1)]) rest (f [f [z,z,z,b3],f [b1,f [b1,b1,b5,b1],b2,b3,b1],f [b4,b17,b2,b4,b19],f [b7,f [b0,f [b0,f [f []]],b0],b18,b7,b7,b7],b8,b10,b11,b12,b13])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g16 : Cover 13557 15654 :=
  viaLists 13557 15653 1455286 20944 8775 (generate [(2,4),(7,1),(11,1),(17,1)]) (generate [(3,3),(5,2),(13,1)]) rest (f [f [z,b0,z,b3],f [b1,f [b1,b1,b5,b1],b2,b3,b1],f [b4,b17,f [b4,f [b28,f [z,b31]],b2],b4,b19,z,b4],f [b7,f [b0,f [b0,b32],b0],b18,b7,b7,b7],f [b8,b8,b2,b3,b8],b10,b11,b12,b13,z,b33])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g17 : Cover 15654 17148 :=
  viaLists 15654 17147 1748832 42075 5824 (generate [(3,2),(5,2),(11,1),(17,1)]) (generate [(2,6),(7,1),(13,1)]) rest (f [f [z,b0],f [b1,b22,b2,b3,b1,b1],f [b4,b17,f [b4,f [b28,f [f [z,b34]]],b4],b4,b19],f [b7,f [b0,b35,b0],b2,b7,b7,b7],f [b8,b8,b2,b3,b8],b10,b11,b12,b13])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g18 : Cover 17148 19173 :=
  viaLists 17148 19172 1928388 16065 18304 (generate [(3,3),(5,1),(7,1),(17,1)]) (generate [(2,7),(11,1),(13,1)]) rest (f [f [z,b0,b2],f [b1,b22,b2,b3,b1,b1],f [b4,b17,f [b4,f [b28,f [f []]],b4],b3,b19],f [b7,f [b0,b35,b0],b2,b7,b7,b7],f [b8,f [b0,f [b0,f [z,b31]],b5],b2,b3,b8],b10,b11,b12,b13])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g19 : Cover 19173 23481 :=
  viaLists 19173 23480 2428215 149175 2464 (generate [(3,3),(5,2),(13,1),(17,1)]) (generate [(2,5),(7,1),(11,1)]) rest (f [f [z,b0,b2],f [b1,b22,b2,b3,b1,b1],f [b4,f [b4,b28,b5,b0],f [b4,f [b28,f [f [f [z,b36]]]],b4,z,b4],b3,b4],f [b7,f [b0,b35,b0,b7],b2,b7,b19,b7],f [b8,f [b0,f [b0,f [f [z,b20]]],b5],b2,b3,b8,b8],b10,b11,b12,b13,b26])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g20 : Cover 23481 26427 :=
  viaLists 23481 26426 3042279 20944 26325 (generate [(2,4),(7,1),(11,1),(17,1)]) (generate [(3,4),(5,2),(13,1)]) rest (f [f [z,b0],f [b1,b0,b2,b3,b1,b1],f [b4,f [b0,b0,b5,b0],b6,b3,b4,b4],f [b7,b7,b2,b7,b7,b7],f [b8,b9,b8,b3,b8,b8],b10,b11,b12,b13,b26])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g21 : Cover 26427 27114 :=
  viaLists 26427 27113 3635208 27664 25245 (generate [(2,4),(7,1),(13,1),(19,1)]) (generate [(3,3),(5,1),(11,1),(17,1)]) rest (f [z,f [z,b0,b2,b3,z,b1],f [b4,f [b0,b0,b5,b0],b2,b4,b4,b4],f [b7,b7,b2,b7,b7],b8,b10,b11,b12,b13,b26])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g22 : Cover 27114 33207 :=
  viaLists 27114 33206 3925340 126225 5824 (generate [(3,3),(5,2),(11,1),(17,1)]) (generate [(2,6),(7,1),(13,1)]) rest (f [f [z,b0,z,z,b19],f [b1,f [b1,f [b1,f [b1,b37],b0],b0,z,b1],b2,b3,b19,b1],f [b4,f [b0,f [b0,b0,b38],b5,b0],b6,b3,b4,b4],f [b7,b7,f [b2,f [b28,f [f [],b31]],b2],b7,b7,z,b7],b8,b10,b11,b12,b13,b26])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g23 : Cover 33207 37374 :=
  viaLists 33207 37373 5082704 41888 26325 (generate [(2,5),(7,1),(11,1),(17,1)]) (generate [(3,4),(5,2),(13,1)]) rest (f [f [],f [z,f [z,f [z,b14,b0],b0,b1],b2,b3,b19,b1],f [b4,f [b0,b16,b5,b0],b2,b4,b4,b4],f [b7,b7,f [b2,f [b28,f [f []]],b2],b7,b7,z,b7],b8,b10,b11,b12,b13,b26])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g24 : Cover 37374 45773 :=
  viaLists 37374 45772 6069045 55328 25245 (generate [(2,5),(7,1),(13,1),(19,1)]) (generate [(3,3),(5,1),(11,1),(17,1)]) rest (f [f [z,z,b2],f [z,f [b0,f [z,b14,b0],b0,b1],b2,b3,b19,b1],f [b4,f [b0,b16,b5,b0],b2,b39,b4,b4],f [b7,b7,f [b2,f [b28,f [f [f [z,b36]]]],b2,z,b2],b3,b7,z,b7],f [b8,b8,b2,b3,b8,b8],b10,b11,b12,b13,b26])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g25 : Cover 45773 46962 :=
  viaLists 45773 46961 7579937 23408 89505 (generate [(2,4),(7,1),(11,1),(19,1)]) (generate [(3,4),(5,1),(13,1),(17,1)]) rest (f [f [z,z,b2],f [z,f [b1,b15,b1],b2,b3,b1],f [b4,b17,b2,b3,b4,b4],f [b7,f [b0,b0,b5,b0],b18,b7,b7],f [b8,b8,b2,b3,b8],b10,b11,b12,b13])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g26 : Cover 46962 48249 :=
  viaLists 46962 48248 8225382 83776 26325 (generate [(2,6),(7,1),(11,1),(17,1)]) (generate [(3,4),(5,2),(13,1)]) rest (f [f [z,z,b2],f [z,f [b1,b15,b1],b2,b3,b1],f [b4,b4,b4,b3,b4,b4],f [b7,f [b0,b0,b5,b0],b18,b7,b7],f [b8,b8,b2,b3,b8],b10,b11,b12,b13])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g27 : Cover 48249 52854 :=
  viaLists 48249 52853 8691480 55328 42075 (generate [(2,5),(7,1),(13,1),(19,1)]) (generate [(3,2),(5,2),(11,1),(17,1)]) rest (f [f [z,z,b2],f [b1,f [b1,b15,b1],b2,b3,b1,z,b1],f [b4,b17,b2,b3,b4,b4],f [b7,f [b0,b0,b5,b0],b18,b7,b7,b7],f [b8,b8,b2,b3,b8],b10,b11,b12,b13])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g28 : Cover 52854 59093 :=
  viaLists 52854 59092 9820086 110656 25245 (generate [(2,6),(7,1),(13,1),(19,1)]) (generate [(3,3),(5,1),(11,1),(17,1)]) rest (f [f [z,z,b2],f [b1,f [b1,b15,b1,b0],b2,b3,b1,z,b1],f [b4,b17,b2,b3,b19,b4],f [b7,f [b0,b0,b5,b0],b18,b7,b7,b7],f [b8,b8,f [b2,f [b28,f [z,b31]],b2],b3,b8,z,b8],b10,b11,b12,b13,b26])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g29 : Cover 59093 68234 :=
  viaLists 59093 68233 11724873 166725 20944 (generate [(3,3),(5,2),(13,1),(19,1)]) (generate [(2,4),(7,1),(11,1),(17,1)]) rest (f [f [z,z,b2],f [b1,f [b1,b28,b1,b0],b2,b3,b19,z,b1],f [b4,f [b0,f [b0,f [b0,f [z,b29]],b28],b4,z,b0],b4,b3,b4,b4],f [b7,f [b0,b35,b5,b0],b18,b7,b7,b7],f [b8,b8,f [b2,f [b28,f [f [z,b34]]],b2],b3,b8,z,b8],b10,b11,b12,b13,b26])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g30 : Cover 68234 74747 :=
  viaLists 68234 74746 14088257 110656 42075 (generate [(2,6),(7,1),(13,1),(19,1)]) (generate [(3,2),(5,2),(11,1),(17,1)]) rest (f [f [z,z,b2],f [b1,b22,b2,b3,b19],f [b4,f [b0,f [b0,f [b0,b29],b0],b0,b0,b0],b6,b3,b4,b4],f [b7,b7,b2,b7,b7,b7],f [b8,b8,b40,b3,b8],b10,b11,b12,b13,b26])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g31 : Cover 74747 83569 :=
  viaLists 74747 83568 15524796 305235 18304 (generate [(3,3),(5,1),(7,1),(17,1),(19,1)]) (generate [(2,7),(11,1),(13,1)]) rest (f [f [z,b0,b2],f [b1,b22,b2,b3,b19],f [b4,f [b0,f [b0,f [b28,b31],b28],b4,b0,b0],f [b4,b28,b5,b4],b3,b4,b4],f [b7,b41,b2,b42,b7,b7],f [b8,b8,b40,b3,b8],b10,b11,b12,b13,b26])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g32 : Cover 83569 102351 :=
  viaLists 83569 102350 19610491 46816 149175 (generate [(2,5),(7,1),(11,1),(19,1)]) (generate [(3,3),(5,2),(13,1),(17,1)]) rest (f [f [z,b0,b2],f [b1,b22,f [b1,f [b1,f [b1,b37],b28],b2,z,b1],b1,b19,b1],f [b4,f [b0,f [b0,f [f [b0,b20],b29],b0],b0,b0,b0],b6,b3,b4,b4,b4],f [b7,b7,b2,b3,b7,b7],f [b8,b9,b40,b3,b8,b8],b10,b11,b12,b13,b26])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g33 : Cover 102351 118185 :=
  viaLists 102351 118184 24601408 500175 20944 (generate [(3,4),(5,2),(13,1),(19,1)]) (generate [(2,4),(7,1),(11,1),(17,1)]) rest (f [f [],f [z,b0,b27,b3,b19,b1],f [b4,f [b0,f [b0,b25,b0],b0,b30],b6,b3,b4,b4,b4],f [b7,b7,b2,b3,b7,b7],b8,b10,b11,b12,b13,b26,b33])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g34 : Cover 118185 144746 :=
  viaLists 118185 144745 31799301 110656 126225 (generate [(2,6),(7,1),(13,1),(19,1)]) (generate [(3,3),(5,2),(11,1),(17,1)]) rest (f [f [z,z,z,b3],f [z,b0,b27,b3,b19,b1],f [b4,f [b0,f [b0,b25,b0],b0,b30],b2,b3,b19,b4,b4],f [b7,f [b0,f [b0,f [b43,f [z,b29]],b38],b5,b0,b0],f [b2,b2,b44,b2],b3,b7,b7],f [b8,b8,b8,b3,b8,b8],b10,b11,b12,b13,b26,b33])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g35 : Cover 144746 167138 :=
  viaLists 144746 167137 41175713 500175 41888 (generate [(3,4),(5,2),(13,1),(19,1)]) (generate [(2,5),(7,1),(11,1),(17,1)]) rest (f [f [z,z,z,b3],f [z,f [b1,b1,b5,b1],b2,b3,b1,b1],f [b4,f [b0,b16,b5,b4],b2,b4,b19,b4,b4],f [b7,f [b0,f [b0,f [b28,b31],b28],b5,b0,b0],f [b2,b28,b5,b2],b3,b7,b7],f [b8,b8,b2,b3,b8,b8],b10,b11,b12,b13,b26,b33])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g36 : Cover 167138 204702 :=
  viaLists 167138 204701 50359225 221312 126225 (generate [(2,7),(7,1),(13,1),(19,1)]) (generate [(3,3),(5,2),(11,1),(17,1)]) rest (f [f [z,z,z,b3],f [b1,f [b1,b1,b5,b1],b2,b3,b1,b45],f [b4,f [f [z,b25,b0],b16,b5,b4],f [b4,f [b28,f [b28,f [z,b34]],b2],b2,b4,b4],b4,b19,b4,b4],f [b7,f [b7,f [b28,f [f [b0,b20],b31],b28],b5,b0,b0],f [b2,f [b28,b28,b38],b5,b2],b3,b7,b7,b7],f [b8,b8,b2,b3,b8,b8],b10,b11,b12,b13,b26,b33])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g37 : Cover 204702 221103 :=
  viaLists 204702 221102 66831165 500175 83776 (generate [(3,4),(5,2),(13,1),(19,1)]) (generate [(2,6),(7,1),(11,1),(17,1)]) rest (f [f [],f [b1,b22,b2,b3,b1,b1],f [b4,b17,f [b4,f [b28,f [b28,b31],b28],b4,b4,b4],b3,b19,b4],f [b7,f [b0,b35,b0,b0],b2,b7,b7,b7,b7],f [b8,b8,b2,b3,b8,b8],b10,b11,b12,b13,b26,z,b46])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g38 : Cover 221103 253478 :=
  viaLists 221103 253477 73851561 387296 126225 (generate [(2,5),(7,2),(13,1),(19,1)]) (generate [(3,3),(5,2),(11,1),(17,1)]) rest (f [f [z,z,b2],f [b1,f [b1,b28,b5],b2,b3,b1,b45],f [b4,b17,f [b4,f [b28,f [b28,b31],b28],b4,b4,b4],b3,b19,b4,b4],f [b7,f [b0,b35,b0,b7],b18,b7,b19,b7,b7],f [b8,f [b0,f [b0,f [b0,f [z,b34]],b28],b5,z,b0],b2,b3,b8,b8],b10,b11,b12,b13,b26,z,b46])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g39 : Cover 253478 270795 :=
  viaLists 253478 270794 86835299 580635 110656 (generate [(3,3),(5,1),(11,1),(17,1),(23,1)]) (generate [(2,6),(7,1),(13,1),(19,1)]) rest (f [f [z,b0,b2],f [b1,b22,b2,b3,b1,b1],f [b4,b4,f [b4,f [b28,b24,b28],b4,b4,b4],b3,b4,b4],f [b7,b41,b2,b7,b19,b7,b7],f [b8,f [b0,f [b0,b47,b28],b5,z,b0],b2,b3,b8,b8],b10,b11,b12,b13,b26])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g40 : Cover 270795 283397 :=
  viaLists 270795 283396 92867398 163856 447525 (generate [(2,4),(7,2),(11,1),(19,1)]) (generate [(3,4),(5,2),(13,1),(17,1)]) rest (f [f [z,b0,b2],f [b1,b22,b2,b3,b1,b1],f [b4,b4,f [b4,f [b28,b24,b28],b4,b4,b4],b3,b4,b4],f [b7,b41,b2,b7,b19,b7,b7],f [b8,f [b0,b21,b5,z,b0],b8,b3,b8,b8],b10,b11,b12,b13,b26])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g41 : Cover 283397 312687 :=
  viaLists 283397 312686 103636476 481712 166725 (generate [(2,4),(7,1),(11,1),(17,1),(23,1)]) (generate [(3,3),(5,2),(13,1),(19,1)]) rest (f [f [z,b0,b2],f [b1,b22,b2,b3,b19,b1],f [b4,f [b4,b28,b5,b0],f [b4,b48,b4,b4,b4],b3,b4,b4,z,b4],f [b7,b41,b2,b7,b19,b7,b7],f [b8,f [b0,b21,b5,b0,b0],b8,b3,b8,b8],b10,b11,b12,b13,b26])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g42 : Cover 312687 358472 :=
  viaLists 312687 358471 120001639 774592 126225 (generate [(2,6),(7,2),(13,1),(19,1)]) (generate [(3,3),(5,2),(11,1),(17,1)]) rest (f [f [z,b0,b2],f [b1,b22,b2,b3,b19,b1],f [b4,f [b4,b28,b5,b0],f [b4,b48,b4,b2,b4],b3,b4,b4,z,b4],f [b7,b41,b2,b7,b19,b7,b7],f [b8,b9,b8,b3,b8,b8],b10,b11,b12,b13,b26,b33])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g43 : Cover 358472 382962 :=
  viaLists 358472 382961 138041757 420992 305235 (generate [(2,7),(11,1),(13,1),(23,1)]) (generate [(3,3),(5,1),(7,1),(17,1),(19,1)]) rest (f [f [z,b0],f [b1,b0,b2,b3,b19,b1],f [b4,f [b0,b0,b5,b0],b6,b3,b4,b45],f [b7,b7,f [b2,f [b28,f [b28,f [z,b34]],b2],b2,b2,b2],b7,b7,b7,b7],b8,b10,b11,b12,b13,b26,b33])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g44 : Cover 382962 400783 :=
  viaLists 382962 400782 155780515 387296 378675 (generate [(2,5),(7,2),(13,1),(19,1)]) (generate [(3,4),(5,2),(11,1),(17,1)]) rest (f [f [],f [z,b0,b2,b3,b19,b1],f [b4,f [b0,b0,b5,b0],b2,b3,b4,b4],f [b7,b7,f [b2,f [b28,f [b28,b49],b28],b2,z,b2],b7,b7,b7,b7],b8,b10,b11,b12,b13,b26,b33])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g45 : Cover 400783 490857 :=
  viaLists 400783 490856 173598081 1076768 149175 (generate [(2,5),(7,1),(11,1),(19,1),(23,1)]) (generate [(3,3),(5,2),(13,1),(17,1)]) rest (f [f [z,b0,z,z,b19],f [b1,b0,b27,b3,b19,b1],f [b4,f [b0,f [b0,b0,b38,b0],b5,b0],b6,b3,b4,b45],f [b7,b7,f [b2,f [b28,f [b43,f [f [z,b50]]],b2],b2,b2,b2],b3,b7,b7,b7],b8,f [b10,b51,b2,b3,b19,b10],b11,b12,b13,b26,b33])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g46 : Cover 490857 541589 :=
  viaLists 490857 541588 218842138 481712 500175 (generate [(2,4),(7,1),(11,1),(17,1),(23,1)]) (generate [(3,4),(5,2),(13,1),(19,1)]) rest (f [f [],f [z,f [z,f [z,b14,b0],b0,b1],b2,b3,b19,b1],f [b4,f [b0,b16,b5,b0],b2,b3,b4,b4,b4],f [b7,b7,f [b2,f [b28,f [b28,b31],b28],b2,b2,b2],b3,b7,b7,b7],f [b8,b8,b2,b3,b8,b8,b8],b10,b11,b12,b13,b26,b33])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g47 : Cover 541589 566793 :=
  viaLists 541589 566792 253338162 774592 378675 (generate [(2,6),(7,2),(13,1),(19,1)]) (generate [(3,4),(5,2),(11,1),(17,1)]) rest (f [f [],f [z,f [z,b15,b1,b1],b2,b3,b1,z,b1],f [b4,b17,b2,b3,b4,b4,b4],f [b7,b7,f [b2,f [b28,b24,b28],b2,b2,b2],b7,b7,b7],f [b8,b8,b2,b3,b8,z,b8],b10,b11,b12,b13,b26,b33])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g48 : Cover 566793 694177 :=
  viaLists 566793 694176 282338322 2903175 110656 (generate [(3,3),(5,2),(11,1),(17,1),(23,1)]) (generate [(2,6),(7,1),(13,1),(19,1)]) rest (f [f [z,z,z,b3],f [z,f [z,f [z,b14,b1],b1,b1],b2,b3,b1,b1,b1],f [b4,f [b0,b16,b5,b0,b0],b2,b3,b19,b4,b4],f [b7,f [b7,b28,b52,b0],f [b2,f [b28,f [f [b28,b34],b31],b28],b2,b30,b2],b3,b7,b7,b7,b7],f [b8,b8,b2,b3,b8,b8,b8],b10,b11,b12,b13,b26,b33,b46])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g49 : Cover 694177 801566 :=
  viaLists 694177 801565 366930556 963424 500175 (generate [(2,5),(7,1),(11,1),(17,1),(23,1)]) (generate [(3,4),(5,2),(13,1),(19,1)]) rest (f [f [z,z,b2,b3],f [z,f [b1,b15,b1,b30],b2,b3,b1,z,b1],f [b4,b17,b2,b3,b19,b4,b4],f [b7,f [b7,b28,b5,b0,b0],b18,b7,b7,b7,z,b7],f [b8,b8,f [b2,f [b28,f [b28,f [z,b34]],b2],b2,b2,b2],b3,b8,b8,b8],b10,b11,b12,b13,b26,b33,b46])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g50 : Cover 801566 981714 :=
  viaLists 801566 981713 449398743 2903175 221312 (generate [(3,3),(5,2),(11,1),(17,1),(23,1)]) (generate [(2,7),(7,1),(13,1),(19,1)]) rest (f [f [z,z,b2,b3],f [b1,f [b1,b15,b1,b30],b2,b3,b19,b45,b1],f [b4,b17,f [b2,b2,b53,b4],b3,b19,b4,b4],f [b7,f [b7,f [b28,b28,b38,b0],b5,b0,b0],b18,b7,b7,b7,z,b7],f [b8,b8,f [b2,f [b28,f [b43,f [f [z,b50]]],b2],b2,b2,b2],b3,b8,b8,b8],b10,b11,b12,b13,b26,b33,b46])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g51 : Cover 981714 1060372 :=
  viaLists 981714 1060371 597027870 1926848 500175 (generate [(2,6),(7,1),(11,1),(17,1),(23,1)]) (generate [(3,4),(5,2),(13,1),(19,1)]) rest (f [f [z,z,b2],f [b1,b22,b2,b3,b19,b1],f [b4,f [b0,f [b0,f [b0,b29,b0],b0],b0,b0,b0],b6,b3,b4,b4],f [b7,b7,b2,b7,b7,b7,b7],f [b8,b8,b40,b3,b8,b8],b10,b11,b12,b13,b26,b33])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g52 : Cover 1060372 1267387 :=
  viaLists 1060372 1267386 660981069 2903175 387296 (generate [(3,3),(5,2),(11,1),(17,1),(23,1)]) (generate [(2,5),(7,2),(13,1),(19,1)]) rest (f [f [z,z,b2],f [b1,f [b1,b28,b5,b0],b2,b3,b19,b1,b1],f [b4,f [b0,f [b0,f [b28,b31,b28],b28],b4,b0,b0],f [b4,f [b28,b28,b38,b28],b5,b4,b4],b3,b4,b4,b4],f [b7,b41,b18,b42,b19,b7,b7],f [b8,f [b8,b28,b52,b0],b40,b3,b8,b8,b8,b8],f [b10,b10,b2,b3,b19,b10,b10],b11,b12,b13,b26,b33])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g53 : Cover 1267387 1298685 :=
  viaLists 1267387 1298684 809595594 1926848 833625 (generate [(2,6),(7,1),(11,1),(17,1),(23,1)]) (generate [(3,3),(5,3),(13,1),(19,1)]) rest (f [f [],f [z,b0,b2,b1,b19,b1],f [z,f [z,f [z,b25,b0],b0,b0],b6,b3,b4,b4,b4],f [b7,b7,b2,b3,b7,b7,b7],b8,b10,b11,b12,b13,b26,b33])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g54 : Cover 1298685 1388353 :=
  viaLists 1298685 1388352 832620627 3768688 447525 (generate [(2,4),(7,2),(11,1),(19,1),(23,1)]) (generate [(3,4),(5,2),(13,1),(17,1)]) rest (f [f [z,b0,b2],f [b1,b22,b2,b3,b19,b1],f [b4,f [b0,f [b0,b23,b0],b0,b0,b0],b6,b3,b4,b4,b4],f [b7,b7,b2,b3,b7,b7,b7],b8,b10,b11,b12,b13,b26,b33])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g55 : Cover 1388353 1499592 :=
  viaLists 1388353 1499591 950045496 8709525 221312 (generate [(3,4),(5,2),(11,1),(17,1),(23,1)]) (generate [(2,7),(7,1),(13,1),(19,1)]) rest (f [f [],f [z,b0,b2,b3,b19,b1],f [z,f [b0,f [z,b25,b0],b0,b0],b6,b3,b4,b4,b4],f [b7,b7,b2,b3,b7,b7,b7],f [b8,b8,b8,b3,b8,b8],b10,b11,b12,b13,b26,b33])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g56 : Cover 1499592 1792356 :=
  viaLists 1499592 1792355 1075498332 2903175 774592 (generate [(3,3),(5,2),(11,1),(17,1),(23,1)]) (generate [(2,6),(7,2),(13,1),(19,1)]) rest (f [f [z,b0,b2],f [b1,b22,f [b1,b48,b2,b1,b1],b3,b19,b1,z,b1],f [b4,f [b0,f [b0,b23,b0,z,b0],b0,b30,b0],b6,b3,b19,b4,b4],f [b7,b7,b2,b3,b7,b7,b7],f [b8,b8,b8,b3,b8,b8,z,b8],b10,b11,b12,b13,b26,b33])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g57 : Cover 1792356 1836618 :=
  viaLists 1792356 1836617 1287496997 4307072 745875 (generate [(2,7),(7,1),(11,1),(19,1),(23,1)]) (generate [(3,3),(5,3),(13,1),(17,1)]) rest (f [f [],f [z,b0,b2,b3,b19,b1],f [b4,f [b0,b16,b0,b30],b2,b3,b19,b4,b4],f [b7,b7,f [b2,b28,b5,b2],b3,b7,b7],f [b8,b8,b2,b3,b8,b8],b10,b11,b12,b13,b26,b33])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g58 : Cover 1836618 2120744 :=
  viaLists 1836618 2120743 1397616148 8709525 387296 (generate [(3,4),(5,2),(11,1),(17,1),(23,1)]) (generate [(2,5),(7,2),(13,1),(19,1)]) rest (f [f [],f [z,b0,b27,b3,b19,b1],f [b4,f [b0,f [b0,b25,b0],b5,b30],b2,b3,b19,b4,b4],f [b7,f [b0,f [b0,f [b0,f [b0,b54],b43],b38,b0],b5,b0,b0],f [b2,b2,b44,b2],b3,b7,b7,b7],f [b8,b8,b8,b3,b8,b8,b8],b10,b11,b12,b13,b26,b33,b46])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g59 : Cover 2120744 2597370 :=
  viaLists 2120744 2597369 1712588913 2220075 2025856 (generate [(3,3),(5,2),(11,1),(13,1),(23,1)]) (generate [(2,7),(7,2),(17,1),(19,1)]) rest (f [f [z,z,z,b3],f [z,f [b0,b0,b5,b1],b27,b3,b19,b45],f [b4,f [b0,f [b0,b25,b0,b0],b5,b30],b2,b3,b19,b4,b4],f [b7,f [b0,f [b0,f [b43,f [b0,b54],b43],b38,b0],b5,b0,b0],f [b2,f [b2,b43,b38,b28],b44,b2,b2],b3,b7,b7,b7],f [b8,b8,b8,b55,b8,b8,b8],b10,b11,b12,b13,b26,b33,b46])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g60 : Cover 2597370 2999184 :=
  viaLists 2597370 2999183 2276515615 8709525 774592 (generate [(3,4),(5,2),(11,1),(17,1),(23,1)]) (generate [(2,6),(7,2),(13,1),(19,1)]) rest (f [f [z,z,z,b3],f [z,f [b1,b1,b5,b1],b2,b3,b1,b45,b1],f [b4,f [b0,b16,b5,b4],b2,b3,b19,b4,b4],f [b7,f [b7,f [b0,f [b28,b31,b28],b28],b5,b0,b0],b18,b3,b7,b7,b7],f [b8,b8,b2,b3,b8,b8,b8],f [b10,b10,b10,b3,b19,b10],b11,b12,b13,b26,b33,b46])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g61 : Cover 2999184 3052271 :=
  viaLists 2999184 3052270 2678967935 4904704 1833975 (generate [(2,8),(7,2),(17,1),(23,1)]) (generate [(3,3),(5,2),(11,1),(13,1),(19,1)]) rest (f [f [],f [z,f [b1,b1,b5],b2,b3,b1,b45,b1],f [b4,b17,b4,b3,b19,b4,b4],f [z,f [b0,b35,b0,b7],b18,b7,b7,b7,b7],f [b8,b8,b2,b3,b8,b8,b8],f [b10,b10,b2,b3,b19,b10],b11,b12,b13,b26,b33,b46])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g62 : Cover 3052271 3673236 :=
  viaLists 3052271 3673235 2832578167 3209024 2903175 (generate [(2,6),(7,1),(13,1),(19,1),(29,1)]) (generate [(3,3),(5,2),(11,1),(17,1),(23,1)]) rest (f [f [z,z,z,b3],f [b1,f [b1,b15,b5,b1],b2,b3,b1,b45,b1],f [b4,f [b0,b16,b5,b4],f [b4,f [b28,f [b43,f [b28,f [f [z,b34],b31]],b43],b2,b28],b2,b4,b4],b3,b19,b4,b4,b4],f [b7,f [b7,f [b28,f [f [b0,b20,b28],b31,b28],b28,z,b0],b5,b30,b0],b18,b3,b19,b7,b7,b7],f [b8,b8,f [b2,b2,b44,b2],b3,b8,b8,b8],f [b10,b10,b10,b3,b19,b10],b11,b12,b13,b26,b33,b46])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g63 : Cover 3673236 4316564 :=
  viaLists 3673236 4316563 3626595867 8709525 1549184 (generate [(3,4),(5,2),(11,1),(17,1),(23,1)]) (generate [(2,7),(7,2),(13,1),(19,1)]) rest (f [f [z,z,b2,b3],f [b1,f [b1,b15,b5,b1,b1],b2,b3,b19,b45,b1],f [b4,b17,f [b2,f [b28,f [b28,f [b28,b34],b28],b28],b2,b4,b4],b3,b19,b4,b4,b4],f [b7,f [b0,f [b0,b32,b0,z,b0],b5,b7,b0],b18,b7,b19,b7,b7],f [b8,f [b0,f [b0,f [b0,f [b0,f [z,b56]],b43],b38,b0],b5,b0,b0],f [b2,b2,b44,b2],b3,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10],b11,b12,b13,b26,b33,b46,b57])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g64 : Cover 4316564 5194740 :=
  viaLists 4316564 5194739 4509735288 6418048 2903175 (generate [(2,7),(7,1),(13,1),(19,1),(29,1)]) (generate [(3,3),(5,2),(11,1),(17,1),(23,1)]) rest (f [f [z,b0,b2],f [b1,f [b1,b28,b5,z,b1],b2,b3,b19,b45,b1],f [b4,f [b17,b28,b52,b0,b0],f [b4,f [b28,f [b28,b31,b28],b28,z,b28],b4,b30,b4],b3,b19,b45,b4,b4],f [b7,f [b0,f [b0,b25,b0,b0],b5,b7],b18,b7,b19,b7,b7],f [b8,f [b0,f [b0,f [b28,f [b0,b58],b28],b28],b5,b0,b0],b40,b3,b8,b8,b8],f [b10,b10,b2,b10,b19,b10,b10],b11,b12,b13,b26,b33,b46,b57])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g65 : Cover 5194740 5286689 :=
  viaLists 5194740 5286688 5677853022 8709525 3098368 (generate [(3,4),(5,2),(11,1),(17,1),(23,1)]) (generate [(2,8),(7,2),(13,1),(19,1)]) rest (f [f [z,b0],f [b1,b0,b2,b3,b19,b1],f [z,f [b0,b0,b5,b0],b6,b3,b4,b45],f [b7,b7,b2,b7,b7,b7,b7],f [b8,b8,b8,b3,b8,b8,b8],b10,b11,b12,b13,b26,b33])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g66 : Cover 5286689 5710277 :=
  viaLists 5286689 5710276 5998908494 14505075 1926848 (generate [(3,4),(5,2),(13,1),(19,1),(29,1)]) (generate [(2,6),(7,1),(11,1),(17,1),(23,1)]) rest (f [f [z,b0],f [b1,b0,b2,b3,b19,b1],f [z,f [b0,b0,b5,b0],b6,b3,b4,b45,b4],f [b7,b7,b2,b3,b7,b7,b7],f [b8,b8,b8,b3,b8,b8,b8],b10,b11,b12,b13,b26,b33])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g67 : Cover 5710277 6825086 :=
  viaLists 5710277 6825085 6639893441 11231584 2903175 (generate [(2,5),(7,2),(13,1),(19,1),(29,1)]) (generate [(3,3),(5,2),(11,1),(17,1),(23,1)]) rest (f [f [z,b0,b2],f [b1,b22,b2,b3,b19,b1],f [b4,f [b4,b28,b5,b0,b0],f [b4,f [b28,b24,b28,z,b28],b5,b2,b4],b3,b4,b45,b4,b4],f [b7,b41,f [b2,f [b28,f [b28,f [b28,f [z,b50]],b2],b2,b28],b2,b2,b2],b3,b19,b7,b7,b7],f [b8,f [b8,b21,b5,b30,b0],b8,b3,b19,b8,b8,b8],f [b10,b10,b2,b3,b19,b10,b10],b11,b12,b13,b26,b33,b46,b57])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g68 : Cover 6825086 6993632 :=
  viaLists 6825086 6993631 8135532065 24175125 1926848 (generate [(3,3),(5,3),(13,1),(19,1),(29,1)]) (generate [(2,6),(7,1),(11,1),(17,1),(23,1)]) rest (f [f [],f [z,b0,b2,b3,b19,b1],f [b4,f [b0,b0,b5,b0],b2,b3,b4,b4,b4],f [b7,b7,f [b2,f [b28,f [b28,b49,b28],b28],b2,b2,b2],b3,b7,b7,b7,b7],f [b8,b8,b2,b3,b8,b8,b8],b10,b11,b12,b13,b26,b33,b46])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g69 : Cover 6993632 7476507 :=
  viaLists 6993632 7476506 8380014567 12978225 3768688 (generate [(3,4),(5,2),(13,1),(17,1),(29,1)]) (generate [(2,4),(7,2),(11,1),(19,1),(23,1)]) rest (f [f [],f [z,b0,b2,b3,b19,b1,b1],f [b4,f [b0,f [b0,b0,b38,b0],b5,b0],b6,b3,b4,b4,b4],f [b7,b7,f [b2,f [b28,f [b28,f [b28,b54],b28],b28],b2,b2,b2],b3,b7,b7,b7,b7],f [b8,b8,b8,b3,b8,b8,b8],b10,b11,b12,b13,b26,b33,b46])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g70 : Cover 7476507 8075550 :=
  viaLists 7476507 8075549 9564439113 6418048 8709525 (generate [(2,7),(7,1),(13,1),(19,1),(29,1)]) (generate [(3,4),(5,2),(11,1),(17,1),(23,1)]) rest (f [f [],f [z,b0,b2,b3,b19,b1,b1],f [b4,f [b0,b16,b5,b0,b0],b2,b4,b4,b4,b4],f [b7,b7,f [b2,f [b28,f [b28,b49,b28],b28],b2,b2,b2],b3,b7,b7,b7,b7],f [b8,b8,b2,b3,b8,b8,b8],b10,b11,b12,b13,b26,b33,b46])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g71 : Cover 8075550 9652129 :=
  viaLists 8075550 9652128 10830649279 22463168 2903175 (generate [(2,6),(7,2),(13,1),(19,1),(29,1)]) (generate [(3,3),(5,2),(11,1),(17,1),(23,1)]) rest (f [f [],f [z,b0,b27,b3,b19,b1,b1],f [b4,f [b0,f [b0,b0,b38,b0],b5,b0,b0],b6,b39,b19,b4,b4],f [b7,b7,f [b2,f [b28,f [b28,f [f [b28,b50],b54],b28],b28,z,b28],b2,b30,b2],b3,b7,b7,b7,b7],f [b8,b8,b8,b3,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10],b11,b12,b13,b26,b33,b46])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g72 : Cover 9652129 9890489 :=
  viaLists 9652129 9890488 12985471579 21630375 4307072 (generate [(3,3),(5,3),(13,1),(17,1),(29,1)]) (generate [(2,7),(7,1),(11,1),(19,1),(23,1)]) rest (f [f [],f [z,f [z,b15,b1,b1],b2,b3,b1,b1,b1],f [b4,f [b0,b16,b5,b0,b0],b2,b3,b19,b4,b4],f [b7,b7,f [b2,f [b28,f [b28,b31,b28],b28,z,b28],b2,b2,b2],b7,b7,b7,z,b7],f [b8,b8,b2,b3,b8,b8,b8],b10,b11,b12,b13,b26,b33,b46])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g73 : Cover 9890489 11420553 :=
  viaLists 9890489 11420552 14092897181 11231584 8709525 (generate [(2,5),(7,2),(13,1),(19,1),(29,1)]) (generate [(3,4),(5,2),(11,1),(17,1),(23,1)]) rest (f [f [],f [z,f [z,f [z,b14,b1],b1,b1],b2,b3,b1,b1,b1],f [b4,f [b0,b16,b5,b4,b0],b2,b3,b19,b4,b4],f [b7,f [b7,b28,b52,b0,b0],f [b2,f [b28,f [f [b28,b34,b28],b31,b28],b28,z,b28],b2,b30,b2],b3,b7,b7,b7,b7],f [b8,b8,b2,b3,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10],b11,b12,b13,b26,b33,b46])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g74 : Cover 11420553 13987263 :=
  viaLists 11420553 13987262 17276343426 64382175 2025856 (generate [(3,3),(5,2),(11,1),(13,1),(23,1),(29,1)]) (generate [(2,7),(7,2),(17,1),(19,1)]) rest (f [f [z,z,z,b3],f [z,f [b1,f [z,b14,b1],b1,b30],b2,b3,b19,b45,b1],f [b4,f [b0,b16,b5,b4,b0],b2,b3,b19,b4,b4],f [b7,f [b7,b28,b52,b0,b0],f [b2,f [b28,f [f [b28,b34,b28],b31,b28],b28,z,b28],b5,b30,b2],b3,b7,b7,b7,b7],f [b8,b8,f [b2,f [b28,f [b28,f [b28,f [f [z,b59],b50]],b2],b2,b28],b2,b2,b2],b3,b8,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10,b10],b11,b12,b13,b26,b33,b46,b57])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g75 : Cover 13987263 16151100 :=
  viaLists 13987263 16151099 22995019350 22463168 8709525 (generate [(2,6),(7,2),(13,1),(19,1),(29,1)]) (generate [(3,4),(5,2),(11,1),(17,1),(23,1)]) rest (f [f [z,z,b2],f [z,f [b1,b15,b1,b0],b2,b3,b19,b45,b1],f [b4,b17,f [b2,b28,b53,b4,b4],b3,b19,b4,b4],f [b7,f [b0,f [b0,b0,b38,b0],b5,b0,b0],b18,b7,b7,b7,b7],f [b8,b8,f [b2,f [b28,f [b28,f [b28,b58],b28],b28],b2,b2,b2],b3,b8,b8,b8,b8],f [b10,b10,b2,b3,b19,b10,b10],b11,b12,b13,b26,b33,b46,b57])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g76 : Cover 16151100 16994326 :=
  viaLists 16151100 16994325 27081861285 53185275 4904704 (generate [(3,3),(5,2),(11,1),(13,1),(19,1),(29,1)]) (generate [(2,8),(7,2),(17,1),(23,1)]) rest (f [f [z,z,b2],f [b1,b22,b2,b3,b19,b1],f [b4,b4,f [b4,b28,b5,b4,b4],b3,b4,b4,b4,b4],f [b7,b41,b18,b7,b19,b7,b7],f [b8,b8,b40,b3,b8,b8,z,b8],f [b10,b10,b2,b3,b19,b10,b10],b11,b12,b13,b26,b33,z,b57])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g77 : Cover 16994326 19780977 :=
  viaLists 16994326 19780976 29436409428 89998425 3209024 (generate [(3,3),(5,2),(11,1),(17,1),(23,1),(31,1)]) (generate [(2,6),(7,1),(13,1),(19,1),(29,1)]) rest (f [f [z,z,b2],f [b1,f [b1,b15,b5,b0],b2,b3,b19,b1,b1],f [b4,f [b0,f [b0,f [b0,f [b0,b34,b28],b28],b28],b5,b0,b0],f [b2,b28,b53,b4,b4],b3,b19,b4,b4,b4],f [b7,f [b0,b35,b5,b0,b0],b18,f [b7,f [b28,f [b28,b60,b43],b38,b28],b5,b7,b7],b19,b7,b7],f [b8,b8,f [b2,f [b28,f [b28,b61,b28],b28,z,b28],b2,b30,b2],b3,b8,b8,b8,b8],f [b10,b10,b2,b3,b19,b10,b10],b11,b12,b13,b26,b33,b46,b57])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g78 : Cover 19780977 24033606 :=
  viaLists 19780977 24033605 36699560725 44926336 8709525 (generate [(2,7),(7,2),(13,1),(19,1),(29,1)]) (generate [(3,4),(5,2),(11,1),(17,1),(23,1)]) rest (f [f [z,z,b2],f [b1,f [b1,b15,b5,b0],b2,b3,b19,b1,b1,b1],f [b4,f [b0,f [b0,f [b28,f [b0,b34,b28],b28],b28,z,b0],b4,b0,b0],f [b4,f [b28,b28,b38,b28],b5,b4,b4],b3,b4,b4,b4,b4],f [b7,f [b0,b35,b5,b7,b0],b18,b42,b19,b7,b7,z,b7],f [b8,f [b8,b8,b52,b0,b0],f [b2,f [b28,f [f [b28,b34,b28],b61,b28],b28,z,b28],b2,b30,b2],b3,b8,b8,b8,b8],f [b10,b10,b2,b3,b19,b10,b10],b11,b12,b13,b26,b33,b46,b57,b62])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g79 : Cover 24033606 27974526 :=
  viaLists 24033606 27974525 47033762940 89998425 6418048 (generate [(3,3),(5,2),(11,1),(17,1),(23,1),(31,1)]) (generate [(2,7),(7,1),(13,1),(19,1),(29,1)]) rest (f [f [z,b0,b2],f [b1,b22,b2,b3,b19,b1,z,b1],f [b4,f [b4,f [b0,f [b28,b29,b28],b28,z,b0],b4,b30,b0],b6,b3,b19,b45,b4,b4],f [b7,b7,b2,b3,b7,b7,b7],f [b8,b9,b40,b3,b8,b8,b8,b8],f [b10,b10,b63,b3,b19,b10,b10,b10],b11,b12,b13,b26,b33,b46,b57,b62])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g80 : Cover 27974526 29435036 :=
  viaLists 27974526 29435035 57555101505 89852672 8709525 (generate [(2,8),(7,2),(13,1),(19,1),(29,1)]) (generate [(3,4),(5,2),(11,1),(17,1),(23,1)]) rest (f [f [],f [z,b0,b27,b3,b19,b1],f [z,f [b0,f [z,b25,b0],b0,b30],b2,b3,b19,b4,b4],f [b7,b7,b2,b3,b7,b7,b7],f [b8,b8,b8,b3,b8,b8,b8],b10,b11,b12,b13,b26,b33,b46])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g81 : Cover 29435036 31793473 :=
  viaLists 29435036 31793472 62620590938 59732288 14505075 (generate [(2,6),(7,1),(11,1),(17,1),(23,1),(31,1)]) (generate [(3,4),(5,2),(13,1),(19,1),(29,1)]) rest (f [f [],f [z,b0,b27,b3,b19,b1],f [z,f [b0,f [b0,b25,b0],b0,b30],b2,b3,b19,b4,b4],f [b7,b7,f [b2,b2,b44,b2,b2],b3,b7,b7,b7],f [b8,b8,b8,b3,b8,b8,b8],b10,b11,b12,b13,b26,b33,b46])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g82 : Cover 31793473 38000468 :=
  viaLists 31793473 38000467 69378369902 89998425 11231584 (generate [(3,3),(5,2),(11,1),(17,1),(23,1),(31,1)]) (generate [(2,5),(7,2),(13,1),(19,1),(29,1)]) rest (f [f [],f [z,b0,f [z,b48,b2,b1],b3,b19,b1,b1],f [b4,f [b0,f [b0,b23,b0,b0],b5,b30,z,b0],b6,b3,b19,b45,b4],f [b7,b7,f [b2,b2,b44,b2,b2],b3,b7,b7,b7,b7],f [b8,b8,b8,f [b3,f [b28,f [b28,f [b28,b64],b43],b38,b28],b5,b3,b3],b8,b8,b8],b10,b11,b12,b13,b26,b33,b46,b57])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g83 : Cover 38000468 38938892 :=
  viaLists 38000468 38938891 85253310431 59732288 24175125 (generate [(2,6),(7,1),(11,1),(17,1),(23,1),(31,1)]) (generate [(3,3),(5,3),(13,1),(19,1),(29,1)]) rest (f [f [],f [z,b1,b2,b3,b1,b1,b1],f [b4,f [b0,b16,b5,b4,z,b0],b2,b4,b19,b4,b4],f [b7,f [b0,f [b0,f [b0,b31,b28],b28],b5,b0,b0],f [b2,b28,b5,b2,b2],b3,b7,b7,b7,b7],f [b8,b8,b2,b3,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,z,b10],b11,b12,b13,b26,b33,b46])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g84 : Cover 38938892 41627427 :=
  viaLists 38938892 41627426 87699706763 402324975 3768688 (generate [(3,4),(5,2),(13,1),(17,1),(29,1),(31,1)]) (generate [(2,4),(7,2),(11,1),(19,1),(23,1)]) rest (f [f [],f [z,b0,b2,b3,b19,b45,b1],f [b4,f [b0,b16,b5,b30,z,b0],b2,b3,b19,b4,b4],f [b7,f [b0,f [b0,f [b0,b49,b28],b28,z,b0],b5,b0,b0],f [b2,b28,b5,b2,b2],b3,b7,b7,b7,b7],f [b8,b8,b2,b55,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,z,b10],b11,b12,b13,b26,b33,b46,b57])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g85 : Cover 41627427 44962760 :=
  viaLists 41627427 44962759 100022493558 269995275 6418048 (generate [(3,4),(5,2),(11,1),(17,1),(23,1),(31,1)]) (generate [(2,7),(7,1),(13,1),(19,1),(29,1)]) rest (f [f [z,z,z,b3],f [z,b1,b2,b3,b1,b45,b1],f [b4,f [b0,b16,b5,b4,z,b0],b2,b4,b19,b4,b4,b4],f [b7,f [b0,f [b0,f [b0,b31,b28],b28,z,b0],b5,b0,b0],f [b2,f [b28,b28,b38,b28],b5,b2,b2],b3,b7,b7,b7,b7],f [b8,b8,b2,b3,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10,b10],b11,b12,b13,b26,b33,b46,b57])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g86 : Cover 44962760 53740777 :=
  viaLists 44962760 53740776 113284631379 89998425 22463168 (generate [(3,3),(5,2),(11,1),(17,1),(23,1),(31,1)]) (generate [(2,6),(7,2),(13,1),(19,1),(29,1)]) rest (f [f [z,z,z,b3],f [z,f [b0,b0,b5,b1],b2,b3,b19,b45,b1],f [b4,f [b0,b16,b5,b30,b0,b0],b2,b3,b19,b4,b4,b4],f [b7,f [b0,f [b0,f [b28,b49,b28],b28,z,b0],b5,b30,b0],f [b2,f [b28,b28,b38,b28],b5,b2,b2],b3,b7,b7,b7,b7],f [b8,b8,b2,b55,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10,b10],b11,b12,b13,b26,b33,b46,b57])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g87 : Cover 53740777 55067910 :=
  viaLists 53740777 55067909 136130221567 670541625 4307072 (generate [(3,3),(5,3),(13,1),(17,1),(29,1),(31,1)]) (generate [(2,7),(7,1),(11,1),(19,1),(23,1)]) rest (f [f [z,z,z,b3],f [z,f [b1,b1,b5,b1],b2,b3,b1,b45,b1],f [b4,b17,b2,b3,b19,b4,b4,b4],f [b7,f [b0,f [b0,b32,b0,z,b0],b0,b7,b0],b18,b7,b7,b7,b7],f [b8,b8,b2,b3,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10],b11,b12,b13,b26,b33,b46,b57])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g88 : Cover 55067910 63586945 :=
  viaLists 55067910 63586944 147559721753 269995275 11231584 (generate [(3,4),(5,2),(11,1),(17,1),(23,1),(31,1)]) (generate [(2,5),(7,2),(13,1),(19,1),(29,1)]) rest (f [f [z,z,z,b3],f [z,f [b1,b1,b5,b1],b2,b3,b1,b45,b1],f [b4,f [b0,b16,b5,b4,b0],f [b4,f [b28,f [b28,f [b28,f [b28,b50],b43],b43,b28],b2,b28,b28],b2,b4,b4],b3,b19,b4,b4,b4],f [b7,f [b7,f [b28,f [b28,b31,b28],b28,z,b0],b5,b30,b0],b18,b3,b19,b7,b7,b7],f [b8,b8,f [b2,b2,b44,b2,b2],b3,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10],b11,b12,b13,b26,b33,b46,b57])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g89 : Cover 63586945 77877784 :=
  viaLists 63586945 77877783 181009366125 62801536 64382175 (generate [(2,7),(7,2),(17,1),(19,1),(31,1)]) (generate [(3,3),(5,2),(11,1),(13,1),(23,1),(29,1)]) rest (f [f [z,z,b2,b3],f [b1,f [b1,b15,b5,b1,b1],b2,b3,b19,b45,b1],f [b4,f [b0,b16,b5,b4,b0],f [b4,f [b28,f [b43,f [b43,f [b43,b50],b43],b43,b28],b2,b28,b28],b2,b30,b4],b3,b19,b4,b4,b4],f [b7,f [b7,f [b28,f [b28,b31,b28],b28,b0,b0],b5,b30,b0,b0],b18,b3,b19,b7,b7,b7],f [b8,f [b0,f [b0,f [b0,f [b0,f [b0,f [z,b65],b28],b66],b67,b0],b38,b0],b5,b30,b0],f [b2,b2,b44,b2,b2],b3,b8,b8,b8,b8],f [b10,b10,b10,b68,b19,b10,b10],f [b11,b11,b11,b3,b19,b45,z,b11],b12,b13,b26,b33,b46,b57,b62])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g90 : Cover 77877784 89925519 :=
  viaLists 77877784 89925518 241085700593 269995275 22463168 (generate [(3,4),(5,2),(11,1),(17,1),(23,1),(31,1)]) (generate [(2,6),(7,2),(13,1),(19,1),(29,1)]) rest (f [f [z,z,b2],f [b1,b22,b2,b3,b19,b1],f [b4,b17,f [b4,f [b28,f [b28,b31,b28],b28,z,b28],b4,b2,b4],b3,b19,b45,b4,b4],f [b7,f [b0,b35,b5,b7,z,b0],b2,b7,b19,b7,b7,b7],f [b8,f [b0,f [b0,f [b0,b61,b28],b28,z,b0],b5,b0,b0],b40,b3,b8,b8,b8,b8],f [b10,b10,b2,b3,b19,b10,b10],f [z,b11,b11,b3,b19,b45,b11],b12,b13,b26,b33,b46,b57,b62])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g91 : Cover 89925519 100539787 :=
  viaLists 89925519 100539786 284305750603 152045824 53185275 (generate [(2,8),(7,2),(17,1),(23,1),(31,1)]) (generate [(3,3),(5,2),(11,1),(13,1),(19,1),(29,1)]) rest (f [f [z,z,b2],f [b1,b22,b2,b3,b19,b1],f [b4,f [b4,b28,b5,b0,b0],f [b4,f [b28,f [b28,b31,b28],b28,b28,b28],b4,b2,b4],b3,b4,b45,b4,b4],f [b7,b41,b2,b3,b19,b7,b7,b7],f [b8,f [b0,f [b0,f [b28,b31,b28],b28,z,b0],b5,b0,b0],b40,b3,b8,b8,b8,b8],f [b10,b10,b2,b3,b19,b10,b10],b11,b12,b13,b26,b33,b46,b57,b62])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g92 : Cover 100539787 110135819 :=
  viaLists 100539787 110135818 328221134828 449992125 22463168 (generate [(3,3),(5,3),(11,1),(17,1),(23,1),(31,1)]) (generate [(2,6),(7,2),(13,1),(19,1),(29,1)]) rest (f [f [z,z,b2],f [b1,b22,b2,b3,b19,b1,z,b1],f [b4,f [b4,b28,b5,b0,b0],f [b4,b48,b5,b2,b4],b3,b4,b45,b4,b4],f [b7,b41,b2,b3,b19,b7,b7,b7],f [b8,b9,b8,b3,b8,b8,b8,b8],b10,b11,b12,b13,b26,b33,b46,b57,b62])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g93 : Cover 110135819 134888279 :=
  viaLists 110135819 134888278 385323828657 269995275 44926336 (generate [(3,4),(5,2),(11,1),(17,1),(23,1),(31,1)]) (generate [(2,7),(7,2),(13,1),(19,1),(29,1)]) rest (f [f [z,b0,b2,z,b19],f [b1,b22,b2,b3,b19,b1,b69,b1],f [b4,f [b4,b28,b5,b0,b4],f [b4,f [b28,f [f [b28,b34,b28],b31,b28],b28,b28,b28],b5,b2,b4,b4],b3,b4,b45,b4,b4,b4],f [b7,b41,f [b2,f [b28,f [b28,f [b28,f [b66,f [z,b50]],b66],b2,b28],b2,b28,b28],b2,b2,b2,b2],b3,b19,b7,b7,b7],f [b8,f [b8,f [b28,b47,b28,b0,b0],b5,b30,b0],b40,b3,b19,b8,b8,b8],f [b10,b10,b63,b3,b19,b10,b10,b10],b11,b12,b13,b26,b33,b46,b57,b62])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g94 : Cover 134888279 142184730 :=
  viaLists 134888279 142184729 490869336830 809985825 22463168 (generate [(3,5),(5,2),(11,1),(17,1),(23,1),(31,1)]) (generate [(2,6),(7,2),(13,1),(19,1),(29,1)]) rest (f [f [],f [z,b0,b2,b3,b19,b1,b1],f [z,f [b0,b16,b5,b0,b0],b2,b3,b19,b4,b4],f [b7,b7,f [b2,f [b28,f [b28,b49,b28],b28,z,b28],b2,b2,b2],b3,b7,b7,b7,b7],f [b8,b8,b2,b3,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10,b10],b11,b12,b13,b26,b33,b46,b57])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g95 : Cover 142184730 155755568 :=
  viaLists 142184730 155755567 524785752613 449992125 44926336 (generate [(3,3),(5,3),(11,1),(17,1),(23,1),(31,1)]) (generate [(2,7),(7,2),(13,1),(19,1),(29,1)]) rest (f [f [],f [z,b0,b27,b3,b19,b1,b1],f [b4,f [b0,f [b0,b0,b38,b0],b5,b0,b0],b6,b3,b19,b4,b4,z,b4],f [b7,b7,f [b2,f [b28,f [b28,f [b28,b70,b28],b28],b28,z,b28],b2,b30,b2],b3,b7,b7,b7,b7],f [b8,b8,b8,b3,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10,b10],b11,b12,b13,b26,b33,b46,b57])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g96 : Cover 155755568 174140019 :=
  viaLists 155755568 174140018 605517010312 269995275 89852672 (generate [(3,4),(5,2),(11,1),(17,1),(23,1),(31,1)]) (generate [(2,8),(7,2),(13,1),(19,1),(29,1)]) rest (f [f [],f [z,b0,b2,b3,b19,b1,b1],f [b4,f [b0,b16,b5,b0,b0],b2,b3,b19,b4,b4],f [b7,b7,f [b2,f [b28,f [b28,b49,b28],b28,z,b28],b2,b30,b2],b3,b7,b45,b7,b7],f [b8,b8,b2,b3,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10,b10],b11,b12,b13,b26,b33,b46,b57])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g97 : Cover 174140019 190760833 :=
  viaLists 174140019 190760832 699161471905 1349976375 22463168 (generate [(3,4),(5,3),(11,1),(17,1),(23,1),(31,1)]) (generate [(2,6),(7,2),(13,1),(19,1),(29,1)]) rest (f [f [],f [z,b1,b2,b3,b1,b1,b1],f [b4,f [b0,b16,b5,b4,b0],b2,b3,b19,b4,b4],f [b7,b7,f [b2,f [b28,f [b28,b31,b28],b28,z,b28],b2,b30,b2],b3,b7,b45,b7,b7],f [b8,b8,b2,b3,b8,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10,b10],b11,b12,b13,b26,b33,b46,b57])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g98 : Cover 190760833 220271637 :=
  viaLists 190760833 220271636 785024747666 809985825 44926336 (generate [(3,5),(5,2),(11,1),(17,1),(23,1),(31,1)]) (generate [(2,7),(7,2),(13,1),(19,1),(29,1)]) rest (f [f [z,z,z,b3],f [z,b0,b2,b3,b19,b45,b1],f [b4,f [b0,b16,b5,b4,b0],b2,b39,b19,b4,b4,b4],f [b7,f [b7,b7,b52,b0,b0],f [b2,f [b28,f [b28,b49,b28],b28,b28,b28],b5,b30,b2],b3,b7,b45,b7,b7],f [b8,b8,b2,b55,b8,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10,b10],b11,b12,b13,b26,b33,b46,b57])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g99 : Cover 220271637 246271177 :=
  viaLists 220271637 246271176 938566018064 251206144 193146525 (generate [(2,9),(7,2),(17,1),(19,1),(31,1)]) (generate [(3,4),(5,2),(11,1),(13,1),(23,1),(29,1)]) rest (f [f [z,z,z,b3],f [z,f [z,b16,b1,b30],b2,b3,b1,b45,b1],f [b4,f [b0,b16,b5,b4,b0],b2,b3,b19,b4,b4,b4],f [b7,f [b7,b28,b5,b0,b0],f [b2,f [b28,f [f [b28,b34,b28],b31,b28],b28,b28,b28],b5,b2,b2,b2],b3,b7,b7,b7,b7],f [b8,b8,f [b2,f [b28,f [b28,f [b28,f [b28,f [z,b71]],b66],b2,b28],b2,b28],b2,b2,b2],b3,b8,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10],f [b11,b11,b11,b3,b19,b45,b11],b12,b13,b26,b33,b46,b57])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g100 : Cover 246271177 269776557 :=
  viaLists 246271177 269776556 1118103736228 1349976375 44926336 (generate [(3,4),(5,3),(11,1),(17,1),(23,1),(31,1)]) (generate [(2,7),(7,2),(13,1),(19,1),(29,1)]) rest (f [f [z,z,z,b3],f [z,f [z,b15,b1,b30],b2,b3,b19,b45,b1],f [b4,b17,b2,b3,b19,b4,b4,b4],f [b7,f [b7,b28,b5,b0,b7],b18,b7,b7,b7,b7,b7,b7],f [b8,b8,f [b2,f [b28,f [b28,f [b28,f [b43,b50],b43],b43,b28],b2,b28,b28],b2,b2,b2],b3,b8,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10],f [b11,b11,b11,b3,b19,b45,b11,b11],b12,b13,b26,b33,b46,b57,b62])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g101 : Cover 269776557 273497789 :=
  viaLists 269776557 273497788 1234131006080 809985825 89852672 (generate [(3,5),(5,2),(11,1),(17,1),(23,1),(31,1)]) (generate [(2,8),(7,2),(13,1),(19,1),(29,1)]) rest (f [f [],f [z,f [z,b15,b1,b0],b2,b3,b19,b1,b1],f [b4,b17,b2,b3,b19,b4,b4,b4],f [z,f [b0,b35,b5,b0,b0],b18,b7,b7,b7,b7,z,b7],f [b8,b8,f [b2,f [b28,f [b28,b61,b28],b28,z,b28],b2,b2,b2],b3,b8,b8,b8,b8],f [b10,b10,b2,b3,b19,b10,b10],f [b11,b0,b11,b3,b19,b45,b11],b12,b13,b26,b33,b46,b57,b62])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g102 : Cover 273497789 326892382 :=
  viaLists 273497789 326892381 1298551226060 831137216 89998425 (generate [(2,6),(7,2),(13,1),(19,1),(29,1),(37,1)]) (generate [(3,3),(5,2),(11,1),(17,1),(23,1),(31,1)]) rest (f [f [z,z,z,b3],f [z,f [b1,b15,b1,b30,z,b1],b2,b3,b19,b45,b1],f [b4,b17,f [b2,b2,b53,b4,b4],b3,b19,b4,b4,b4],f [b7,f [b7,f [b28,b28,b38,b0],b5,b0,b7],f [b2,f [b28,f [f [b28,b34,b28],b31,b28],b28,b2,b28],b5,b2,b2,b2],b7,b19,b7,b7,b7,b7],f [b8,b8,f [b2,f [b28,f [b43,f [b43,f [f [b28,b71],b72],b43],b43,b28],b2,b28,b28],b2,b30,b2],b3,b8,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10],f [b11,b11,b11,b3,b19,b45,b11,b11],b12,b13,b26,b33,b46,b57,b62])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g103 : Cover 326892382 334965014 :=
  viaLists 326892382 334965013 1561125205714 159361664 670541625 (generate [(2,7),(7,1),(11,1),(19,1),(23,1),(37,1)]) (generate [(3,3),(5,3),(13,1),(17,1),(29,1),(31,1)]) rest (f [f [z,z,b2],f [z,f [b1,b28,b1,b0],b2,b3,b19,b1,b1],f [b4,b4,f [b4,b28,b5,b4,b4],b3,b4,b4,b4,b4],f [b7,b41,b18,b7,b19,b7,b7,z,b7],f [b8,b8,f [b2,f [b28,f [b28,b31,b28],b28,z,b28],b2,b30,b2],b3,b8,b8,b8,b8],f [b10,b10,b2,b3,b19,b10,b10],b11,b12,b13,b26,b33,b46,b57,b62])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g104 : Cover 334965014 386784282 :=
  viaLists 334965014 386784281 1692491453622 415568608 269995275 (generate [(2,5),(7,2),(13,1),(19,1),(29,1),(37,1)]) (generate [(3,4),(5,2),(11,1),(17,1),(23,1),(31,1)]) rest (f [f [z,z,b2],f [b1,f [b1,b15,b5,b0],b2,b3,b19,b45,b1,b1],f [b4,b17,f [b2,b28,b53,b4,b2],b3,b19,b4,b4,b4],f [b7,f [b0,b35,b5,b7,b0],b18,f [b7,f [b28,f [b28,f [b28,b64,b43],b43,b28],b38,b28,b28],b5,b7,b7],b19,b7,b7,z,b7],f [b8,b8,f [b2,f [b28,f [b28,b61,b28],b28,z,b28],b2,b30,b2],b3,b8,b8,b8,b8],f [b10,b10,b2,b3,b19,b10,b10,b10],f [b11,b11,b11,b3,b19,b45,b11,b11],b12,b13,b26,b33,b46,b57,b62])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g105 : Cover 386784282 473712066 :=
  viaLists 386784282 473712065 2077188169280 2323656832 64382175 (generate [(2,7),(7,2),(17,1),(19,1),(31,1),(37,1)]) (generate [(3,3),(5,2),(11,1),(13,1),(23,1),(29,1)]) rest (f [f [z,z,b2],f [b1,f [b1,b15,b5,b0,b1],b2,b3,b19,b45,b1,b1],f [b4,f [b0,f [b0,f [b0,f [b0,b34,b28],b28],b28,z,b0],b5,b0,b0],f [b2,f [b28,b28,b38,b28],b53,b4,b2],b3,b19,b45,b4,b4],f [b7,f [b0,b35,b5,b7,b0],b18,f [b7,f [b28,f [b43,f [b43,b64,b43],b43,b28],b38,b28,b28],b5,b3,b7],b19,b7,b7,b7,b7],f [b8,f [b8,b8,b52,b0,b0],f [b2,f [b28,f [b28,b61,b28],b28,b28,b28],b44,b30,b2,b2],b3,b8,b8,b8,b8],f [b10,b10,f [b2,f [b28,f [b28,f [b28,f [b28,f [],b43],b2],b2,b28],b2,b28],b2,b2,b2],b3,b19,b10,b10,b10],f [b11,b11,b11,b3,b19,b45,b11,b11],f [b12,b12,b2,b3,b19,b45,b69],b13,b26,b33,b46,b57,b62])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g106 : Cover 473712066 546995578 :=
  viaLists 473712066 546995577 2768766223707 831137216 269995275 (generate [(2,6),(7,2),(13,1),(19,1),(29,1),(37,1)]) (generate [(3,4),(5,2),(11,1),(17,1),(23,1),(31,1)]) rest (f [f [z,z,b2],f [b1,b22,b2,b3,b19,b1,z,b1],f [b4,f [b0,f [b0,f [b28,b29,b28],b28,z,b0],b4,b30,b0],b6,b3,b19,b45,b4,b4],f [b7,b7,b2,b3,b7,b7,b7,b7],f [b8,b9,b40,b3,b8,b8,b8,b8,b8],f [b10,b10,b63,b3,b19,b10,b10,b10],b11,b12,b13,b26,b33,b46,b57,b62,b73])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g107 : Cover 546995578 611559648 :=
  viaLists 546995578 611559647 3266397687887 1967855175 152045824 (generate [(3,3),(5,2),(11,1),(13,1),(19,1),(29,1),(37,1)]) (generate [(2,8),(7,2),(17,1),(23,1),(31,1)]) rest (f [f [z,b0,b2],f [b1,b22,b2,b3,b19,b1,z,b1],f [b4,f [b0,f [b0,b23,b0,b0,b0],b0,b30,b0],b6,b3,b19,b45,b4],f [b7,b7,f [b2,b2,b44,b2,b2],b3,b7,b7,b7,b7],f [b8,b8,b8,b3,b8,b8,b8,b8,b8],f [b10,b10,b63,b3,b19,b10,b10,b10],b11,b12,b13,b26,b33,b46,b57,b62,b73])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g108 : Cover 611559648 669930028 :=
  viaLists 611559648 669930027 3772450308781 831137216 449992125 (generate [(2,6),(7,2),(13,1),(19,1),(29,1),(37,1)]) (generate [(3,3),(5,3),(11,1),(17,1),(23,1),(31,1)]) rest (f [f [],f [z,b0,b27,b3,b19,b1,b1],f [z,f [b0,f [z,b25,b0,b0],b0,b30,z,b0],b6,b3,b19,b4,b4,z,b4],f [b7,b7,f [b2,b2,b44,b2,b2],b3,b7,b7,b7,b7],f [b8,b8,b8,b3,b8,b8,b8,z,b8],f [b10,b10,b10,b3,b19,b10,b10,b10],b11,b12,b13,b26,b33,b46,b57])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g109 : Cover 669930028 820493366 :=
  viaLists 669930028 820493365 4430472730076 1662274432 269995275 (generate [(2,7),(7,2),(13,1),(19,1),(29,1),(37,1)]) (generate [(3,4),(5,2),(11,1),(17,1),(23,1),(31,1)]) rest (f [f [z,b0,b2,z,b19],f [b1,b22,f [b1,b48,b2,b2,b1],b3,b19,b45,b1,b1],f [b4,f [b0,f [b0,b23,b0,b0,b0],b5,b30,b0,b0],b6,b3,b19,b45,b4,b4,b4],f [b7,b7,f [b2,f [b2,b2,b74,b28],b44,b2,b2],b3,b7,b7,b7,b7],f [b8,b8,b8,f [b3,f [b28,f [b28,f [b28,f [b66,b75],b66],b67,b28],b38,b28,b28],b5,b3,b3],b8,b8,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10,b10],f [b11,b11,b2,b3,b19,b45,b11,b11],b12,b13,b26,b33,b46,b57,b62,b73])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g110 : Cover 820493366 864875948 :=
  viaLists 820493366 864875947 5647640476965 831137216 809985825 (generate [(2,6),(7,2),(13,1),(19,1),(29,1),(37,1)]) (generate [(3,5),(5,2),(11,1),(17,1),(23,1),(31,1)]) rest (f [f [],f [z,b0,b2,b3,b19,b45,b1],f [b4,f [b0,b16,b5,b4,z,b0],b2,b4,b19,b4,b4,b4],f [b7,b7,f [b2,f [b28,b28,b38,b28],b5,b2,b2],b3,b7,b7,b7,b7],f [b8,b8,b2,b3,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10,b10],b11,b12,b13,b26,b33,b46,b57,b62])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g111 : Cover 864875948 947424132 :=
  viaLists 864875948 947424131 6037970528416 1662274432 449992125 (generate [(2,7),(7,2),(13,1),(19,1),(29,1),(37,1)]) (generate [(3,3),(5,3),(11,1),(17,1),(23,1),(31,1)]) rest (f [f [],f [z,b0,b2,b3,b19,b45,b1],f [b4,f [b0,b16,b5,b30,b0,b0],b2,b3,b19,b4,b4,b4],f [b7,f [b0,f [b0,f [b0,b49,b28],b28,z,b0],b5,b0,b0],f [b2,f [b28,b28,b38,b28],b5,b2,b2],b3,b7,b7,b7,b7],f [b8,b8,b2,b55,b8,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10,b10],f [b11,b11,b11,b3,b19,b45,b11,b11],b12,b13,b26,b33,b46,b57,b62])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g112 : Cover 947424132 1059252381 :=
  viaLists 947424132 1059252380 6969496650246 3324548864 269995275 (generate [(2,8),(7,2),(13,1),(19,1),(29,1),(37,1)]) (generate [(3,4),(5,2),(11,1),(17,1),(23,1),(31,1)]) rest (f [f [z,z,z,b3],f [z,b1,b2,b3,b1,b45,b1],f [b4,f [b0,b16,b5,b4,b0,b0],b2,b3,b19,b4,b4,b4],f [b7,f [b0,f [b0,f [b28,b31,b28],b28,z,b0],b5,b30,b0],f [b2,f [b28,b28,b38,b28],b5,b2,b2],b3,b19,b7,b7,b7],f [b8,b8,b2,b3,b8,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10,b10,b10],b11,b12,b13,b26,b33,b46,b57,b62])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g113 : Cover 1059252381 1160352846 :=
  viaLists 1059252381 1160352845 8050162157480 831137216 1349976375 (generate [(2,6),(7,2),(13,1),(19,1),(29,1),(37,1)]) (generate [(3,4),(5,3),(11,1),(17,1),(23,1),(31,1)]) rest (f [f [z,z,z,b3],f [z,f [z,b1,b5,b1],b2,b3,b1,b45,b1],f [b4,f [b0,b16,b5,b4,b0],b2,b3,b19,b4,b4,b4],f [b7,f [b0,f [b0,f [b28,b31,b28],b28,b0,b0],b5,b30,b0],b18,b3,b19,b7,b7,b7],f [b8,b8,b2,b3,b8,b8,b8,b8],f [z,b10,b10,b3,b19,b10,b10,z,b10],b11,b12,b13,b26,b33,b46,b57,b62])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g114 : Cover 1160352846 1339860056 :=
  viaLists 1160352846 1339860055 9041065345170 1662274432 809985825 (generate [(2,7),(7,2),(13,1),(19,1),(29,1),(37,1)]) (generate [(3,5),(5,2),(11,1),(17,1),(23,1),(31,1)]) rest (f [f [z,z,z,b3],f [z,f [b1,b1,b5,b1,b1],b2,b3,b19,b45,b1],f [b4,f [b0,b16,b5,b4,b0],f [b4,f [b28,f [b28,f [b28,f [b28,b72,b43],b43,b28],b43,b28],b2,b28,b28],b2,b4,b4],b3,b19,b4,b4,b4],f [b7,f [b7,f [b0,f [b28,b31,b28],b28,b0,b0],b5,b30,b0,b0],f [b2,f [b28,b24,b38,b28],b5,b2,b2],b3,b19,b7,b7,b7,b7],f [b8,b8,f [b2,b2,b44,b2,b2],b3,b8,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10,z,b10],f [b11,b11,b11,b3,b19,b45,b11,b11],b12,b13,b26,b33,b46,b57,b62])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g115 : Cover 1339860056 1498009083 :=
  viaLists 1339860056 1498009082 10814246496787 9294627328 193146525 (generate [(2,9),(7,2),(17,1),(19,1),(31,1),(37,1)]) (generate [(3,4),(5,2),(11,1),(13,1),(23,1),(29,1)]) rest (f [f [z,z,z,b3],f [z,f [b1,b1,b5,b1,b1],b2,b3,b19,b45,b1],f [b4,b17,f [b4,f [b28,f [b28,f [b28,b70,b28],b28],b28,z,b28],b2,b30,b4],b3,b19,b4,b4,b4],f [b7,f [b0,f [b0,f [b0,b29,b0],b0,b0,b0],b5,b7,b0,b0],b18,b7,b19,b7,b7,b7,b7],f [b8,b8,f [b2,b2,b44,b2,b2],b3,b8,b8,b8,b8],f [b10,b10,b10,b68,b19,b10,b10,z,b10],f [b11,b11,b11,b3,b19,b45,b11,b11],b12,b13,b26,b33,b46,b57,b62])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g116 : Cover 1498009083 1640986732 :=
  viaLists 1498009083 1640986731 12888792447427 1662274432 1349976375 (generate [(2,7),(7,2),(13,1),(19,1),(29,1),(37,1)]) (generate [(3,4),(5,3),(11,1),(17,1),(23,1),(31,1)]) rest (f [f [],f [z,f [b1,b28,b5,z,b1],b2,b3,b19,b45,b1],f [b4,b17,f [b4,f [b28,f [b28,b31,b28],b28,z,b28],b4,b30,b4],b3,b19,b45,b4,b4],f [b7,f [b0,b35,b5,b7,z,b0],b18,b7,b19,b7,b7,b7,b7],f [b8,b8,b40,b3,b8,b8,b8,b8],f [b10,b10,b2,b10,b19,b10,b10],f [b11,b11,b11,b3,b19,b45,b11,b11],b12,b13,b26,b33,b46,b57,b62,b73])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g117 : Cover 1640986732 1751240320 :=
  viaLists 1640986732 1751240319 14229932001369 3324548864 809985825 (generate [(2,8),(7,2),(13,1),(19,1),(29,1),(37,1)]) (generate [(3,5),(5,2),(11,1),(17,1),(23,1),(31,1)]) rest (f [f [z,z,b2],f [z,b22,b2,b3,b19,b1],f [b4,b17,f [b4,f [b28,f [b28,b31,b28],b28,b28,b28],b4,b2,b4],b3,b19,b45,b4,b4],f [b7,f [b0,b35,b5,b7,z,b0],b2,b42,b19,b7,b7,b7],f [b8,b8,b40,b3,b8,b8,b8,b8],f [b10,b10,b2,b3,b19,b10,b10],f [z,b11,b11,b3,b19,b45,b11],b12,b13,b26,b33,b46,b57,b62,b73])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g118 : Cover 1751240320 2093132532 :=
  viaLists 1751240320 2093132531 15698157760813 3689935425 831137216 (generate [(3,3),(5,2),(11,1),(17,1),(23,1),(31,1),(41,1)]) (generate [(2,6),(7,2),(13,1),(19,1),(29,1),(37,1)]) rest (f [f [z,z,b2,b3],f [b1,f [b1,b15,b5,b0,b1],b2,b3,b19,b45,b1,b1],f [b4,b17,f [b2,f [b28,f [b28,f [b28,b34,b28],b28],b28,b28,b28],b5,b30,b4,b4],b3,b19,b45,b4,b4],f [b7,f [b0,f [b0,b32,b0,b7,b0],b5,b7,b0,b0],b18,b42,b19,b7,b7,b7,b7],f [b8,f [b0,f [b0,f [b0,f [b0,f [b43,b50,b43],b43,b0],b43,b0],b38,b0,b0],b5,b30,b0],f [b2,f [b2,b43,b38,b28],b44,b2,b2],b3,b8,b8,b8,b8],f [b10,b10,b10,b10,b19,b10,b10,b10,b10],f [b11,b11,b11,b3,b19,b45,b11,b11],b12,b13,b26,b33,b46,b57,b62,b73])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g119 : Cover 2093132532 2118504762 :=
  viaLists 2093132532 2118504761 18910168614301 6533828224 670541625 (generate [(2,7),(7,1),(11,1),(19,1),(23,1),(37,1),(41,1)]) (generate [(3,3),(5,3),(13,1),(17,1),(29,1),(31,1)]) rest (f [f [z,z,b2],f [b1,b22,b2,b3,b19,b1,z,b1],f [b4,b4,f [b4,b48,b5,b2,b4,b4],b3,b4,b45,b4,b4],f [b7,b41,b2,b3,b19,b7,b7,b7],f [b8,f [b0,b21,b5,b30,b0],b8,b3,b19,b8,b8,b8],f [b10,b10,b2,b3,b19,b10,b10,b10],f [z,b11,b11,b3,b19,b45,b11,z,b11],b12,b13,b26,b33,b46,b57,b62,b73])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g120 : Cover 2118504762 2476627811 :=
  viaLists 2118504762 2476627810 20289519013027 3324548864 1349976375 (generate [(2,8),(7,2),(13,1),(19,1),(29,1),(37,1)]) (generate [(3,4),(5,3),(11,1),(17,1),(23,1),(31,1)]) rest (f [f [z,z,b2],f [b1,b22,b2,b3,b19,b1,b69,b1],f [b4,f [b0,b28,b5,b0,b76],f [b4,f [b28,f [b28,b31,b28],b28,b28,b28],b5,b2,b4,b4],b3,b19,b45,b4,b4,b4],f [b7,f [b0,b35,b5,b7,b0,b0],b2,b42,b19,b7,b7,b7],f [b8,f [b0,f [b0,f [b28,b61,b28],b28,b0,b0],b5,b30,b0],b40,b3,b19,b8,b8,b8],f [b10,b10,f [b2,b2,b44,b2,b2],b3,b19,b10,b10,b10],f [b11,b11,b11,b3,b19,b45,b11,z,b11],b12,b13,b26,b33,b46,b57,b62,b73])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g121 : Cover 2476627811 2996018166 :=
  viaLists 2476627811 2996018165 25143888858403 2639669175 2323656832 (generate [(3,3),(5,2),(11,1),(13,1),(23,1),(29,1),(41,1)]) (generate [(2,7),(7,2),(17,1),(19,1),(31,1),(37,1)]) rest (f [f [z,b0,b2],f [b1,b22,b2,b3,b19,b1,b69,b1],f [b4,f [b4,b28,b5,b0,b4],f [b4,f [b28,f [b28,b31,b28],b28,b2,b28],b5,b2,b4,b4],b3,b19,b45,b4,b4,b4],f [b7,b41,f [b2,f [b28,f [b28,f [b28,f [b66,f [b28,f [z,b71]],b66],b66,b28],b2,b28],b2,b28,b28],b2,b30,b2,b2],b3,b19,b7,b7,b7],f [b8,f [b8,f [b28,f [b28,b31,b28],b28,b0,b0],b5,b30,b0,b0],b40,b3,b19,b8,b8,b8,b8],f [b10,b10,b63,b3,b19,b10,b10,b10],f [b11,b11,b11,b11,b19,b45,b11,z,b11],f [b12,b12,b12,b3,b19,b45,b69,b12],b13,b26,b33,b46,b57,b62,b73])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g122 : Cover 2996018166 3033237210 :=
  viaLists 2996018166 3033237209 31507077024400 6649097728 1349976375 (generate [(2,9),(7,2),(13,1),(19,1),(29,1),(37,1)]) (generate [(3,4),(5,3),(11,1),(17,1),(23,1),(31,1)]) rest (f [f [],f [z,b0,b2,b3,b19,b1,b1],f [z,f [b0,b0,b5,b0,b0],b2,b3,b19,b4,b4],f [b7,b7,f [b2,f [b28,f [b28,b49,b28],b28,z,b28],b2,b30,b2],b3,b7,b7,b7,b7],f [b8,b8,b2,b3,b8,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10,b10],b11,b12,b13,b26,b33,b46,b57,b62])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g123 : Cover 3033237210 3502480639 :=
  viaLists 3033237210 3502480638 33529237572382 11069806275 831137216 (generate [(3,4),(5,2),(11,1),(17,1),(23,1),(31,1),(41,1)]) (generate [(2,6),(7,2),(13,1),(19,1),(29,1),(37,1)]) rest (f [f [z,b0,z,z,b19],f [b1,b0,b27,b3,b19,b1,b1],f [z,f [b0,f [b0,b0,b38,b0],b5,b30,b0],b6,b3,b19,b45,b4,z,b4],f [b7,b7,f [b2,f [b28,f [b43,f [b43,f [b43,b50,b43],b43,b28],b43,b28],b2,b28,b28],b2,b30,b2],b3,b7,b45,b7,b7],f [b8,b8,b8,b55,b8,b8,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10,b10],b11,b12,b13,b26,b33,b46,b57,b62,b73,b77])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g124 : Cover 3502480639 3915892400 :=
  viaLists 3502480639 3915892399 39604057123850 6233878784 1967855175 (generate [(2,8),(7,2),(17,1),(23,1),(31,1),(41,1)]) (generate [(3,3),(5,2),(11,1),(13,1),(19,1),(29,1),(37,1)]) rest (f [f [],f [z,b0,b27,b3,b19,b1,b1],f [b4,f [b0,f [b0,b0,b38,b0],b5,b30,b0],b6,b3,b19,b4,b4,b4,b4],f [b7,b7,f [b2,f [b28,f [b28,f [b28,b70,b28],b28],b28,b28,b28],b2,b30,b2,b2],b3,b7,b45,b7,b7],f [b8,b8,b8,b55,b8,b8,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10,b10],b11,b12,b13,b26,b33,b46,b57,b62])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g125 : Cover 3915892400 4289645200 :=
  viaLists 3915892400 4289645199 45763861560914 18449677125 831137216 (generate [(3,3),(5,3),(11,1),(17,1),(23,1),(31,1),(41,1)]) (generate [(2,6),(7,2),(13,1),(19,1),(29,1),(37,1)]) rest (f [f [],f [z,b0,b2,b3,b19,b45,b1],f [b4,f [b0,b16,b5,b4,b0],b2,b39,b19,b4,b4,b4],f [b7,b7,f [b2,f [b28,f [b28,b49,b28],b28,b28,b28],b5,b30,b2,b2],b3,b7,b45,b7,b7],f [b8,b8,b2,b55,b8,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10,b10],f [b11,b11,b2,b3,b19,b45,b11,b11],b12,b13,b26,b33,b46,b57,b62])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g126 : Cover 4289645200 5253720959 :=
  viaLists 4289645200 5253720958 53715250600727 11069806275 1662274432 (generate [(3,4),(5,2),(11,1),(17,1),(23,1),(31,1),(41,1)]) (generate [(2,7),(7,2),(13,1),(19,1),(29,1),(37,1)]) rest (f [f [z,z,z,b3],f [z,b0,b27,b3,b19,b45,b1],f [b4,f [b0,b78,b5,b30,b0,b0],b6,b39,b19,b4,b69,b4,b4],f [b7,f [b7,b7,b52,b0,b7],f [b2,f [b28,f [b28,f [b28,b70,b28],b28],b28,b28,b28],b44,b30,b2,b2],b3,b19,b45,b7,b7,b7],f [b8,b8,b8,b55,b8,b8,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10,b10],f [b11,b11,b11,b3,b19,b45,b11,b11],b12,b13,b26,b33,b46,b57,b62,b73,b77])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g127 : Cover 5253720959 5537908140 :=
  viaLists 5253720959 5537908139 68574081053072 33209418825 831137216 (generate [(3,5),(5,2),(11,1),(17,1),(23,1),(31,1),(41,1)]) (generate [(2,6),(7,2),(13,1),(19,1),(29,1),(37,1)]) rest (f [f [z,z,z,b3],f [z,b1,b2,b3,b1,b45,b1],f [b4,b17,b2,b3,b19,b4,b4,b4],f [b7,f [b7,b28,b5,b0,b7],b18,b7,b19,b7,b7,b7,b7],f [b8,b8,f [b2,f [b28,f [b28,f [b28,f [b28,b50,b43],b43,b28],b43,b28],b2,b28,b28],b2,b2,b2],b3,b8,b8,b8,b8],f [z,b10,b10,b3,b19,b10,b10,z,b10],f [b11,b11,b11,b3,b19,b45,b11,b11],b12,b13,b26,b33,b46,b57,b62,b73])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g128 : Cover 5537908140 6066474419 :=
  viaLists 5537908140 6066474418 73327223670282 18449677125 1662274432 (generate [(3,3),(5,3),(11,1),(17,1),(23,1),(31,1),(41,1)]) (generate [(2,7),(7,2),(13,1),(19,1),(29,1),(37,1)]) rest (f [f [z,z,z,b3],f [z,f [z,b1,b1,b30],b2,b3,b19,b45,b1],f [b4,b17,b2,b3,b19,b4,b4,b4],f [b7,f [b7,b28,b5,b0,b7],f [b2,f [b28,b24,b28,b2,b28],b5,b2,b2,b2],b7,b19,b7,b7,b7,b7],f [b8,b8,f [b2,f [b28,f [b28,f [b28,f [b43,b72,b43],b43,b28],b43,b28],b2,b28,b28],b2,b30,b2],b3,b8,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10,b10,b10],f [b11,b11,b11,b3,b19,b45,b11,b11],b12,b13,b26,b33,b46,b57,b62,b73])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g129 : Cover 6066474419 6782524593 :=
  viaLists 6066474419 6782524592 84628643597777 11069806275 3324548864 (generate [(3,4),(5,2),(11,1),(17,1),(23,1),(31,1),(41,1)]) (generate [(2,8),(7,2),(13,1),(19,1),(29,1),(37,1)]) rest (f [f [z,z,z,b3],f [z,f [z,b15,b1,b30],b2,b3,b19,b45,b1],f [b4,b17,f [b4,b2,b53,b4,b4],b3,b19,b4,b4,b4],f [b7,f [b7,f [b28,b28,b38,b0],b5,b0,b7],b18,b7,b19,b7,b7,b7,b7],f [b8,b8,f [b2,f [b28,f [b43,f [b28,f [b43,b50,b43],b43,b28],b43,b28],b2,b28,b28],b2,b30,b2],b3,b8,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10,b10,b10],f [b11,b11,b11,b3,b19,b45,b11,b11],b12,b13,b26,b33,b46,b57,b62,b73])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g130 : Cover 6782524593 7429883433 :=
  viaLists 6782524593 7429883432 97800591956601 55349031375 831137216 (generate [(3,4),(5,3),(11,1),(17,1),(23,1),(31,1),(41,1)]) (generate [(2,6),(7,2),(13,1),(19,1),(29,1),(37,1)]) rest (f [f [],f [z,f [z,b15,b1,b0],b2,b3,b19,b45,b1,b1],f [b4,b17,f [b4,b28,b53,b4,b2],b3,b19,b4,b4,b4],f [z,f [b0,b35,b5,b7,b0],b18,b7,b19,b7,b7,z,b7],f [b8,b8,f [b2,f [b28,f [b28,b61,b28],b28,b28,b28],b2,b30,b2],b3,b8,b8,b8,b8],f [b10,b10,b2,b3,b19,b10,b10,b10],f [b11,b11,b11,b3,b19,b45,b11],b12,b13,b26,b33,b46,b57,b62,b73])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g131 : Cover 7429883433 8579290400 :=
  viaLists 7429883433 8579290399 109889791805955 33209418825 1662274432 (generate [(3,5),(5,2),(11,1),(17,1),(23,1),(31,1),(41,1)]) (generate [(2,7),(7,2),(13,1),(19,1),(29,1),(37,1)]) rest (f [f [z,z,b2],f [z,f [z,b15,b5,b0,b1],b2,b3,b19,b45,b1,b1],f [b4,b17,f [b2,b28,b53,b4,b2],b3,b19,b45,b4,b4],f [b7,f [b0,f [b0,b0,b38,b0],b5,b7,b0],b18,f [b7,f [b28,f [b28,f [b28,b64,b43,b28],b43,b28],b38,b28,b28],b5,b7,b7],b19,b7,b7,b7,b7],f [b8,b8,f [b2,f [b28,f [b28,f [b28,b58,b28],b28],b28,b28,b28],b44,b30,b2,b2],b3,b8,b8,b8,b8],f [b10,b10,b2,b10,b19,b10,b10,b10],f [b11,b11,b11,b3,b19,b45,b11,b11],f [b12,b12,b2,b3,b19,b45,b69,b12],b13,b26,b33,b46,b57,b62,b73])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g132 : Cover 8579290400 9591938266 :=
  viaLists 8579290400 9591938265 131547659841260 7919007525 9294627328 (generate [(3,4),(5,2),(11,1),(13,1),(23,1),(29,1),(41,1)]) (generate [(2,9),(7,2),(17,1),(19,1),(31,1),(37,1)]) rest (f [f [z,z,b2],f [b1,f [b1,b15,b5,b0,b1],b2,b3,b19,b1,b1,b1],f [b4,b4,f [b4,f [b28,b28,b38,b28],b5,b4,b4],b3,b4,b45,b4,b4],f [b7,f [b0,b35,b5,b7,b0,b0],b18,b42,b19,b7,b7,b7,b7],f [b8,f [b0,b8,b52,b0,b0],f [b2,f [b28,f [b28,b61,b28],b28,b28,b28],b5,b30,b2,b2],b3,b8,b8,b8,b8,b8],f [b10,b10,b2,b3,b19,b10,b10,b10],f [b11,b11,b11,b3,b19,b45,b11],f [b12,b12,b12,b3,b19,b45,b69,b12],b13,b26,b33,b46,b57,b62,b73])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g133 : Cover 9591938266 10507441917 :=
  viaLists 9591938266 10507441916 156733774369926 55349031375 1662274432 (generate [(3,4),(5,3),(11,1),(17,1),(23,1),(31,1),(41,1)]) (generate [(2,7),(7,2),(13,1),(19,1),(29,1),(37,1)]) rest (f [f [z,z,b2],f [b1,b22,b2,b3,b19,b1,z,b1],f [b4,b4,f [b4,b48,b5,b2,b4],b3,b4,b45,b4,b4],f [b7,b41,b2,b42,b19,b7,b7,b7],f [b8,b9,b40,b3,b19,b8,b8,b8,b8],f [b10,b10,b2,b3,b19,b10,b10,b10],f [z,b11,b11,b3,b19,b45,b11],b12,b13,b26,b33,b46,b57,b62,b73])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g134 : Cover 10507441917 11483650736 :=
  viaLists 10507441917 11483650735 173158326174537 33209418825 3324548864 (generate [(3,5),(5,2),(11,1),(17,1),(23,1),(31,1),(41,1)]) (generate [(2,8),(7,2),(13,1),(19,1),(29,1),(37,1)]) rest (f [f [z,z,b2],f [b1,b22,b2,b3,b19,b1,z,b1],f [b4,f [b0,b28,b4,b30,b0],f [b4,b48,b5,b2,b4],b3,b4,b45,b4,b4,b4],f [b7,b7,b2,b3,b7,b7,b7,b7],f [b8,b9,b40,b3,b19,b8,b8,b8,b8],f [b10,b10,b63,b3,b19,b10,b10,b10],b11,b12,b13,b26,b33,b46,b57,b62,b73])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g135 : Cover 11483650736 13565049185 :=
  viaLists 11483650736 13565049184 195626724133297 35738900288 3689935425 (generate [(2,6),(7,2),(13,1),(19,1),(29,1),(37,1),(43,1)]) (generate [(3,3),(5,2),(11,1),(17,1),(23,1),(31,1),(41,1)]) rest (f [f [z,z,b2],f [b1,b22,b2,b3,b19,b1,b69,b1],f [b4,f [b0,f [b0,f [b0,b31,b28],b28,b0,b0],b4,b30,b0,b0],f [b4,f [b28,b28,b38,b28,b28],b5,b2,b4,b4],b3,b19,b45,b4,b4,b4],f [b7,b41,f [b2,b48,f [b2,f [b43,f [b43,f [b43,f [b43,f [z,b79]],b66],b66,b43],b2,b43],b2,b2,b2],b2,b2,b2],b42,b19,b7,b7,b7,b7,b7],f [b8,f [b8,f [b28,b28,b38,b0],b52,b0,b8],b40,b3,b19,b8,b8,b8,b8],f [b10,b10,f [b2,f [b28,f [b43,f [b28,b80,b43,b28],b43,b28],b2,b28,b28],b2,b30,b2],b3,b19,b10,b10,b10],f [b11,b11,b11,b3,b19,b45,b11,b11,b11],b12,b13,b26,b33,b46,b57,b62,b73,b77])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g136 : Cover 13565049185 16240334617 :=
  viaLists 13565049185 16240334616 247006032365375 55349031375 3324548864 (generate [(3,4),(5,3),(11,1),(17,1),(23,1),(31,1),(41,1)]) (generate [(2,8),(7,2),(13,1),(19,1),(29,1),(37,1)]) rest (f [f [z,b0,b2,z,b19],f [b1,b22,b2,b3,b19,b1,b69,b1],f [b4,f [b0,f [b0,f [b0,b29,b0],b0,b0,b0],b5,b30,b0,b0],b6,b3,b19,b45,b4,b4,b4],f [b7,b7,f [b2,b2,f [b2,f [b43,f [b43,b81,b43,b43],b43,b43],b2,b2,b2],b2,b2,b2],b3,b7,b45,b7,b7,z,b7],f [b8,b9,b40,f [b3,f [b28,f [b28,f [b28,f [b28,f [b28,f [z,b82]],b66],b66,b28],b67,b28],b38,b28,b28],b5,b3,b3,b3],b19,b8,b8,b8,b8],f [b10,b10,b63,b3,b19,b10,b10,b10],f [b11,b11,b2,b11,b19,b45,b11,b11],b12,b13,b26,b33,b46,b57,b62,b73,b77])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g137 : Cover 16240334617 19183876532 :=
  viaLists 16240334617 19183876531 313569023342811 113505774525 2323656832 (generate [(3,3),(5,2),(11,1),(13,1),(23,1),(29,1),(41,1),(43,1)]) (generate [(2,7),(7,2),(17,1),(19,1),(31,1),(37,1)]) rest (f [f [z,b0,b2,z,b19],f [b1,b22,b27,b3,b19,b45,b1,b1],f [b4,f [b0,f [b0,b23,b0,b0,b0],b5,b30,b0,b0],b6,b3,b19,b45,b4,b4,b4],f [b7,b7,f [b2,f [b2,b2,b74,b28],b44,b2,b2,z,b2],b3,b7,b45,b7,b7],f [b8,b8,b8,f [b3,f [b28,f [b3,f [b28,f [b66,b75,b66],b66,b28],b67,b28],b38,b28,b28],b5,b3,b3],b8,b8,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10,b10,b10],f [b11,b11,b2,b3,b19,b45,b11,b11],b12,b13,b26,b33,b46,b57,b62,b73,b77])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g138 : Cover 19183876532 19890266531 :=
  viaLists 19183876532 19890266530 384069083166080 55349031375 6649097728 (generate [(3,4),(5,3),(11,1),(17,1),(23,1),(31,1),(41,1)]) (generate [(2,9),(7,2),(13,1),(19,1),(29,1),(37,1)]) rest (f [f [],f [z,b0,b2,b3,b19,b45,b1],f [b4,f [b0,b16,b5,b4,b0,b0],b2,b4,b19,b4,b4,b4],f [b7,b7,f [b2,f [b28,b28,b38,b28],b5,b2,b2],b3,b7,b7,b7,b7],f [b8,b8,b2,b55,b8,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10,b10,b10],f [b11,b11,b2,b3,b19,b45,b11,b11],b12,b13,b26,b33,b46,b57,b62])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g139 : Cover 19890266531 22967301472 :=
  viaLists 19890266531 22967301471 418375709150949 35738900288 11069806275 (generate [(2,6),(7,2),(13,1),(19,1),(29,1),(37,1),(43,1)]) (generate [(3,4),(5,2),(11,1),(17,1),(23,1),(31,1),(41,1)]) rest (f [f [],f [z,b0,b27,b3,b19,b45,b1,z,b1],f [b4,f [b0,f [b0,b25,b0,b28],b5,b30,b0,b0],b2,b3,b19,b4,b4,b4],f [b7,f [b0,b28,b5,b30,b0],f [b2,f [b28,b28,b38,b28],b44,b30,b2,z,b2],b3,b7,b45,b7,b7,b7],f [b8,b8,b8,b55,b8,b8,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10,b10,b10],f [b11,b11,b11,b3,b19,b45,b11,b11],b12,b13,b26,b33,b46,b57,b62,b73])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g140 : Cover 22967301472 25678223676 :=
  viaLists 22967301472 25678223675 494206032710669 84617772525 6233878784 (generate [(3,3),(5,2),(11,1),(13,1),(19,1),(29,1),(37,1),(43,1)]) (generate [(2,8),(7,2),(17,1),(23,1),(31,1),(41,1)]) rest (f [f [z,z,z,b3],f [z,b0,b2,b3,b19,b45,b1],f [b4,f [b0,b16,b5,b4,b0,b0],b2,b3,b19,b4,b69,b4],f [b7,f [b0,b28,b5,b30,b0,b0],f [b2,f [b28,b28,b38,b28,b28],b5,b2,b2],b3,b19,b7,b7,b7,b7],f [b8,b8,b2,b55,b8,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10,b10,b10],f [b11,b11,b11,b3,b19,b45,b11,b11],f [b12,b12,b2,b3,b19,b45,b69,b12],b13,b26,b33,b46,b57,b62,b73])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g141 : Cover 25678223676 28129084688 :=
  viaLists 25678223676 28129084687 571201128777601 35738900288 18449677125 (generate [(2,6),(7,2),(13,1),(19,1),(29,1),(37,1),(43,1)]) (generate [(3,3),(5,3),(11,1),(17,1),(23,1),(31,1),(41,1)]) rest (f [f [z,z,z,b3],f [z,f [z,b1,b1,b1,b1],b2,b3,b1,b45,b1],f [b4,f [b0,b16,b5,b4,b0],b2,b3,b19,b4,b4,b4],f [b7,f [b0,f [b0,f [b0,b31,b28],b28,b0,b0],b5,b30,b0,b0],b18,b3,b19,b7,b7,b7,b7],f [b8,b8,f [b2,b2,b44,b2,b2],b3,b8,b8,b8,b8,z,b8],f [z,b10,b10,b3,b19,b10,b10,z,b10],f [b11,b11,b11,b3,b19,b45,b11,b11],f [b12,b12,b2,b3,b19,b45,b69,b12],b13,b26,b33,b46,b57,b62,b73])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g142 : Cover 28129084688 34450952208 :=
  viaLists 28129084688 34450952207 670766621936571 71477800576 11069806275 (generate [(2,7),(7,2),(13,1),(19,1),(29,1),(37,1),(43,1)]) (generate [(3,4),(5,2),(11,1),(17,1),(23,1),(31,1),(41,1)]) rest (f [f [z,z,z,b3],f [z,f [z,b0,b5,b1,b0],b2,b3,b19,b45,b1],f [b4,f [b0,b16,b5,b4,b0,b0],f [b4,b2,b2,b30,b4],b3,b19,b4,b69,b4],f [b7,f [b0,f [b0,f [b28,b31,b28],b28,b0,b0],b5,b30,b7,b0],f [b2,f [b28,f [b28,b28,b67,b28],b38,b28,b28],b5,b2,b2,b2],b3,b19,b7,b7,b7,b7],f [b8,b8,f [b2,b2,b83,b2,b2,b2],b3,b8,b8,b8,b8,z,b8],f [b10,b10,b10,b68,b19,b10,b10,b10,b10],f [b11,b11,b11,b3,b19,b45,b11,b11],f [b12,b12,b2,b3,b19,b45,b69,b12],b13,b26,b33,b46,b57,b62,b73])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g143 : Cover 34450952208 36314492180 :=
  viaLists 34450952208 36314492179 856470048058340 35738900288 33209418825 (generate [(2,6),(7,2),(13,1),(19,1),(29,1),(37,1),(43,1)]) (generate [(3,5),(5,2),(11,1),(17,1),(23,1),(31,1),(41,1)]) rest (f [f [],f [z,f [z,b1,b5,z,b1],b2,b3,b19,b45,b1,b1],f [b4,b17,f [b4,b28,b4,b30,b4],b3,b19,b45,b4,b4],f [z,f [b0,b35,b5,b7,b0,b0],b18,b7,b19,b7,b7,b7,b7],f [b8,b8,b40,b3,b8,b8,b8,b8],f [b10,b10,b2,b10,b19,b10,b10,b10],f [b11,b11,b11,b3,b19,b45,b11,b11,b11],b12,b13,b26,b33,b46,b57,b62,b73])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g144 : Cover 36314492180 39780533062 :=
  viaLists 36314492180 39780533061 915973757734862 71477800576 18449677125 (generate [(2,7),(7,2),(13,1),(19,1),(29,1),(37,1),(43,1)]) (generate [(3,3),(5,3),(11,1),(17,1),(23,1),(31,1),(41,1)]) rest (f [f [],f [z,f [z,b1,b5,b0,b1],b2,b3,b19,b45,b1,b1],f [b4,b17,f [b4,f [b28,f [b28,f [b28,b34,b28],b28],b28,b28,b28],b4,b30,b4,b4],b3,b19,b45,b4,b4],f [b7,f [b0,f [z,b32,b0,b0],b5,b7,b0,b0],b18,b7,b19,b7,b7,b7,b7],f [b8,b8,f [b2,f [b28,b28,b38,b28],b44,b2,b2,z,b2],b3,b8,b8,b8,b8],f [b10,b10,b2,b10,b19,b10,b10,b10],f [b11,b11,b11,b3,b19,b45,b11,b11,b11],f [b12,b12,b2,b3,b19,b45,b69,b12],b13,b26,b33,b46,b57,b62,b73])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g145 : Cover 39780533062 44475988054 :=
  viaLists 39780533062 44475988053 1057451773915466 142955601152 11069806275 (generate [(2,8),(7,2),(13,1),(19,1),(29,1),(37,1),(43,1)]) (generate [(3,4),(5,2),(11,1),(17,1),(23,1),(31,1),(41,1)]) rest (f [f [z,z,b2],f [z,b22,b2,b3,b19,b45,z,b1],f [b4,b17,f [b4,f [b28,f [b28,b31,b28],b28,b28,b28],b4,b30,b4,b4],b3,b19,b45,b4,b4,b4],f [b7,f [b0,b35,b5,b7,b0,b0],b18,b42,b19,b7,b7,b7,b7],f [b8,b8,b40,b3,b8,b8,b8,b8],f [b10,b10,b2,b3,b19,b10,b10,b10],f [z,b11,b11,b3,b19,b45,b11,z,b11],b12,b13,b26,b33,b46,b57,b62,b73,b77])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g146 : Cover 44475988054 48721003849 :=
  viaLists 44475988054 48721003848 1222281435496131 35738900288 55349031375 (generate [(2,6),(7,2),(13,1),(19,1),(29,1),(37,1),(43,1)]) (generate [(3,4),(5,3),(11,1),(17,1),(23,1),(31,1),(41,1)]) rest (f [f [z,z,b2],f [b1,b22,b2,b3,b19,b1,z,b1],f [b4,b4,f [b4,f [b28,f [b28,b31,b28],b28,b28,b28],b5,b2,b4,b4],b3,b4,b45,b4,b4,b4],f [b7,b41,b2,b3,b19,b7,b7,b7],f [b8,b9,b40,b3,b19,b8,b8,b8,b8],f [b10,b10,b2,b3,b19,b10,b10,b10],f [z,b11,b11,b3,b19,b45,b11,z,b11],b12,b13,b26,b33,b46,b57,b62,b73,b77])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g147 : Cover 48721003849 56258169375 :=
  viaLists 48721003849 56258169374 1373600203161068 71477800576 33209418825 (generate [(2,7),(7,2),(13,1),(19,1),(29,1),(37,1),(43,1)]) (generate [(3,5),(5,2),(11,1),(17,1),(23,1),(31,1),(41,1)]) rest (f [f [z,z,b2],f [b1,b22,b2,b3,b19,b1,b69,b1],f [b4,f [b0,b28,b4,b0,b76],f [b4,f [b28,f [b28,b31,b28],b28,b28,b28],b5,b2,b4,b4],b3,b19,b45,b4,b4,b4],f [b7,f [b0,b35,b5,b7,b0,b0],b2,b42,b19,b7,b7,b7],f [b8,f [b0,f [b0,f [b0,b61,b28],b28,b0,b0],b5,b30,b0,b0],b40,b3,b19,b8,b8,b8,b8],f [b10,b10,f [b2,b2,b84,b2,b2,b2],b3,b19,b10,b10,b10,z,b10],f [z,b11,b11,b3,b19,b45,b11,z,b11],f [b12,b12,b12,b3,b19,b45,b69,b12],b13,b26,b33,b46,b57,b62,b73,b77])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g148 : Cover 56258169375 62898545506 :=
  viaLists 56258169375 62898545505 1644759848598510 340517323575 9294627328 (generate [(3,4),(5,2),(11,1),(13,1),(23,1),(29,1),(41,1),(43,1)]) (generate [(2,9),(7,2),(17,1),(19,1),(31,1),(37,1)]) rest (f [f [z,z,b2],f [b1,b22,b2,b3,b19,b1,b69,b1],f [b4,f [b0,b28,b0,b0,b4],f [b4,f [b28,b24,b28,b28,b28],b5,b2,b4,b4],b3,b19,b45,b4,b4,b4],f [b7,b41,b2,b3,b19,b7,b7,b7],f [b8,f [b0,b21,b5,b30,b0,b0],b40,b3,b19,b8,b8,b8,b8],f [b10,b10,b63,b3,b19,b10,b10,b10],f [b11,b11,b11,b3,b19,b45,b11,b11,b11],b12,b13,b26,b33,b46,b57,b62,b73,b77])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g149 : Cover 62898545506 68901904416 :=
  viaLists 62898545506 68901904415 1960398596760213 71477800576 55349031375 (generate [(2,7),(7,2),(13,1),(19,1),(29,1),(37,1),(43,1)]) (generate [(3,4),(5,3),(11,1),(17,1),(23,1),(31,1),(41,1)]) rest (f [f [],f [b1,b0,b2,b3,b19,b1,b1],f [z,f [z,b0,b5,b0,b0],b6,b3,b19,b45,b4,z,b4],f [b7,b7,f [b2,b2,b2,b30,b2],b3,b7,b7,b7,b7],f [b8,b8,b8,b3,b8,b8,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10,b10],f [b11,b11,b2,b3,b19,b45,b11,b11],b12,b13,b26,b33,b46,b57,b62,b73,b77])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g150 : Cover 68901904416 77034671026 :=
  viaLists 68901904416 77034671025 2166341946975909 142955601152 33209418825 (generate [(2,8),(7,2),(13,1),(19,1),(29,1),(37,1),(43,1)]) (generate [(3,5),(5,2),(11,1),(17,1),(23,1),(31,1),(41,1)]) rest (f [f [],f [b1,b0,b2,b3,b19,b1,b69],f [z,f [z,b0,b5,b0,b0],b6,b3,b19,b45,b4,b4,b4],f [b7,b7,f [b2,b2,b2,b30,b2,b2],b3,b7,b45,b7,b7],f [b8,b9,b8,b3,b19,b8,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10,b10],f [b11,b11,b2,b3,b19,b45,b11,b11],f [z,b12,b12,b3,b19,b45,b69,z,b12],b13,b26,b33,b46,b57,b62,b73,b77])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g151 : Cover 77034671026 88951976108 :=
  viaLists 77034671026 88951976107 2504364087417804 346163614875 17143166656 (generate [(3,5),(5,3),(13,1),(19,1),(29,1),(37,1),(43,1)]) (generate [(2,6),(7,2),(11,1),(17,1),(23,1),(31,1),(41,1)]) rest (f [f [z,z,z,z,b19],f [b1,b0,b27,b3,b19,b1,b69],f [z,f [b0,b0,b5,b30,b0,b0],b6,b3,b19,b45,b4,b4,b4],f [b7,b7,f [b2,f [b28,f [b28,f [b28,f [b43,b72,b43,b28],b43,b28],b43,b28],b2,b28,b28],b2,b30,b2,b2],b3,b7,b45,b7,b7,b7],f [b8,b9,b8,b55,b19,b8,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10,b10],f [b11,b11,b2,b3,b19,b45,b11,b11],f [z,b12,b12,b3,b19,b45,b69,z,b12],b13,b26,b33,b46,b57,b62,b73,b77,b85])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g152 : Cover 88951976108 108943476538 :=
  viaLists 88951976108 108943476537 3092032500909607 142955601152 55349031375 (generate [(2,8),(7,2),(13,1),(19,1),(29,1),(37,1),(43,1)]) (generate [(3,4),(5,3),(11,1),(17,1),(23,1),(31,1),(41,1)]) rest (f [f [z,b0,z,z,b19],f [b1,b0,b27,b3,b19,b45,b69,z,b1],f [b4,f [b0,f [b0,b0,b38,b0],b5,b30,b0,b0],b6,b39,b19,b45,b69,b4,b4],f [b7,b7,f [b2,f [b28,f [b43,f [b43,f [b43,b72,b43,b28],b43,b28],b43,b28],b2,b28,b28],b44,b30,b2,b2],b3,b7,b45,b7,b7,b7],f [b8,b8,b8,b55,b8,b8,b8,b8,b8],f [b10,b51,b10,b3,b19,b10,b10,b10,b10],f [b11,b11,b11,b3,b19,b45,b11,b11,z,b11],f [z,b12,b12,b3,b19,b45,b69,z,b12],b13,b26,b33,b46,b57,b62,b73,b77,b85])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g153 : Cover 108943476538 125797091011 :=
  viaLists 108943476538 125797091010 4017642291755584 259499608875 45736797568 (generate [(3,5),(5,3),(13,1),(17,1),(29,1),(31,1),(43,1)]) (generate [(2,7),(7,2),(11,1),(19,1),(23,1),(37,1),(41,1)]) rest (f [f [z,z,z,b3],f [z,b0,b2,b3,b19,b45,b1],f [b4,f [b0,b16,b5,b4,b0,b0],b2,b39,b19,b4,b69,b4],f [b7,f [b0,b7,b5,b0,b7,z,b0],f [b2,f [b28,f [b28,b49,b28],b28,b28,b28],b5,b30,b2,b2],b3,b19,b45,b7,b7,b7],f [b8,b8,b2,b55,b8,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10,b10,b10],f [b11,b11,b11,b3,b19,b45,b11,b11],f [b12,b12,b2,b3,b19,b45,b69,b12],b13,b26,b33,b46,b57,b62,b73,b77])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g154 : Cover 125797091011 131937102127 :=
  viaLists 125797091011 131937102126 4811904778673240 285911202304 55349031375 (generate [(2,9),(7,2),(13,1),(19,1),(29,1),(37,1),(43,1)]) (generate [(3,4),(5,3),(11,1),(17,1),(23,1),(31,1),(41,1)]) rest (f [f [],f [z,b1,b2,b3,b1,b45,b1],f [b4,b17,b2,b3,b19,b4,b4,b4],f [b7,f [b0,b28,b5,b0,b7],b18,b7,b19,b7,b7,b7,b7],f [b8,b8,b2,b3,b8,b8,b8,b8],f [z,b10,b10,b3,b19,b10,b10,b10,b10],f [b11,b11,b11,b3,b19,b45,b11,b11],b12,b13,b26,b33,b46,b57,b62,b73,b77])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g155 : Cover 131937102127 136360797246 :=
  viaLists 131937102127 136360797245 5101585318645122 142955601152 121767869025 (generate [(2,8),(7,2),(13,1),(19,1),(29,1),(37,1),(43,1)]) (generate [(3,4),(5,2),(11,2),(17,1),(23,1),(31,1),(41,1)]) rest (f [f [],f [z,b1,b2,b3,b1,b45,b1],f [b4,b17,b2,b3,b19,b4,b4,b4],f [b7,f [b0,b28,b5,b0,b7],b18,b7,b19,b7,b7,b7,b7],f [b8,b8,f [b2,b2,b2,b30,b2],b3,b8,b8,b8,b8],f [z,b10,b10,b3,b19,b10,b10,b10,b10],f [b11,b11,b11,b3,b19,b45,b11,b11],b12,b13,b26,b33,b46,b57,b62,b73,b77])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g156 : Cover 136360797246 154069342052 :=
  viaLists 136360797246 154069342051 5463007038231248 520280894925 35738900288 (generate [(3,4),(5,2),(11,1),(17,1),(23,1),(31,1),(41,1),(47,1)]) (generate [(2,6),(7,2),(13,1),(19,1),(29,1),(37,1),(43,1)]) rest (f [f [z,z,z,b3],f [z,f [z,b1,b1,b1,z,b1],b2,b3,b19,b45,b1],f [b4,f [b0,b16,b5,b0,b0],b2,b3,b19,b4,b69,b4],f [b7,f [b0,b28,b5,b0,b7],f [b2,f [b28,f [b28,b31,b28],b28,b2,b28],b5,b2,b2,b2],b7,b19,b7,b7,b7,b7],f [b8,b8,f [b2,b2,b2,b30,b2,b2],b3,b8,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10,b10,b10],f [b11,b11,b11,b3,b19,b45,b11,b11],f [b12,b12,b2,b3,b19,b45,b69,b12],b13,b26,b33,b46,b57,b62,b73,b77])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g157 : Cover 154069342052 176041032270 :=
  viaLists 154069342052 176041032269 6338406106488313 142955601152 166047094125 (generate [(2,8),(7,2),(13,1),(19,1),(29,1),(37,1),(43,1)]) (generate [(3,5),(5,3),(11,1),(17,1),(23,1),(31,1),(41,1)]) rest (f [f [z,z,z,b3],f [z,f [z,b1,b1,b30,z,b1],b2,b3,b19,b45,b1,b1],f [b4,b17,f [b4,b2,b2,b4,b2],b3,b19,b4,b4,b4],f [b7,f [b7,b28,b5,b7,b7,b0],f [b2,f [b28,f [b28,b31,b28,z,b28],b28,b2,b28],b5,b2,b2,b2],b7,b19,b7,b7,b7,b7],f [b8,b8,f [b2,f [b28,f [b28,f [b28,f [b43,b72,b43,b28],b43,b28],b43,b28],b2,b28,b28],b2,b30,b2,b2],b3,b8,b8,b8,b8,b8],f [b10,b10,b10,b68,b19,b10,b10,b10,b10],f [b11,b11,b11,b3,b19,b45,b11,b11],f [b12,b12,b2,b3,b19,b45,b69,b12],b13,b26,b33,b46,b57,b62,b73,b77])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g158 : Cover 176041032270 186587239208 :=
  viaLists 176041032270 186587239207 7469084459400663 867134824875 35738900288 (generate [(3,3),(5,3),(11,1),(17,1),(23,1),(31,1),(41,1),(47,1)]) (generate [(2,6),(7,2),(13,1),(19,1),(29,1),(37,1),(43,1)]) rest (f [f [],f [z,b22,b2,b3,b19,b45,b1,b1],f [b4,b17,f [b4,b28,b4,b4,b2],b3,b19,b45,b4,b4],f [b7,f [b0,b35,b5,b7,b0,b0],b18,b7,b19,b7,b7,b7,b7],f [b8,b8,f [b2,f [b28,f [b28,b61,b28],b28,b28,b28],b2,b30,b2,b2],b3,b8,b8,b8,b8,b8],f [b10,b10,b2,b3,b19,b10,b10,b10],f [b11,b11,b11,b3,b19,b45,b11,z,b11],f [b12,b12,b2,b3,b19,b45,b69,b12],b13,b26,b33,b46,b57,b62,b73,b77])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g159 : Cover 186587239208 192843288841 :=
  viaLists 186587239208 192843288840 7941896750920528 285911202304 121767869025 (generate [(2,9),(7,2),(13,1),(19,1),(29,1),(37,1),(43,1)]) (generate [(3,4),(5,2),(11,2),(17,1),(23,1),(31,1),(41,1)]) rest (f [f [],f [z,b22,b2,b3,b19,b1,b1,b1],f [b4,b4,f [b4,b28,b4,b4,b4],b3,b4,b45,b4,b4],f [b7,f [b0,b35,b5,b7,b0,b0],b18,b7,b19,b7,b7,b7,b7],f [b8,b8,f [b2,f [b28,f [b28,b61,b28],b28,b28,b28],b5,b30,b2,b2],b3,b8,b8,b8,b8,b8],f [b10,b10,b2,b3,b19,b10,b10,b10],f [b11,b11,b11,b3,b19,b45,b11,z,b11],f [b12,b12,b2,b3,b19,b45,b69,b12],b13,b26,b33,b46,b57,b62,b73,b77])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g160 : Cover 192843288841 228521764287 :=
  viaLists 192843288841 228521764286 8766153143575943 520280894925 71477800576 (generate [(3,4),(5,2),(11,1),(17,1),(23,1),(31,1),(41,1),(47,1)]) (generate [(2,7),(7,2),(13,1),(19,1),(29,1),(37,1),(43,1)]) rest (f [f [z,z,b2],f [z,f [z,b15,b5,b0,b1],b2,b3,b19,b45,b1,b1],f [b4,b17,f [b4,b28,b53,b4,b2,z,b4],b3,b19,b45,b4,b4,b4],f [b7,f [b0,f [b0,b0,b38,b0],b5,b7,b0,b0],b18,b42,b19,b7,b69,b7,b7],f [b8,f [b0,b8,b5,b0,b8],f [b2,f [b28,f [b28,f [b28,b58,b28],b28],b28,b28,b28],b44,b30,b2,b2],b3,b8,b8,b8,b8,b8],f [b10,b10,b2,b10,b19,b10,b10,b10],f [b11,b11,b11,b3,b19,b45,b11,b11,b11],f [b12,b12,b12,b3,b19,b45,b69,b12],b13,b26,b33,b46,b57,b62,b73,b77])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g161 : Cover 228521764287 236183828991 :=
  viaLists 228521764287 236183828990 10461879937728641 107165863168 487302534675 (generate [(2,8),(7,2),(13,1),(17,1),(29,1),(31,1),(43,1)]) (generate [(3,5),(5,2),(11,2),(19,1),(23,1),(37,1),(41,1)]) rest (f [f [],f [z,b22,b2,b3,b19,b1,z,b1],f [b4,b4,f [b4,b28,b5,b2,b4],b3,b4,b45,b4,b4,b4],f [b7,b41,b2,b42,b19,b7,b7,b7],f [b8,b8,b40,b3,b8,b8,b8,b8,b8],f [b10,b10,b2,b3,b19,b10,b10,b10],f [z,b11,b11,b3,b19,b45,b11,b11,b11],f [b12,b12,b12,b3,b19,b45,b69,b12],b13,b26,b33,b46,b57,b62,b73,b77])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g162 : Cover 236183828991 248959615370 :=
  viaLists 236183828991 248959615369 11206588848340956 1560842684775 35738900288 (generate [(3,5),(5,2),(11,1),(17,1),(23,1),(31,1),(41,1),(47,1)]) (generate [(2,6),(7,2),(13,1),(19,1),(29,1),(37,1),(43,1)]) rest (f [f [z,z,b2],f [z,b22,b2,b3,b19,b1,z,b1],f [b4,b4,f [b4,b28,b5,b2,b4],b3,b4,b45,b4,b4,b4],f [b7,b41,b2,b42,b19,b7,b7,b7],f [b8,b8,b40,b3,b19,b8,b8,b8,b8],f [b10,b10,b2,b3,b19,b10,b10,b10],f [z,b11,b2,b3,b19,b45,b11,b11],f [b12,b12,b12,b3,b19,b45,b69,b12],b13,b26,b33,b46,b57,b62,b73,b77,b85])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g163 : Cover 248959615370 272721594492 :=
  viaLists 248959615370 272721594491 11986053126921398 867134824875 71477800576 (generate [(3,3),(5,3),(11,1),(17,1),(23,1),(31,1),(41,1),(47,1)]) (generate [(2,7),(7,2),(13,1),(19,1),(29,1),(37,1),(43,1)]) rest (f [f [z,z,b2],f [b1,b22,b2,b3,b19,b1,b69,b1],f [b4,b4,f [b4,f [b28,b28,b38,b28,b28],b5,b2,b4,b4],b3,b4,b45,b4,b4,b4],f [b7,b41,b2,b42,b19,b7,b7,b7,z,b7],f [b8,f [b0,b28,b5,b0,b8],b40,b3,b19,b8,b8,b8,b8],f [b10,b10,b63,b3,b19,b10,b10,b10],f [z,b11,b11,b3,b19,b45,b11,b11,b11],f [b12,b12,b12,b3,b19,b45,b69,b12],b13,b26,b33,b46,b57,b62,b73,b77,b85])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g164 : Cover 272721594492 304912012108 :=
  viaLists 272721594492 304912012107 13835683100959550 520280894925 142955601152 (generate [(3,4),(5,2),(11,1),(17,1),(23,1),(31,1),(41,1),(47,1)]) (generate [(2,8),(7,2),(13,1),(19,1),(29,1),(37,1),(43,1)]) rest (f [f [z,z,b2],f [b1,b22,b2,b3,b19,b1,b69,b1],f [b4,f [b0,b28,b4,b0,b0,b0],b6,b3,b19,b45,b4,b4,b4],f [b7,b7,b2,b3,b7,b7,b7,b7,z,b7],f [b8,b9,b40,b3,b19,b8,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10,b10],f [b11,b11,b2,b3,b19,b45,b11,b11],f [b12,b12,b12,b3,b19,b45,b69,b12],b13,b26,b33,b46,b57,b62,b73,b77,b85])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g165 : Cover 304912012108 334014374172 :=
  viaLists 304912012108 334014374171 15998585577981931 2601404474625 35738900288 (generate [(3,4),(5,3),(11,1),(17,1),(23,1),(31,1),(41,1),(47,1)]) (generate [(2,6),(7,2),(13,1),(19,1),(29,1),(37,1),(43,1)]) rest (f [f [z,z,b2],f [z,b22,b2,b3,b19,b1,b1,b1],f [b4,f [b0,b0,b0,b30,b0,b0],b6,b3,b19,b45,b4,b4,b4],f [b7,b7,b2,b3,b7,b7,b7,b7,z,b7],f [b8,b8,b8,b3,b8,b8,b8,b8,b8],f [b10,b10,b63,b3,b19,b10,b10,b10],f [b11,b11,b2,b3,b19,b45,b11,b11],b12,b13,b26,b33,b46,b57,b62,b73,b77,b85])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g166 : Cover 334014374172 385686577682 :=
  viaLists 334014374172 385686577681 17985050572615177 1560842684775 71477800576 (generate [(3,5),(5,2),(11,1),(17,1),(23,1),(31,1),(41,1),(47,1)]) (generate [(2,7),(7,2),(13,1),(19,1),(29,1),(37,1),(43,1)]) rest (f [f [z,z,b2],f [b1,b22,b2,b3,b19,b1,b69,b1],f [b4,f [b0,b0,b0,b30,b0,b0],b6,b3,b19,b45,b4,b4,b4],f [b7,b7,f [b2,b2,b2,b2,b2,b2,b2],b3,b7,b45,b7,b7,z,b7],f [b8,b9,b40,b3,b19,b8,b8,b8,b8],f [b10,b10,b63,b3,b19,b10,b10,b10,b10],f [b11,b11,b2,b3,b19,b45,b11,b11],b12,b13,b26,b33,b46,b57,b62,b73,b77,b85])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g167 : Cover 385686577682 431210702853 :=
  viaLists 385686577682 431210702852 21548546591550409 436847484416 340517323575 (generate [(2,9),(7,2),(17,1),(19,1),(31,1),(37,1),(47,1)]) (generate [(3,4),(5,2),(11,1),(13,1),(23,1),(29,1),(41,1),(43,1)]) rest (f [f [],f [z,b0,b2,b3,b19,b1,b1],f [z,f [z,f [z,b23,b0,b0],b0,b30,b0,b0],b6,b3,b19,b45,b4,b4,b4],f [b7,b7,f [b2,b2,b44,b2,b2,z,b2],b3,b7,b45,b7,b7,b7],f [b8,b8,b8,b55,b8,b8,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10,b10,b10],f [b11,b11,b2,b3,b19,b45,b11,b11],b12,b13,b26,b33,b46,b57,b62,b73,b77,b85])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g168 : Cover 431210702853 472367657981 :=
  viaLists 431210702853 472367657980 25677393988657944 2601404474625 71477800576 (generate [(3,4),(5,3),(11,1),(17,1),(23,1),(31,1),(41,1),(47,1)]) (generate [(2,7),(7,2),(13,1),(19,1),(29,1),(37,1),(43,1)]) rest (f [f [],f [z,b0,b2,b3,b19,b45,b1],f [b4,f [z,f [z,b25,b0,b0],b5,b30,b0,b0],b2,b3,b19,b4,b4,b4],f [b7,b7,f [b2,b28,b44,b30,b2,z,b2],b3,b7,b45,b7,b7,b7],f [b8,b8,b8,b55,b8,b8,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10,b10,b10],f [b11,b11,b2,b3,b19,b45,b11,b11],f [z,b12,b2,b3,b19,b45,b69,b12],b13,b26,b33,b46,b57,b62,b73,b77,b85])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g169 : Cover 472367657981 528123096809 :=
  viaLists 472367657981 528123096808 28388157273623785 1560842684775 142955601152 (generate [(3,5),(5,2),(11,1),(17,1),(23,1),(31,1),(41,1),(47,1)]) (generate [(2,8),(7,2),(13,1),(19,1),(29,1),(37,1),(43,1)]) rest (f [f [],f [z,b0,b2,b3,b19,b45,b1,z,b1],f [b4,f [z,f [z,b25,b0,b0],b5,b30,b0,b0],b2,b3,b19,b4,b4,b4],f [b7,b7,f [b2,b28,b44,b30,b2,b2,b2],b3,b7,b45,b7,b7,b7],f [b8,b8,b8,b55,b8,b8,b8,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10,b10,b10],f [b11,b11,b2,b3,b19,b45,b11,b11],f [z,b12,b2,b3,b19,b45,b69,b12],b13,b26,b33,b46,b57,b62,b73,b77,b85,b86])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g170 : Cover 528123096809 609824024215 :=
  viaLists 528123096809 609824024214 32827078437287722 805728832832 346163614875 (generate [(2,6),(7,2),(11,1),(17,1),(23,1),(31,1),(41,1),(47,1)]) (generate [(3,5),(5,3),(13,1),(19,1),(29,1),(37,1),(43,1)]) rest (f [f [],f [z,b0,b27,b3,b19,b45,b1,z,b1],f [b4,f [b0,f [z,b25,b0,b0],b5,b30,b0,b0],b2,b3,b19,b4,b69,b4],f [b7,f [b0,b28,b5,b0,b0,b0],f [b2,f [b28,b28,b38,b28,b28],b44,b30,b2,b2,b2],b3,b19,b45,b7,b7,b7],f [b8,b8,b8,b55,b8,b8,b8,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10,b10,b10],f [b11,b11,b11,b3,b19,b45,b11,b11],f [b12,b12,b2,b3,b19,b45,b69,b12],b13,b26,b33,b46,b57,b62,b73,b77,b85,b86])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g171 : Cover 609824024215 746878846109 :=
  viaLists 609824024215 746878846108 40533259690312807 2601404474625 142955601152 (generate [(3,4),(5,3),(11,1),(17,1),(23,1),(31,1),(41,1),(47,1)]) (generate [(2,8),(7,2),(13,1),(19,1),(29,1),(37,1),(43,1)]) rest (f [f [z,z,z,b3],f [z,f [z,b0,b0,b1],b27,b3,b19,b45,b1,z,b1],f [b4,f [b0,f [b0,b25,b0,b28],b5,b30,b0,b0],b2,b3,b19,b4,b69,b4,z,b4],f [b7,f [b0,b28,b5,b30,b0,b0],f [b2,f [b28,b28,b38,b28,b28],b44,b30,b2,b2,b2],b3,b19,b45,b7,b7,b7],f [b8,b8,f [b2,b8,b2,b2,b8,b2,b2],b55,b8,b45,b8,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10,b10,b10],f [b11,b11,b11,b3,b19,b45,b11,b11,b11],f [b12,b12,b2,b3,b19,b45,b69,b12],b13,b26,b33,b46,b57,b62,b73,b77,b85,b86])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g172 : Cover 746878846109 862421405706 :=
  viaLists 746878846109 862421405705 52695702962113255 12196481617125 45736797568 (generate [(3,5),(5,3),(13,1),(17,1),(29,1),(31,1),(43,1),(47,1)]) (generate [(2,7),(7,2),(11,1),(19,1),(23,1),(37,1),(41,1)]) rest (f [f [z,z,z,b3],f [z,f [z,b1,b1,b1,b1],b2,b3,b19,b45,b1,b1],f [b4,f [b0,b16,b5,b4,b0],f [b4,b2,b2,b4,b4,b4],b3,b19,b4,b4,b4],f [b7,f [b0,f [b0,f [b0,b31,b28],b28,b0,b0],b5,b30,b7,b0],b18,b3,b19,b7,b7,b7,b7],f [b8,b8,f [b2,b2,b44,b2,b2,z,b2],b3,b8,b8,b8,b8,b8,b8],f [b10,b10,b10,b68,b19,b10,b10,b10,b10],f [b11,b11,b11,b3,b19,b45,b11,b11,b11],f [b12,b12,b2,b3,b19,b45,b69,b12],b13,b26,b33,b46,b57,b62,b73,b77,b85])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g173 : Cover 862421405706 904515201156 :=
  viaLists 862421405706 904515201155 63141221359185307 2601404474625 285911202304 (generate [(3,4),(5,3),(11,1),(17,1),(23,1),(31,1),(41,1),(47,1)]) (generate [(2,9),(7,2),(13,1),(19,1),(29,1),(37,1),(43,1)]) rest (f [f [],f [z,b22,b2,b3,b19,b45,b1,b1],f [b4,b17,b6,b3,b19,b45,b4,b4],f [z,f [z,f [z,b32,b0,b0],b0,b7,b0,b0],b18,b7,b19,b7,b7,b7,b7],f [b8,b8,f [b2,b28,b44,b2,b2,z,b2],b3,b8,b8,b8,b8,b8],f [b10,b10,b2,b3,b19,b10,b10,b10],f [b11,b11,b11,b3,b19,b45,b11,b11,b11],f [b12,b12,b2,b3,b19,b45,b69,b12],b13,b26,b33,b46,b57,b62,b73,b77,b85])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g174 : Cover 904515201156 992721588539 :=
  viaLists 904515201156 992721588538 66956301803855630 5723089844175 142955601152 (generate [(3,4),(5,2),(11,2),(17,1),(23,1),(31,1),(41,1),(47,1)]) (generate [(2,8),(7,2),(13,1),(19,1),(29,1),(37,1),(43,1)]) rest (f [f [z,z,z,b3],f [z,b22,b2,b3,b19,b45,b1,b1],f [b4,b17,f [b4,b28,b2,b30,b4,b4],b3,b19,b45,b4,b4,b4],f [b7,f [b0,f [b0,b32,b0,b0,b0],b5,b7,b0,b0],b18,b7,b19,b7,b7,b7,b7],f [b8,b8,f [b2,b2,b44,b30,b2,z,b2],b3,b8,b8,b8,b8,b8],f [b10,b10,b10,b68,b19,b10,b10,b10,b10],f [b11,b11,b11,b3,b19,b45,b11,b11,b11],f [b12,b12,b2,b3,b19,b45,b69,b12],f [z,b13,b2,b3,b19,b45,b69,b87],b26,b33,b46,b57,b62,b73,b77,b85])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g175 : Cover 992721588539 1056246193617 :=
  viaLists 992721588539 1056246193616 75992791790583183 1894161715264 520280894925 (generate [(2,6),(7,2),(13,1),(19,1),(29,1),(37,1),(43,1),(53,1)]) (generate [(3,4),(5,2),(11,1),(17,1),(23,1),(31,1),(41,1),(47,1)]) rest (f [f [],f [z,b22,b2,b3,b19,b45,z,b1],f [b4,b17,f [b4,b28,b4,b30,b4,b4],b3,b19,b45,b4,b4,b4],f [b7,f [z,b35,b5,b7,b0,b0],b18,b3,b19,b7,b7,b7,b7],f [b8,b8,b40,b3,b8,b8,b8,b8,b8],f [b10,b10,b2,b3,b19,b10,b10,b10,z,b10],f [z,b11,b11,b3,b19,b45,b11,z,b11],b12,b13,b26,b33,b46,b57,b62,b73,b77,b85])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g176 : Cover 1056246193617 1219648048430 :=
  viaLists 1056246193617 1219648048429 83198057717831555 7804213423875 142955601152 (generate [(3,5),(5,3),(11,1),(17,1),(23,1),(31,1),(41,1),(47,1)]) (generate [(2,8),(7,2),(13,1),(19,1),(29,1),(37,1),(43,1)]) rest (f [f [z,z,b2,b3],f [b1,f [z,b1,b5,b0,b1],b2,b3,b19,b45,b1,b1],f [b4,b17,f [b4,f [b28,f [b28,f [b28,b34,b28],b28],b28,b28,b28],b2,b30,b2,b4],b3,b19,b45,b4,b4,b4],f [b7,f [b0,f [b0,b32,b0,b0,b0],b5,b7,b0,b0],b18,b42,b19,b7,b7,b7,b7],f [b8,f [b0,b8,b5,b0,b0,b0],f [b2,f [b2,b43,b38,b28,b28],b44,b30,b2,b2,b2],b3,b19,b8,b8,b8,b8],f [b10,b10,b2,b10,b19,b10,b10,b10,z,b10],f [b11,b11,b11,b3,b19,b45,b11,b11,b11],f [b12,b12,b12,b3,b19,b45,b69,b12],f [b13,b13,b2,b3,b19,b45,b69,b87],b26,b33,b46,b57,b62,b73,b77,b85])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g177 : Cover 1219648048430 1279177664847 :=
  viaLists 1219648048430 1279177664846 97292592070954393 2601404474625 571822404608 (generate [(3,4),(5,3),(11,1),(17,1),(23,1),(31,1),(41,1),(47,1)]) (generate [(2,10),(7,2),(13,1),(19,1),(29,1),(37,1),(43,1)]) rest (f [f [],f [z,b22,b2,b3,b19,b1,z,b1],f [b4,b4,f [b4,f [b28,f [b28,b31,b28],b28,b28,b28],b4,b2,b4,b4],b3,b4,b45,b4,b4,b4],f [b7,b41,b2,b3,b19,b7,b7,b7,z,b7],f [b8,b8,b40,b3,b19,b8,b8,b8,b8],f [b10,b10,b2,b3,b19,b10,b10,b10,z,b10],f [z,b11,b11,b3,b19,b45,b11,b11,b11],b12,b13,b26,b33,b46,b57,b62,b73,b77])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g178 : Cover 1279177664847 1403920334172 :=
  viaLists 1279177664847 1403920334171 104311978951473916 5723089844175 285911202304 (generate [(3,4),(5,2),(11,2),(17,1),(23,1),(31,1),(41,1),(47,1)]) (generate [(2,9),(7,2),(13,1),(19,1),(29,1),(37,1),(43,1)]) rest (f [f [z,z,b2],f [b1,b22,b2,b3,b19,b1,b69,b1],f [b4,f [b0,b28,b4,b0,b0],f [b4,f [b28,f [b28,b31,b28],b28,b28,b28],b5,b2,b4,b4],b3,b4,b45,b4,b4,b4],f [b7,f [b0,b35,b5,b7,b0,b0],b2,b42,b19,b7,b7,b7,z,b7],f [b8,f [b0,b28,b5,b30,b0,b0],b40,b3,b19,b8,b8,b8,b8],f [b10,b10,b63,b3,b19,b10,b10,b10,z,b10],f [z,b11,b11,b3,b19,b45,b11,b11,b11],f [b12,b12,b12,b3,b19,b45,b69,b12,b12],b13,b26,b33,b46,b57,b62,b73,b77,b85])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g179 : Cover 1403920334172 1566666284620 :=
  viaLists 1403920334172 1566666284619 122010101348017962 3788323430528 520280894925 (generate [(2,7),(7,2),(13,1),(19,1),(29,1),(37,1),(43,1),(53,1)]) (generate [(3,4),(5,2),(11,1),(17,1),(23,1),(31,1),(41,1),(47,1)]) rest (f [f [z,z,b2],f [z,b22,b2,b3,b19,b1,b69,b1],f [b4,f [b0,b28,b0,b0,b0],f [b4,f [b28,b24,b28,b28,b28],b5,b2,b4,b4],b3,b19,b45,b4,b4,b4],f [b7,b41,b2,b3,b19,b7,b7,b7,z,b7],f [b8,b9,b40,b3,b19,b8,b8,b8,b8],f [b10,b10,b63,b3,b19,b10,b10,b10],f [b11,b11,b11,b3,b19,b45,b11,b11,b11],f [b12,b12,b12,b3,b19,b45,b69,b12,b12],b13,b26,b33,b46,b57,b62,b73,b77,b85])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g180 : Cover 1566666284620 1719444229120 :=
  viaLists 1566666284620 1719444229119 137462401908640700 5036795568896 487302534675 (generate [(2,8),(7,2),(13,1),(17,1),(29,1),(31,1),(43,1),(47,1)]) (generate [(3,5),(5,2),(11,2),(19,1),(23,1),(37,1),(41,1)]) rest (f [f [z,z,b2],f [b1,b22,b2,b3,b19,b1,b69,b1],f [b4,f [b0,b28,b0,b0,b4],f [b4,f [b28,b24,b28,b28,b28],b5,b2,b4,b4],b3,b19,b45,b4,b4,b4],f [b7,b41,f [b2,b2,b2,b2,b2,b2],b3,b19,b7,b7,b7,z,b7],f [b8,f [b0,b21,b5,b30,b8,b0],b8,b3,b19,b8,b8,b8,b8],f [b10,b10,b63,b3,b19,b10,b10,b10,b10],f [b11,b11,b11,b3,b19,b45,b11,b11,b11],f [b12,b12,b12,b3,b19,b45,b69,b12,b12],b13,b26,b33,b46,b57,b62,b73,b77,b85])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g181 : Cover 1719444229120 1812453357883 :=
  viaLists 1719444229120 1812453357882 155984276501366538 1894161715264 1560842684775 (generate [(2,6),(7,2),(13,1),(19,1),(29,1),(37,1),(43,1),(53,1)]) (generate [(3,5),(5,2),(11,1),(17,1),(23,1),(31,1),(41,1),(47,1)]) rest (f [f [],f [z,b0,b2,b3,b19,b1,b1],f [z,f [z,b0,b0,b0,b0],b6,b3,b19,b45,b4,b4,b4],f [b7,b7,f [b2,b2,b2,b2,b2,b2],b3,b7,b45,b7,b7],f [b8,b8,b8,b3,b8,b8,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10,b10,b10],f [b11,b11,b2,b3,b19,b45,b11,b11],f [z,b12,b12,b3,b19,b45,b69,z,b12],b13,b26,b33,b46,b57,b62,b73,b77,b85])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g182 : Cover 1812453357883 1985443177077 :=
  viaLists 1812453357883 1985443177076 166856894479259521 3788323430528 867134824875 (generate [(2,7),(7,2),(13,1),(19,1),(29,1),(37,1),(43,1),(53,1)]) (generate [(3,3),(5,3),(11,1),(17,1),(23,1),(31,1),(41,1),(47,1)]) rest (f [f [],f [z,b0,b2,b3,b19,b1,b69],f [z,f [z,b0,b0,b0,b0,b0],b6,b3,b19,b45,b4,b4,b4],f [b7,b7,f [b2,b2,b2,b30,b2,b2],b3,b7,b45,b7,b7,b7],f [b8,b9,b8,b3,b19,b8,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10,b10,b10],f [b11,b11,b2,b3,b19,b45,b11,b11],f [z,b12,b12,b3,b19,b45,b69,z,b12],b13,b26,b33,b46,b57,b62,b73,b77,b85])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g183 : Cover 1985443177077 2219792954704 :=
  viaLists 1985443177077 2219792954703 192651006296182485 7576646861056 520280894925 (generate [(2,8),(7,2),(13,1),(19,1),(29,1),(37,1),(43,1),(53,1)]) (generate [(3,4),(5,2),(11,1),(17,1),(23,1),(31,1),(41,1),(47,1)]) rest (f [f [],f [z,b0,b2,b3,b19,b1,b1],f [z,f [z,b0,b5,b0,b0,b0],b6,b3,b19,b45,b4,b4,b4],f [b7,b7,f [b2,b2,b2,b30,b2,b2],b3,b7,b45,b7,b7,b7],f [b8,b8,b8,b55,b8,b8,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10,b10,b10],f [b11,b11,b2,b3,b19,b45,b11,b11,z,b11],f [z,b12,b12,b3,b19,b45,b69,z,b12],b13,b26,b33,b46,b57,b62,b73,b77,b85])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g184 : Cover 2219792954704 2431661348565 :=
  viaLists 2219792954704 2431661348564 222799392526917645 1894161715264 2601404474625 (generate [(2,6),(7,2),(13,1),(19,1),(29,1),(37,1),(43,1),(53,1)]) (generate [(3,4),(5,3),(11,1),(17,1),(23,1),(31,1),(41,1),(47,1)]) rest (f [f [],f [z,b0,b2,b3,b19,b45,b1],f [b4,f [z,b0,b5,b30,b0,b0],b6,b3,b19,b4,b4,b4,b4],f [b7,b7,f [b2,f [b28,f [b28,f [b28,b70,b28],b28],b28,b28,b28],b2,b30,b2,b2],b3,b7,b45,b7,b7,b7],f [b8,b8,b8,b55,b8,b8,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10,b10,b10],f [b11,b11,b2,b3,b19,b45,b11,b11],f [z,b12,b12,b3,b19,b45,b69,b12,b12],b13,b26,b33,b46,b57,b62,b73,b77,b85])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g185 : Cover 2431661348565 2807840668344 :=
  viaLists 2431661348565 2807840668343 250494685107172631 3788323430528 1560842684775 (generate [(2,7),(7,2),(13,1),(19,1),(29,1),(37,1),(43,1),(53,1)]) (generate [(3,5),(5,2),(11,1),(17,1),(23,1),(31,1),(41,1),(47,1)]) rest (f [f [],f [z,b0,b2,b3,b19,b45,b1,z,b1],f [b4,f [z,b0,b5,b30,b0,b0],b6,b3,b19,b45,b69,b4,b4],f [b7,f [b0,b7,b5,b7,b0,z,b0],f [b2,f [b28,f [b28,f [b28,b54,b43,b28],b43,b28],b2,b28,b28],b44,b30,b2,b2,b2],b3,b7,b45,b7,b7,b7],f [b8,b8,b8,b55,b8,b8,b8,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10,b10,b10],f [b11,b11,b11,b3,b19,b45,b11,b11,z,b11],f [z,b12,b12,b3,b19,b45,b69,b12,b12],f [b13,b13,b13,b3,b19,b45,b69,b87,b13],b26,b33,b46,b57,b62,b73,b77,b85,b86])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g186 : Cover 2807840668344 3139261302202 :=
  viaLists 2807840668344 3139261302201 300176591554183351 23152916674048 340517323575 (generate [(2,9),(7,2),(17,1),(19,1),(31,1),(37,1),(47,1),(53,1)]) (generate [(3,4),(5,2),(11,1),(13,1),(23,1),(29,1),(41,1),(43,1)]) rest (f [f [z,z,z,b3],f [z,b0,b2,b3,b19,b45,b1],f [b4,f [b0,b16,b5,b30,b0,b0],b2,b3,b19,b4,b69,b4,z,b4],f [b7,f [b0,b7,b5,b0,b0,z,b0],f [b2,f [b28,f [b28,b49,b28],b28,b28,b28],b5,b30,b2,b2],b3,b19,b45,b7,b7,b7],f [b8,b8,b2,b55,b8,b8,b8,b8,z,b8],f [b10,b10,b10,b3,b19,b10,b10,b10,b10],f [b11,b11,b11,b3,b19,b45,b11,b11],f [b12,b12,b2,b3,b19,b45,b69,b12],f [z,b0,b13,b3,b19,b45,b69,z,b13],b26,b33,b46,b57,b62,b73,b77,b85,b86])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g187 : Cover 3139261302202 3438888458239 :=
  viaLists 3139261302202 3438888458238 357807455011852754 3788323430528 2601404474625 (generate [(2,7),(7,2),(13,1),(19,1),(29,1),(37,1),(43,1),(53,1)]) (generate [(3,4),(5,3),(11,1),(17,1),(23,1),(31,1),(41,1),(47,1)]) rest (f [f [],f [z,b1,b2,b3,b1,b45,b1],f [b4,f [b0,b16,b5,b4,b0],b2,b3,b19,b4,b69,b4],f [b7,f [b0,b28,b5,b0,b7],f [b2,f [b28,f [b28,b31,b28],b28,b28,b28],b5,b2,b2,b2],b3,b19,b7,b7,b7,b7],f [b8,b8,f [b2,b2,b2,b2,b2,b2],b3,b8,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10,b10,b10],f [b11,b11,b11,b3,b19,b45,b11,b11,b11],f [b12,b12,b2,b3,b19,b45,b69,b12],f [z,b0,b13,b3,b19,b45,b69,z,b13],b26,b33,b46,b57,b62,b73,b77])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g188 : Cover 3438888458239 3844794179830 :=
  viaLists 3438888458239 3844794179829 395643666107501594 7576646861056 1560842684775 (generate [(2,8),(7,2),(13,1),(19,1),(29,1),(37,1),(43,1),(53,1)]) (generate [(3,5),(5,2),(11,1),(17,1),(23,1),(31,1),(41,1),(47,1)]) rest (f [f [z,z,z,b3],f [z,b22,b2,b3,b19,b45,b1],f [b4,f [b0,b16,b5,b4,b0],b2,b3,b19,b4,b69,b4,z,b4],f [b7,f [b0,b28,b5,b0,b7],f [b2,f [b28,f [b28,b31,b28,z,b28],b28,b2,b28],b5,b2,b2,b2],b3,b19,b7,b7,b7,b7],f [b8,b8,f [b2,b2,b2,b2,b2,b2],b3,b8,b8,b8,b8,z,b8],f [b10,b10,b10,b3,b19,b10,b10,b10,b10],f [b11,b11,b11,b3,b19,b45,b11,b11,b11],f [b12,b12,b2,b3,b19,b45,b69,b12],f [z,b13,b13,b3,b19,b45,b69,z,b13],b26,b33,b46,b57,b62,b73,b77])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g189 : Cover 3844794179830 4439585909407 :=
  viaLists 3844794179830 4439585909406 457603950223625559 18346671588375 805728832832 (generate [(3,5),(5,3),(13,1),(19,1),(29,1),(37,1),(43,1),(53,1)]) (generate [(2,6),(7,2),(11,1),(17,1),(23,1),(31,1),(41,1),(47,1)]) rest (f [f [z,z,z,b3],f [z,f [z,b1,b1,b1,z,b1],b2,b3,b19,b45,b1,b1],f [b4,f [b0,b16,b5,b4,b0],f [b4,b2,b2,b4,b4,z,b4],b3,b19,b4,b69,b4,z,b4],f [b7,f [b0,b28,b5,b0,b7,b0],f [b2,f [b28,f [b28,b31,b28,b28,b28],b28,b2,b28],b5,b2,b2,b2],b3,b19,b7,b7,b7,b7],f [b8,b8,f [b2,b2,b2,b30,b2,b2],b3,b8,b45,b8,b8,b8,b8],f [b10,b10,b10,b68,b19,b10,b10,b10,b10],f [b11,b11,b11,b3,b19,b45,b11,b11,b11],f [b12,b12,b2,b3,b19,b45,b69,b12,z,b12],f [z,b13,b13,b3,b19,b45,b69,z,b13],b26,b33,b46,b57,b62,b73,b77,b85,b86])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g190 : Cover 4439585909407 5437360073649 :=
  viaLists 4439585909407 5437360073648 565163191806634513 7576646861056 2601404474625 (generate [(2,8),(7,2),(13,1),(19,1),(29,1),(37,1),(43,1),(53,1)]) (generate [(3,4),(5,3),(11,1),(17,1),(23,1),(31,1),(41,1),(47,1)]) rest (f [f [z,z,b2,b3],f [z,f [z,b1,b1,b30,z,b1],b2,b3,b19,b45,b1,b1],f [b4,f [b0,b16,b5,b4,b0],f [b4,b2,b2,b4,b2,z,b4],b3,b19,b45,b69,b4,b4],f [b7,f [b0,b28,b5,b30,b7,b0],f [b2,f [b28,f [b28,b31,b28,b28,b28],b28,b2,b28],b5,b2,b2,b2],b42,b19,b7,b69,b7,b7],f [b8,b8,f [b2,f [b28,f [b28,f [b28,f [b66,b72,b66,b28],b66,b28],b2,b28],b2,b28,b28],b44,b30,b2,b2,b2],b3,b8,b8,b8,b8,b8],f [b10,b10,b10,b68,b19,b10,b10,b10,b10,b10],f [b11,b11,b11,b3,b19,b45,b11,b11,b11],f [b12,b12,b12,b3,b19,b45,b69,b12],f [z,b13,b13,b3,b19,b45,b69,b87,b13],f [z,b0,b26,b3,b19,b45,b69,z,b88],b33,b46,b57,b62,b73,b77,b85,b86,b89])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g191 : Cover 5437360073649 6278522604404 :=
  viaLists 5437360073649 6278522604403 735005314273965023 2424050271104 12196481617125 (generate [(2,7),(7,2),(11,1),(19,1),(23,1),(37,1),(41,1),(53,1)]) (generate [(3,5),(5,3),(13,1),(17,1),(29,1),(31,1),(43,1),(47,1)]) rest (f [f [z,z,b2],f [b1,f [z,b1,b1,b0,b1],b2,b3,b19,b45,b1,b1],f [b4,b17,f [b4,b28,b53,b4,b2,b4,b4],b3,b19,b45,b4,b4,b4],f [b7,f [b0,f [b0,b0,b38,b0],b5,b7,b0,b0],b18,b42,b19,b7,b7,b7,b7,b7],f [b8,b9,f [b2,f [b28,f [b28,f [b28,b70,b28],b28],b28,b28,b28],b44,b30,b2,b2,b2],b3,b19,b8,b8,b8,b8],f [b10,b10,b2,b10,b19,b10,b10,b10,z,b10],f [b11,b11,b11,b3,b19,b45,b11,b11,b11],f [b12,b12,b12,b3,b19,b45,b69,b12],b13,b26,b33,b46,b57,b62,b73,b77,b85])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g192 : Cover 6278522604404 6584970060935 :=
  viaLists 6278522604404 6584970060934 880935194713768475 15153293722112 2601404474625 (generate [(2,9),(7,2),(13,1),(19,1),(29,1),(37,1),(43,1),(53,1)]) (generate [(3,4),(5,3),(11,1),(17,1),(23,1),(31,1),(41,1),(47,1)]) rest (f [f [],f [z,b22,b2,b3,b19,b1,z,b1],f [b4,b4,f [b4,b28,b5,b4,b4,b4],b3,b4,b45,b4,b4,b4],f [b7,b41,b2,b3,b19,b7,b7,b7,z,b7],f [b8,b8,b40,b3,b8,b8,b8,b8,b8],f [b10,b10,b2,b3,b19,b10,b10,b10],f [z,b11,b11,b3,b19,b45,b11,b11,b11],f [b12,b12,b12,b3,b19,b45,b69,b12],b13,b26,b33,b46,b57,b62,b73,b77,b85])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g193 : Cover 6584970060935 7362220343026 :=
  viaLists 6584970060935 7362220343025 934218527783637809 7576646861056 5723089844175 (generate [(2,8),(7,2),(13,1),(19,1),(29,1),(37,1),(43,1),(53,1)]) (generate [(3,4),(5,2),(11,2),(17,1),(23,1),(31,1),(41,1),(47,1)]) rest (f [f [],f [z,b22,b2,b3,b19,b1,b69,b1],f [b4,f [b0,b28,b4,b0,b0],f [b4,b28,b5,b2,b4,b4],b3,b4,b45,b4,b4,b4],f [b7,b41,b18,b42,b19,b7,b7,b7,b7,b7],f [b8,b9,b40,b3,b19,b8,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10,b10,z,b10],f [b11,b11,b11,b3,b19,b45,b11,b11,b11],f [b12,b12,b12,b3,b19,b45,b69,b12,b12],b13,b26,b33,b46,b57,b62,b73,b77,b85])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g194 : Cover 7362220343026 7689588359660 :=
  viaLists 7362220343026 7689588359659 1080617296469077573 56921724671625 952224984256 (generate [(3,4),(5,3),(11,2),(19,1),(29,1),(37,1),(43,1),(53,1)]) (generate [(2,6),(7,2),(13,1),(17,1),(23,1),(31,1),(41,1),(47,1)]) rest (f [f [],f [z,b22,b2,b3,b19,b1,b1,b1],f [b4,f [b0,b0,b0,b0,b0],b6,b3,b19,b45,b4,z,b4],f [b7,b7,b2,b3,b7,b7,b7,b7,z,b7],f [b8,b8,b40,b3,b19,b8,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10,b10],f [b11,b11,b2,b3,b19,b45,b11,b11],f [b12,b0,b12,b3,b19,b45,b69,z,b12],b13,b26,b33,b46,b57,b62,b73,b77,b85])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g195 : Cover 7689588359660 8879171818814 :=
  viaLists 7689588359660 8879171818813 1161169915965289518 7576646861056 7804213423875 (generate [(2,8),(7,2),(13,1),(19,1),(29,1),(37,1),(43,1),(53,1)]) (generate [(3,5),(5,3),(11,1),(17,1),(23,1),(31,1),(41,1),(47,1)]) rest (f [f [z,z,b2],f [b1,b22,b2,b3,b19,b1,b69,b1],f [b4,f [b0,b28,b4,b0,b0,b0],f [b4,f [b28,b28,b38,b28,b28],b5,b2,b4,b4],b3,b19,b45,b4,b4,b4],f [b7,b41,f [b2,b2,b2,b2,b2,b2,b2],b42,b19,b7,b7,b7,z,b7],f [b8,f [b0,b28,b52,b0,b8,b0],b40,b3,b19,b8,b8,b8,b8],f [b10,b10,b63,b3,b19,b10,b10,b10,b10],f [b11,b11,b11,b3,b19,b45,b11,b11,b11],f [b12,b12,b12,b3,b19,b45,b69,b12,b12],f [b13,b13,b2,b3,b19,b45,b69,b87],b26,b33,b46,b57,b62,b73,b77,b85,b86])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g196 : Cover 8879171818814 9312553967996 :=
  viaLists 8879171818814 9312553967995 1358339305877988268 30306587444224 2601404474625 (generate [(2,10),(7,2),(13,1),(19,1),(29,1),(37,1),(43,1),(53,1)]) (generate [(3,4),(5,3),(11,1),(17,1),(23,1),(31,1),(41,1),(47,1)]) rest (f [f [],f [z,b22,b2,b3,b19,b1,b1,b1],f [b4,f [b0,b0,b0,b0,b0,b0],b6,b3,b19,b45,b4,b4,b4],f [b7,b7,f [b2,b2,b2,b2,b2,z,b2],b3,b7,b45,b7,b7],f [b8,b8,b8,b3,b8,b8,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10,b10,b10],f [b11,b11,b2,b3,b19,b45,b11,b11],f [b12,b12,b12,b3,b19,b45,b69,z,b12],f [b13,b13,b2,b3,b19,b45,b69,b87],b26,b33,b46,b57,b62,b73,b77,b85,b86])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g197 : Cover 9312553967996 10411751858287 :=
  viaLists 9312553967996 10411751858286 1456541639880417716 15153293722112 5723089844175 (generate [(2,9),(7,2),(13,1),(19,1),(29,1),(37,1),(43,1),(53,1)]) (generate [(3,4),(5,2),(11,2),(17,1),(23,1),(31,1),(41,1),(47,1)]) rest (f [f [],f [z,b22,b2,b3,b19,b1,b69,b1],f [b4,f [b0,b0,b0,b30,b0,b0],b6,b3,b19,b45,b4,b4,b4],f [b7,b7,f [b2,b2,b2,b2,b2,b2,b2],b3,b7,b45,b7,b7,b7,b7],f [b8,b9,b40,b55,b19,b8,b8,b8,b8],f [b10,b10,b63,b3,b19,b10,b10,b10,b10],f [b11,b11,b2,b3,b19,b45,b11,b11,z,b11],f [b12,b12,b12,b3,b19,b45,b69,b12,b12],f [b13,b13,b2,b3,b19,b45,b69,b87],b26,b33,b46,b57,b62,b73,b77,b85,b86])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g198 : Cover 10411751858287 11405502711860 :=
  viaLists 10411751858287 11405502711859 1735984607945000041 56921724671625 1904449968512 (generate [(3,4),(5,3),(11,2),(19,1),(29,1),(37,1),(43,1),(53,1)]) (generate [(2,7),(7,2),(13,1),(17,1),(23,1),(31,1),(41,1),(47,1)]) rest (f [f [],f [z,b0,b2,b3,b19,b45,b1],f [z,f [z,b0,b0,b30,b0,b0],b6,b3,b19,b4,b4,b4,b4],f [b7,b7,f [b2,b2,b2,b2,b2,z,b2],b3,b7,b45,b7,b7,b7],f [b8,b8,b8,b3,b8,b8,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10,b10,b10],f [b11,b11,b2,b3,b19,b45,b11,b11],f [z,b12,b12,b3,b19,b45,b69,b12,b12],f [b13,b13,b13,b3,b19,b45,b69,b87],b26,b33,b46,b57,b62,b73,b77,b85,b86])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g199 : Cover 11405502711860 12751739690638 :=
  viaLists 11405502711860 12751739690637 1919955259696371571 25827034337775 5036795568896 (generate [(3,5),(5,2),(11,2),(19,1),(23,1),(37,1),(41,1),(53,1)]) (generate [(2,8),(7,2),(13,1),(17,1),(29,1),(31,1),(43,1),(47,1)]) rest (f [f [],f [z,b0,b2,b3,b19,b45,b1,z,b1],f [b4,f [z,b0,b0,b30,b0,b0],b6,b3,b19,b4,b4,b4,b4],f [b7,b7,f [b2,b2,b44,b2,b2,b2,b2],b3,b7,b45,b7,b7,b7],f [b8,b8,b8,b55,b8,b8,b8,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10,b10,b10],f [b11,b11,b2,b3,b19,b45,b11,b11],f [z,b12,b12,b3,b19,b45,b69,b12,b12],f [b13,b13,b13,b3,b19,b45,b69,b87],b26,b33,b46,b57,b62,b73,b77,b85,b86])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g200 : Cover 12751739690638 13921718403112 :=
  viaLists 12751739690638 13921718403111 2220926788532038242 17630274426688 9223161319125 (generate [(2,6),(7,2),(11,2),(19,1),(29,1),(37,1),(43,1),(53,1)]) (generate [(3,5),(5,3),(13,1),(17,1),(23,1),(31,1),(41,1),(47,1)]) rest (f [f [],f [z,b0,b2,b3,b19,b45,b1],f [b4,f [z,b0,b0,b30,b0,b0],b2,b3,b19,b4,b69,b4],f [b7,b7,f [b2,b2,b44,b30,b2,b2,b2],b3,b7,b45,b7,b7,b7],f [b8,b8,b8,b55,b8,b8,b8,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10,b10,b10],f [b11,b11,b11,b3,b19,b45,b11,b11],f [z,b12,b2,b3,b19,b45,b69,b12],f [b13,b0,b13,b3,b19,b45,b69,z,b13],b26,b33,b46,b57,b62,b73,b77,b85,b86])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g201 : Cover 13921718403112 14724440686052 :=
  viaLists 13921718403112 14724440686051 2453631478555133379 51160954667625 3788323430528 (generate [(3,3),(5,3),(11,1),(17,1),(23,1),(31,1),(41,1),(47,1),(59,1)]) (generate [(2,7),(7,2),(13,1),(19,1),(29,1),(37,1),(43,1),(53,1)]) rest (f [f [],f [z,b0,b2,b3,b19,b45,b1,z,b1],f [b4,f [z,b0,b5,b30,b0,b0],b2,b3,b19,b4,b4,b4,z,b4],f [b7,f [b0,b28,b5,b0,b0],f [b2,b28,b44,b30,b2,b2],b3,b7,b7,b7,b7,b7],f [b8,b8,b8,b55,b8,b8,b8,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10,b10,b10],f [b11,b11,b11,b3,b19,b45,b11,b11],f [z,b12,b2,b3,b19,b45,b69,b12],b13,b26,b33,b46,b57,b62,b73,b77,b85])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g202 : Cover 14724440686052 17050553215170 :=
  viaLists 14724440686052 17050553215169 2743099165574386399 56921724671625 3808899937024 (generate [(3,4),(5,3),(11,2),(19,1),(29,1),(37,1),(43,1),(53,1)]) (generate [(2,8),(7,2),(13,1),(17,1),(23,1),(31,1),(41,1),(47,1)]) rest (f [f [z,z,z,b3],f [z,b0,b2,b3,b19,b45,b1,z,b1],f [b4,f [z,f [z,b25,b0,b0],b5,b30,b0,b0],b2,b3,b19,b4,b69,b4,z,b4],f [b7,f [b0,b28,b5,b0,b0,b0],f [b2,f [b28,b28,b38,b28,b28],b44,b30,b2,b2,b2],b3,b19,b45,b7,b7,b7],f [b8,b8,f [b2,b8,b2,b2,b2,b2,b2],b55,b8,b8,b8,b8,b8,b8],f [b10,b10,b10,b3,b19,b10,b10,b10,b10],f [b11,b11,b11,b3,b19,b45,b11,b11,b11],f [b12,b12,b2,b3,b19,b45,b69,b12],f [b13,b0,b13,b3,b19,b45,b69,z,b13],f [b26,b26,b2,b3,b19,b45,b69,b87],b33,b46,b57,b62,b73,b77,b85,b86,b89])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g203 : Cover 17050553215170 17592186044416 :=
  viaLists 17050553215170 17592186044415 3276918845000949018 153482864002875 1894161715264 (generate [(3,4),(5,3),(11,1),(17,1),(23,1),(31,1),(41,1),(47,1),(59,1)]) (generate [(2,6),(7,2),(13,1),(19,1),(29,1),(37,1),(43,1),(53,1)]) rest (f [f [],f [z,b22,b2,b3,b1,b45,b1],f [b4,f [z,b16,b5,b4,b0],b2,b3,b19,b4,b4,b4],f [b7,f [b0,b28,b5,b0,b0,b0],b18,b3,b19,b7,b7,b7,b7],f [b8,b8,b40,b3,b8,b8,b8,b8,z,b8],f [z,b10,b10,b3,b19,b10,b10,b10,b10],f [b11,b11,b11,b3,b19,b45,b11,b11,b11],f [b12,b12,b2,b3,b19,b45,b69,b12],b13,b26,b33,b46,b57,b62,b73,b77,b85])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) complete (by decide +kernel)
theorem allRoots : Cover 2402 17592186044416 :=
  (join (join (join (join (join (join (join g0 (join g1 g2)) (join g3 (join g4 g5))) (join (join g6 (join g7 g8)) (join g9 (join g10 g11)))) (join (join (join g12 (join g13 g14)) (join g15 (join g16 g17))) (join (join g18 (join g19 g20)) (join (join g21 g22) (join g23 g24))))) (join (join (join (join g25 (join g26 g27)) (join g28 (join g29 g30))) (join (join g31 (join g32 g33)) (join (join g34 g35) (join g36 g37)))) (join (join (join g38 (join g39 g40)) (join g41 (join g42 g43))) (join (join g44 (join g45 g46)) (join (join g47 g48) (join g49 g50)))))) (join (join (join (join (join g51 (join g52 g53)) (join g54 (join g55 g56))) (join (join g57 (join g58 g59)) (join g60 (join g61 g62)))) (join (join (join g63 (join g64 g65)) (join g66 (join g67 g68))) (join (join g69 (join g70 g71)) (join (join g72 g73) (join g74 g75))))) (join (join (join (join g76 (join g77 g78)) (join g79 (join g80 g81))) (join (join g82 (join g83 g84)) (join (join g85 g86) (join g87 g88)))) (join (join (join g89 (join g90 g91)) (join g92 (join g93 g94))) (join (join g95 (join g96 g97)) (join (join g98 g99) (join g100 g101))))))) (join (join (join (join (join (join g102 (join g103 g104)) (join g105 (join g106 g107))) (join (join g108 (join g109 g110)) (join g111 (join g112 g113)))) (join (join (join g114 (join g115 g116)) (join g117 (join g118 g119))) (join (join g120 (join g121 g122)) (join (join g123 g124) (join g125 g126))))) (join (join (join (join g127 (join g128 g129)) (join g130 (join g131 g132))) (join (join g133 (join g134 g135)) (join (join g136 g137) (join g138 g139)))) (join (join (join g140 (join g141 g142)) (join g143 (join g144 g145))) (join (join g146 (join g147 g148)) (join (join g149 g150) (join g151 g152)))))) (join (join (join (join (join g153 (join g154 g155)) (join g156 (join g157 g158))) (join (join g159 (join g160 g161)) (join g162 (join g163 g164)))) (join (join (join g165 (join g166 g167)) (join g168 (join g169 g170))) (join (join g171 (join g172 g173)) (join (join g174 g175) (join g176 g177))))) (join (join (join (join g178 (join g179 g180)) (join g181 (join g182 g183))) (join (join g184 (join g185 g186)) (join (join g187 g188) (join g189 g190)))) (join (join (join g191 (join g192 g193)) (join g194 (join g195 g196))) (join (join g197 (join g198 g199)) (join (join g200 g201) (join g202 g203))))))))
end DivisorBlock

theorem OMA.solution : OMA.R_oeis_a141406_R2_H1_R1.H1 := by
  intro k l u _ _
  exact DivisorBlock.allRoots k l u
