import OMAReductions.R_oeis_a141406_R2_H1_R1
open OMA.S_oeis_a141406
namespace Smooth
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


def Rank (p D U : ℕ) := ∀ x : ℕ, 0 < x → rough p x.primeFactors → tau x ^ 7 * D ≤ x ^ 2 * U

lemma topRank : Rank 47 1 1 := by
  intro x hx hr
  rw [mul_one,mul_one]
  have point (p e : ℕ) (hp : 47 ≤ p) : (2*e+1)^7 ≤ (p^e)^2 := by
    induction e with
    | zero => simp
    | succ e ih =>
      calc
        _ ≤ (3*(2*e+1))^7 := Nat.pow_le_pow_left (by omega) _
        _ ≤ p^2*(p^e)^2 := by
          rw [mul_pow]
          exact Nat.mul_le_mul ((by decide : 3^7 ≤ 47^2).trans (Nat.pow_le_pow_left hp 2)) ih
        _ = _ := by rw [pow_succ' p e,mul_pow]
  have eq : tau x = ∏ p ∈ x.primeFactors, (2*x.factorization p+1) := by
    unfold tau
    rw [Nat.card_divisors (mul_ne_zero hx.ne' hx.ne'),Nat.primeFactors_mul hx.ne' hx.ne',union_idempotent]
    simp only [Nat.factorization_mul hx.ne' hx.ne',Finsupp.add_apply,two_mul]
  rw [eq,← prod_pow]
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hx.ne',← prod_pow]
  exact prod_le_prod' fun p h => point _ _ (hr p h).2

-- Adapted from Near.stepUp in the higher-range proof of A141406.
lemma slope (p r e : ℕ) (ht : (2*r+3)^7 ≤ p^2*(2*r+1)^7)
    (small : ∀ i : Fin r, (2*i.val+1)^7*(p^r)^2 ≤ (p^i.val)^2*(2*r+1)^7) :
    (2*e+1)^7*(p^r)^2 ≤ (p^e)^2*(2*r+1)^7 := by
  by_cases h : r ≤ e
  · induction e, h using Nat.le_induction with
    | base => exact le_of_eq (mul_comm ..)
    | succ i hi ih =>
      have rel : (2*(i+1)+1)*(2*r+1) ≤ (2*r+3)*(2*i+1) := by nlinarith
      have step : (2*(i+1)+1)^7 ≤ p^2*(2*i+1)^7 := by
        apply Nat.le_of_mul_le_mul_right _ (show 0<(2*r+1)^7 by positivity)
        rw [← mul_pow]
        apply (Nat.pow_le_pow_left rel 7).trans
        rw [mul_pow]
        exact (Nat.mul_le_mul_right _ ht).trans_eq (by ring)
      refine (Nat.mul_le_mul_right _ step).trans ?_
      rw [mul_assoc, pow_succ' p i,mul_pow, mul_assoc]
      exact Nat.mul_le_mul_left _ ih
  exact small ⟨e,lt_of_not_ge h⟩

lemma down {p q D U : ℕ} (r : ℕ) (hp : p.Prime)
    (gap : ∀ i : Fin q, Nat.Prime i.val → p < i.val → False)
    (ht : (2*r+3)^7 ≤ p^2*(2*r+1)^7)
    (small : ∀ i : Fin r, (2*i.val+1)^7*(p^r)^2 ≤ (p^i.val)^2*(2*r+1)^7)
    (next : Rank q D U) : Rank p ((p^r)^2*D) ((2*r+1)^7*U) := by
  intro x hx hr
  let e := x.factorization p
  let y := x / p^e
  have eq : p^e*y=x := Nat.mul_div_cancel' (Nat.ordProj_dvd x p)
  have hy : 0 < y := Nat.pos_of_mul_pos_left (eq.symm ▸ hx)
  have ry : rough q y.primeFactors := by
    intro i h
    obtain ⟨pi,di,_⟩ := Nat.mem_primeFactors.mp h
    have dx : i ∣ x := by rw [← eq]; exact dvd_mul_of_dvd_right di _
    have le := (hr i (Nat.mem_primeFactors.mpr ⟨pi,dx,hx.ne'⟩)).2
    have ne : p ≠ i := by intro he; subst i; exact Nat.not_dvd_ordCompl hp hx.ne' di
    exact ⟨pi,Classical.byContradiction fun h' => gap ⟨i,lt_of_not_ge h'⟩ pi (lt_of_le_of_ne le ne)⟩
  have t : tau x ≤ (2*e+1)*tau y :=
    (congrArg tau eq.symm).le.trans ((tau_mul _ _).trans_eq (by rw [tau_power hp]))
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left t 7)).trans ?_
  rw [mul_pow,mul_mul_mul_comm]
  refine (Nat.mul_le_mul (slope _ _ _ ht small) (next y hy ry)).trans_eq ?_
  rw [mul_mul_mul_comm,← mul_pow,eq]
theorem ra43 : Rank 43 1849 2187 :=
  down (p:=43) (q:=47) (D:=1) (U:=1) 1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) topRank
theorem ra41 : Rank 41 3108169 4782969 :=
  down (p:=41) (q:=43) (D:=1849) (U:=2187) 1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ra43
theorem ra37 : Rank 37 4255083361 10460353203 :=
  down (p:=37) (q:=41) (D:=3108169) (U:=4782969) 1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ra41
theorem ra31 : Rank 31 4089135109921 22876792454961 :=
  down (p:=31) (q:=37) (D:=4255083361) (U:=10460353203) 1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ra37
theorem ra29 : Rank 29 3438962627443561 50031545098999707 :=
  down (p:=29) (q:=31) (D:=4089135109921) (U:=22876792454961) 1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ra31
theorem ra23 : Rank 23 1819211229917643769 109418989131512359209 :=
  down (p:=23) (q:=29) (D:=3438962627443561) (U:=50031545098999707) 1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ra29
theorem ra19 : Rank 19 656735254000269400609 239299329230617529590083 :=
  down (p:=19) (q:=23) (D:=1819211229917643769) (U:=109418989131512359209) 1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ra23
theorem ra17 : Rank 17 189796488406077856776001 523347633027360537213511521 :=
  down (p:=17) (q:=19) (D:=656735254000269400609) (U:=239299329230617529590083) 1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ra19
theorem ra13 : Rank 13 32075606540627157795144169 1144561273430837494885949696427 :=
  down (p:=13) (q:=17) (D:=189796488406077856776001) (U:=523347633027360537213511521) 1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ra17
theorem ra11 : Rank 11 3881148391415886093212444449 2503155504993241601315571986085849 :=
  down (p:=11) (q:=13) (D:=32075606540627157795144169) (U:=1144561273430837494885949696427) 1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ra13
theorem ra7 : Rank 7 190176271179378418567409778001 5474401089420219382077155933569751763 :=
  down (p:=7) (q:=11) (D:=3881148391415886093212444449) (U:=2503155504993241601315571986085849) 1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ra11
theorem ra5 : Rank 5 118860169487111511604631111250625 427687585110954639224777807310136856484375 :=
  down (p:=5) (q:=7) (D:=190176271179378418567409778001) (U:=5474401089420219382077155933569751763) 2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ra7
theorem ra3 : Rank 3 86649063556104291959776080101705625 352219116905030916451091189765612037199711640625 :=
  down (p:=3) (q:=5) (D:=118860169487111511604631111250625) (U:=427687585110954639224777807310136856484375) 3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ra5
theorem ra2 : Rank 2 88728641081450794966810706024146560000 6863754160597328229169127151555931688569141891549921875 :=
  down (p:=2) (q:=3) (D:=86649063556104291959776080101705625) (U:=352219116905030916451091189765612037199711640625) 5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ra3

lemma rank_bound {p D U x m C : ℕ} (r : Rank p D U) (hx : 0 < x)
    (hr : rough p x.primeFactors) (hm : x ≤ m)
    (h : Nat.blt (m^2*U) ((C+1)^7*D) = true) : tau x ≤ C := by
  by_contra! bad
  exact (Nat.blt_eq.mp h).not_ge ((Nat.mul_le_mul_right D (Nat.pow_le_pow_left bad 7)).trans
    ((r x hx hr).trans (Nat.mul_le_mul_right U (Nat.pow_le_pow_left hm 2))))

def rapid (p m C : ℕ) : Bool :=
  if p = 2 then Nat.blt (m^2*6863754160597328229169127151555931688569141891549921875) ((C+1)^7*88728641081450794966810706024146560000) else
  if p = 3 then Nat.blt (m^2*352219116905030916451091189765612037199711640625) ((C+1)^7*86649063556104291959776080101705625) else
  if p = 5 then Nat.blt (m^2*427687585110954639224777807310136856484375) ((C+1)^7*118860169487111511604631111250625) else
  if p = 7 then Nat.blt (m^2*5474401089420219382077155933569751763) ((C+1)^7*190176271179378418567409778001) else
  if p = 11 then Nat.blt (m^2*2503155504993241601315571986085849) ((C+1)^7*3881148391415886093212444449) else
  if p = 13 then Nat.blt (m^2*1144561273430837494885949696427) ((C+1)^7*32075606540627157795144169) else
  if p = 17 then Nat.blt (m^2*523347633027360537213511521) ((C+1)^7*189796488406077856776001) else
  if p = 19 then Nat.blt (m^2*239299329230617529590083) ((C+1)^7*656735254000269400609) else
  if p = 23 then Nat.blt (m^2*109418989131512359209) ((C+1)^7*1819211229917643769) else
  if p = 29 then Nat.blt (m^2*50031545098999707) ((C+1)^7*3438962627443561) else
  if p = 31 then Nat.blt (m^2*22876792454961) ((C+1)^7*4089135109921) else
  if p = 37 then Nat.blt (m^2*10460353203) ((C+1)^7*4255083361) else
  if p = 41 then Nat.blt (m^2*4782969) ((C+1)^7*3108169) else
  if p = 43 then Nat.blt (m^2*2187) ((C+1)^7*1849) else
  false

set_option maxHeartbeats 2000000 in
lemma rapid_ok {p m C x : ℕ} (hx : 0 < x) (hr : rough p x.primeFactors)
    (hm : x ≤ m) (h : rapid p m C = true) : tau x ≤ C := by
  unfold rapid at h
  by_cases eq2 : p = 2
  · rw [if_pos eq2] at h; subst p; exact rank_bound ra2 hx hr hm h
  rw [if_neg eq2] at h
  by_cases eq3 : p = 3
  · rw [if_pos eq3] at h; subst p; exact rank_bound ra3 hx hr hm h
  rw [if_neg eq3] at h
  by_cases eq5 : p = 5
  · rw [if_pos eq5] at h; subst p; exact rank_bound ra5 hx hr hm h
  rw [if_neg eq5] at h
  by_cases eq7 : p = 7
  · rw [if_pos eq7] at h; subst p; exact rank_bound ra7 hx hr hm h
  rw [if_neg eq7] at h
  by_cases eq11 : p = 11
  · rw [if_pos eq11] at h; subst p; exact rank_bound ra11 hx hr hm h
  rw [if_neg eq11] at h
  by_cases eq13 : p = 13
  · rw [if_pos eq13] at h; subst p; exact rank_bound ra13 hx hr hm h
  rw [if_neg eq13] at h
  by_cases eq17 : p = 17
  · rw [if_pos eq17] at h; subst p; exact rank_bound ra17 hx hr hm h
  rw [if_neg eq17] at h
  by_cases eq19 : p = 19
  · rw [if_pos eq19] at h; subst p; exact rank_bound ra19 hx hr hm h
  rw [if_neg eq19] at h
  by_cases eq23 : p = 23
  · rw [if_pos eq23] at h; subst p; exact rank_bound ra23 hx hr hm h
  rw [if_neg eq23] at h
  by_cases eq29 : p = 29
  · rw [if_pos eq29] at h; subst p; exact rank_bound ra29 hx hr hm h
  rw [if_neg eq29] at h
  by_cases eq31 : p = 31
  · rw [if_pos eq31] at h; subst p; exact rank_bound ra31 hx hr hm h
  rw [if_neg eq31] at h
  by_cases eq37 : p = 37
  · rw [if_pos eq37] at h; subst p; exact rank_bound ra37 hx hr hm h
  rw [if_neg eq37] at h
  by_cases eq41 : p = 41
  · rw [if_pos eq41] at h; subst p; exact rank_bound ra41 hx hr hm h
  rw [if_neg eq41] at h
  by_cases eq43 : p = 43
  · rw [if_pos eq43] at h; subst p; exact rank_bound ra43 hx hr hm h
  rw [if_neg eq43] at h
  contradiction

def unitB : Block := make 1 1 1 [1] (by decide) (by decide) (by simp [tau]) (by decide) (by decide +kernel)

inductive Tree where
  | done (r : Block)
  | fork (cs : List Tree)

def basic := Tree.done unitB

def exceptional (_a : ℕ) := false

def leaf (lo hi S a t : ℕ) (ps : List ℕ) (r : Block) :=
  let u := r.M*t
  a % r.b == 0 && Nat.gcd r.b (a/r.b) == 1 &&
    (Nat.blt a lo || exceptional a || Nat.ble (u+r.D) (r.D*(2*(S/a)))) &&
    (rapid (ps.headD 0) (hi/a) ((r.D*(2*(S/hi))-r.D)/u) || tails (ps.headD 0) ((r.D*(2*(S/hi))-r.D)/u) ps (hi/a) 0)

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

lemma special (a : ℕ) (h : exceptional a = true) : Smooth.Goal a := by simp [exceptional] at h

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
  have upper : tau x ≤ (r.D*(2*(S/hi))-r.D)/(r.M*t) := by
    rcases tail with ht'|ht'
    · exact rapid_ok hx hr rem ht'
    · exact roughBound x p (hi/a) _ ps hx one rem ((Nat.div_le_self _ _).trans_lt small) hc hr ht' 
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


end DivisorBlock
namespace Packed
open Finset OMA.S_oeis_a141406

def R : ℕ := 2^128

def Rep (n V : ℕ) := ∃ (ι : Type) (s : Finset ι) (d w : ι → ℕ),
  Set.InjOn d ↑s ∧ (∀ i ∈ s, d i ∣ n ∧ d i ^ 64 ≤ 2 ^ w i) ∧
  V = ∑ i ∈ s, d i * R ^ w i

def geom (p j : ℕ) : ℕ → ℕ
  | 0 => 1
  | e+1 => 1 + ((p * geom p j e) <<< (128*j))

lemma geom_eq (p j e : ℕ) : geom p j e =
    ∑ i ∈ range (e+1), p^i * R^(j*i) := by
  induction e with
  | zero => simp [geom]
  | succ e ih =>
    rw [geom,Nat.shiftLeft_eq,sum_range_succ',ih,add_comm]
    simp only [pow_zero,mul_zero,one_mul]
    rw [mul_sum,sum_mul]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [pow_succ,mul_add,mul_one,pow_add,pow_mul 2 128 j]
    unfold R
    ring

lemma rep_pow (p e j : ℕ) (hp : 2 ≤ p) (h : p^64 ≤ 2^j) : Rep (p^e) (geom p j e) := by
  refine ⟨ℕ,range (e+1),fun i => p^i,fun i => j*i, (Nat.pow_right_injective hp).injOn,?_,geom_eq _ _ _⟩
  intro i hi
  refine ⟨pow_dvd_pow _ (Nat.le_of_lt_succ (mem_range.mp hi)),?_⟩
  rw [← pow_mul,mul_comm i,pow_mul,pow_mul]
  exact Nat.pow_le_pow_left h _

lemma rep_mul {a b U V : ℕ} (ha : 0 < a) (cop : a.Coprime b) (x : Rep a U) (y : Rep b V) :
    Rep (a*b) (U*V) := by
  obtain ⟨ι,s,d,w,inj,h,rfl⟩ := x
  obtain ⟨κ,t,f,v,inj',g,rfl⟩ := y
  refine ⟨ι × κ,s ×ˢ t,fun z => d z.1 * f z.2,fun z => w z.1 + v z.2,?_,?_,?_⟩
  · rintro ⟨i,k⟩ hi ⟨j,l⟩ hj he
    obtain ⟨si,tk⟩ := mem_product.mp hi
    obtain ⟨sj,tl⟩ := mem_product.mp hj
    have gcd (i k) (si : i ∈ s) (tk : k ∈ t) : (d i * f k).gcd a = d i :=
      ((cop.symm.coprime_dvd_left (g k tk).1).gcd_mul_right_cancel (d i)).trans
        (Nat.gcd_eq_left (h i si).1)
    change d i * f k = d j * f l at he
    have ij : i = j := inj si sj (by rw [← gcd i k si tk,he,gcd j l sj tl])
    subst j
    exact Prod.ext rfl (inj' tk tl (Nat.mul_left_cancel (Nat.pos_of_dvd_of_pos (h i si).1 ha) he))
  · rintro ⟨i,k⟩ hi
    obtain ⟨si,tk⟩ := mem_product.mp hi
    refine ⟨Nat.mul_dvd_mul (h i si).1 (g k tk).1,?_⟩
    rw [mul_pow,pow_add]
    exact Nat.mul_le_mul (h i si).2 (g k tk).2
  · rw [sum_product,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    dsimp only
    rw [pow_add]
    ring

def decode (V L : ℕ) := (V % (1 <<< (128*(L+1)))) % (R-1)

lemma add_mod {m b : ℕ} (a : ℕ) (h : m ∣ b) : (a+b)%m=a%m := by
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd h, add_zero, Nat.mod_mod]

lemma lower {n V L : ℕ} (hn : 0 < n) (h : Rep n V) (cut : 2^(2*L) < n^64) :
    decode V L ≤ S1 n := by
  classical
  obtain ⟨ι,s,d,w,inj,g,rfl⟩ := h
  let t := s.filter (fun i => w i ≤ L)
  let F := ∑ i ∈ t, d i * R ^ w i
  let U := ∑ i ∈ t, d i
  have sub : t.image d ⊆ n.divisors.filter (fun a => a*a<n) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨si,le⟩ := mem_filter.mp hi
    obtain ⟨di,wi⟩ := g i si
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨di,hn.ne'⟩,?_⟩
    have l := wi.trans (Nat.pow_le_pow_right (by decide : 0 < 2) le)
    rw [two_mul,pow_add] at cut
    by_contra! bad
    have u := Nat.pow_le_pow_left bad 64
    rw [mul_pow] at u
    exact cut.not_ge (u.trans (Nat.mul_le_mul l l))
  have bound : U ≤ S1 n := by
    have hle := sum_le_sum_of_subset sub (f:=fun d => d)
    rw [sum_image (inj.mono (show (t : Set ι) ⊆ ↑s from filter_subset _ _))] at hle
    exact hle
  have congr : (∑ i ∈ s, d i * R ^ w i) % R^(L+1) = F % R^(L+1) := by
    have dv : R^(L+1) ∣ ∑ i ∈ s.filter (fun i => ¬ w i ≤ L), d i * R^w i := by
      exact dvd_sum fun i hi => dvd_mul_of_dvd_right (pow_dvd_pow _ (lt_of_not_ge (mem_filter.mp hi).2)) _
    rw [← sum_filter_add_sum_filter_not s (fun i => w i ≤ L)]
    exact add_mod _ dv
  have dif : R-1 ∣ F-U := by
    have le (i : ι) : d i ≤ d i * R^w i := Nat.le_mul_of_pos_right _ (pow_pos (by decide : 0<R) _)
    unfold F U
    rw [← sum_tsub_distrib _ (fun i _ => le i)]
    refine dvd_sum fun i _ => ?_
    rw [show ∀ a b : ℕ, a*b-a = a*(b-1) from fun a b => by rw [Nat.mul_sub,mul_one]]
    exact dvd_mul_of_dvd_right (Nat.sub_one_dvd_pow_sub_one _ _) _
  have uf : U ≤ F := sum_le_sum fun _ _ => Nat.le_mul_of_pos_right _ (pow_pos (by decide : 0<R) _)
  let q := F/R^(L+1)
  have qu : q ≤ U := by
    have lim : F ≤ U*R^(L+1) := by
      unfold F U
      rw [sum_mul]
      exact sum_le_sum fun i hi => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<R)
        ((mem_filter.mp hi).2.trans (Nat.le_succ _)))
    exact (Nat.div_le_div_right lim).trans_eq (Nat.mul_div_cancel _ (pow_pos (by decide : 0<R) _))
  have d1 : R-1 ∣ q*R^(L+1)-q := by
    rw [show ∀ a b : ℕ, a*b-a = a*(b-1) from fun a b => by rw [Nat.mul_sub,mul_one]]
    exact dvd_mul_of_dvd_right (Nat.sub_one_dvd_pow_sub_one _ _) _
  have eq : F%R^(L+1) + (q*R^(L+1)-q) = U-q + (F-U) := by
    have he : q*R^(L+1)+F%R^(L+1)=F := by unfold q; rw [mul_comm,Nat.div_add_mod]
    have l : q ≤ q*R^(L+1) := Nat.le_mul_of_pos_right _ (pow_pos (by decide : 0<R) _)
    omega
  unfold decode
  rw [Nat.shiftLeft_eq,one_mul,pow_mul 2 128 (L+1),show 2^128=R by rfl,congr,
    ← add_mod _ d1,eq,add_mod _ dif]
  exact (Nat.mod_le _ _).trans ((Nat.sub_le _ _).trans bound)

def build (p j U : ℕ) : ℕ → ℕ
  | 0 => U
  | e+1 => U + ((p * build p j U e) <<< (128*j))

lemma build_eq (p j U e : ℕ) : build p j U e = geom p j e * U := by
  induction e with
  | zero => simp [build,geom]
  | succ e ih => rw [build,geom,ih,Nat.shiftLeft_eq,Nat.shiftLeft_eq]; ring

abbrev Factors := List (ℕ × ℕ × ℕ)

def val : Factors → ℕ
  | [] => 1
  | (p,e,_)::xs => p^e * val xs

def pack : Factors → ℕ
  | [] => 1
  | (p,e,j)::xs => build p j (pack xs) e

def test : Factors → Bool
  | [] => true
  | (p,e,j)::xs =>
    Nat.ble 2 p && Nat.ble (p^64) (2^j) && Nat.gcd (p^e) (val xs) == 1 && test xs

lemma rep_pack (fs : Factors) (ht : test fs = true) : Rep (val fs) (pack fs) := by
  induction fs with
  | nil =>
    exact ⟨ℕ,{1},id,fun _ => 0,Set.injOn_id _,by simp [val],by simp [pack]⟩
  | cons a xs ih =>
    obtain ⟨p,e,j⟩ := a
    rw [test,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq,beq_iff_eq] at ht
    rw [val,pack,build_eq]
    exact rep_mul (pow_pos (by omega : 0 < p) _) (Nat.coprime_iff_gcd_eq_one.mpr ht.1.2)
      (rep_pow p e j ht.1.1.1 ht.1.1.2) (ih ht.2)

lemma certify (fs : Factors) (L S : ℕ) (hp : 0 < val fs) (test' : test fs = true)
    (cut : 2^(2*L) < val fs ^ 64) (low : S ≤ decode (pack fs) L) :
    S ≤ S1 (val fs) :=
  low.trans (lower hp (rep_pack fs test') cut)

end Packed

namespace DivisorBlock
lemma viaPack (lo hi S L : ℕ) (fs : Packed.Factors) (ps : List ℕ) (c : Tree)
    (p : 0 < Packed.val fs) (t : Packed.test fs = true) (cut : 2^(2*L) < Packed.val fs ^ 64)
    (low : S ≤ Packed.decode (Packed.pack fs) L)
    (hlt : Packed.val fs < lo*lo) (hs : hi ≤ S) (small : hi < 2^90)
    (hc : chain (2::ps)) (h : walk lo hi S (2::ps) 1 1 c = true) : Cover lo (hi+1) :=
  interval lo hi S (Packed.val fs) ps c p hlt (Packed.certify fs L S p t cut low) hs small hc h

def z := basic
def f := Tree.fork
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b0 := Tree.done (make 6 156 324 [36,18,12,9,6,4,3,2,1] (by decide) (by decide +kernel) (by
    change tau (2^1*3^1) = 9
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^1) (3^1)),(tau_power (by decide : Nat.Prime 2) 1),(tau_power (by decide : Nat.Prime 3) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b1 := Tree.done (make 9 153 405 [81,27,9,3,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 3) 2)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b2 := Tree.done (make 27 1431 5103 [729,243,81,27,9,3,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 3) 3)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b3 := Tree.done (make 81 13041 59049 [6561,2187,729,243,81,27,9,3,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 3) 4)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b4 := Tree.done (make 243 117855 649539 [59049,19683,6561,2187,729,243,81,27,9,3,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 3) 5)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b5 := Tree.done (make 2 8 12 [4,2,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 2) 1)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b6 := Tree.done (make 4 40 80 [16,8,4,2,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 2) 2)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b7 := Tree.done (make 15 765 2025 [225,75,45,25,15,9,5,3,1] (by decide) (by decide +kernel) (by
    change tau (3^1*5^1) = 9
    rw [tau_cop (by decide +kernel : Nat.Coprime (3^1) (5^1)),(tau_power (by decide : Nat.Prime 3) 1),(tau_power (by decide : Nat.Prime 5) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b8 := Tree.done (make 25 925 3125 [625,125,25,5,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 5) 2)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b9 := Tree.done (make 3 15 27 [9,3,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 3) 1)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b10 := Tree.done (make 729 1062153 6908733 [531441,177147,59049,19683,6561,2187,729,243,81,27,9,3,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 3) 6)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b11 := Tree.done (make 8 176 448 [64,32,16,8,4,2,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 2) 3)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b12 := Tree.done (make 5 35 75 [25,5,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 5) 1)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b13 := Tree.done (make 49 3185 12005 [2401,343,49,7,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 7) 2)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b14 := Tree.done (make 16 736 2304 [256,128,64,32,16,8,4,2,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 2) 4)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b15 := Tree.done (make 432 2834398 11757312 [186624,93312,62208,46656,31104,23328,20736,15552,11664,10368,7776,6912,5832,5184,3888,3456,2916,2592,2304,1944,1728,1458,1296,1152,972,864,768,729,648,576,486,432,384,324,288,256,243,216,192,162,144,128,108,96,81,72,64,54,48,36,32,27,24,18,16,12,9,8,6,4,3,2,1] (by decide) (by decide +kernel) (by
    change tau (2^4*3^3) = 63
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^4) (3^3)),(tau_power (by decide : Nat.Prime 2) 4),(tau_power (by decide : Nat.Prime 3) 3)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b16 := Tree.done (make 32 3008 11264 [1024,512,256,128,64,32,16,8,4,2,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 2) 5)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b17 := Tree.done (make 64 12160 53248 [4096,2048,1024,512,256,128,64,32,16,8,4,2,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 2) 6)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b18 := Tree.done (make 128 48896 245760 [16384,8192,4096,2048,1024,512,256,128,64,32,16,8,4,2,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 2) 7)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b19 := Tree.done (make 256 196096 1114112 [65536,32768,16384,8192,4096,2048,1024,512,256,128,64,32,16,8,4,2,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 2) 8)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b20 := Tree.done (make 512 785408 4980736 [262144,131072,65536,32768,16384,8192,4096,2048,1024,512,256,128,64,32,16,8,4,2,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 2) 9)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b21 := Tree.done (make 1024 3143680 22020096 [1048576,524288,262144,131072,65536,32768,16384,8192,4096,2048,1024,512,256,128,64,32,16,8,4,2,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 2) 10)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b22 := Tree.done (make 2048 12578816 96468992 [4194304,2097152,1048576,524288,262144,131072,65536,32768,16384,8192,4096,2048,1024,512,256,128,64,32,16,8,4,2,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 2) 11)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b23 := Tree.done (make 4096 50323456 419430400 [16777216,8388608,4194304,2097152,1048576,524288,262144,131072,65536,32768,16384,8192,4096,2048,1024,512,256,128,64,32,16,8,4,2,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 2) 12)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b24 := Tree.done (make 8192 201310208 1811939328 [67108864,33554432,16777216,8388608,4194304,2097152,1048576,524288,262144,131072,65536,32768,16384,8192,4096,2048,1024,512,256,128,64,32,16,8,4,2,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 2) 13)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b25 := Tree.done (make 16384 805273600 7784628224 [268435456,134217728,67108864,33554432,16777216,8388608,4194304,2097152,1048576,524288,262144,131072,65536,32768,16384,8192,4096,2048,1024,512,256,128,64,32,16,8,4,2,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 2) 14)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b26 := Tree.done (make 32768 3221159936 33285996544 [1073741824,536870912,268435456,134217728,67108864,33554432,16777216,8388608,4194304,2097152,1048576,524288,262144,131072,65536,32768,16384,8192,4096,2048,1024,512,256,128,64,32,16,8,4,2,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 2) 15)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b27 := Tree.done (make 65536 12884770816 141733920768 [4294967296,2147483648,1073741824,536870912,268435456,134217728,67108864,33554432,16777216,8388608,4194304,2097152,1048576,524288,262144,131072,65536,32768,16384,8192,4096,2048,1024,512,256,128,64,32,16,8,4,2,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 2) 16)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b28 := Tree.done (make 131072 51539345408 601295421440 [17179869184,8589934592,4294967296,2147483648,1073741824,536870912,268435456,134217728,67108864,33554432,16777216,8388608,4194304,2097152,1048576,524288,262144,131072,65536,32768,16384,8192,4096,2048,1024,512,256,128,64,32,16,8,4,2,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 2) 17)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b29 := Tree.done (make 262144 206157905920 2542620639232 [68719476736,34359738368,17179869184,8589934592,4294967296,2147483648,1073741824,536870912,268435456,134217728,67108864,33554432,16777216,8388608,4194304,2097152,1048576,524288,262144,131072,65536,32768,16384,8192,4096,2048,1024,512,256,128,64,32,16,8,4,2,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 2) 18)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b30 := Tree.done (make 21 1349 3969 [441,147,63,49,21,9,7,3,1] (by decide) (by decide +kernel) (by
    change tau (3^1*7^1) = 9
    rw [tau_cop (by decide +kernel : Nat.Coprime (3^1) (7^1)),(tau_power (by decide : Nat.Prime 3) 1),(tau_power (by decide : Nat.Prime 7) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b31 := Tree.done (make 125 23375 109375 [15625,3125,625,125,25,5,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 5) 3)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b32 := Tree.done (make 225 309705 1265625 [50625,16875,10125,5625,3375,2025,1875,1125,675,625,405,375,225,135,125,81,75,45,27,25,15,9,5,3,1] (by decide) (by decide +kernel) (by
    change tau (3^2*5^2) = 25
    rw [tau_cop (by decide +kernel : Nat.Coprime (3^2) (5^2)),(tau_power (by decide : Nat.Prime 3) 2),(tau_power (by decide : Nat.Prime 5) 2)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b33 := Tree.done (make 864 13207212 57480192 [746496,373248,248832,186624,124416,93312,82944,62208,46656,41472,31104,27648,23328,20736,15552,13824,11664,10368,9216,7776,6912,5832,5184,4608,3888,3456,3072,2916,2592,2304,1944,1728,1536,1458,1296,1152,1024,972,864,768,729,648,576,512,486,432,384,324,288,256,243,216,192,162,144,128,108,96,81,72,64,54,48,36,32,27,24,18,16,12,9,8,6,4,3,2,1] (by decide) (by decide +kernel) (by
    change tau (2^5*3^3) = 77
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^5) (3^3)),(tau_power (by decide : Nat.Prime 2) 5),(tau_power (by decide : Nat.Prime 3) 3)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b34 := Tree.done (make 12 936 2160 [144,72,48,36,24,18,16,12,9,8,6,4,3,2,1] (by decide) (by decide +kernel) (by
    change tau (2^2*3^1) = 15
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^2) (3^1)),(tau_power (by decide : Nat.Prime 2) 2),(tau_power (by decide : Nat.Prime 3) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b35 := Tree.done (make 72 57600 181440 [5184,2592,1728,1296,864,648,576,432,324,288,216,192,162,144,108,96,81,72,64,54,48,36,32,27,24,18,16,12,9,8,6,4,3,2,1] (by decide) (by decide +kernel) (by
    change tau (2^3*3^2) = 35
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^3) (3^2)),(tau_power (by decide : Nat.Prime 2) 3),(tau_power (by decide : Nat.Prime 3) 2)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b36 := Tree.done (make 63 18711 59535 [3969,1323,567,441,189,147,81,63,49,27,21,9,7,3,1] (by decide) (by decide +kernel) (by
    change tau (3^2*7^1) = 15
    rw [tau_cop (by decide +kernel : Nat.Coprime (3^2) (7^1)),(tau_power (by decide : Nat.Prime 3) 2),(tau_power (by decide : Nat.Prime 7) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b37 := Tree.done (make 36 10722 32400 [1296,648,432,324,216,162,144,108,81,72,54,48,36,27,24,18,16,12,9,8,6,4,3,2,1] (by decide) (by decide +kernel) (by
    change tau (2^2*3^2) = 25
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^2) (3^2)),(tau_power (by decide : Nat.Prime 2) 2),(tau_power (by decide : Nat.Prime 3) 2)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b38 := Tree.done (make 24 4382 12096 [576,288,192,144,96,72,64,48,36,32,24,18,16,12,9,8,6,4,3,2,1] (by decide) (by decide +kernel) (by
    change tau (2^3*3^1) = 21
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^3) (3^1)),(tau_power (by decide : Nat.Prime 2) 3),(tau_power (by decide : Nat.Prime 3) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b39 := Tree.done (make 144 265248 933120 [20736,10368,6912,5184,3456,2592,2304,1728,1296,1152,864,768,648,576,432,384,324,288,256,216,192,162,144,128,108,96,81,72,64,54,48,36,32,27,24,18,16,12,9,8,6,4,3,2,1] (by decide) (by decide +kernel) (by
    change tau (2^4*3^2) = 45
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^4) (3^2)),(tau_power (by decide : Nat.Prime 2) 4),(tau_power (by decide : Nat.Prime 3) 2)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b40 := Tree.done (make 33 3003 9801 [1089,363,121,99,33,11,9,3,1] (by decide) (by decide +kernel) (by
    change tau (3^1*11^1) = 9
    rw [tau_cop (by decide +kernel : Nat.Coprime (3^1) (11^1)),(tau_power (by decide : Nat.Prime 3) 1),(tau_power (by decide : Nat.Prime 11) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b41 := Tree.done (make 216 573264 2286144 [46656,23328,15552,11664,7776,5832,5184,3888,2916,2592,1944,1728,1458,1296,972,864,729,648,576,486,432,324,288,243,216,192,162,144,108,96,81,72,64,54,48,36,32,27,24,18,16,12,9,8,6,4,3,2,1] (by decide) (by decide +kernel) (by
    change tau (2^3*3^3) = 49
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^3) (3^3)),(tau_power (by decide : Nat.Prime 2) 3),(tau_power (by decide : Nat.Prime 3) 3)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b42 := Tree.done (make 56 21168 65856 [3136,1568,784,448,392,224,196,112,98,64,56,49,32,28,16,14,8,7,4,2,1] (by decide) (by decide +kernel) (by
    change tau (2^3*7^1) = 21
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^3) (7^1)),(tau_power (by decide : Nat.Prime 2) 3),(tau_power (by decide : Nat.Prime 7) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b43 := Tree.done (make 48 18828 62208 [2304,1152,768,576,384,288,256,192,144,128,96,72,64,48,36,32,24,18,16,12,9,8,6,4,3,2,1] (by decide) (by decide +kernel) (by
    change tau (2^4*3^1) = 27
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^4) (3^1)),(tau_power (by decide : Nat.Prime 2) 4),(tau_power (by decide : Nat.Prime 3) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b44 := Tree.done (make 675 3721275 15946875 [455625,151875,91125,50625,30375,18225,16875,10125,6075,5625,3645,3375,2025,1875,1215,1125,729,675,625,405,375,243,225,135,125,81,75,45,27,25,15,9,5,3,1] (by decide) (by decide +kernel) (by
    change tau (3^3*5^2) = 35
    rw [tau_cop (by decide +kernel : Nat.Coprime (3^3) (5^2)),(tau_power (by decide : Nat.Prime 3) 3),(tau_power (by decide : Nat.Prime 5) 2)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b45 := Tree.done (make 7 63 147 [49,7,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 7) 1)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b46 := Tree.done (make 245 205555 900375 [60025,12005,8575,2401,1715,1225,343,245,175,49,35,25,7,5,1] (by decide) (by decide +kernel) (by
    change tau (5^1*7^2) = 15
    rw [tau_cop (by decide +kernel : Nat.Coprime (5^1) (7^2)),(tau_power (by decide : Nat.Prime 5) 1),(tau_power (by decide : Nat.Prime 7) 2)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b47 := Tree.done (make 625 585625 3515625 [390625,78125,15625,3125,625,125,25,5,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 5) 4)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b48 := Tree.done (make 55 7645 27225 [3025,605,275,121,55,25,11,5,1] (by decide) (by decide +kernel) (by
    change tau (5^1*11^1) = 9
    rw [tau_cop (by decide +kernel : Nat.Coprime (5^1) (11^1)),(tau_power (by decide : Nat.Prime 5) 1),(tau_power (by decide : Nat.Prime 11) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b49 := Tree.done (make 40 11440 33600 [1600,800,400,320,200,160,100,80,64,50,40,32,25,20,16,10,8,5,4,2,1] (by decide) (by decide +kernel) (by
    change tau (2^3*5^1) = 21
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^3) (5^1)),(tau_power (by decide : Nat.Prime 2) 3),(tau_power (by decide : Nat.Prime 5) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b50 := Tree.done (make 45 9885 30375 [2025,675,405,225,135,81,75,45,27,25,15,9,5,3,1] (by decide) (by decide +kernel) (by
    change tau (3^2*5^1) = 15
    rw [tau_cop (by decide +kernel : Nat.Coprime (3^2) (5^1)),(tau_power (by decide : Nat.Prime 3) 2),(tau_power (by decide : Nat.Prime 5) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b51 := Tree.done (make 800 8011720 35200000 [640000,320000,160000,128000,80000,64000,40000,32000,25600,20000,16000,12800,10000,8000,6400,5120,5000,4000,3200,2560,2500,2000,1600,1280,1250,1024,1000,800,640,625,512,500,400,320,256,250,200,160,128,125,100,80,64,50,40,32,25,20,16,10,8,5,4,2,1] (by decide) (by decide +kernel) (by
    change tau (2^5*5^2) = 55
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^5) (5^2)),(tau_power (by decide : Nat.Prime 2) 5),(tau_power (by decide : Nat.Prime 5) 2)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b52 := Tree.done (make 288 1130688 4561920 [82944,41472,27648,20736,13824,10368,9216,6912,5184,4608,3456,3072,2592,2304,1728,1536,1296,1152,1024,864,768,648,576,512,432,384,324,288,256,216,192,162,144,128,108,96,81,72,64,54,48,36,32,27,24,18,16,12,9,8,6,4,3,2,1] (by decide) (by decide +kernel) (by
    change tau (2^5*3^2) = 55
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^5) (3^2)),(tau_power (by decide : Nat.Prime 2) 5),(tau_power (by decide : Nat.Prime 3) 2)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b53 := Tree.done (make 18 1659 4860 [324,162,108,81,54,36,27,18,12,9,6,4,3,2,1] (by decide) (by decide +kernel) (by
    change tau (2^1*3^2) = 15
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^1) (3^2)),(tau_power (by decide : Nat.Prime 2) 1),(tau_power (by decide : Nat.Prime 3) 2)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b54 := Tree.done (make 80 50720 172800 [6400,3200,1600,1280,800,640,400,320,256,200,160,128,100,80,64,50,40,32,25,20,16,10,8,5,4,2,1] (by decide) (by decide +kernel) (by
    change tau (2^4*5^1) = 27
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^4) (5^1)),(tau_power (by decide : Nat.Prime 2) 4),(tau_power (by decide : Nat.Prime 5) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b55 := Tree.done (make 117 54171 205335 [13689,4563,1521,1053,507,351,169,117,81,39,27,13,9,3,1] (by decide) (by decide +kernel) (by
    change tau (3^2*13^1) = 15
    rw [tau_cop (by decide +kernel : Nat.Coprime (3^2) (13^1)),(tau_power (by decide : Nat.Prime 3) 2),(tau_power (by decide : Nat.Prime 13) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b56 := Tree.done (make 524288 824632672256 10720238370816 [274877906944,137438953472,68719476736,34359738368,17179869184,8589934592,4294967296,2147483648,1073741824,536870912,268435456,134217728,67108864,33554432,16777216,8388608,4194304,2097152,1048576,524288,262144,131072,65536,32768,16384,8192,4096,2048,1024,512,256,128,64,32,16,8,4,2,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 2) 19)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b57 := Tree.done (make 88 43648 162624 [7744,3872,1936,968,704,484,352,242,176,121,88,64,44,32,22,16,11,8,4,2,1] (by decide) (by decide +kernel) (by
    change tau (2^3*11^1) = 21
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^3) (11^1)),(tau_power (by decide : Nat.Prime 2) 3),(tau_power (by decide : Nat.Prime 11) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b58 := Tree.done (make 343 156751 823543 [117649,16807,2401,343,49,7,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 7) 3)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b59 := Tree.done (make 153 82323 351135 [23409,7803,2601,1377,867,459,289,153,81,51,27,17,9,3,1] (by decide) (by decide +kernel) (by
    change tau (3^2*17^1) = 15
    rw [tau_cop (by decide +kernel : Nat.Coprime (3^2) (17^1)),(tau_power (by decide : Nat.Prime 3) 2),(tau_power (by decide : Nat.Prime 17) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b60 := Tree.done (make 176 222698 836352 [30976,15488,7744,3872,2816,1936,1408,968,704,484,352,256,242,176,128,121,88,64,44,32,22,16,11,8,4,2,1] (by decide) (by decide +kernel) (by
    change tau (2^4*11^1) = 27
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^4) (11^1)),(tau_power (by decide : Nat.Prime 2) 4),(tau_power (by decide : Nat.Prime 11) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b61 := Tree.done (make 100 62200 250000 [10000,5000,2500,2000,1250,1000,625,500,400,250,200,125,100,80,50,40,25,20,16,10,8,5,4,2,1] (by decide) (by decide +kernel) (by
    change tau (2^2*5^2) = 25
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^2) (5^2)),(tau_power (by decide : Nat.Prime 2) 2),(tau_power (by decide : Nat.Prime 5) 2)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b62 := Tree.done (make 208 300768 1168128 [43264,21632,10816,5408,3328,2704,1664,1352,832,676,416,338,256,208,169,128,104,64,52,32,26,16,13,8,4,2,1] (by decide) (by decide +kernel) (by
    change tau (2^4*13^1) = 27
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^4) (13^1)),(tau_power (by decide : Nat.Prime 2) 4),(tau_power (by decide : Nat.Prime 13) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b63 := Tree.done (make 108 103536 408240 [11664,5832,3888,2916,1944,1458,1296,972,729,648,486,432,324,243,216,162,144,108,81,72,54,48,36,27,24,18,16,12,9,8,6,4,3,2,1] (by decide) (by decide +kernel) (by
    change tau (2^2*3^3) = 35
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^2) (3^3)),(tau_power (by decide : Nat.Prime 2) 2),(tau_power (by decide : Nat.Prime 3) 3)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b64 := Tree.done (make 75 21075 84375 [5625,1875,1125,625,375,225,125,75,45,25,15,9,5,3,1] (by decide) (by decide +kernel) (by
    change tau (3^1*5^2) = 15
    rw [tau_cop (by decide +kernel : Nat.Coprime (3^1) (5^2)),(tau_power (by decide : Nat.Prime 3) 1),(tau_power (by decide : Nat.Prime 5) 2)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b65 := Tree.done (make 121 17545 73205 [14641,1331,121,11,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 11) 2)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b66 := Tree.done (make 400 1700776 7200000 [160000,80000,40000,32000,20000,16000,10000,8000,6400,5000,4000,3200,2500,2000,1600,1280,1250,1000,800,640,625,500,400,320,256,250,200,160,128,125,100,80,64,50,40,32,25,20,16,10,8,5,4,2,1] (by decide) (by decide +kernel) (by
    change tau (2^4*5^2) = 45
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^4) (5^2)),(tau_power (by decide : Nat.Prime 2) 4),(tau_power (by decide : Nat.Prime 5) 2)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b67 := Tree.done (make 2187 9563751 71744535 [4782969,1594323,531441,177147,59049,19683,6561,2187,729,243,81,27,9,3,1] (by decide) (by decide +kernel) ((tau_power (by decide : Nat.Prime 3) 7)) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b68 := Tree.done (make 119 31773 127449 [14161,2023,833,289,119,49,17,7,1] (by decide) (by decide +kernel) (by
    change tau (7^1*17^1) = 9
    rw [tau_cop (by decide +kernel : Nat.Coprime (7^1) (17^1)),(tau_power (by decide : Nat.Prime 7) 1),(tau_power (by decide : Nat.Prime 17) 1)]) (by decide) (by decide +kernel))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
def b69 := Tree.done (make 20 2240 6000 [400,200,100,80,50,40,25,20,16,10,8,5,4,2,1] (by decide) (by decide +kernel) (by
    change tau (2^2*5^1) = 15
    rw [tau_cop (by decide +kernel : Nat.Coprime (2^2) (5^1)),(tau_power (by decide : Nat.Prime 2) 2),(tau_power (by decide : Nat.Prime 5) 1)]) (by decide) (by decide +kernel))
def rest : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73]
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
def weights : List (ℕ × ℕ) := [(2, 64), (3, 102), (5, 149), (7, 180), (11, 222), (13, 237), (17, 262), (19, 272), (23, 290), (29, 311), (31, 318), (37, 334), (41, 343), (43, 348), (47, 356), (53, 367), (59, 377), (61, 380), (67, 389), (71, 394), (73, 397), (79, 404), (83, 409), (89, 415), (97, 423), (101, 427), (103, 428), (107, 432), (109, 434), (113, 437), (127, 448), (131, 451)]
def factors (es : List ℕ) : Packed.Factors := (weights.zip es).map fun z => (z.1.1,z.2,z.1.2)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g0 : Cover 17592186044416 18033683214352 :=
  viaPack 17592186044416 18033683214351 3118582412621644007 2813 (factors [6,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [],f [z,b0,b1,b2,b3,b4,b5],f [b6,f [z,b7,b8,b6,b9,b9],b1,b2,b3,b6,b10,b6,z,b6],f [b11,f [b9,b12,b8,b9,b9,b9],f [b1,f [b12,b12,b13,b12,b12],b8,b1,b1,b1],b2,b3,b11,b11,b11,b11],f [b14,b14,f [b1,b1,b1,b1,b1,b1,b1],b15,b14,b14,b14,b14,z,b14],f [b16,b16,b16,b2,b3,b16,b16,b16,b16],f [b17,b17,b17,b2,b3,b4,b17,b17,b17],b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g1 : Cover 18033683214352 20823503716573 :=
  viaPack 18033683214352 20823503716572 3377053049581413803 2818 (factors [7,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [z,z,z,b2],f [z,f [z,b9,b9,b5],b1,b2,b3,b4,b5,b5,b5],f [b6,f [b9,f [z,b30,b9,b12],b8,b31,b9,b9],b1,b2,b3,b6,b10,b6,z,b6],f [b11,f [b9,b12,b8,b31,b9,b9,b9],f [b1,f [b12,b12,b13,b12,b12],b32,b31,b1,b1,b1],b2,b3,b4,b11,b11,b11],f [b14,b14,f [b1,b14,b1,b1,b14,b1,b1],b15,b14,b14,b14,b14,b14,b14],f [b16,b16,b16,b33,b3,b16,b16,b16,b16],f [b17,b17,b17,b2,b3,b4,b17,b17,b17],b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g2 : Cover 20823503716573 23742447202097 :=
  viaPack 20823503716573 23742447202096 4048281433081444659 2831 (factors [9,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [z,z,z,b2],f [z,f [z,b9,b5,b5],b1,b2,b3,b4,b5,b5],f [b6,f [b9,b7,b8,b31,b9,b9],f [b6,b1,b1,b6,b6],b2,b3,b4,b10,b6,z,b6],f [b11,f [b9,b12,b8,b31,b11,b9],f [b1,f [b12,b12,b13,b12,b12],b8,b1,b1,b1],b2,b3,b11,b11,b11,b11],f [b14,b14,f [b1,b1,b1,b1,b1,b1,b1],b15,b14,b4,b14,b14,b14,b14],f [b16,b16,b16,b33,b3,b16,b16,b16,b16,b16],f [b17,b17,b17,b2,b3,b4,b17,b17,b17],b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g3 : Cover 23742447202097 24113123602857 :=
  viaPack 23742447202097 24113123602856 4651196403944190021 2843 (factors [8,4,2,2,2,2,1,1,1,1,1,1,1,1,1,1]) rest (f [f [],f [z,b0,b1,b2,b3,b4,b5,b5],f [b6,b34,f [b6,b12,b1,b6,b6],b2,b3,b4,b6,b6],f [b11,f [b9,b9,b9,b11,b9,b9],b35,b11,b3,b11,b11,b11,b11],f [b14,b14,f [b1,b1,b32,b1,b1,b1,b1],b2,b14,b14,b14,b14,b14],f [b16,b16,b16,b16,b3,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g4 : Cover 24113123602857 25503479381276 :=
  viaPack 24113123602857 25503479381275 5011319278130738566 2845 (factors [7,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [],f [z,f [z,b5,b5,b5,b5],b1,b2,b3,b4,b5,b5],f [b6,b34,f [b6,b12,b1,b6,b6,b6],b2,b3,b4,b6,b6,b6],f [b11,f [b9,b9,b9,b11,b9,b9],b35,b2,b3,b11,b11,b11,b11],f [b14,b14,f [b1,b1,b32,b1,b1,b1,b1],b2,b14,b14,b14,b14,b14],f [b16,b16,b16,b16,b3,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g5 : Cover 25503479381276 29448881372104 :=
  viaPack 25503479381276 29448881372103 5337148074712698456 2850 (factors [8,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [z,z,b1,b2],f [z,f [z,b5,b5,b5,b5],b1,b2,b3,b4,b5,b5],f [b6,f [b9,b7,b8,b6,b9],f [b6,b1,b1,b6,b6,b6,b6],b2,b3,b4,b6,b6,b6],f [b11,f [b9,b12,b8,b31,b11,b9],f [b1,f [b12,b36,b13,b12,b12],b8,b1,b1,b1],f [b11,b2,b8,b11,b2,b11,b11],b3,b11,b11,b11,b11,b11],f [b14,f [b9,b14,b8,b31,b9],f [b1,b1,b32,b31,b1,b1,b1],b2,b14,b14,b14,b14,b14,b14],f [b16,b16,b16,b33,b3,b16,b16,b16,b16,b16],f [b17,b17,b17,b2,b3,b4,b17,b17,b17],b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g6 : Cover 29448881372104 29532424465830 :=
  viaPack 29448881372104 29532424465829 6245327900980889139 2863 (factors [10,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [],f [z,b0,b1,b2,b3,b4,b5,b5],f [b6,b34,b37,b2,b3,b4,b6,b6,b6],f [b11,b38,b35,b2,b3,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14],f [b16,b16,b1,b16,b3,b16,b16,b16,z,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g7 : Cover 29532424465830 32924850304675 :=
  viaPack 29532424465830 32924850304674 6341987248072881159 2863 (factors [6,5,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [z,z,b1],f [z,f [z,b5,b5,b5,b5],b1,b2,b3,b4,b5,b5],f [b6,b34,f [b6,b12,b1,b31,b6,b6,b6],b2,b3,b4,b6,b6,b6],f [b11,f [b9,f [b9,f [b9,b40,b9],b9,b9,b9],b8,b11,b9,b9],b35,b41,b3,b11,b10,b11,b11,b11],f [b14,f [b9,b14,b8,b9,b9,b9],f [b1,b1,b32,b31,b1,b1,b1],b2,b3,b14,b14,b14,b14],f [b16,b16,b16,b33,b3,b16,b16,b16,b16,b16],f [b17,b17,b17,b2,b3,b4,b17,b17,b17],b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g8 : Cover 32924850304675 34101106430339 :=
  viaPack 32924850304675 34101106430338 7078171032657758057 2873 (factors [8,4,4,2,2,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [z,z,b1],f [b5,b0,b1,b2,b3,b4,b10,b5],f [b6,b34,f [b6,b12,b6,b31,b6,b6],b2,b3,b4,b6,b6,b6],f [b11,f [z,f [z,b42,b9,b9],b8,b11,b9,b9],b35,b41,b3,b11,b11,b11,b11,b11],f [b14,b43,f [b1,f [b12,b12,b13,b12,b12],b32,b31,b1,b1,b1],b2,b3,b14,b14,b14,b14],f [b16,b16,b16,b16,b3,b16,b16,b16,z,b16],f [b17,b17,b17,b2,b3,b4,b17,b17,b17],b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g9 : Cover 34101106430339 41123124850053 :=
  viaPack 34101106430339 41123124850052 7920212952533529695 2877 (factors [8,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [z,z,b1,b2],f [b5,f [z,b5,b8,b9,b5],b1,b2,b3,b4,b10,b5],f [b6,f [b9,b7,b8,b9,b9,z,b9],f [b6,b12,b1,b31,b1,b6,b6],b2,b3,b4,b6,b6,b6],f [b11,f [b9,f [b9,f [b9,b40,b9,b9,b9],b9,b11,b9],b8,b11,b9,b9],b35,f [b11,b11,b44,b2,b11,b11,b11],b3,b11,b10,b11,b11,b11],f [b14,f [b9,b14,b8,b31,b9,b9,b9],f [b1,f [b1,b45,b46,b12,b12],b32,b31,b1,b1,b1],b2,b3,b14,b14,b14,b14,z,b14],f [b16,b16,f [b1,b16,b1,b1,b47,b1,b1],b33,b3,b16,b16,b16,b16,b16],f [b17,b17,b17,b17,b3,b4,b17,b17,b17],b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g10 : Cover 41123124850053 41765155209336 :=
  viaPack 41123124850053 41765155209335 9565385105488189730 2894 (factors [8,5,2,2,2,2,1,1,1,1,1,1,1,1,1,1]) rest (f [f [],f [z,b0,b1,b2,b3,b5,b10,b5],f [b6,f [b9,b12,b9,b9,b9],b37,b2,b3,b4,b6,b6,b6],f [b11,b38,b1,b2,b3,b11,b11,b11,z,b11],f [b14,b43,b39,b2,b3,b14,b14,b14,b14],f [b16,b16,b16,b2,b3,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g11 : Cover 41765155209336 48226247205713 :=
  viaPack 41765155209336 48226247205712 10192413302468748102 2895 (factors [7,5,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [z,z,b1],f [b5,f [z,b5,b8,b9,b5],b1,b2,b3,b4,b10,b5],f [b6,f [b9,b12,b6,b9,b9,z,b9],f [b6,f [b12,f [b12,b48,b12],b12,b12,b12],b8,b31,b6,b6],b2,b3,b4,b6,b6,b6],f [b11,f [b9,b49,b8,b11,b9,b9],f [b1,b50,b8,b1,b1,b1],b41,b3,b4,b11,b11,b11,b11],f [b14,f [b9,b12,b8,b31,b14,b9,b9],b39,b2,b3,b14,b14,b14,b14],f [b16,b16,f [b1,b1,b51,b1,b1,b1,b1],b16,b3,b16,b16,b16,b16,b16],f [b17,b17,b17,b17,b3,b4,b17,b17,b17,b17],b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g12 : Cover 48226247205713 50580114783393 :=
  viaPack 48226247205713 50580114783392 12356057379788701824 2909 (factors [9,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [],f [z,b0,b1,b2,b3,b5,b10,b5],f [b6,f [b9,b12,b9,b9,b6],b37,b2,b3,b4,b6,b6,b6],f [b11,b11,f [b1,b1,b1,b1,b1,b1],b2,b11,b4,b11,b11,b11],f [b14,b14,b14,b15,b3,b14,b14,b14,b14],f [b16,b16,b16,b2,b3,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g13 : Cover 50580114783393 56550287482705 :=
  viaPack 50580114783393 56550287482704 13032986652988595602 2913 (factors [8,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [z,z,b1],f [z,b0,b1,b2,b3,b4,b10,b5],f [b6,f [b9,b12,b9,b9,b6],f [b6,f [b12,f [b12,b48,b12,z,b12],b12,b12,b12],b8,b1,b6,b6],b2,b3,b4,b6,b6,b6],f [b11,b38,f [b1,b1,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11],f [b14,b43,b39,b15,b3,b14,b14,b14,b14],f [b16,b16,b52,b2,b3,b16,b16,b16,b16],f [b17,b17,b17,b17,b3,b4,b17,b17,b17,b17],b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g14 : Cover 56550287482705 59064848931660 :=
  viaPack 56550287482705 59064848931659 14995465219349292562 2923 (factors [6,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [],f [z,b9,b1,b2,b3,b4,b10],f [b6,f [z,b9,b9,b9,b9,b9],b37,b2,b3,b4,b6,b6,b6],f [b11,b11,f [b1,b1,b1,b1,b1,b1,b1],b2,b11,b4,b11,b11,b11],f [b14,b14,b14,b15,b3,b14,b14,b14,b14,b14],f [b16,b16,b16,b2,b3,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g15 : Cover 59064848931660 68202212860677 :=
  viaPack 59064848931660 68202212860676 16110855814318057920 2927 (factors [8,5,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [z,z,b1,z,b3],f [b5,b0,b53,b2,b3,b4,b10,b5,b5],f [b6,f [b9,b12,b9,b9,b6,b9],f [b6,f [b12,b36,b12,b1,b12],b8,b1,b6,b6],b2,b3,b4,b10,b6,b6],f [b11,b38,f [b1,b1,b1,b31,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11],f [b14,f [b9,b54,b8,b31,b14,b9],b14,b15,b3,b14,b14,b14,b14,b14],f [b16,b16,b52,b2,b3,b16,b16,b16,b16],f [b17,b17,b17,b17,b3,b4,b17,b17,b17,b17],b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g16 : Cover 68202212860677 71531084313062 :=
  viaPack 68202212860677 71531084313061 19067418118199830985 2941 (factors [10,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [],f [z,b9,b1,b2,b3,b4,b5,z,b5],f [b6,f [z,b9,b9,b31,b9,b9],b37,b2,b3,b4,b10,b6,b6],f [b11,f [b9,b11,b8,b11,b9],f [b1,b1,b1,b31,b1,b1,b1],b2,b11,b4,b11,b11,b11],f [b14,b14,b14,b15,b14,b14,b14,b14,b14,b14],f [b16,b16,b16,b2,b3,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g17 : Cover 71531084313062 79974183514138 :=
  viaPack 71531084313062 79974183514137 20331892748370060153 2945 (factors [9,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [z,z,z,b2],f [z,b9,b53,b2,b3,b4,b10,z,b5],f [b6,f [z,b9,b8,b31,b9,b9],b37,b2,b3,b4,b10,b6,b6,b6],f [b11,f [b9,b11,b8,b11,b9],f [b1,b1,b1,b31,b1,b1,b1],b2,b3,b4,b11,b11,b11],f [b14,b43,b14,b15,b3,b14,b14,b14,b14,b14],f [b16,b16,b16,b2,b3,b16,b16,b16,b16],f [b17,b17,b17,b2,b3,b4,b17,b17,b17,b17],b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g18 : Cover 79974183514138 87607328657502 :=
  viaPack 79974183514138 87607328657501 24100495510665932023 2955 (factors [7,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [],f [z,b9,b1,b2,b3,b4,b5,z,b5],f [b6,f [z,b9,b8,b31,b9,b9],b37,b2,b3,b6,b10,b6,b6,b6],f [b11,f [b9,b11,b8,b9,b9,z,b9],f [b1,b12,b32,b31,b1,b1,b1],b2,b3,b4,b11,b11,b11],f [b14,b14,f [b1,b14,b8,b1,b1,b1],b15,b14,b14,b14,b14,b14,b14],f [b16,b16,b16,b2,b3,b16,b16,b16,b16],f [b17,b17,b17,b2,b3,b4,b17,b17,b17],b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g19 : Cover 87607328657502 97947971102670 :=
  viaPack 87607328657502 97947971102669 26809872129635804813 2964 (factors [8,5,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [z,z,z,b2],f [z,b9,b1,b2,b3,b4,b5,z,b5],f [b6,f [z,b9,b8,b31,b9,b9],b37,b2,b3,b6,b10,b6,b6,b6],f [b11,f [b9,b11,b8,b9,b9,z,b9],f [b1,f [b12,f [b12,f [b12,b55,b12],b12],b12,b12,b12],b32,b31,b1,b1,b1],b2,b3,b4,b11,b11,b11],f [b14,b14,f [b1,b14,b8,b1,b1,b1],b15,b14,b14,b14,b14,b14,b14],f [b16,b16,b16,b2,b3,b16,b16,b16,b16],f [b17,b17,b17,b2,b3,b4,b17,b17,b17],b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b56])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g20 : Cover 97947971102670 108732096645969 :=
  viaPack 97947971102670 108732096645968 30846200449189373899 2974 (factors [6,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [z,z,z,b2],f [z,f [z,b9,b9,b5],b1,b2,b3,b4,b5,b5],f [b6,f [z,b7,b8,b31,b9,b9],f [b6,b1,b1,b1,b6,b6],b2,b3,b6,b10,b6,z,b6],f [b11,f [b9,b11,b8,b9,b11,z,b9],f [b1,f [b12,f [b12,b57,b12,z,b12],b12,b12,b12],b8,b31,b1,b1],b2,b3,b4,b11,b11,b11],f [b14,b14,f [b1,b1,b1,b1,b1,b1],b15,b14,b4,b14,b14,b14,b14],f [b16,b16,b16,b33,b3,b16,b16,b16,b16],f [b17,b17,b17,b2,b3,b4,b17,b17,b17],b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b56])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g21 : Cover 108732096645969 113100574965409 :=
  viaPack 108732096645969 113100574965408 35031383342054646665 2984 (factors [7,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [z,z,z,b2],f [z,b0,b1,b2,b3,b4,b5,b5],f [b6,f [z,b7,b8,b6,b9],f [b6,b1,b1,b6,b6],b2,b3,b4,b10,b6,z,b6],f [b11,f [b9,b12,b8,b9,b11],f [b1,f [b12,f [b12,b48,b12,z,b12],b12,b12,b12],b8,b1,b1,b1],b2,b3,b11,b11,b11,b11],f [b14,b14,f [b1,b1,b1,b1,b1,b1],b2,b14,b14,b14,b14,b14,b14],f [b16,b16,b16,b2,b3,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g22 : Cover 113100574965409 133169077722805 :=
  viaPack 113100574965409 133169077722804 38103687970055395678 2987 (factors [8,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [z,z,z,b2],f [z,f [z,b9,b9,b5,z,b5],b1,b2,b3,b4,b5,b5],f [b6,f [b9,b7,b8,b31,b9,b9],f [b6,b1,b1,b1,b6,b6,b6],b2,b3,b4,b10,b6,b6,b6],f [b11,f [b9,b11,b8,b9,b11,b9,b9],f [b1,f [b12,f [b12,b57,b12,b12,b12],b12,b58,b12],b8,b31,b1,b1],f [b11,b2,b8,b11,b11,b11],b3,b4,b11,b11,b11],f [b14,b14,f [b1,b1,b1,b31,b1,b1,b1],b15,b14,b4,b14,b14,b14,b14],f [b16,b16,b16,b33,b3,b16,b16,b16,b16,b16],f [b17,b17,b17,b2,b3,b4,b17,b17,b17],b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b56])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g23 : Cover 133169077722805 138519349140324 :=
  viaPack 133169077722805 138519349140323 46286609795958483386 3002 (factors [6,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [],f [z,b0,b1,b2,b3,b4,b5,b5],f [b6,b34,f [b6,b1,b1,b6,b6,z,b6],b2,b3,b4,b6,b6,b6],f [b11,f [b9,b12,b9,b9,b11,b9],b35,b2,b3,b11,b11,b11,b11],f [b14,b14,f [b1,b1,b1,b31,b1,b1,b1],b2,b14,b14,b14,b14,b14],f [b16,b16,b16,b2,b3,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g24 : Cover 138519349140324 159948367028276 :=
  viaPack 138519349140324 159948367028275 49583760546570522737 3006 (factors [7,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [z,z,b1,b2],f [z,f [z,b5,b5,b5,z,b5],b1,b2,b3,b4,b5,b5],f [b6,f [b9,b7,b8,b6,b9],f [b6,b1,b1,b6,b1,z,b6],b2,b3,b4,b10,b6,b6,b6],f [b11,f [b9,b12,b8,b31,b11,b9],f [b1,f [b12,f [b12,b48,b12,b12,b12],b12,b1,b12],b8,b1,b1,b1],f [b11,b2,b8,b11,b11,b11],b3,b11,b10,b11,b11,b11],f [b14,f [b9,b14,b8,b31,b9,b9],f [b1,b1,b1,b31,b1,b1,b1],b2,b3,b4,b14,b14,b14,b14],f [b16,b16,b16,b33,b3,b16,b16,b16,b16,b16],f [b17,b17,b17,b2,b3,b4,b17,b17,b17],b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g25 : Cover 159948367028276 182369197370377 :=
  viaPack 159948367028276 182369197370376 59457127395554906522 3019 (factors [9,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [z,z,b1,b2],f [b5,f [z,b5,b5,b5,b5],b1,b2,b3,b4,b10,b5],f [b6,f [b9,b7,b8,b9,b9],f [b6,b1,b1,b6,b1,b6,b6],b2,b3,b4,b6,b6,b6],f [b11,f [b9,b12,b8,b11,b11,b9],f [b1,f [b12,b36,b12,b1,b12],b8,b1,b1,b1],f [b11,b11,b8,b2,b11,b11,b11],b3,b11,b11,b11,b11,b11],f [b14,f [b9,b14,b8,b31,b9,z,b9],f [b1,f [b12,f [b12,f [b12,f [b12,b59,b45,b12],b45,b12],b45,b12],b1,b12,b12],b32,b31,b1,b1,b1],b2,b3,b14,b14,b14,b14,z,b14],f [b16,b16,b52,b33,b3,b16,b16,b16,b16,b16],f [b17,b17,b17,b2,b3,b4,b17,b17,b17],b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g26 : Cover 182369197370377 188329515804307 :=
  viaPack 182369197370377 188329515804306 68336576836149818605 3031 (factors [8,4,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [z,z,b1],f [z,b0,b1,b2,b3,b5,b10,b5],f [b6,b34,f [b6,b12,b6,b6,b1,b6],b2,b3,b4,b6,b6,b6],f [b11,f [z,b9,b8,b11,b9,b9],b35,b41,b3,b11,b11,b11,b11,b11],f [b14,b43,f [b1,f [b12,f [b12,b60,b12],b12,b12,b12],b32,b31,b1,b1],b2,b3,b14,b14,b14,b14],f [b16,b16,b16,b2,b3,b16,b16,b16,z,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g27 : Cover 188329515804307 195895942205340 :=
  viaPack 188329515804307 195895942205339 74407852938822430599 3034 (factors [7,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [],f [z,b0,b1,b2,b3,b5,b5,b5],f [b6,b34,b37,b2,b3,b4,b6,b6,b6],f [b11,b38,b35,b2,b3,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14],f [b16,b16,b16,b2,b3,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g28 : Cover 195895942205340 226201149930817 :=
  viaPack 195895942205340 226201149930816 78403306864391550376 3038 (factors [8,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [z,z,b1],f [b5,f [z,b5,b5,b9,b5],b1,b2,b3,b4,b10,b5],f [b6,f [b9,b12,b8,b9,b9],f [b6,b12,b61,b31,b1,b6,b6],b2,b3,b4,b6,b6,b6],f [b11,f [z,f [b9,b9,b13,b9],b8,b11,b9,b9],f [b1,b50,b8,b1,b1,b1],b41,b3,b4,b10,b11,b11,b11],f [b14,f [b9,b14,b8,b9,b14,z,b9],f [b1,f [b12,f [b12,f [b12,b62,b12],b12,z,b12],b12,b12,b12],b32,b31,b1,b1,b1],b2,b3,b14,b14,b14,b14],f [b16,b16,b52,b16,b3,b16,b16,b16,b16,b16],f [b17,b17,b17,b17,b3,b4,b17,b17,b17],b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g29 : Cover 226201149930817 230655608612987 :=
  viaPack 226201149930817 230655608612986 91787044724264999206 3051 (factors [10,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [],f [z,b0,b1,b2,b3,b5,b5,b5],f [b6,f [b9,b12,b6,b9,b9],f [b6,b12,b8,b1,b6,b6],b2,b3,b4,b6,b6,b6],f [b11,b38,f [b1,b1,b1,b1,b1,b1],b2,b3,b4,b11,b11,z,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14],f [b16,b16,b16,b2,b3,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g30 : Cover 230655608612987 252900573916964 :=
  viaPack 230655608612987 252900573916963 95248707284795474773 3053 (factors [6,5,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [z,z,b1],f [z,b0,b1,b2,b3,b5,b10,b5],f [b6,f [b9,b12,b6,b9,b9,b9],f [b6,b12,b8,b1,b6,b6],b2,b3,b4,b6,b6,b6],f [b11,b38,f [b1,b50,b1,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11],f [b14,b43,f [b1,f [b12,f [b12,b48,b12,b12,b12],b12,b58,b12],b8,b31,b1,b1],b15,b3,b14,b14,b14,b14],f [b16,b16,b52,b2,b3,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g31 : Cover 252900573916964 266338155445609 :=
  viaPack 252900573916964 266338155445608 105203156507189109588 3062 (factors [8,4,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [],f [z,b0,b1,b2,b3,b5,b10,b5],f [b6,f [b9,b12,b6,b9,b9,b9],f [b6,b12,b8,b1,b6,b6],b2,b3,b4,b6,b6,b6],f [b11,b38,f [b1,b1,b1,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11],f [b14,b14,b39,b15,b3,b14,b14,b14,b14],f [b16,b16,b52,b2,b3,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g32 : Cover 266338155445609 315872715581050 :=
  viaPack 266338155445609 315872715581049 117661622817428309658 3066 (factors [8,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [z,z,b1,z,b3],f [b5,f [z,b12,b8,b9,b5],b53,b2,b3,b4,b10,b5,b5],f [b6,f [b9,b12,b6,b9,b9,b9],f [b6,f [b12,b12,b13,b12,b12],b8,b1,b6,b6],b63,b3,b4,b6,b6,b6],f [b11,f [b9,b49,b8,b11,b9,b9],f [b1,b50,b1,b1,b47,b1,b1],b41,b3,b4,b11,b11,b11,b11],f [b14,f [b9,b12,b64,b31,b14,b9,b9],f [b1,f [b12,f [b12,b60,b12,b12,b12],b12,b58,b12],b8,b31,b1,b1],f [b2,b2,b8,b2,b2,b2],b3,b14,b14,b14,b14,b14],f [b16,b16,f [b1,b1,b1,b31,b1,b1,b1],b2,b3,b16,b16,b16,b16,b16],f [b17,b17,b17,b17,b3,b4,b17,b17,b17,b17],b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b56])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g33 : Cover 315872715581050 326196289937906 :=
  viaPack 315872715581050 326196289937905 140655812539935458346 3082 (factors [8,5,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [],f [z,b0,b1,b2,b3,b4,b5,b5],f [b6,f [b9,b9,b9,b9,b9,b9],b37,b2,b3,b4,b6,b6,b6],f [b11,b11,f [b1,b1,b1,b1,b1,z,b1],b2,b11,b4,b11,b11,b11,b11],f [b14,b14,b14,b15,b14,b14,b14,b14,b14,b14],f [b16,b16,b16,b2,b3,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g34 : Cover 326196289937906 376659031608614 :=
  viaPack 326196289937906 376659031608613 153135699766281211612 3085 (factors [7,5,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [z,z,b1,z,b3],f [b5,b0,b53,b2,b3,b4,b10,b5,b5],f [b6,f [b9,b12,b6,b31,b6,b9],f [b6,b50,b8,b1,b6,b6],b63,b3,b4,b10,b6,b6,b6],f [b11,f [b9,b11,b8,b11,b9,b9],f [b1,b1,b1,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11],f [b14,b43,b39,f [b2,b2,b8,b2,b2,b2,b2],b3,b14,b14,b14,b14,b14],f [b16,b16,b52,b2,b3,b16,b16,b16,b16,z,b16],f [b17,b17,b17,b17,b3,b4,b17,b17,z,b17],b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b56])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g35 : Cover 376659031608614 395043325094315 :=
  viaPack 376659031608614 395043325094314 183632745708962349143 3098 (factors [9,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [],f [z,b9,b1,b2,b3,b4,b5],f [b6,f [z,b9,b9,b31,b9,b9],b1,b2,b3,b6,b10,b6,z,b6],f [b11,b11,f [b1,b1,b1,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11],f [b14,b14,b14,b15,b14,b14,b14,b14,b14,b14],f [b16,b16,b16,b2,b3,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g36 : Cover 395043325094315 441671864484219 :=
  viaPack 395043325094315 441671864484218 195861771384314214683 3103 (factors [8,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [],f [z,b9,b1,b2,b3,b4,b5,z,b5],f [b6,f [z,b9,b9,b31,b9,b9],b37,b2,b3,b4,b10,b6,b6,b6],f [b11,f [b9,b11,b8,b11,b9],f [b1,b1,b1,b31,b1,b1,b1],b2,b3,b4,b11,b11,b11,z,b11],f [b14,b14,f [b1,b14,b8,b1,b1,b1],b15,b14,b14,b14,b14,b14,b14],f [b16,b16,b16,b2,b3,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g37 : Cover 441671864484219 461311217225973 :=
  viaPack 441671864484219 461311217225972 225399007548126938739 3113 (factors [6,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [z,z,z,b2],f [z,b9,b1,b2,b3,b4,b5,z,b5],f [b6,f [z,b9,b9,b31,b9,b9],b1,b2,b3,b6,b10,b6,z,b6],f [b11,f [b9,b12,b8,b9,b9],f [b1,b12,b32,b31,b1,b1,b1],b2,b3,b4,b11,b11,b11],f [b14,b14,f [b1,b14,b1,b1,b1,b1],b2,b14,b14,b14,b14,b14,b14],f [b16,b16,b16,b2,b3,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g38 : Cover 461311217225973 532676310891218 :=
  viaPack 461311217225973 532676310891217 242187369938271865506 3117 (factors [8,5,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [z,z,z,b2],f [z,f [z,b9,b9,b5],b1,b2,b3,b4,b5,b5,b5],f [b6,f [z,b9,b8,b31,b9,b9],b37,b2,b3,b6,b10,b6,b6,b6],f [b11,f [b9,b11,b8,b9,b9,b9],f [b1,b1,b32,b31,b1,b1,b1],b2,b3,b4,b11,b11,b11,z,b11],f [b14,b14,f [b1,b14,b8,b1,b1,b1,b1],b15,b14,b4,b14,b14,b14,b14],f [b16,b16,b16,b33,b3,b16,b16,b16,b16],f [b17,b17,b17,b2,b3,b4,b17,b17,b17],b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g39 : Cover 532676310891218 558675628073344 :=
  viaPack 532676310891218 558675628073343 283543753942826817095 3130 (factors [10,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [],f [z,b0,b1,b2,b3,b4,b5,b5],f [b6,f [z,b9,b8,b31,b9,b9],b37,b2,b3,b6,b10,b6,z,b6],f [b11,f [b9,b12,b8,b9,b9,b9],f [b1,b12,b32,b1,b1,b1],b2,b3,b11,b11,b11,b11],f [b14,b14,f [b1,b1,b1,b1,b1,b1,b1],b15,b14,b14,b14,b14,b14,b14],f [b16,b16,b16,b2,b3,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g40 : Cover 558675628073344 624618340872194 :=
  viaPack 558675628073344 624618340872193 305737541565786772760 3135 (factors [9,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [z,z,z,b2],f [z,f [z,b9,b9,b5],b1,b2,b3,b4,b5,b5,b5],f [b6,f [z,f [z,b30,b9,b9],b8,b31,b9,b9],f [b6,b1,b1,b6,b6,b6],b2,b3,b4,b10,b6,b6,b6],f [b11,f [b9,b12,b8,b9,b9,b9,b9],f [b1,f [b12,b12,b13,b12,b12],b32,b31,b1,b1,b1],b2,b3,b4,b11,b11,b11],f [b14,b14,f [b1,b14,b1,b1,b14,b1,b1],b15,b14,b14,b14,b14,b14,b14],f [b16,b16,b16,b33,b3,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g41 : Cover 624618340872194 684235110254303 :=
  viaPack 624618340872194 684235110254302 362421482871444685185 3145 (factors [7,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [z,z,z,b2],f [z,b0,b1,b2,b3,b4,b5,b5],f [b6,f [z,b7,b8,b6,b9,b9],f [b6,b1,b1,b6,b6],b2,b3,b4,b10,b6,b6],f [b11,f [b9,b12,b8,b9,b9,b9],f [b1,f [b12,b12,b13,b12,b12],b8,b1,b1,b1],b41,b3,b11,b11,b11,b11],f [b14,b14,f [b1,b1,b1,b1,b1,b1,b1],b2,b14,b14,b14,b14,b14,b14],f [b16,b16,b16,b16,b3,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g42 : Cover 684235110254303 764998109560343 :=
  viaPack 684235110254303 764998109560342 403228919551608327819 3154 (factors [8,5,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [z,z,b1,b2],f [z,f [z,b9,b5,b5],b1,b2,b3,b4,b5,b5],f [b6,f [z,b7,b8,b6,b9,b9],f [b6,b1,b1,b6,b6,b6],b2,b3,b4,b10,b6,b6],f [b11,f [b9,b12,b8,b31,b11,b9],f [b1,f [b12,b12,b13,b12,b12],b8,b1,b1,b1],b41,b3,b11,b11,b11,b11,b11],f [b14,b14,f [b1,b1,b1,b1,b1,b1,b1],b2,b3,b14,b14,b14,b14,b14],f [b16,b16,b16,b33,b3,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g43 : Cover 764998109560343 863034261767619 :=
  viaPack 764998109560343 863034261767618 464029849510464936221 3164 (factors [6,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [z,z,b1,b2],f [z,f [z,b5,b5,b5],b1,b2,b3,b4,b10,b5],f [b6,f [b9,b7,b8,b6,b9,b9],f [b6,b1,b1,b6,b6,b6,b6],b2,b3,b4,b6,b6,b6],f [b11,f [b9,b12,b8,b31,b11,b9],f [b1,f [b12,b12,b13,b12,b12],b8,b1,b1,b1],b41,b3,b11,b10,b11,b11,b11],f [b14,f [b9,b14,b8,b31,b9,b9],f [b1,b1,b1,b31,b1,b1,b1],b2,b3,b14,b14,b14,b14,b14],f [b16,b16,b52,b33,b3,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g44 : Cover 863034261767619 883343728968437 :=
  viaPack 863034261767619 883343728968436 529871597356661594663 3175 (factors [7,5,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b0,b1,b2,b3,b4,b10,b5],f [b6,b34,f [b6,b12,b1,b6,b6,b6],b2,b3,b4,b6,b6,b6],f [b11,f [b9,b9,b9,b11,b9,b9],b35,b2,b3,b11,b11,b11,b11,b11],f [b14,b43,b39,b2,b3,b14,b14,b14,b14],f [b16,b16,b16,b2,b3,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g45 : Cover 883343728968437 1081870701730015 :=
  viaPack 883343728968437 1081870701730014 573276469956226108633 3177 (factors [8,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [z,z,b1,b2],f [b5,f [z,b9,b5,b5,b9,b5],b1,b2,b3,b4,b10,b5],f [b6,f [b9,b7,b8,b6,b9,b9],f [b6,b1,b1,b6,b1,b6,b6],b2,b3,b4,b10,b6,b6],f [b11,f [b9,b12,b8,b31,b11,b9],f [b1,f [b12,f [b12,b12,b65,b12],b13,b12,b12],b8,b1,b1,b1],f [b11,b2,b8,b11,b2,b11,b11],b3,b11,b10,b11,b11,b11],f [b14,f [b9,b14,b8,b31,b9,b14],f [b1,b1,b66,b31,b1,b1,b1],b2,b3,b14,b14,b14,b14,b14,b14],f [b16,b16,f [b1,b16,b8,b1,b1,b1,b1],b33,b3,b16,b16,b16,b16,b16],f [b17,b17,b17,b17,b3,b4,b17,b17,b17],b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b56])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g46 : Cover 1081870701730015 1249236681744387 :=
  viaPack 1081870701730015 1249236681744386 746187335512488812965 3196 (factors [7,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [z,z,b1],f [z,b0,b1,b2,b3,b4,b10,b5],f [b6,f [b9,b7,b8,b9,b9],f [b6,b12,b1,b31,b1,b6],b2,b3,b4,b6,b6,b6],f [b11,f [b9,f [b9,f [b9,b40,b9,z,b9],b9,b9,b9],b8,b11,b9,b9],f [b1,b50,b8,b1,b1,b1],b41,b3,b4,b11,b11,b11,b11],f [b14,f [b9,b14,b8,b9,b9,b9,b9],f [b1,f [b1,b45,b13,b12,b12],b32,b31,b1,b1,b1],b2,b3,b14,b14,b14,b14,z,b14],f [b16,b16,f [b1,b16,b1,b1,b47,b1,b1],b33,b3,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g47 : Cover 1249236681744387 1424348964657343 :=
  viaPack 1249236681744387 1424348964657342 894974054074773353686 3209 (factors [9,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [z,z,b1,z,b3],f [z,b0,b1,b2,b3,b4,b10,b5],f [b6,f [b9,b12,b6,b9,b9,z,b9],f [b6,b12,b6,b31,b6,b6],b2,b3,b4,b6,b6,b6],f [b11,f [z,f [z,b42,b9,b9],b8,b11,b9,b9],f [b1,b50,b8,b1,b1,b1],b41,b3,b4,b11,b11,b11,b11],f [b14,b43,f [b1,f [b12,b12,b13,b12,b12],b32,b31,b1,b1,b1],b15,b3,b14,b14,b14,b14],f [b16,b16,b52,b16,b3,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g48 : Cover 1424348964657343 1529996219120685 :=
  viaPack 1424348964657343 1529996219120684 1028959545683349156598 3221 (factors [8,4,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [z,z,b1],f [z,b0,b1,b2,b3,b4,b10,b5,b5],f [b6,f [b9,b12,b6,b9,b9],f [b6,b12,b6,b1,b6,b6],b2,b3,b4,b6,b6,b6],f [b11,f [z,b49,b8,b11,b9,b9],f [b1,b1,b1,b1,b1,b1],b41,b3,b4,b11,b11,b11,b11],f [b14,b43,b39,b15,b3,b14,b14,b14,b14,b14],f [b16,b16,b16,b2,b3,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g49 : Cover 1529996219120685 1766687457936874 :=
  viaPack 1529996219120685 1766687457936873 1180421470124010519254 3228 (factors [8,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [z,z,b1,z,b3],f [z,b0,b1,b2,b3,b4,b10,b5,b5],f [b6,f [b9,b12,b6,b9,b9,b9],f [b6,b12,b8,b1,b6,b6],b2,b3,b4,b10,b6,b6],f [b11,f [b9,b49,b8,b11,b9,b9],f [b1,b1,b1,b1,b1,b1,b1],b41,b3,b4,b11,b11,b11,b11],f [b14,f [b9,b12,b8,b31,b14,b9],b39,b15,b3,b14,b14,b14,b14,b14],f [b16,b16,b52,b2,b3,b16,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g50 : Cover 1766687457936874 1873855022616580 :=
  viaPack 1766687457936874 1873855022616579 1382383286378343665057 3241 (factors [10,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b0,b1,b2,b3,b4,b10,b5,b5],f [b6,f [b9,b12,b9,b9,b6,b9],b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b11,f [b1,b1,b1,b1,b1,b1,b1],b2,b11,b4,b11,b11,b11],f [b14,b14,b14,b15,b3,b14,b14,b14,b14,b14],f [b16,b16,b16,b2,b3,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g51 : Cover 1873855022616580 1975216625471575 :=
  viaPack 1873855022616580 1975216625471574 1491288288457459533647 3247 (factors [7,6,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b10,z,b5],f [b6,f [z,b9,b9,b9,b9,b9],b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b11,f [b1,b1,b1,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11],f [b14,b14,b14,b15,b3,b14,b14,b14,b14,b14],f [b16,b16,b16,b2,b3,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g52 : Cover 1975216625471575 2163741403460030 :=
  viaPack 1975216625471575 2163741403460029 1567367809278889066697 3251 (factors [8,4,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [],f [z,b0,b1,b2,b3,b4,b10,b5,b5],f [b6,f [b9,b12,b9,b9,b6,b9],f [b6,b50,b8,b1,b6,b6],b2,b3,b4,b10,b6,b6,b6],f [b11,f [b9,b7,b8,b11,b9,b9],f [b1,b1,b1,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11],f [b14,b14,b39,b15,b3,b14,b14,b14,b14,b14],f [b16,b16,b16,b2,b3,b16,b16,b16,b16,z,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g53 : Cover 2163741403460030 2467044774494645 :=
  viaPack 2163741403460030 2467044774494644 1843080137442923951095 3260 (factors [9,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [z,z,z,b2],f [z,b9,b1,b2,b3,b4,b10,z,b5],f [b6,f [z,b9,b9,b9,b9,b9],b37,b2,b3,b4,b10,b6,b6,b6],f [b11,f [b9,b11,b8,b11,b9,b9],f [b1,b1,b1,b31,b1,b1,b1],b2,b3,b4,b11,b11,b11],f [b14,b43,f [b1,b14,b8,b1,b1,b1],b15,b3,b14,b14,b14,b14,b14],f [b16,b16,b16,b2,b3,b16,b16,b16,b16,z,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g54 : Cover 2467044774494645 2650031186905310 :=
  viaPack 2467044774494645 2650031186905309 2119272908924777941036 3272 (factors [8,5,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [z,z,z,b2],f [z,b0,b1,b2,b3,b4,b5,b5,b5],f [b6,f [z,b9,b9,b31,b9,b9],b37,b2,b3,b4,b10,b6,b6,b6],f [b11,f [b9,b11,b8,b11,b9,z,b9],f [b1,b1,b1,b31,b1,b1,b1],b2,b3,b4,b11,b11,b11,z,b11],f [b14,b14,f [b1,b14,b8,b1,b1,b1],b15,b14,b4,b14,b14,b14,b14],f [b16,b16,b16,b33,b3,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g55 : Cover 2650031186905310 2670031706017743 :=
  viaPack 2650031186905310 2670031706017742 2359417113085642688639 3279 (factors [8,6,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b0,b1,b2,b3,b4,b5,b5],f [b6,f [z,b9,b9,b6,b9,b9],b1,b2,b3,b6,b10,b6,z,b6],f [b11,f [b9,b12,b8,b9,b9,z,b9],f [b1,b12,b1,b31,b1,b1],b2,b3,b4,b11,b11,b11],f [b14,b14,f [b1,b1,b1,b1,b1,b1],b2,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g56 : Cover 2670031706017743 3059992438241369 :=
  viaPack 2670031706017743 3059992438241368 2400551513710100774605 3279 (factors [7,5,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [z,z,z,b2],f [z,f [b5,b9,b9,b5,b5],b1,b2,b3,b4,b5,b5,b5],f [b6,f [z,b9,b8,b31,b9,b9],f [b6,b50,b1,b1,b6,b6],b2,b3,b4,b10,b6,b6,b6],f [b11,f [b9,b11,b8,b11,b9,z,b9],f [b1,b1,b1,b31,b1,b1,b1],b2,b3,b4,b11,b11,b11,z,b11],f [b14,b14,f [b1,b14,b8,b1,b1,b1],b15,b14,b4,b14,b14,b14,b14],f [b16,b16,b16,b33,b3,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g57 : Cover 3059992438241369 3083087048428360 :=
  viaPack 3059992438241369 3083087048428359 2847234414168687017332 3292 (factors [10,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b0,b1,b2,b3,b4,b5,b5],f [b6,f [z,b9,b8,b6,b9],b37,b2,b3,b4,b6,b6,b6,b6],f [b11,f [b9,b12,b8,b9,b9],b35,b2,b3,b11,b11,b11,b11],f [b14,b14,f [b1,b1,b1,b1,b1,b1],b2,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g58 : Cover 3083087048428360 3184941108655263 :=
  viaPack 3083087048428360 3184941108655262 2911275759517572608220 3293 (factors [9,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b0,b1,b2,b3,b4,b5,b5],f [b6,f [z,b9,b8,b6,b9],f [b6,b1,b1,b6,b6],b2,b3,b4,b6,b6,b6,b6],f [b11,f [b9,b12,b8,b9,b9],b35,b2,b3,b11,b11,b11,b11],f [b14,b14,f [b1,b1,b1,b1,b1,b1],b2,b14,b14,b14,b14,b14,b14],f [b16,b16,b16,b2,b3,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g59 : Cover 3184941108655263 3615240020213970 :=
  viaPack 3184941108655263 3615240020213969 3046704687598652377941 3296 (factors [8,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [z,z,z,b2],f [z,b0,b1,b2,b3,b4,b5,b5],f [b6,f [z,b9,b8,b31,b9,b9],f [b6,b1,b1,b1,b6,b6],b2,b3,b4,b10,b6,b6,b6],f [b11,f [b9,b11,b8,b9,b9,b9,b9],f [b1,b12,b32,b31,b1,b1],b2,b3,b4,b11,b11,b11],f [b14,b14,f [b1,b1,b1,b1,b1,b1,b1],b15,b14,b4,b14,b14,b14,b14],f [b16,b16,b16,b33,b3,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g60 : Cover 3615240020213970 3775995050616465 :=
  viaPack 3615240020213970 3775995050616464 3535185574829904082641 3307 (factors [6,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b0,b1,b2,b3,b4,b5,b5],f [b6,f [z,b9,b8,b6,b9],f [b6,b1,b1,b6,b6,z,b6],b2,b3,b4,b10,b6,b6],f [b11,f [b9,b12,b8,b9,b11,b9],f [b1,f [b12,f [b12,b48,b12,z,b12],b12,b12,b12],b8,b1,b1,b1],b41,b3,b11,b11,b11,b11,b11],f [b14,b14,f [b1,b1,b1,b1,b1,b1,b1],b2,b3,b14,b14,b14,b14],f [b16,b16,b16,b33,b3,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g61 : Cover 3775995050616465 4360143517864221 :=
  viaPack 3775995050616465 4360143517864220 3798280155317941505822 3311 (factors [8,5,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [z,z,b1,b2],f [z,f [z,b9,b9,b5],b1,b2,b3,b4,b10,b5],f [b6,f [z,b7,b8,b6,b9,b9],f [b6,b1,b1,b6,b6,b6,b6],b2,b3,b4,b10,b6,b6,b6],f [b11,f [b9,b12,b8,b9,b11,b9,b9],f [b1,f [b12,f [b12,b48,b12,b12,b12],b12,b12,b12],b8,b31,b1,b1],b41,b3,b4,b10,b11,b11,b11],f [b14,f [b9,b14,b8,b31,b9,b9],f [b1,b1,b1,b1,b1,b1,b1],b2,b3,b14,b14,b14,b14,b14],f [b16,b16,b16,b33,b3,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g62 : Cover 4360143517864221 4504186911219875 :=
  viaPack 4360143517864221 4504186911219874 4498084128032361760133 3325 (factors [10,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b0,b1,b2,b3,b4,b10,b5],f [b6,b34,f [b6,b1,b1,b6,b6,z,b6],b2,b3,b4,b6,b6,b6],f [b11,f [b9,b12,b9,b9,b11,b9],b35,b2,b3,b11,b11,b11,b11,b11],f [b14,b14,f [b1,b1,b1,b31,b1,b1,b1],b2,b3,b14,b14,b14,b14],f [b16,b16,b16,b2,b3,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g63 : Cover 4504186911219875 5112721467820578 :=
  viaPack 4504186911219875 5112721467820577 4757918690751037899126 3328 (factors [9,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [z,z,b1,b2],f [z,b0,b1,b2,b3,b4,b10,b5],f [b6,f [z,b7,b8,b6,b9],f [b6,b1,b1,b6,b6,z,b6],b2,b3,b4,b10,b6,b6,b6],f [b11,f [b9,b12,b8,b9,b11,b9],f [b1,f [b12,f [b12,b48,b12,b12,b12],b12,b1,b12],b8,b1,b1,b1],f [b11,b2,b8,b11,b11,b11,b11],b3,b11,b10,b11,b11,b11],f [b14,f [b9,b14,b8,b31,b9,b9,b9],f [b1,b1,b1,b31,b1,b1,b1],b2,b3,b4,b14,b14,b14,b14,b14],f [b16,b16,f [b1,b16,b8,b1,b1,b1],b33,b3,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g64 : Cover 5112721467820578 5516479819305664 :=
  viaPack 5112721467820578 5516479819305663 5686445046851613334083 3339 (factors [7,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b0,b1,b2,b3,b4,b10,b5],f [b6,f [b9,b7,b8,b9,b9],f [b6,b1,b6,b6,b6,b6,b6],b2,b3,b4,b6,b6,b6],f [b11,f [b9,b12,b9,b11,b11,b9],b35,b41,b3,b11,b11,b11,b11,b11],f [b14,b43,f [b1,b1,b1,b31,b1,b1,b1],b2,b3,b14,b14,b14,b14,z,b14],f [b16,b16,b52,b16,b3,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g65 : Cover 5516479819305664 6261779396566930 :=
  viaPack 5516479819305664 6261779396566929 6207831998840750324371 3346 (factors [8,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [z,z,b1],f [z,b0,b1,b2,b3,b4,b10,b5],f [b6,f [b9,b7,b8,b9,b9],f [b6,b1,b1,b6,b1,b6,b6],b2,b3,b4,b6,b6,b6],f [b11,f [b9,b12,b8,b11,b11,b9],f [b1,b35,b8,b1,b1,b1],b41,b3,b4,b11,b11,b11,b11],f [b14,f [b9,b14,b8,b31,b9,z,b9],f [b1,b1,b32,b31,b1,b1,b1],b2,b3,b14,b14,b14,b14,z,b14],f [b16,b16,f [b1,b16,b8,b1,b1,b1],b33,b3,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g66 : Cover 6261779396566930 7064239886780469 :=
  viaPack 6261779396566930 7064239886780468 7283125980646286955781 3358 (factors [6,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [z,z,b1,b2],f [z,b0,b1,b2,b3,b4,b10,b5],f [b6,f [b9,b7,b8,b9,b9],f [b6,b1,b6,b6,b1,b6,b6],b2,b3,b4,b6,b6,b6],f [b11,f [b9,b12,b8,b11,b11,b9],f [b1,b50,b8,b1,b1,b1],b41,b3,b4,b11,b11,b11,b11],f [b14,f [b9,b14,b8,b31,b9,b9,b9],f [b1,b1,b32,b31,b1,b1,b1],b2,b3,b14,b14,b14,b14,z,b14],f [b16,b16,f [b1,b1,b1,b1,b1,b1,b1],b16,b3,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g67 : Cover 7064239886780469 7230480040427939 :=
  viaPack 7064239886780469 7230480040427938 8318876081003871043619 3369 (factors [7,5,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b10,b5],f [b6,f [b9,b12,b6,b9,b9],b37,b2,b3,b4,b6,b6,b6],f [b11,b38,f [b1,b50,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14],f [b16,b16,b16,b2,b3,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g68 : Cover 7230480040427939 8855493347213367 :=
  viaPack 7230480040427939 8855493347213366 8998225673030423611611 3371 (factors [8,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [z,z,b1,b2,b3],f [b5,f [z,b5,b5,b31,b5],b53,b2,b3,b4,b10,b5,b5],f [b6,f [b9,b7,b8,b9,b9,z,b9],f [b6,b1,b1,b31,b1,b6,b6],b2,b3,b4,b10,b67,b6,z,b6],f [b11,f [b9,f [b12,b12,b13,b9,b9],b8,b11,b11,b9],f [b1,b50,b8,b1,b1,b1,b1],b41,b3,b4,b10,b11,b11,b11],f [b14,f [b9,b14,b8,b31,b14,b9,b9],f [b1,f [b12,f [b45,f [b12,f [b45,b68,b45,b12],b45,b12],b45,b12,b12],b1,b58,b12],b32,b31,b1,b1,b1],f [b2,b2,b8,b2,b2,b2,z,b2],b3,b14,b14,b14,b14,b14,b14],f [b16,b16,f [b1,b16,b8,b1,b47,b1,b1],b16,b3,b16,b16,b16,b16,b16,b16],f [b17,b17,b17,b17,b3,b4,b17,b17,b17,b17],b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b56])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g69 : Cover 8855493347213367 10225442935641155 :=
  viaPack 8855493347213367 10225442935641154 11715848513529629690526 3390 (factors [7,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [],f [z,b0,b1,b2,b3,b4,b10,b5,b5],f [b6,f [b9,b12,b6,b9,b9,b9],f [b6,b12,b8,b1,b6,b6],b2,b3,b4,b10,b6,b6,b6],f [b11,f [z,b38,b8,b11,b9,b9],f [b1,b50,b1,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11],f [b14,b43,b39,f [b2,b2,b8,b2,b2,b2,b2],b3,b14,b14,b14,b14,b14],f [b16,b16,b52,b2,b3,b16,b16,b16,b16,z,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g70 : Cover 10225442935641155 11658798745971632 :=
  viaPack 10225442935641155 11658798745971631 14054776613783901989250 3403 (factors [9,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [z,z,z,b2],f [z,b0,b1,b2,b3,b4,b10,b5,b5],f [b6,f [b9,b12,b6,b9,b9,b9],f [b6,b12,b8,b1,b6,b6],b2,b3,b4,b10,b6,b6,b6],f [b11,f [b9,b7,b8,b11,b9,b9],f [b1,b1,b1,b1,b1,b1,b1],b41,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b15,b3,b4,b14,b14,b14,b14],f [b16,b16,b16,b2,b3,b16,b16,b16,b16,z,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g71 : Cover 11658798745971632 12523558793133860 :=
  viaPack 11658798745971632 12523558793133859 16164085655141788793048 3415 (factors [8,4,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5,b5],f [b6,f [b9,b9,b9,b9,b9,b9],b37,b2,b3,b4,b10,b6,b6,b6],f [b11,f [b9,b11,b8,b11,b9],f [b1,b1,b1,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11],f [b14,b14,f [b1,b14,b8,b1,b1,b1],b15,b14,b14,b14,b14,b14,b14],f [b16,b16,b16,b2,b3,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g72 : Cover 12523558793133860 14460960080855877 :=
  viaPack 12523558793133860 14460960080855876 18541517443520106035736 3422 (factors [8,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [z,z,z,b2],f [z,b0,b1,b2,b3,b4,b5,b5,b5],f [b6,f [b9,b9,b9,b9,b9,b9],b37,b2,b3,b4,b10,b6,b6,b6],f [b11,f [b9,b11,b8,b11,b9],f [b1,b1,b1,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,f [b1,b14,b8,b1,b1,b1],b15,b14,b4,b14,b14,b14,b14],f [b16,b16,b16,b2,b3,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g73 : Cover 14460960080855877 15338164403461733 :=
  viaPack 14460960080855877 15338164403461732 21720288361774119686780 3435 (factors [10,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [b6,f [z,b9,b9,b31,b9,b9],f [z,b1,b1,b1,b6,b6],b2,b3,b4,b10,b6,b6,b6],f [b11,f [b9,b11,b8,b9,b9],f [b1,b1,b1,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11],f [b14,b14,f [b1,b14,b1,b1,b1,b1,b1],b15,b14,b14,b14,b14,b14,b14],f [b16,b16,b16,b33,b3,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g74 : Cover 15338164403461733 16167844880352298 :=
  viaPack 15338164403461733 16167844880352297 23433509987167244779376 3441 (factors [7,6,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b0,b1,b2,b3,b4,b5,b5],f [b6,f [z,b9,b9,b31,b9,b9],f [b6,b1,b1,b6,b6,b6],b2,b3,b4,b10,b6,b6,b6],f [b11,f [b9,b12,b8,b9,b9],f [b1,b12,b1,b31,b1,b1,b1],b2,b3,b4,b11,b11,b11],f [b14,b14,f [b1,b14,b1,b1,b1,b1,b1],b2,b14,b14,b14,b14,b14,b14],f [b16,b16,b16,b16,b3,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g75 : Cover 16167844880352298 17710986694426734 :=
  viaPack 16167844880352298 17710986694426733 24905254753644016274776 3446 (factors [8,4,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b0,b1,b2,b3,b4,b5,b5,b5],f [b6,f [z,b9,b9,b31,b9,b9],f [b6,b1,b1,b1,b6,b6],b2,b3,b4,b10,b6,b6,b6],f [b11,f [b9,b11,b8,b9,b9,z,b9],f [b1,b1,b1,b31,b1,b1,b1],b2,b3,b4,b11,b11,b11,z,b11],f [b14,b14,f [b1,b14,b1,b1,b1,b1,b1],b15,b14,b4,b14,b14,b14,b14],f [b16,b16,b16,b33,b3,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g76 : Cover 17710986694426734 20193631783243178 :=
  viaPack 17710986694426734 20193631783243177 28963514430098101809215 3454 (factors [9,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [z,z,z,b2],f [z,b0,b1,b2,b3,b4,b5,b5,b5],f [b6,f [z,b9,b9,b31,b9,b9],f [b6,b1,b1,b1,b6,b6],b2,b3,b4,b10,b6,b6,b6],f [b11,f [b9,b11,b8,b9,b9,b9,b9],f [b1,b1,b32,b31,b1,b1,b1],b41,b3,b4,b10,b11,b11,b11,b11],f [b14,b14,f [b1,b14,b1,b1,b1,b1,b1],b15,b14,b4,b14,b14,b14,b14],f [b16,b16,b16,b33,b3,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g77 : Cover 20193631783243178 21691440121283815 :=
  viaPack 20193631783243178 21691440121283814 33312956160269134776920 3466 (factors [8,5,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b0,b1,b2,b3,b4,b5,b5],f [b6,f [z,b9,b8,b31,b9,b9],f [b6,b1,b1,b6,b6],b2,b3,b4,b10,b6,b6,b6],f [b11,f [b9,b12,b8,b9,b9,b9],f [b1,b12,b8,b1,b1,b1],b41,b3,b11,b11,b11,b11,b11],f [b14,b43,f [b1,b1,b1,b1,b1,b1,b1],b2,b14,b14,b14,b14,b14,b14],f [b16,b16,b16,b33,b3,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g78 : Cover 21691440121283815 22498087054035090 :=
  viaPack 21691440121283815 22498087054035089 37088774442842440190724 3473 (factors [8,6,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [b6,b34,b37,b2,b3,b4,b6,b6,b6],f [b11,f [b9,b12,b8,b9,b9,b9],b35,b2,b3,b11,b11,b11,b11,b11],f [b14,b14,f [b1,b1,b1,b1,b1,b1,b1],b2,b3,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g79 : Cover 22498087054035090 25047117586267719 :=
  viaPack 22498087054035090 25047117586267718 39027583522605965504050 3476 (factors [7,5,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b0,b1,b2,b3,b4,b10,b5],f [b6,f [z,b9,b8,b6,b9,b9],f [b6,b1,b1,b6,b6],b2,b3,b4,b10,b6,b6,b6],f [b11,f [b9,b12,b8,b9,b9,b9],f [b1,b12,b8,b1,b1,b1],b41,b3,b11,b10,b11,b11,b11],f [b14,b43,f [b1,b1,b1,b1,b1,b1,b1],b15,b3,b14,b14,b14,b14,b14,b14],f [b16,b16,b52,b33,b3,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g80 : Cover 25047117586267719 25978553233797587 :=
  viaPack 25047117586267719 25978553233797586 44765409240208588375299 3486 (factors [10,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b10,b5],f [b6,f [z,b9,b8,b9,b9],b37,b2,b3,b4,b6,b6,b6],f [b11,f [b9,b9,b9,b9,b9,b9],b35,b2,b3,b11,b11,b11,b11,b11],f [b14,b14,f [b1,b1,b1,b1,b1,b1,b1],b2,b3,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g81 : Cover 25978553233797587 26069866531981870 :=
  viaPack 25978553233797587 26069866531981869 46821887790468240703029 3489 (factors [9,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b10,b5],f [b6,b34,b37,b2,b3,b4,b6,b6,b6],f [b11,b38,b35,b2,b3,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g82 : Cover 26069866531981870 30462553876304031 :=
  viaPack 26069866531981870 30462553876304030 47902262298386911803886 3490 (factors [8,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [z,z,b1,b2],f [z,b0,b1,b2,b3,b4,b10,b5],f [b6,f [z,b7,b8,b6,b9,b9],f [b6,b1,b1,b6,b6,b6,b6],b2,b3,b4,b10,b67,b6],f [b11,f [b9,b12,b8,b31,b11,b9],f [b1,f [b12,b12,b13,b12,b12],b8,b1,b1,b1],b41,b3,b4,b10,b11,b11,b11],f [b14,f [b9,b14,b8,b31,b9,b9],f [b1,b1,b1,b1,b1,b1,b1],b2,b3,b14,b14,b14,b14,b14,b14],f [b16,b16,f [b1,b16,b8,b1,b1,b1,b1],b33,b3,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g83 : Cover 30462553876304031 31817099839266976 :=
  viaPack 30462553876304031 31817099839266975 57493219096525598337444 3504 (factors [6,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b10,b5],f [b6,f [z,b7,b8,b9,b9],b37,b2,b3,b4,b6,b6,b6],f [b11,f [b9,b9,b9,b11,b9,b9],f [b1,b50,b8,b1,b1,b1],b2,b3,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14,z,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g84 : Cover 31817099839266976 36739222314067974 :=
  viaPack 31817099839266976 36739222314067973 61774947012910640099784 3508 (factors [8,5,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [z,z,z,b2],f [z,b0,b1,b2,b3,b4,b10,b5],f [b6,f [b9,b7,b8,b6,b9],f [b6,b1,b1,b6,b6,b6,b6],b2,b3,b4,b6,b67,b6],f [b11,f [b9,b12,b8,b31,b11,b9],f [b1,b50,b8,b1,b1,b1],b41,b3,b4,b10,b11,b11,b11],f [b14,f [b9,b14,b8,b31,b9,z,b9],f [b1,b1,b32,b31,b1,b1,b1],b15,b3,b14,b14,b14,b14,b14,b14],f [b16,b16,f [b1,b16,b8,b1,b1,b1,b1],b33,b3,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g85 : Cover 36739222314067974 36868358818785206 :=
  viaPack 36739222314067974 36868358818785205 72370571197974823597796 3521 (factors [10,4,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b5,b10,b5],f [b6,f [b9,b12,b6,b9,b9],b37,b2,b3,b4,b6,b6,b6],f [b11,b38,f [b1,b1,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g86 : Cover 36868358818785206 43080556836390259 :=
  viaPack 36868358818785206 43080556836390258 74839078153346079855820 3522 (factors [9,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [z,z,b1],f [z,b0,b1,b2,b3,b4,b10,b5,b5],f [b6,f [b9,b7,b8,b9,b9],f [b6,b12,b1,b6,b1,b6,b6],b2,b3,b4,b10,b6,b6],f [b11,f [b9,b9,b8,b11,b9,b9],f [b1,b50,b8,b1,b1,b1],b41,b3,b4,b10,b11,b11,b11],f [b14,f [b9,b14,b8,b9,b9,b9,b9],f [b1,b1,b32,b31,b1,b1,b1],f [b2,b2,b8,b2,b2,b2],b3,b14,b14,b14,b14,b14,b14],f [b16,b16,b52,b16,b3,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g87 : Cover 43080556836390259 45154333379932045 :=
  viaPack 43080556836390259 45154333379932044 92510636870413168448107 3536 (factors [7,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b10,b5,b5],f [b6,f [b9,b12,b6,b9,b9],b37,b2,b3,b4,b6,b6,b6],f [b11,b11,f [b1,b1,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11],f [b14,b14,b39,b15,b3,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g88 : Cover 45154333379932045 52139733063963740 :=
  viaPack 45154333379932045 52139733063963739 97662974791656349539940 3540 (factors [8,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [],f [z,b0,b1,b2,b3,b4,b10,b5,b5],f [b6,f [b9,b12,b6,b9,b9,z,b9],f [b6,b12,b6,b31,b6,b6],b2,b3,b4,b10,b6,b6,b6],f [b11,f [z,b9,b8,b11,b9,b9],f [b1,b50,b8,b1,b1,b1],b41,b3,b4,b11,b11,b11,b11],f [b14,b43,f [b1,f [b12,b12,b13,b12,b12],b32,b31,b1,b1,b1],b15,b3,b14,b14,b14,b14,b14],f [b16,b16,b52,b16,b3,b16,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g89 : Cover 52139733063963740 52762691042062830 :=
  viaPack 52139733063963740 52762691042062829 115687775436874767881172 3554 (factors [10,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [b6,f [b9,b12,b9,b9,b9],b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,f [b1,b1,b1,b1,b1,z,b1],b2,b11,b4,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g90 : Cover 52762691042062830 58293993729858157 :=
  viaPack 52762691042062830 58293993729858156 118519385464687195376763 3555 (factors [6,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b0,b1,b2,b3,b4,b10,b5,b5],f [b6,f [b9,b12,b6,b9,b9],f [b6,b12,b6,b1,b6,b6],b2,b3,b4,b10,b6,b6,b6],f [b11,f [z,b38,b8,b11,b9,b9],f [b1,b1,b1,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b15,b3,b14,b14,b14,b14,b14],f [b16,b16,b16,b2,b3,b16,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g91 : Cover 58293993729858157 59524343319658631 :=
  viaPack 58293993729858157 59524343319658630 131220033724945738912362 3564 (factors [8,4,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5,b5],f [b6,f [b9,b12,b9,b9,b9],b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,f [b1,b1,b1,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11],f [b14,b14,b14,b15,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g92 : Cover 59524343319658631 60925107752608061 :=
  viaPack 59524343319658631 60925107752608060 135401414319450040720264 3566 (factors [7,5,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,z,b5],f [b6,f [z,b9,b9,b9],b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,f [b1,b1,b1,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11],f [b14,b14,f [z,b14,b8,b1,b1,b1],b15,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g93 : Cover 60925107752608061 74617713258986665 :=
  viaPack 60925107752608061 74617713258986664 146445923903609792341321 3568 (factors [8,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [z,z,b1,b2,b3],f [z,b0,b1,b2,b3,b4,b10,b67,b5],f [b6,f [b9,b12,b6,b9,b9,b9],f [b6,b12,b8,b1,b6,b6],b63,b3,b4,b10,b6,b6,b6],f [b11,f [b9,b49,b8,b11,b9,b9],f [b1,b1,b1,b1,b1,b1,b1],b41,b3,b4,b11,b11,b11,b11,b11],f [b14,f [b9,b12,b8,b31,b14,b9],f [b1,b54,b32,b1,b1,b1],f [b2,b2,b8,b2,b2,b2,b2],b3,b4,b14,b14,b14,b14],f [b16,b16,f [b1,b1,b51,b31,b1,b1,b1],f [b2,b2,b8,b2,b2,b2],b3,b16,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g94 : Cover 74617713258986665 86161113672780517 :=
  viaPack 74617713258986665 86161113672780516 190720599807773806713566 3587 (factors [7,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b0,b1,b2,b3,b4,b10,b5,b5],f [b6,f [b9,b12,b9,b9,b6,b9],f [b6,b50,b8,b1,b6,b6],b2,b3,b4,b10,b6,b6,b6],f [b11,f [b9,b11,b8,b11,b9,b9],f [b1,b1,b1,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11,z,b11],f [b14,b14,f [b1,b14,b8,b1,b1,b1,z,b1],b15,b3,b4,b14,b14,b14,b14],f [b16,b16,b16,b33,b3,b16,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g95 : Cover 86161113672780517 98238784408877676 :=
  viaPack 86161113672780517 98238784408877675 228831026107189506150289 3600 (factors [9,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b0,b1,b2,b3,b4,b5,b5,b5],f [b6,f [z,b9,b9,b9,b9,b9],f [z,b50,b1,b1,b6,b6],b2,b3,b4,b10,b6,b6,b6],f [b11,f [b9,b11,b8,b11,b9,z,b9],f [b1,b1,b1,b31,b1,b1,b1],b41,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,f [b1,b14,b8,b1,b1,b1],b15,b14,b4,b14,b14,b14,b14],f [b16,b16,b16,b33,b3,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g96 : Cover 98238784408877676 105525382084125659 :=
  viaPack 98238784408877676 105525382084125658 263242218074200950093702 3612 (factors [8,4,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b0,b1,b2,b3,b4,b5,b5,b5],f [b6,f [z,b9,b9,b9,b9,b9],f [z,b69,b1,b1,b6,b6],b2,b3,b4,b10,b6,b6,b6],f [b11,f [b9,b11,b8,b9,b9,z,b9],f [b1,b12,b1,b31,b1,b1],b41,b3,b4,b10,b11,b11,b11],f [b14,b14,f [b1,b14,b8,b1,b1,b1,b1],b2,b14,b14,b14,b14,b14,b14],f [b16,b16,b16,b33,b3,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g97 : Cover 105525382084125659 121850215505216122 :=
  viaPack 105525382084125659 121850215505216121 301936962712257060065743 3619 (factors [8,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b0,b1,b2,b3,b4,b5,b5,b5],f [b6,f [z,b9,b9,b31,b9,b9],f [b6,b50,b1,b1,b6,b6],b2,b3,b4,b10,b6,b6,b6],f [b11,f [b9,b11,b8,b9,b9,z,b9],f [b1,b12,b1,b31,b1,b1,b1],b41,b3,b4,b10,b11,b11,b11],f [b14,b14,f [b1,b14,b8,b1,b1,b1,b1],b15,b3,b4,b14,b14,b14,b14,b14],f [b16,b16,b52,b33,b3,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g98 : Cover 121850215505216122 129241670509170776 :=
  viaPack 121850215505216122 129241670509170775 353786226732955877379703 3632 (factors [10,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b10,b5],f [b6,b34,b37,b2,b3,b4,b6,b6,b6,b6],f [b11,f [b9,b12,b8,b9,b9],b35,b2,b3,b11,b11,b11,b11,b11],f [b14,b14,f [b1,b1,b1,b1,b1,b1,b1],b2,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g99 : Cover 129241670509170776 136232682471331065 :=
  viaPack 129241670509170776 136232682471331064 377554169890238360326170 3637 (factors [7,6,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b10,b5],f [b6,f [z,b9,b8,b6,b9],b37,b2,b3,b4,b6,b6,b6,b6],f [b11,f [b9,b12,b8,b9,b9,b9],b35,b2,b3,b11,b11,b11,b11,b11],f [b14,b14,f [b1,b1,b1,b1,b1,b1,b1],b2,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g100 : Cover 136232682471331065 149235426517973329 :=
  viaPack 136232682471331065 149235426517973328 401310637738146441652743 3642 (factors [8,4,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b0,b1,b2,b3,b4,b10,b5],f [b6,f [z,b9,b8,b6,b9,b9],f [b6,b1,b1,b6,b6,b6,b6],b2,b3,b4,b10,b6,b6,b6],f [b11,f [b9,b12,b8,b9,b9,b9],f [b1,b12,b8,b31,b1,b1],b41,b3,b11,b10,b11,b11,b11],f [b14,b14,f [b1,b1,b1,b1,b1,b1,b1],b2,b3,b14,b14,b14,b14,b14,b14],f [b16,b16,b52,b33,b3,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g101 : Cover 149235426517973329 170154565869981410 :=
  viaPack 149235426517973329 170154565869981409 471836517425134379217449 3651 (factors [9,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b0,b1,b2,b3,b4,b10,b5],f [b6,f [z,b9,b8,b6,b9],f [b6,b1,b1,b6,b6,z,b6],b2,b3,b4,b10,b6,b6,b6],f [b11,f [b9,b12,b8,b9,b11,b9],f [b1,f [b12,f [b12,b48,b12,b12,b12],b12,b12,b12],b8,b1,b1,b1],b41,b3,b4,b11,b11,b11,b11],f [b14,b14,f [b1,b1,b1,b1,b1,b1,b1],b2,b3,b14,b14,b14,b14,b14,b14],f [b16,b16,b52,b33,b3,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g102 : Cover 170154565869981410 182775323257824183 :=
  viaPack 170154565869981410 182775323257824182 542823835446735273153138 3663 (factors [8,5,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b0,b1,b2,b3,b4,b10,b5],f [b6,f [z,b9,b8,b9,b9],b37,b2,b3,b4,b6,b6,b6],f [b11,f [b9,b12,b9,b9,b11,b9],f [b1,b35,b8,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11],f [b14,b14,f [b1,b1,b1,b31,b1,b1,b1],b15,b3,b14,b14,b14,b14,z,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g103 : Cover 182775323257824183 192223740052155667 :=
  viaPack 182775323257824183 192223740052155666 597771439217309042714150 3669 (factors [8,6,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b10,b5],f [b6,f [z,b12,b8,b9,b9],b37,b2,b3,b4,b6,b6,b6],f [b11,b38,f [z,b50,b8,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11],f [b14,b14,b39,b15,b3,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g104 : Cover 192223740052155667 211050764168251318 :=
  viaPack 192223740052155667 211050764168251317 641045500553033410775740 3674 (factors [7,5,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b0,b1,b2,b3,b4,b10,b5],f [b6,f [z,b7,b8,b9,b9],f [b6,b1,b1,b6,b6,b6,b6],b2,b3,b4,b6,b6,b6],f [b11,f [b9,b12,b9,b9,b11,b9],f [b1,b50,b8,b1,b1,b1],b41,b3,b4,b11,b11,b11,b11],f [b14,b14,f [b1,b1,b1,b31,b1,b1,b1],b15,b3,b14,b14,b14,b14,b14,b14],f [b16,b16,b16,b2,b3,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g105 : Cover 211050764168251318 219668599965196977 :=
  viaPack 211050764168251318 219668599965196976 729569366027181820398854 3683 (factors [10,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [b6,f [z,b12,b8,b9,b9],b37,b2,b3,b4,b6,b6,b6],f [b11,b38,f [z,b50,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g106 : Cover 219668599965196977 258483341018341551 :=
  viaPack 219668599965196977 258483341018341550 772182446163186120945880 3686 (factors [8,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b0,b1,b2,b3,b4,b10,b5,b5],f [b6,f [b9,b7,b8,b9,b9],f [b6,b1,b1,b6,b1,b6,b6],b2,b3,b4,b10,b6,b6,b6],f [b11,f [b9,b12,b9,b11,b11,b9],f [b1,b35,b8,b1,b1,b1],b41,b3,b4,b11,b11,b11,b11],f [b14,b43,f [b1,b1,b32,b31,b1,b1,b1],b15,b3,b14,b14,b14,b14,b14,b14],f [b16,b16,b52,b33,b3,b16,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g107 : Cover 258483341018341551 269037991213145594 :=
  viaPack 258483341018341551 269037991213145593 934254923024451398722312 3701 (factors [9,6,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b10,b5,b5],f [b6,f [b9,b12,b6,b9,b9],b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,f [b1,b50,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g108 : Cover 269037991213145594 310658313298291559 :=
  viaPack 269037991213145594 310658313298291558 1005760224862092401342274 3705 (factors [7,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b0,b1,b2,b3,b4,b10,b5,b5],f [b6,f [b9,b12,b8,b9,b9],f [b6,b12,b6,b6,b1,b6],b2,b3,b4,b10,b6,b6,b6],f [b11,f [z,b9,b8,b11,b9,b9],f [b1,b50,b8,b1,b1,b1,b1],b41,b3,b4,b11,b11,b11,b11,b11],f [b14,b43,f [b1,b12,b32,b31,b1,b1],b15,b3,b14,b14,b14,b14,b14],f [b16,b16,b52,b2,b3,b16,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g109 : Cover 310658313298291559 365550646515648366 :=
  viaPack 310658313298291559 365550646515648365 1206856497204073448433607 3718 (factors [9,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b0,b1,b2,b3,b4,b10,b5,b5],f [b6,f [b9,b12,b8,b9,b9],f [b6,b12,b6,b1,b1,b6],b2,b3,b4,b10,b6,b6,b6],f [b11,f [z,b9,b8,b11,b9,b9],f [b1,b50,b1,b1,b1,b1,b1],b41,b3,b4,b11,b11,b11,b11,b11],f [b14,b43,f [b1,f [b12,f [b12,b60,b12,b12,b12],b12,b58,b12],b8,b31,b1,b1],b15,b3,b4,b14,b14,b14,b14],f [b16,b16,b52,b33,b3,b16,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g110 : Cover 365550646515648366 368080438960483140 :=
  viaPack 365550646515648366 368080438960483139 1444740825191859489392436 3733 (factors [10,6,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [b6,b34,b1,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,f [b1,b1,b1,b1,b1,z,b1],b2,b3,b4,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g111 : Cover 368080438960483140 380477175967244074 :=
  viaPack 368080438960483140 380477175967244073 1520582073123537907905970 3734 (factors [7,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [b6,b34,b1,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,f [b1,b1,b1,b1,b1,z,b1],b2,b3,b4,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g112 : Cover 380477175967244074 439337199930393953 :=
  viaPack 380477175967244074 439337199930393952 1592569025768522123293089 3737 (factors [8,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b0,b1,b2,b3,b4,b10,b5,b5],f [b6,f [b9,b12,b6,b9,b9,b9],f [b6,b12,b8,b1,b6,b6],b2,b3,b4,b10,b6,b6,b6],f [b11,f [z,b7,b8,b11,b9,b9],f [b1,b1,b1,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,f [b1,b54,b8,b1,b1,b1],b15,b3,b4,b14,b14,b14,b14],f [b16,b16,b16,b33,b3,b16,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g113 : Cover 439337199930393953 450804629876416566 :=
  viaPack 439337199930393953 450804629876416565 1866342222338172369808176 3750 (factors [10,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5,b5],f [b6,b34,b37,b2,b3,b4,b6,b6,b6,b6],f [b11,b38,f [b1,b1,b1,b1,b1,b1,b1],b2,b3,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g114 : Cover 450804629876416566 491193922044388377 :=
  viaPack 450804629876416566 491193922044388376 1948578388859128333157821 3753 (factors [6,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5,b5],f [b6,f [b9,b9,b9,b9,b9,b9],b37,b2,b3,b4,b10,b6,b6,b6],f [b11,f [z,b11,b8,b11,b9],f [b1,b1,b1,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,f [b1,b14,b8,b1,b1,b1],b15,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g115 : Cover 491193922044388377 508576212260729909 :=
  viaPack 491193922044388377 508576212260729908 2140629532103817317124926 3761 (factors [8,4,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [b6,f [z,b9,b9,b9,z,b9],b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,f [b1,b1,b1,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g116 : Cover 508576212260729909 520544348822157427 :=
  viaPack 508576212260729909 520544348822157426 2226715391364607243964773 3764 (factors [7,5,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [b6,b34,b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,f [b1,b1,b1,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g117 : Cover 520544348822157427 637534021551811666 :=
  viaPack 520544348822157427 637534021551811665 2407892938749024680509692 3766 (factors [8,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [f [z,z,b1,b2],f [z,b0,b1,b2,b3,b4,b10,b67,b5],f [b6,f [b9,b9,b9,b9,b9,b9],f [z,b50,b8,b1,b6,b6],b2,b3,b4,b10,b6,b6,b6],f [b11,f [b9,b11,b8,b11,b9,b9],f [b1,b1,b1,b1,b1,b1,b1],b41,b3,b4,b10,b11,b11,b11,b11],f [b14,f [b9,b12,b8,b31,b14,b9],f [b1,b54,b8,b1,b1,b1,b1],b15,b3,b4,b14,b14,b14,b14,b14],f [b16,b16,b52,b33,b3,b16,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g118 : Cover 637534021551811666 736160877920966279 :=
  viaPack 637534021551811666 736160877920966278 3136491121920577782924151 3785 (factors [7,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b0,b1,b2,b3,b4,b10,b5,b5],f [b6,f [z,b9,b9,b31,b9,b9],f [z,b1,b1,b1,b6,b6],b2,b3,b4,b10,b6,b6,b6],f [b11,f [b9,b11,b8,b9,b9,z,b9],f [b1,b1,b1,b31,b1,b1,b1],b41,b3,b4,b10,b11,b11,b11,b11],f [b14,b14,f [b1,b14,b1,b1,b1,b1,b1],b15,b3,b4,b14,b14,b14,b14,b14],f [b16,b16,b16,b33,b3,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g119 : Cover 736160877920966279 839352541924892345 :=
  viaPack 736160877920966279 839352541924892344 3763909685419650679022587 3798 (factors [9,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b0,b1,b2,b3,b4,b10,b5,b5],f [b6,f [z,b9,b9,b31,b9,b9],f [b6,b1,b1,b6,b6,b6],b2,b3,b4,b10,b6,b6,b6],f [b11,f [b9,b12,b8,b9,b9,b9],f [b1,b12,b32,b31,b1,b1],b41,b3,b4,b10,b11,b11,b11],f [b14,b14,f [b1,b14,b1,b1,b1,b1,b1],b2,b3,b14,b14,b14,b14,b14,b14],f [b16,b16,b16,b33,b3,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g120 : Cover 839352541924892345 901609259752833131 :=
  viaPack 839352541924892345 901609259752833130 4330972006529648022147469 3810 (factors [8,4,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b10,b5],f [b6,f [z,b9,b9,b6,b9,b9],b37,b2,b3,b4,b6,b6,b6],f [b11,b38,f [b1,b12,b8,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11],f [b14,b14,f [b1,b1,b1,b1,b1,b1,b1],b2,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g121 : Cover 901609259752833131 1041088697644314854 :=
  viaPack 901609259752833131 1041088697644314853 4967066832584462095795204 3817 (factors [8,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b0,b1,b2,b3,b4,b10,b5],f [b6,f [z,b9,b8,b6,b9,b9],f [b6,b1,b1,b6,b6,z,b6],b2,b3,b4,b10,b6,b6,z,b6],f [b11,f [b9,b12,b8,b9,b9,b9],f [b1,b12,b8,b1,b1,b1],b41,b3,b4,b10,b11,b11,b11],f [b14,b14,f [b1,b1,b1,b1,b1,b1,b1],b15,b3,b14,b14,b14,b14,b14,b14],f [b16,b16,b16,b16,b3,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g122 : Cover 1041088697644314854 1104241316881449418 :=
  viaPack 1041088697644314854 1104241316881449417 5821672704559525405210729 3830 (factors [10,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b10,b5],f [b6,f [z,b9,b8,b9,b9],b37,b2,b3,b4,b6,b6,b6],f [b11,b38,f [z,b50,b8,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g123 : Cover 1104241316881449418 1163972549269706592 :=
  viaPack 1104241316881449418 1163972549269706591 6281666364491360884319456 3836 (factors [7,6,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b10,b5,b5],f [b6,b34,b37,b2,b3,b4,b6,b6,b6],f [b11,b38,f [z,b50,b8,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g124 : Cover 1163972549269706592 1275068043103623332 :=
  viaPack 1163972549269706592 1275068043103623331 6604852497598356690151979 3840 (factors [8,4,4,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b10,b5,b5],f [b6,f [z,b7,b8,b9,b9],b37,b2,b3,b4,b10,b6,b6,b6],f [b11,f [b9,b9,b9,b9,b9,b9],f [z,b50,b8,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11],f [b14,b14,f [b1,b1,b1,b1,b1,b1,b1],b15,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g125 : Cover 1275068043103623332 1453801248075999721 :=
  viaPack 1275068043103623332 1453801248075999720 7764912575378463936166431 3849 (factors [9,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b0,b1,b2,b3,b4,b10,b5,b5],f [b6,f [z,b7,b8,b9,b9],b37,b2,b3,b4,b10,b6,b6,b6],f [b11,f [b9,b9,b9,b11,b9,b9],f [z,b50,b8,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b15,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g126 : Cover 1453801248075999721 1561633046466472280 :=
  viaPack 1453801248075999721 1561633046466472279 8935230112327719767845066 3861 (factors [8,5,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b10,b5,b5],f [b6,f [z,b12,b6,b9,b9],b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,f [b1,b50,b8,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g127 : Cover 1561633046466472280 1686756473368986669 :=
  viaPack 1561633046466472280 1686756473368986668 9948755664003826617653214 3868 (factors [8,6,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b10,b5,b5],f [b6,f [z,b12,b6,b9,b9],b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,f [b1,b1,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g128 : Cover 1686756473368986669 1803218519505666262 :=
  viaPack 1686756473368986669 1803218519505666261 10899947716181096573535218 3875 (factors [7,5,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5,b5],f [b6,f [b9,b12,b6,b9,b9],b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,f [b1,b1,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g129 : Cover 1803218519505666262 1876849340831301463 :=
  viaPack 1803218519505666262 1876849340831301462 12011135690031080583619808 3881 (factors [10,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5,b5],f [b6,b34,b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,b35,b2,b3,b4,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g130 : Cover 1876849340831301463 2208482633762898835 :=
  viaPack 1876849340831301463 2208482633762898834 12712918247792282818216742 3884 (factors [8,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b0,b1,b2,b3,b4,b10,b5,b5],f [b6,f [b9,b12,b6,b9,b9,z,b9],f [b6,b12,b6,b31,b6,b6],b2,b3,b4,b10,b6,b6,b6],f [b11,f [z,b9,b8,b11,b9,b9],f [b1,b50,b8,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b43,f [b1,b39,b32,b31,b1,b1,b1],b15,b3,b4,b14,b14,b14,b14],f [b16,b16,b52,b16,b3,b16,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g131 : Cover 2208482633762898835 2298661604557820991 :=
  viaPack 2208482633762898835 2298661604557820990 15554000178389430216944758 3900 (factors [9,6,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5,b5],f [b6,b34,b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,b35,b2,b3,b4,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g132 : Cover 2298661604557820991 2654265792334630079 :=
  viaPack 2298661604557820991 2654265792334630078 16561605883600432684114257 3903 (factors [7,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b0,b1,b2,b3,b4,b10,b5,b5],f [b6,f [b9,b12,b9,b9,b9],f [b6,b12,b6,b1,b6,b6],b2,b3,b4,b10,b6,b6,b6],f [b11,f [z,b38,b8,b11,b9,b9],f [b1,b1,b1,b1,b1,b1,b1],b2,b3,b4,b10,b11,b11,b11,b11],f [b14,b14,f [b1,b54,b8,b1,b1,b1],b15,b3,b4,b14,b14,b14,b14],f [b16,b16,b16,b33,b3,b16,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g133 : Cover 2654265792334630079 3123266092932944560 :=
  viaPack 2654265792334630079 3123266092932944559 19876042528344681429308005 3916 (factors [9,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b0,b1,b2,b3,b4,b10,b5,b5],f [b6,f [b9,b12,b9,b9,b9,b9],f [b6,b12,b8,b1,b6,b6],b2,b3,b4,b10,b6,b6,b6],f [b11,f [z,b7,b8,b11,b9,b9],f [b1,b1,b1,b1,b1,b1,b1],b41,b3,b4,b10,b11,b11,b11,b11],f [b14,b14,f [b1,b54,b8,b1,b1,b1,z,b1],b15,b3,b4,b14,b14,b14,b14,b14],f [b16,b16,b16,b33,b3,b16,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g134 : Cover 3123266092932944560 3250798416471970722 :=
  viaPack 3123266092932944560 3250798416471970721 24061881335439674337466820 3932 (factors [10,6,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [b6,b34,b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,b35,b2,b3,b4,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g135 : Cover 3250798416471970722 3753698681662602925 :=
  viaPack 3250798416471970722 3753698681662602924 26232023725539355034874586 3935 (factors [8,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b0,b1,b2,b3,b4,b10,b5,b5],f [b6,f [z,b9,b9,b9,b9,b9],b37,b2,b3,b4,b10,b6,b6,b6],f [b11,f [b9,b11,b8,b11,b9],f [b1,b1,b1,b1,b1,b1,b1],b2,b3,b4,b10,b11,b11,b11,b11],f [b14,b14,f [b1,b14,b8,b1,b1,b1],b15,b3,b4,b14,b14,b14,b14,b14],f [b16,b16,b16,b33,b3,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g136 : Cover 3753698681662602925 3981398688501945118 :=
  viaPack 3753698681662602925 3981398688501945117 30748858025740311909721891 3948 (factors [10,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b10,b5],f [b6,b34,b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,f [b1,b12,b1,b31,b1,b1],b2,b3,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g137 : Cover 3981398688501945118 4196762709624461722 :=
  viaPack 3981398688501945118 4196762709624461721 33179518904337434729666349 3954 (factors [7,6,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [b6,b34,b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,f [b1,b12,b1,b31,b1,b1],b2,b3,b4,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g138 : Cover 4196762709624461722 4520324250595327508 :=
  viaPack 4196762709624461722 4520324250595327507 35272984336650179437360560 3959 (factors [8,4,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b10,b5],f [b6,f [z,b9,b9,b9,b9,b9],b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,f [b1,b12,b1,b31,b1,b1],b2,b3,b4,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g139 : Cover 4520324250595327508 4597323209115641982 :=
  viaPack 4520324250595327508 4597323209115641981 38338172940905201976050485 3966 (factors [7,5,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [b6,b34,b37,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g140 : Cover 4597323209115641982 5630548022493904387 :=
  viaPack 4597323209115641982 5630548022493904386 41015485941890524926908208 3967 (factors [9,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b0,b1,b2,b3,b4,b10,b5,b5],f [b6,f [z,b9,b9,b31,b9,b9],f [b6,b50,b1,b1,b6,b6],b2,b3,b4,b10,b67,b6,b6,b6],f [b11,f [b9,b11,b8,b9,b9,b9,b9],f [b1,b12,b32,b31,b1,b1,b1],b41,b3,b4,b10,b11,b11,b11],f [b14,b43,f [b1,b14,b8,b1,b1,b1,b1],b15,b3,b4,b14,b14,b14,b14,b14],f [b16,b16,b52,b33,b3,b16,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g141 : Cover 5630548022493904387 5666526331205568755 :=
  viaPack 5630548022493904387 5666526331205568754 52557291055131423506080927 3986 (factors [8,6,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g142 : Cover 5666526331205568755 6501596832943941444 :=
  viaPack 5666526331205568755 6501596832943941443 54008428710829741028662310 3987 (factors [7,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b10,b5,b5],f [b6,f [z,b9,b8,b6,b9],b37,b2,b3,b4,b10,b6,b6,b6],f [b11,f [b9,b12,b8,b9,b9,b9],f [b1,b12,b8,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11],f [b14,b14,f [b1,b1,b1,b1,b1,b1,b1],b15,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g143 : Cover 6501596832943941444 6543141005383275205 :=
  viaPack 6501596832943941444 6543141005383275204 63457054318613211594039145 3999 (factors [10,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g144 : Cover 6543141005383275205 7269006240379998604 :=
  viaPack 6543141005383275205 7269006240379998603 64821063002011664521292681 4000 (factors [9,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b10,b5,b5],f [b6,f [z,b9,b8,b9,b9],b37,b2,b3,b4,b6,b6,b6,b6],f [b11,b38,f [b1,b12,b8,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g145 : Cover 7269006240379998604 7962797377003890236 :=
  viaPack 7269006240379998604 7962797377003890235 72795859538957233284479192 4010 (factors [8,5,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b10,b5,b5],f [b6,f [z,b9,b8,b9,b9],b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,f [b1,b50,b8,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g146 : Cover 7962797377003890236 8013678389135172061 :=
  viaPack 7962797377003890236 8013678389135172060 82183410782563732746844577 4018 (factors [9,6,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g147 : Cover 8013678389135172061 9253398750332556316 :=
  viaPack 8013678389135172061 9253398750332556315 85554372875508987822963285 4019 (factors [8,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b10,b5,b5],f [b6,f [z,b7,b8,b9,b9],b37,b2,b3,b4,b10,b6,b6,b6],f [b11,f [b9,b12,b9,b11,b11,b9],f [b1,b50,b8,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,f [b1,b1,b1,b31,b1,b1,b1],b15,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g148 : Cover 9253398750332556316 9814711508074912808 :=
  viaPack 9253398750332556316 9814711508074912807 100293698255131833896920857 4032 (factors [10,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5,b5],f [b6,b34,b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g149 : Cover 9814711508074912808 10279927210120056297 :=
  viaPack 9814711508074912808 10279927210120056296 107044141568871278921966971 4037 (factors [7,6,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5,b5],f [b6,b34,b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g150 : Cover 10279927210120056297 11261096044987808774 :=
  viaPack 10279927210120056297 11261096044987808773 113835064579684397813588953 4042 (factors [9,5,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b10,b5,b5],f [b6,f [z,b12,b6,b9,b9],b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,f [b1,b50,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g151 : Cover 11261096044987808774 11333052662411137510 :=
  viaPack 11261096044987808774 11333052662411137509 127162599128486677174064381 4050 (factors [10,6,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g152 : Cover 11333052662411137510 12921668137035536173 :=
  viaPack 11333052662411137510 12921668137035536172 133786460529905864563380646 4051 (factors [9,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b10,b5,b5],f [b6,f [b9,b12,b6,b9,b9],b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,f [b1,b50,b1,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b15,b3,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g153 : Cover 12921668137035536173 13880098125498834474 :=
  viaPack 12921668137035536173 13880098125498834473 153978985322733758952092119 4063 (factors [8,5,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5,b5],f [b6,b34,b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,f [b1,b1,b1,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g154 : Cover 13880098125498834474 14992219469969158025 :=
  viaPack 13880098125498834474 14992219469969158024 169580933206152095002192161 4069 (factors [8,6,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5,b5],f [b6,b34,b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,f [b1,b1,b1,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g155 : Cover 14992219469969158025 16027356778270344122 :=
  viaPack 14992219469969158025 16027356778270344121 185812926778934356880195185 4076 (factors [7,5,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5,b5],f [b6,b34,b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,f [b1,b1,b1,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g156 : Cover 16027356778270344122 16681801833319216522 :=
  viaPack 16027356778270344122 16681801833319216521 207015847041383049448385547 4083 (factors [10,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g157 : Cover 16681801833319216522 19629423016149825615 :=
  viaPack 16681801833319216522 19629423016149825614 219116341482903533452628787 4086 (factors [8,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b0,b1,b2,b3,b4,b10,b5,b5],f [b6,f [b9,b9,b9,b9,b9,b9],f [z,b12,b8,b1,b6,b6],b2,b3,b4,b10,b6,b6,b6],f [b11,f [z,b11,b8,b11,b9,b9],f [b1,b1,b1,b1,b1,b1,b1],b2,b3,b4,b10,b11,b11,b11,b11],f [b14,b14,f [b1,b54,b8,b1,b1,b1],b15,b3,b4,b14,b14,b14,b14,b14],f [b16,b16,b16,b33,b3,b16,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g158 : Cover 19629423016149825615 20430951240928518258 :=
  viaPack 19629423016149825615 20430951240928518257 265206643365382835213393432 4101 (factors [9,6,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g159 : Cover 20430951240928518258 23591630397500397149 :=
  viaPack 20430951240928518258 23591630397500397148 285498807331170114040476404 4105 (factors [7,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b10,b5,b5],f [b6,f [z,b9,b9,b9,b9,b9],b37,b2,b3,b4,b10,b6,b6,b6,b6],f [b11,f [z,b11,b8,b9,b9],f [b1,b1,b1,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11],f [b14,b14,f [b1,b14,b8,b1,b1,b1,b1],b15,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g160 : Cover 23591630397500397149 27760196250997668947 :=
  viaPack 23591630397500397149 27760196250997668946 342681478720824763833226005 4118 (factors [9,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b0,b1,b2,b3,b4,b10,b5,b5],f [b6,f [z,b9,b9,b9,b9,b9],f [z,b50,b8,b1,b6,b6],b2,b3,b4,b10,b6,b6,b6,b6],f [b11,f [b9,b11,b8,b9,b9,z,b9],f [b1,b1,b1,b31,b1,b1,b1],b2,b3,b4,b10,b11,b11,b11,b11],f [b14,b14,f [b1,b14,b8,b1,b1,b1,b1],b15,b3,b4,b14,b14,b14,b14,b14],f [b16,b16,b16,b33,b3,b16,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g161 : Cover 27760196250997668947 28893728337104526743 :=
  viaPack 27760196250997668947 28893728337104526742 410410112719401980438636688 4133 (factors [10,6,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b37,b2,b3,b4,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g162 : Cover 28893728337104526743 33363603666638433043 :=
  viaPack 28893728337104526743 33363603666638433042 452324501356310821041423513 4137 (factors [8,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b10,b5,b5],f [b6,f [z,b9,b9,b31,b9,b9],b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,f [b1,b12,b1,b31,b1,b1],b2,b3,b4,b11,b11,b11,b11],f [b14,b14,f [b1,b1,b1,b1,b1,b1,b1],b15,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g163 : Cover 33363603666638433043 35387445596250595723 :=
  viaPack 33363603666638433043 35387445596250595722 530312548382229874171871204 4150 (factors [10,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5,b5],f [b6,b34,b37,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g164 : Cover 35387445596250595723 37301642886482384356 :=
  viaPack 35387445596250595723 37301642886482384355 572263241329946844205738391 4156 (factors [7,6,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5,b5],f [z,b34,b37,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g165 : Cover 37301642886482384356 40861902481857036515 :=
  viaPack 37301642886482384356 40861902481857036514 608416969072014613061703521 4161 (factors [8,4,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b10,b5,b5],f [b6,b34,b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,f [b1,b12,b8,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g166 : Cover 40861902481857036515 50045405499957649564 :=
  viaPack 40861902481857036515 50045405499957649563 707447431870867873544902437 4169 (factors [9,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b0,b1,b2,b3,b4,b10,b5,b5],f [b6,f [z,b9,b8,b6,b9,b9],f [b6,b1,b1,b6,b6,b6,b6],b2,b3,b4,b10,b6,b6,b6,b6],f [b11,f [b9,b12,b8,b9,b11,b9],f [b1,b12,b8,b1,b1,b1],b41,b3,b4,b10,b11,b11,b11,b11],f [b14,b14,f [b1,b1,b1,b1,b1,b1,b1],b15,b3,b14,b14,b14,b14,b14,b14,b14],f [b16,b16,b52,b33,b3,b16,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g167 : Cover 50045405499957649564 51624511764920562548 :=
  viaPack 50045405499957649564 51624511764920562547 906715000562309484647629559 4188 (factors [8,6,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g168 : Cover 51624511764920562548 57787456674209053485 :=
  viaPack 51624511764920562548 57787456674209053484 949172632693599481782759040 4191 (factors [7,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b10,b5,b5],f [b6,b34,b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,f [z,b50,b8,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g169 : Cover 57787456674209053485 59610851528519778123 :=
  viaPack 57787456674209053485 59610851528519778122 1094880445630901186162998260 4201 (factors [10,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g170 : Cover 59610851528519778123 64608340685177680864 :=
  viaPack 59610851528519778123 64608340685177680863 1139352673691961744218144889 4204 (factors [9,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5,b5],f [b6,b34,b37,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g171 : Cover 64608340685177680864 70774891192501191446 :=
  viaPack 64608340685177680864 70774891192501191445 1242491192242384522120567249 4211 (factors [8,5,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b10,b5,b5],f [b6,b34,b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,f [z,b50,b8,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g172 : Cover 70774891192501191446 73008084688840065144 :=
  viaPack 70774891192501191446 73008084688840065143 1418235354712822037339667136 4220 (factors [9,6,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g173 : Cover 73008084688840065144 84302474696241613567 :=
  viaPack 73008084688840065144 84302474696241613566 1503971210694726369748779691 4223 (factors [8,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b10,b5,b5],f [b6,f [z,b12,b6,b9,b9],b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,f [b1,b1,b1,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g174 : Cover 84302474696241613567 89416277292779667185 :=
  viaPack 84302474696241613567 89416277292779667184 1763457001674041778169040849 4236 (factors [10,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5,b5],f [z,b34,b37,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g175 : Cover 89416277292779667185 91369991639399700678 :=
  viaPack 89416277292779667185 91369991639399700677 1882272782439221325940662039 4241 (factors [7,6,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g176 : Cover 91369991639399700678 100090810999915299127 :=
  viaPack 91369991639399700678 100090810999915299126 1943507274502233228081338604 4243 (factors [9,5,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b10,b5,b5],f [b6,b34,b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,f [b1,b1,b1,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g177 : Cover 100090810999915299127 103249023529841125096 :=
  viaPack 100090810999915299127 103249023529841125095 2195113688744703487087581687 4252 (factors [10,6,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g178 : Cover 103249023529841125096 117721999294207504529 :=
  viaPack 103249023529841125096 117721999294207504528 2352555543586457728037138996 4255 (factors [9,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b10,b5,b5],f [b6,f [z,b9,b9,b9,z,b9],b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,f [b1,b1,b1,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g179 : Cover 117721999294207504529 126453712044362420350 :=
  viaPack 117721999294207504529 126453712044362420349 2708165555028365933151606116 4267 (factors [8,5,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [b6,b34,b37,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g180 : Cover 126453712044362420350 136585619685107959871 :=
  viaPack 126453712044362420350 136585619685107959870 2982671860428920351051349369 4273 (factors [8,6,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [b6,b34,b37,b2,b3,b4,b6,b6,b6,b6],f [b11,b38,b35,b2,b3,b4,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g181 : Cover 136585619685107959871 146016169377680130288 :=
  viaPack 136585619685107959871 146016169377680130287 3268444201259051781349295204 4280 (factors [7,5,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5,b5],f [b6,b34,b37,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g182 : Cover 146016169377680130288 151978447582902316573 :=
  viaPack 146016169377680130288 151978447582902316572 3641461114880564630862837273 4287 (factors [10,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g183 : Cover 151978447582902316573 178832554585559334369 :=
  viaPack 151978447582902316573 178832554585559334368 3854359578525231887862261645 4290 (factors [8,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b10,b5,b5],f [b6,f [z,b9,b9,b9,b9,b9],b37,b2,b3,b4,b10,b6,b6,b6,b6],f [b11,f [b9,b11,b8,b11,b9,z,b9],f [b1,b1,b1,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,f [b1,b14,b8,b1,b1,b1,b1],b15,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g184 : Cover 178832554585559334369 186134824239215055290 :=
  viaPack 178832554585559334369 186134824239215055289 4665895646194088893866506285 4305 (factors [9,6,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g185 : Cover 186134824239215055290 214929981760148981737 :=
  viaPack 186134824239215055290 214929981760148981736 5022828138916836233439087507 4309 (factors [7,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b10,b5,b5],f [b6,f [z,b9,b9,b9,b9,b9],b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,f [b1,b12,b1,b31,b1,b1],b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g186 : Cover 214929981760148981737 252907424088724840700 :=
  viaPack 214929981760148981737 252907424088724840699 6029607098737623377413390705 4322 (factors [9,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b10,b5,b5],f [b6,f [z,b9,b9,b6,b9,b9],b37,b2,b3,b4,b10,b6,b6,b6,b6],f [b11,f [b9,b12,b8,b9,b9,b9,b9],f [b1,b12,b1,b31,b1,b1],b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,f [b1,b1,b1,b1,b1,b1,b1],b15,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g187 : Cover 252907424088724840700 263234392869030244758 :=
  viaPack 252907424088724840700 263234392869030244757 7222767721499308290012524296 4337 (factors [10,6,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g188 : Cover 263234392869030244758 303956895165804633146 :=
  viaPack 263234392869030244758 303956895165804633145 7959762402655285674647381476 4341 (factors [8,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b10,b5,b5],f [b6,f [z,b9,b8,b9,b9],b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,f [b1,b12,b8,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g189 : Cover 303956895165804633146 322394972640223472605 :=
  viaPack 303956895165804633146 322394972640223472604 9333935980234938031744728090 4354 (factors [10,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g190 : Cover 322394972640223472605 339834139910258184987 :=
  viaPack 322394972640223472605 339834139910258184986 10072740173960968061619360503 4360 (factors [7,6,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g191 : Cover 339834139910258184987 372269648478430110579 :=
  viaPack 339834139910258184987 372269648478430110578 10709958176820484093838037685 4365 (factors [8,4,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5,b5],f [b6,b34,b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g192 : Cover 372269648478430110579 455935342748706949719 :=
  viaPack 372269648478430110579 455935342748706949718 12452636259405708307041209883 4373 (factors [9,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b0,b1,b2,b3,b4,b10,b5,b5],f [b6,f [z,b12,b8,b9,b9],f [b6,b1,b1,b6,b6,b6,b6],b2,b3,b4,b10,b6,b6,b6],f [b11,f [b9,b12,b9,b11,b11,b9],f [b1,b50,b8,b1,b1,b1],b41,b3,b4,b10,b11,b11,b11,b11],f [b14,b14,f [b1,b1,b1,b31,b1,b1,b1],b15,b3,b4,b14,b14,b14,b14,b14,b14],f [b16,b16,b16,b33,b3,b16,b16,b16,b16,b16,b16],b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g193 : Cover 455935342748706949719 487024669941894750678 :=
  viaPack 455935342748706949719 487024669941894750677 15963399211717240360832420016 4392 (factors [8,6,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g194 : Cover 487024669941894750678 526468785738060489516 :=
  viaPack 487024669941894750678 526468785738060489515 17290244778443102426561494716 4398 (factors [7,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g195 : Cover 526468785738060489516 562367648585883148093 :=
  viaPack 526468785738060489516 562367648585883148092 19278141465441986606389650503 4405 (factors [10,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g196 : Cover 562367648585883148093 588609996471037522644 :=
  viaPack 562367648585883148093 588609996471037522643 20756920082493866134469680302 4411 (factors [9,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g197 : Cover 588609996471037522644 644789945280446945210 :=
  viaPack 588609996471037522644 644789945280446945209 21879959714155728475298067209 4415 (factors [8,5,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5,b5],f [b6,b34,b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g198 : Cover 644789945280446945210 688756893442107801385 :=
  viaPack 644789945280446945210 688756893442107801384 24975577222672335662031290085 4424 (factors [9,6,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g199 : Cover 688756893442107801385 795307955670022655073 :=
  viaPack 688756893442107801385 795307955670022655072 27403046845864425135486429049 4430 (factors [8,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b10,b5,b5],f [b6,f [b9,b9,b9,b9,b9,b9],b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,f [b1,b1,b1,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g200 : Cover 795307955670022655073 832420239957720880093 :=
  viaPack 795307955670022655073 832420239957720880092 32135998238460990432487879463 4443 (factors [10,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g201 : Cover 832420239957720880093 911870685497413899438 :=
  viaPack 832420239957720880093 911870685497413899437 34233457150448466289754478010 4447 (factors [9,5,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5,b5],f [b6,b34,b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,b35,b2,b3,b4,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g202 : Cover 911870685497413899438 974049339883789501356 :=
  viaPack 911870685497413899438 974049339883789501355 38667871432203272337248513880 4456 (factors [10,6,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g203 : Cover 974049339883789501356 1085343206094347990288 :=
  viaPack 974049339883789501356 1085343206094347990287 42875417669328952751499803707 4462 (factors [9,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5,b5],f [b6,b34,b37,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g204 : Cover 1085343206094347990288 1177219992942075045288 :=
  viaPack 1085343206094347990288 1177219992942075045287 48294285673691264739057146289 4472 (factors [8,5,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5,b5],f [z,b34,b37,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g205 : Cover 1177219992942075045288 1192961933505033982609 :=
  viaPack 1177219992942075045288 1192961933505033982608 53003030258761180391976568019 4479 (factors [10,5,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b5,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],b14,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g206 : Cover 1192961933505033982609 1288546159019567541451 :=
  viaPack 1192961933505033982609 1288546159019567541450 54369197724578517501195384557 4480 (factors [8,6,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5,b5],f [z,b34,b37,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g207 : Cover 1288546159019567541451 1377513786884215602770 :=
  viaPack 1288546159019567541451 1377513786884215602769 60238061089647032184094527603 4488 (factors [7,5,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g208 : Cover 1377513786884215602770 1433761806976354019720 :=
  viaPack 1377513786884215602770 1433761806976354019719 66383997397146240138559502796 4494 (factors [10,5,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b5,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],b14,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g209 : Cover 1433761806976354019720 1687102945757649444277 :=
  viaPack 1433761806976354019720 1687102945757649444276 70266250687715101412789953461 4497 (factors [8,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b10,b5,b5],f [b6,f [z,b9,b9,b31,b9,b9],b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,f [b1,b12,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b15,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g210 : Cover 1687102945757649444277 1755992419891427026560 :=
  viaPack 1687102945757649444277 1755992419891427026559 85073228179542054698115861137 4512 (factors [9,6,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],b14,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g211 : Cover 1755992419891427026560 2027645392638515499345 :=
  viaPack 1755992419891427026560 2027645392638515499344 91580767156975032044457914965 4516 (factors [7,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b10,b5,b5],f [b6,f [z,b9,b9,b6,b9],b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,f [b1,b12,b8,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g212 : Cover 2027645392638515499345 2385923867010067965218 :=
  viaPack 2027645392638515499345 2385923867010067965217 109949168381241547518980849618 4529 (factors [9,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b10,b5,b5],f [b6,f [z,b9,b8,b6,b9],b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,f [b1,b12,b8,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b15,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g213 : Cover 2385923867010067965218 2483348295634806746090 :=
  viaPack 2385923867010067965218 2483348295634806746089 131728814700507033547340311600 4544 (factors [10,6,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g214 : Cover 2483348295634806746090 2867523613952708039440 :=
  viaPack 2483348295634806746090 2867523613952708039439 145162069410938262553084103643 4548 (factors [8,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b10,b5,b5],f [b6,b34,b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,f [z,b50,b8,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g215 : Cover 2867523613952708039440 3041468088957773249018 :=
  viaPack 2867523613952708039440 3041468088957773249017 170250059360245107179874046154 4561 (factors [10,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g216 : Cover 3041468088957773249018 3205988863942059797943 :=
  viaPack 3041468088957773249018 3205988863942059797942 183733550229827085878677278306 4567 (factors [7,6,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g217 : Cover 3205988863942059797943 3511984839782854053120 :=
  viaPack 3205988863942059797943 3511984839782854053119 195369476721777531301055418368 4572 (factors [8,4,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5,b5],f [b6,b34,b37,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g218 : Cover 3511984839782854053120 4301285420929062059160 :=
  viaPack 3511984839782854053120 4301285420929062059159 227154285060797569629645962918 4580 (factors [9,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b10,b5,b5],f [b6,f [z,b12,b6,b9,b9],b37,b2,b3,b4,b10,b6,b6,b6,b6],f [b11,f [z,b9,b8,b11,b9,b9],f [b1,b1,b1,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,f [b1,b12,b32,b1,b1,b1],b15,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g219 : Cover 4301285420929062059160 4645919247147226120499 :=
  viaPack 4301285420929062059160 4645919247147226120498 291246254007947605399802105779 4599 (factors [8,6,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g220 : Cover 4645919247147226120499 4966696591269613492179 :=
  viaPack 4645919247147226120499 4966696591269613492178 319185467970421111191556570265 4606 (factors [7,5,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g221 : Cover 4966696591269613492179 5364645455947428944724 :=
  viaPack 4966696591269613492179 5364645455947428944723 351754938305788290290052237394 4612 (factors [10,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g222 : Cover 5364645455947428944724 5552935600847672142267 :=
  viaPack 5364645455947428944724 5552935600847672142266 383222188770780719719825595467 4619 (factors [9,4,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b5,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],b14,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g223 : Cover 5552935600847672142267 6082936177915546498035 :=
  viaPack 5552935600847672142267 6082936177915546498034 399273243642747931573942947928 4622 (factors [8,5,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5,b5],f [z,b34,b37,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g224 : Cover 6082936177915546498035 6570322009005806458533 :=
  viaPack 6082936177915546498035 6570322009005806458532 455778562257740670131090364403 4631 (factors [9,6,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g225 : Cover 6570322009005806458533 7586754361124050230850 :=
  viaPack 6570322009005806458533 7586754361124050230849 505976650715548858820108175904 4638 (factors [8,5,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b10,b5,b5],f [b6,b34,b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,f [b1,b12,b1,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g226 : Cover 7586754361124050230850 7853036837703169418715 :=
  viaPack 7586754361124050230850 7853036837703169418714 593464645063814176425338118879 4651 (factors [10,4,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b5,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],b14,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g227 : Cover 7853036837703169418715 8602570841858124118319 :=
  viaPack 7853036837703169418715 8602570841858124118318 624850925366360672208177929071 4654 (factors [9,5,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5,b5],f [z,b34,b37,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g228 : Cover 8602570841858124118319 9291838494294452240998 :=
  viaPack 8602570841858124118319 9291838494294452240997 705833819547914127560515834166 4663 (factors [10,6,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g229 : Cover 9291838494294452240998 10239107328099900914268 :=
  viaPack 9291838494294452240998 10239107328099900914267 791848226719927076136708334406 4670 (factors [9,5,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g230 : Cover 10239107328099900914268 11105871201695344284534 :=
  viaPack 10239107328099900914268 11105871201695344284533 881670332852077597686133954099 4679 (factors [8,5,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g231 : Cover 11105871201695344284534 11380131541686075346275 :=
  viaPack 11105871201695344284534 11380131541686075346274 967696489614853965162168571519 4686 (factors [10,5,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b5,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],b14,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g232 : Cover 11380131541686075346275 12690707891234271973640 :=
  viaPack 11380131541686075346275 12690707891234271973639 1015344091078493985953198484582 4689 (factors [8,6,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5,b5],f [b6,b34,b37,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g233 : Cover 12690707891234271973640 13140644018011612917066 :=
  viaPack 12690707891234271973640 13140644018011612917065 1147032498690128601742943122858 4699 (factors [7,5,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b5,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],b14,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g234 : Cover 13140644018011612917066 14120916158556345054048 :=
  viaPack 13140644018011612917066 14120916158556345054047 1226334675239234328555951883190 4702 (factors [10,5,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g235 : Cover 14120916158556345054048 16093936367842286834171 :=
  viaPack 14120916158556345054048 16093936367842286834170 1352731277281306589852724452536 4709 (factors [8,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5,b5],f [b6,b34,b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g236 : Cover 16093936367842286834171 17294519644542502500383 :=
  viaPack 16093936367842286834171 17294519644542502500382 1589091167231740886491641086982 4721 (factors [9,6,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g237 : Cover 17294519644542502500383 19235933183652358787655 :=
  viaPack 17294519644542502500383 19235933183652358787654 1744127517723263872871126077429 4727 (factors [7,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5,b5],f [b6,b34,b37,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g238 : Cover 19235933183652358787655 19969991144563769419888 :=
  viaPack 19235933183652358787655 19969991144563769419887 1942073475655108928969766642049 4737 (factors [10,6,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],b14,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g239 : Cover 19969991144563769419888 22760263083372150692550 :=
  viaPack 19969991144563769419888 22760263083372150692549 2117189080786821202660062278227 4741 (factors [9,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5,b5],f [b6,b34,b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g240 : Cover 22760263083372150692550 24458144236039925972242 :=
  viaPack 22760263083372150692550 24458144236039925972241 2461181357130173639125283533404 4753 (factors [10,6,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g241 : Cover 24458144236039925972242 28241832317112690108096 :=
  viaPack 24458144236039925972242 28241832317112690108095 2765134387324205728923351723323 4759 (factors [8,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5,b5],f [b6,b34,b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,f [b1,b1,b1,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g242 : Cover 28241832317112690108096 29954986716845654129831 :=
  viaPack 28241832317112690108096 29954986716845654129830 3279200966746952194906378009365 4773 (factors [10,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],b14,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g243 : Cover 29954986716845654129831 31575328435107186125424 :=
  viaPack 29954986716845654129831 31575328435107186125423 3500570831383996214147808805297 4778 (factors [7,6,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],b14,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g244 : Cover 31575328435107186125424 34589039289085005000765 :=
  viaPack 31575328435107186125424 34589039289085005000764 3722512567153008534288886214281 4783 (factors [8,4,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5,b5],f [z,b34,b37,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g245 : Cover 34589039289085005000765 42362748475669035162144 :=
  viaPack 34589039289085005000765 42362748475669035162143 4327969100059607579525099546108 4791 (factors [9,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b10,b5,b5],f [b6,f [z,b9,b9,b9,b9,b9],b37,b2,b3,b4,b10,b6,b6,b6,b6],f [b11,f [z,b12,b8,b11,b9,b9],f [b1,b1,b1,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,f [b1,b14,b8,b1,b1,b1],b15,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g246 : Cover 42362748475669035162144 45756998023780643221890 :=
  viaPack 42362748475669035162144 45756998023780643221889 5550058724659392480730118656358 4810 (factors [8,6,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g247 : Cover 45756998023780643221890 48916288472079851944484 :=
  viaPack 45756998023780643221890 48916288472079851944483 6082895192032442992174287560830 4817 (factors [7,5,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g248 : Cover 48916288472079851944484 52835630252677856986108 :=
  viaPack 48916288472079851944484 52835630252677856986107 6703702236860890917631504944833 4823 (factors [10,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g249 : Cover 52835630252677856986108 54690073115279936242443 :=
  viaPack 52835630252677856986108 54690073115279936242442 7303994520121376661230196751675 4830 (factors [9,4,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b5,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],b14,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g250 : Cover 54690073115279936242443 59909973433691308259662 :=
  viaPack 54690073115279936242443 59909973433691308259661 7693764175759157916695055026389 4834 (factors [8,5,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g251 : Cover 59909973433691308259662 64710167178709493568181 :=
  viaPack 59909973433691308259662 64710167178709493568180 8687373251811295805664549357828 4842 (factors [9,6,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g252 : Cover 64710167178709493568181 74720864879867224214442 :=
  viaPack 64710167178709493568181 74720864879867224214441 9644564906982422797986749789049 4849 (factors [8,5,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5,b5],f [b6,b34,b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,f [b1,b12,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g253 : Cover 74720864879867224214442 77343443126805070758471 :=
  viaPack 74720864879867224214442 77343443126805070758470 11313892663310204457800225255243 4862 (factors [10,4,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b5,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],b14,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g254 : Cover 77343443126805070758471 84725496951338070324288 :=
  viaPack 77343443126805070758471 84725496951338070324287 12043156981963084400016653804392 4866 (factors [9,5,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g255 : Cover 84725496951338070324288 91513996047561286443780 :=
  viaPack 84725496951338070324288 91513996047561286443779 13456864544632828997963075408584 4874 (factors [10,6,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g256 : Cover 91513996047561286443780 100843512091784377317177 :=
  viaPack 91513996047561286443780 100843512091784377317176 15096936490218758838538388287848 4881 (factors [9,5,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g257 : Cover 100843512091784377317177 109380146230559872484885 :=
  viaPack 100843512091784377317177 109380146230559872484884 16811400617332774862434830375543 4890 (factors [8,5,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g258 : Cover 109380146230559872484885 112081297319800836321662 :=
  viaPack 109380146230559872484885 112081297319800836321661 18655521547522674692809961847041 4898 (factors [10,5,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b5,b1,b2,b3,b4,b5,b5],f [z,b6,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],b14,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g259 : Cover 112081297319800836321662 127540035850881812613810 :=
  viaPack 112081297319800836321662 127540035850881812613809 19361071518963437548763349507604 4900 (factors [8,6,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5,b5],f [b6,b34,b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g260 : Cover 127540035850881812613810 129420334357418987136362 :=
  viaPack 127540035850881812613810 129420334357418987136361 22311753903314723016710320033691 4912 (factors [7,5,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b5,b1,b2,b3,b4,b5,b5],f [z,b6,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],b14,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g261 : Cover 129420334357418987136362 141913451049767464083692 :=
  viaPack 129420334357418987136362 141913451049767464083691 23386264726731895212985396133815 4913 (factors [10,5,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g262 : Cover 141913451049767464083692 158506890758033570958324 :=
  viaPack 141913451049767464083692 158506890758033570958323 26313710002756517523160832590813 4922 (factors [8,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5,b5],f [z,b34,b37,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g263 : Cover 158506890758033570958324 173807771354684020730064 :=
  viaPack 158506890758033570958324 173807771354684020730063 30308021983243522125695285546396 4932 (factors [9,6,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g264 : Cover 173807771354684020730064 189451970610643116752539 :=
  viaPack 173807771354684020730064 189451970610643116752538 33931496840928059405586618152376 4940 (factors [7,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g265 : Cover 189451970610643116752539 200695927157751490598534 :=
  viaPack 189451970610643116752539 200695927157751490598533 37046502252061787190948957350272 4948 (factors [10,6,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g266 : Cover 200695927157751490598534 224162594639601672643324 :=
  viaPack 200695927157751490598534 224162594639601672643323 41192836983568359447429771190942 4954 (factors [9,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5,b5],f [z,b34,b37,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g267 : Cover 224162594639601672643324 245801307495636073276833 :=
  viaPack 224162594639601672643324 245801307495636073276832 46951948307734980761100464923500 4964 (factors [10,6,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g268 : Cover 245801307495636073276833 283826902099534928167384 :=
  viaPack 245801307495636073276833 283826902099534928167383 53804968821589907042126822859821 4972 (factors [8,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5,b5],f [b6,b34,b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,f [b1,b1,b1,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g269 : Cover 283826902099534928167384 301043890736627235897801 :=
  viaPack 283826902099534928167384 301043890736627235897800 63816090290615778790758266598941 4986 (factors [10,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],b14,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g270 : Cover 301043890736627235897801 317328123468868940350582 :=
  viaPack 301043890736627235897801 317328123468868940350581 68126998150936263025082297842687 4991 (factors [7,6,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],b14,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g271 : Cover 317328123468868940350582 347615542709368041460127 :=
  viaPack 317328123468868940350582 347615542709368041460126 72450232727309845836050582493042 4996 (factors [8,4,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5,b5],f [z,b34,b37,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g272 : Cover 347615542709368041460127 425740353149302392251075 :=
  viaPack 347615542709368041460127 425740353149302392251074 84232607865021183035512072622295 5004 (factors [9,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b10,b5,b5],f [b6,f [z,b9,b9,b9,b9,b9],b37,b2,b3,b4,b10,b6,b6,b6,b6],f [b11,f [b9,b12,b8,b9,b9,z,b9],f [b1,b12,b1,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,f [b1,b14,b8,b1,b1,b1,b1],b15,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g273 : Cover 425740353149302392251075 459852138934869840422885 :=
  viaPack 425740353149302392251075 459852138934869840422884 108033172132842599839619223247242 5023 (factors [8,6,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g274 : Cover 459852138934869840422885 491602614991272146553666 :=
  viaPack 459852138934869840422885 491602614991272146553665 118411892816895410607899383166398 5030 (factors [7,5,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g275 : Cover 491602614991272146553666 530991512402944578509663 :=
  viaPack 491602614991272146553666 530991512402944578509662 130499311365218851624751788791340 5036 (factors [10,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g276 : Cover 530991512402944578509663 549628432518570851550574 :=
  viaPack 530991512402944578509663 549628432518570851550573 143756962301444456864357912984761 5044 (factors [9,4,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b5,b1,b2,b3,b4,b5,b5],f [z,b6,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],b14,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g277 : Cover 549628432518570851550574 602087781473254471795601 :=
  viaPack 549628432518570851550574 602087781473254471795600 149785731270691709395632730648556 5047 (factors [8,5,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g278 : Cover 602087781473254471795601 650329131567969719248286 :=
  viaPack 602087781473254471795601 650329131567969719248285 169135926088207664197577695718982 5055 (factors [9,6,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g279 : Cover 650329131567969719248286 750935398345245735895998 :=
  viaPack 650329131567969719248286 750935398345245735895997 187778456503555039411342750232986 5062 (factors [8,5,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5,b5],f [b6,b34,b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,f [b1,b12,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g280 : Cover 750935398345245735895998 777291983533628361974022 :=
  viaPack 750935398345245735895998 777291983533628361974021 222728822370685817962043050183938 5076 (factors [10,4,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b5,b1,b2,b3,b4,b5,b5],f [z,b6,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],b14,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g281 : Cover 777291983533628361974022 851480706298604784502150 :=
  viaPack 777291983533628361974022 851480706298604784502149 234508641573639872339571518398220 5079 (factors [9,5,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g282 : Cover 851480706298604784502150 919704277869739680845769 :=
  viaPack 851480706298604784502150 919704277869739680845768 262051644093500118687067392025152 5087 (factors [10,6,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g283 : Cover 919704277869739680845769 1013464753719433527415198 :=
  viaPack 919704277869739680845769 1013464753719433527415197 293993862397376998843739860450489 5094 (factors [9,5,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g284 : Cover 1013464753719433527415198 1099256865037141703101147 :=
  viaPack 1013464753719433527415198 1099256865037141703101146 327413313776356721338311512253588 5103 (factors [8,5,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g285 : Cover 1099256865037141703101147 1126403097517868603843997 :=
  viaPack 1099256865037141703101147 1126403097517868603843996 363346596230507964940894153907568 5111 (factors [10,5,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b5,b1,b2,b3,b4,b5,b5],f [z,b6,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],b14,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g286 : Cover 1126403097517868603843997 1294389994058573700185788 :=
  viaPack 1126403097517868603843997 1294389994058573700185787 377086101439863069155861084476247 5113 (factors [8,6,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5,b5],f [b6,b34,b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,f [b1,b1,b1,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g287 : Cover 1294389994058573700185788 1300658263135939438496571 :=
  viaPack 1294389994058573700185788 1300658263135939438496570 441209440012939457240617615774275 5126 (factors [7,5,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b5,b1,b2,b3,b5,b5,b5],f [z,b6,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],b14,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g288 : Cover 1300658263135939438496571 1433255599697131519175816 :=
  viaPack 1300658263135939438496571 1433255599697131519175815 455517044398822201058906479913053 5126 (factors [10,5,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g289 : Cover 1433255599697131519175816 1592974537208833735528988 :=
  viaPack 1433255599697131519175816 1592974537208833735528987 512632814148623641899803036270062 5135 (factors [9,5,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5,b5],f [z,b34,b37,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g290 : Cover 1592974537208833735528988 1755372445122338178923722 :=
  viaPack 1592974537208833735528988 1755372445122338178923721 590408970909232815042965300999312 5145 (factors [9,6,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g291 : Cover 1755372445122338178923722 1763956224649029741548935 :=
  viaPack 1755372445122338178923722 1763956224649029741548934 657539177076083612025610605828694 5154 (factors [8,6,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b5,b1,b2,b3,b5,b5,b5],f [z,b6,b1,b2,b3,b4,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],b14,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g292 : Cover 1763956224649029741548935 1903968740813213642103491 :=
  viaPack 1763956224649029741548935 1903968740813213642103490 671074682102060864710124641828184 5154 (factors [7,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g293 : Cover 1903968740813213642103491 2026929507438867054830396 :=
  viaPack 1903968740813213642103491 2026929507438867054830395 721784801445018844847256207712392 5161 (factors [10,6,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g294 : Cover 2026929507438867054830396 2036841202279666599064044 :=
  viaPack 2026929507438867054830396 2036841202279666599064043 794313940342985726562834937655575 5167 (factors [10,5,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b5,b1,b2,b3,b5,b5,b5],f [z,b6,b1,b2,b3,b4,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],b14,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g295 : Cover 2036841202279666599064044 2252806195035737207687994 :=
  viaPack 2036841202279666599064044 2252806195035737207687993 814750676188194934372772197018299 5168 (factors [9,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g296 : Cover 2252806195035737207687994 2482471518908032169862368 :=
  viaPack 2252806195035737207687994 2482471518908032169862367 914831480118654534878360585943013 5177 (factors [10,6,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g297 : Cover 2482471518908032169862368 2494610816331099884359331 :=
  viaPack 2482471518908032169862368 2494610816331099884359330 1029558324767618864559222447461049 5186 (factors [9,6,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b5,b1,b2,b3,b5,b5,b5],f [z,b6,b1,b2,b3,b4,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],b14,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g298 : Cover 2494610816331099884359331 2880528452664225189000610 :=
  viaPack 2494610816331099884359331 2880528452664225189000609 1064298261060060011956702513427991 5186 (factors [8,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5,b5],f [b6,b34,b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,f [b1,b12,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g299 : Cover 2880528452664225189000610 3055261803419499898596066 :=
  viaPack 2880528452664225189000610 3055261803419499898596065 1262486318227754296113835011308118 5200 (factors [10,4,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b5,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],b14,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g300 : Cover 3055261803419499898596066 3204856950055013069835780 :=
  viaPack 3055261803419499898596066 3204856950055013069835779 1347821412579151532748824787376445 5205 (factors [7,6,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b5,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],b14,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g301 : Cover 3204856950055013069835780 3510744890244676357847443 :=
  viaPack 3204856950055013069835780 3510744890244676357847442 1427631576944481519349592035897996 5210 (factors [9,5,4,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g302 : Cover 3510744890244676357847443 3527912449298059483097869 :=
  viaPack 3510744890244676357847443 3527912449298059483097868 1595357719686305718895995701253067 5218 (factors [10,6,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b5,b1,b2,b3,b5,b5,b5],f [z,b6,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],b14,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g303 : Cover 3527912449298059483097869 4320792678996337783500915 :=
  viaPack 3527912449298059483097869 4320792678996337783500914 1666493978385822335278193365436462 5218 (factors [9,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b10,b5,b5],f [b6,f [z,b9,b9,b9,b9,b9],b37,b2,b3,b4,b10,b6,b6,b6,b6],f [b11,f [b9,b12,b8,b9,b9,b9],f [b1,b12,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,f [b1,b1,b1,b1,b1,b1,b1],b15,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g304 : Cover 4320792678996337783500915 4666989494025715927750166 :=
  viaPack 4320792678996337783500915 4666989494025715927750165 2137674632133118740474651361694810 5237 (factors [8,6,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g305 : Cover 4666989494025715927750166 4989221632662199768718661 :=
  viaPack 4666989494025715927750166 4989221632662199768718660 2343171844496356805741321734903711 5244 (factors [7,5,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],b14,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g306 : Cover 4989221632662199768718661 5388975281361804869129870 :=
  viaPack 4989221632662199768718661 5388975281361804869129869 2582398215708387757994636792355195 5250 (factors [10,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g307 : Cover 5388975281361804869129870 5578119362722581863157463 :=
  viaPack 5388975281361804869129870 5578119362722581863157462 2844925821087238622713479900218641 5258 (factors [9,4,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b5,b1,b2,b3,b4,b5,b5],f [z,b6,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],b14,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g308 : Cover 5578119362722581863157463 6110523606838999797192131 :=
  viaPack 5578119362722581863157463 6110523606838999797192130 2964303846269851901895417874701527 5261 (factors [8,5,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g309 : Cover 6110523606838999797192131 6600119837903916114814190 :=
  viaPack 6110523606838999797192131 6600119837903916114814189 3347344311416426969190268693039164 5269 (factors [9,6,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g310 : Cover 6600119837903916114814190 7621161930195230270311874 :=
  viaPack 6600119837903916114814190 7621161930195230270311873 3716418494482865205029559614620864 5276 (factors [8,5,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5,b5],f [b6,b34,b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,f [z,b1,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g311 : Cover 7621161930195230270311874 7888652055298241230389139 :=
  viaPack 7621161930195230270311874 7888652055298241230389138 4408665175958309843059156791887630 5290 (factors [10,4,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b5,b1,b2,b3,b4,b5,b5],f [z,b6,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],b14,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g312 : Cover 7888652055298241230389139 8641585357992675567001829 :=
  viaPack 7888652055298241230389139 8641585357992675567001828 4641837335655663977867264512570194 5293 (factors [9,5,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g313 : Cover 8641585357992675567001829 9333978988051431855500332 :=
  viaPack 8641585357992675567001829 9333978988051431855500331 5187281878672886099940456712035933 5301 (factors [10,6,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g314 : Cover 9333978988051431855500332 10285543890541422484044308 :=
  viaPack 9333978988051431855500332 10285543890541422484044307 5819635301412077409521084775296485 5308 (factors [9,5,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g315 : Cover 10285543890541422484044308 11156238725445163726314926 :=
  viaPack 10285543890541422484044308 11156238725445163726314925 6481807120086286982329412545062365 5317 (factors [8,5,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g316 : Cover 11156238725445163726314926 11431742895292845405467810 :=
  viaPack 11156238725445163726314926 11431742895292845405467809 7193480073554231232442622672973910 5325 (factors [10,5,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b5,b1,b2,b3,b5,b5,b5],f [z,b6,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],b14,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g317 : Cover 11431742895292845405467810 13200239675807832229628380 :=
  viaPack 11431742895292845405467810 13200239675807832229628379 7465441622835655977670336364589243 5327 (factors [8,6,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b10,b5,b5],f [b6,b34,b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,f [b1,b1,b1,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g318 : Cover 13200239675807832229628380 14545955666387408699500652 :=
  viaPack 13200239675807832229628380 14545955666387408699500651 9018802388688043826802239948040073 5340 (factors [10,5,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g319 : Cover 14545955666387408699500652 16166925844085414607389608 :=
  viaPack 14545955666387408699500652 16166925844085414607389607 10150389281108036199213374921351538 5349 (factors [9,5,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g320 : Cover 16166925844085414607389608 17815084601897402851325853 :=
  viaPack 16166925844085414607389608 17815084601897402851325852 11690804845885049900757881073903976 5359 (factors [9,6,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g321 : Cover 17815084601897402851325853 18246505067687681324698901 :=
  viaPack 17815084601897402851325853 18246505067687681324698900 13021273148324277382361557553208365 5368 (factors [8,6,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b5,b1,b2,b3,b4,b5,b5],f [z,b6,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],b14,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g322 : Cover 18246505067687681324698901 19323172293838478158488227 :=
  viaPack 18246505067687681324698901 19323172293838478158488226 13539732563588707820672678535112419 5370 (factors [7,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b5,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],b14,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g323 : Cover 19323172293838478158488227 20571087781082844968088615 :=
  viaPack 19323172293838478158488227 20571087781082844968088614 14294194500041444890235261386208184 5375 (factors [10,6,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g324 : Cover 20571087781082844968088615 20871411517837698925809815 :=
  viaPack 20571087781082844968088615 20871411517837698925809814 15730869106563996027778066808553814 5381 (factors [10,5,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b5,b1,b2,b3,b5,b5,b5],f [z,b6,b1,b2,b3,b4,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],b14,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g325 : Cover 20871411517837698925809815 22863485790585690810935620 :=
  viaPack 20871411517837698925809815 22863485790585690810935619 16212821270250572269289355987513546 5383 (factors [9,5,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g326 : Cover 22863485790585690810935620 25194334258827397903873615 :=
  viaPack 22863485790585690810935620 25194334258827397903873614 18118280973299211533754141555595787 5391 (factors [10,6,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g327 : Cover 25194334258827397903873615 25804454932633327608412507 :=
  viaPack 25194334258827397903873615 25804454932633327608412506 20391891338442555392999088403199637 5400 (factors [9,6,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b5,b1,b2,b3,b4,b5,b5],f [z,b6,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],b14,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g328 : Cover 25804454932633327608412507 29516633234396099034560856 :=
  viaPack 25804454932633327608412507 29516633234396099034560855 21476845595861626700690876987486665 5402 (factors [8,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5,b5],f [b6,b34,b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g329 : Cover 29516633234396099034560856 31603873837798060481644563 :=
  viaPack 29516633234396099034560856 31603873837798060481644562 25126989349050772462921652442006187 5415 (factors [10,5,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g330 : Cover 31603873837798060481644563 32525745667740498635449685 :=
  viaPack 31603873837798060481644563 32525745667740498635449684 27201938172589583737877484151679382 5421 (factors [7,6,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b5,b1,b2,b3,b4,b5,b5],f [z,b6,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],b14,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g331 : Cover 32525745667740498635449685 35630169203794805702651705 :=
  viaPack 32525745667740498635449685 35630169203794805702651704 27973280939944160343722678651449266 5423 (factors [9,5,4,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5,b5],f [z,b34,b37,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g332 : Cover 35630169203794805702651705 36150345174573153415837004 :=
  viaPack 35630169203794805702651705 36150345174573153415837003 31604345633672018271547347272923214 5432 (factors [10,6,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b5,b1,b2,b3,b5,b5,b5],f [z,b6,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],b14,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g333 : Cover 36150345174573153415837004 36493010135375362649397802 :=
  viaPack 36150345174573153415837004 36493010135375362649397801 32218928434755069811362155040652224 5433 (factors [9,6,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b5,b1,b2,b3,b5,b5,b5],f [z,b6,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],b14,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g334 : Cover 36493010135375362649397802 44694627004942254202273673 :=
  viaPack 36493010135375362649397802 44694627004942254202273672 33634504203185389297558486887116647 5434 (factors [9,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b10,b5,b5],f [b6,f [z,b9,b9,b9,b9],b37,b2,b3,b4,b10,b6,b6,b6,b6],f [b11,f [b9,b12,b9,b9,b9,b9],f [b1,b1,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,f [b1,b1,b1,b1,b1,b1,b1],b15,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g335 : Cover 44694627004942254202273673 48275714705181379140285005 :=
  viaPack 44694627004942254202273673 48275714705181379140285004 43149450299049333295946616019825523 5453 (factors [8,6,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g336 : Cover 48275714705181379140285005 51124308430350125918888579 :=
  viaPack 48275714705181379140285005 51124308430350125918888578 47299760590108395954086790010209214 5460 (factors [7,5,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b5,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],b14,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g337 : Cover 51124308430350125918888579 51608909865266655216825014 :=
  viaPack 51124308430350125918888579 51608909865266655216825013 49935790170603971426987422085582336 5465 (factors [10,6,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b5,b1,b2,b3,b5,b5,b5],f [z,b6,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],b14,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g338 : Cover 51608909865266655216825014 55743993760716088497260223 :=
  viaPack 51608909865266655216825014 55743993760716088497260222 52129704274442873558468194774327595 5466 (factors [10,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g339 : Cover 55743993760716088497260223 57700515351697876844906218 :=
  viaPack 55743993760716088497260223 57700515351697876844906217 56808800882480959878661728820231954 5473 (factors [9,4,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b5,b1,b2,b3,b4,b5,b5],f [z,b6,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],b14,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g340 : Cover 57700515351697876844906218 63207747675596120963289125 :=
  viaPack 57700515351697876844906218 63207747675596120963289124 59193740049752704339188429469512962 5476 (factors [8,5,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g341 : Cover 63207747675596120963289125 68272170469321768183921004 :=
  viaPack 63207747675596120963289125 68272170469321768183921003 67578237501182642937982735775430856 5485 (factors [9,6,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g342 : Cover 68272170469321768183921004 78833911997245883256973008 :=
  viaPack 68272170469321768183921004 78833911997245883256973007 75031651755325727828374887146350515 5492 (factors [8,5,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5,b5],f [b6,b34,b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g343 : Cover 78833911997245883256973008 81600851366288113751696453 :=
  viaPack 78833911997245883256973008 81600851366288113751696452 88050550476010000090834433023296705 5505 (factors [10,4,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b5,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],b14,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g344 : Cover 81600851366288113751696453 89389254009884508404547346 :=
  viaPack 81600851366288113751696453 89389254009884508404547345 92707690571254191684399140440359527 5508 (factors [9,5,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g345 : Cover 89389254009884508404547346 96551429410362758280570010 :=
  viaPack 89389254009884508404547346 96551429410362758280570009 104743239890462002654052551147270885 5517 (factors [10,6,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g346 : Cover 96551429410362758280570010 106394493298737862946245498 :=
  viaPack 96551429410362758280570010 106394493298737862946245497 117513397231323393631142362870569328 5524 (factors [9,5,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g347 : Cover 106394493298737862946245498 115401030703395753689812435 :=
  viaPack 106394493298737862946245498 115401030703395753689812434 130894934623680192634611893980512129 5533 (factors [8,5,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g348 : Cover 115401030703395753689812435 118250867995868824885459512 :=
  viaPack 115401030703395753689812435 118250867995868824885459511 143695761631913309198324804335539172 5540 (factors [10,5,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b5,b1,b2,b3,b4,b5,b5],f [z,b6,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],b14,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g349 : Cover 118250867995868824885459512 136544340938643536367842007 :=
  viaPack 118250867995868824885459512 136544340938643536367842006 150764238864402366594429649745668283 5543 (factors [8,6,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5,b5],f [b6,b34,b37,b2,b3,b4,b10,b6,b6,b6],f [b11,b38,f [b1,b12,b1,b1,b1,b1],b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b3,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g350 : Cover 136544340938643536367842007 150464535384888461931001207 :=
  viaPack 136544340938643536367842007 150464535384888461931001206 182145708599953926008297781080196852 5556 (factors [10,5,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g351 : Cover 150464535384888461931001207 167231981282148265491780668 :=
  viaPack 150464535384888461931001207 167231981282148265491780667 205012354338758427120025186630720809 5565 (factors [9,5,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g352 : Cover 167231981282148265491780668 184280668038960418991509934 :=
  viaPack 167231981282148265491780668 184280668038960418991509933 236133411125229962039949889652725414 5575 (factors [9,6,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g353 : Cover 184280668038960418991509934 190499105623049038315017782 :=
  viaPack 184280668038960418991509934 190499105623049038315017781 263027784104246956854944908110495765 5584 (factors [8,6,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b5,b1,b2,b3,b4,b5,b5],f [z,b6,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],b14,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g354 : Cover 190499105623049038315017782 199880448424097418835638370 :=
  viaPack 190499105623049038315017782 199880448424097418835638369 275999175262725231414827472241869574 5587 (factors [7,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b5,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],b14,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g355 : Cover 199880448424097418835638370 212788986597475725892490996 :=
  viaPack 199880448424097418835638370 212788986597475725892490995 288753365511166053157727954919664712 5591 (factors [10,6,4,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],f [b14,b14,b14,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g356 : Cover 212788986597475725892490996 215895559486343565337451145 :=
  viaPack 212788986597475725892490996 215895559486343565337451144 317780744263280272592145953660811677 5597 (factors [10,5,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b5,b1,b2,b3,b5,b5,b5],f [z,b6,b1,b2,b3,b4,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],b14,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g357 : Cover 215895559486343565337451145 236501735991737649770919023 :=
  viaPack 215895559486343565337451145 236501735991737649770919022 323958921719253061213353290391386794 5598 (factors [9,5,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g358 : Cover 236501735991737649770919023 260612220023871973754199449 :=
  viaPack 236501735991737649770919023 260612220023871973754199448 366021804043890696800075377318727371 5607 (factors [10,6,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5],f [z,b34,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g359 : Cover 260612220023871973754199449 269406418792060682885265312 :=
  viaPack 260612220023871973754199449 269406418792060682885265311 411978568009923005899898160631546301 5616 (factors [9,6,3,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b5,b1,b2,b3,b4,b5,b5],f [z,b6,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],b14,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g360 : Cover 269406418792060682885265312 305322428281714388194281759 :=
  viaPack 269406418792060682885265312 305322428281714388194281758 437853926069613510229246741608864562 5619 (factors [8,5,3,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b9,b1,b2,b3,b4,b5,b5,b5],f [b6,b34,b37,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b4,b11,b11,b11,b11,b11],f [b14,b14,b39,b2,b14,b14,b14,b14,b14,b14,b14],b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
theorem g361 : Cover 305322428281714388194281759 309485009821345068724781056 :=
  viaPack 305322428281714388194281759 309485009821345068724781055 502166914916526309600179651110386480 5630 (factors [10,5,4,3,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) rest (f [z,f [z,b5,b1,b2,b3,b5,b5,b5],f [z,b6,b1,b2,b3,b4,b6,b6,b6,b6],f [b11,b11,b35,b2,b3,b11,b11,b11,b11,b11],b14,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) complete (by decide +kernel)
set_option maxHeartbeats 12000000 in
theorem allRoots : Cover 17592186044416 309485009821345068724781056 :=
  (join (join (join (join (join (join (join (join g0 g1) (join g2 (join g3 g4))) (join (join g5 (join g6 g7)) (join g8 (join g9 g10)))) (join (join (join g11 g12) (join g13 (join g14 g15))) (join (join g16 (join g17 g18)) (join g19 (join g20 g21))))) (join (join (join (join g22 g23) (join g24 (join g25 g26))) (join (join g27 (join g28 g29)) (join g30 (join g31 g32)))) (join (join (join g33 (join g34 g35)) (join g36 (join g37 g38))) (join (join g39 (join g40 g41)) (join g42 (join g43 g44)))))) (join (join (join (join (join g45 g46) (join g47 (join g48 g49))) (join (join g50 (join g51 g52)) (join g53 (join g54 g55)))) (join (join (join g56 g57) (join g58 (join g59 g60))) (join (join g61 (join g62 g63)) (join g64 (join g65 g66))))) (join (join (join (join g67 g68) (join g69 (join g70 g71))) (join (join g72 (join g73 g74)) (join g75 (join g76 g77)))) (join (join (join g78 (join g79 g80)) (join g81 (join g82 g83))) (join (join g84 (join g85 g86)) (join g87 (join g88 g89))))))) (join (join (join (join (join (join g90 g91) (join g92 (join g93 g94))) (join (join g95 (join g96 g97)) (join g98 (join g99 g100)))) (join (join (join g101 g102) (join g103 (join g104 g105))) (join (join g106 (join g107 g108)) (join g109 (join g110 g111))))) (join (join (join (join g112 g113) (join g114 (join g115 g116))) (join (join g117 (join g118 g119)) (join g120 (join g121 g122)))) (join (join (join g123 (join g124 g125)) (join g126 (join g127 g128))) (join (join g129 (join g130 g131)) (join g132 (join g133 g134)))))) (join (join (join (join (join g135 g136) (join g137 (join g138 g139))) (join (join g140 (join g141 g142)) (join g143 (join g144 g145)))) (join (join (join g146 (join g147 g148)) (join g149 (join g150 g151))) (join (join g152 (join g153 g154)) (join g155 (join g156 g157))))) (join (join (join (join g158 g159) (join g160 (join g161 g162))) (join (join g163 (join g164 g165)) (join g166 (join g167 g168)))) (join (join (join g169 (join g170 g171)) (join g172 (join g173 g174))) (join (join g175 (join g176 g177)) (join g178 (join g179 g180)))))))) (join (join (join (join (join (join (join g181 g182) (join g183 (join g184 g185))) (join (join g186 (join g187 g188)) (join g189 (join g190 g191)))) (join (join (join g192 g193) (join g194 (join g195 g196))) (join (join g197 (join g198 g199)) (join g200 (join g201 g202))))) (join (join (join (join g203 g204) (join g205 (join g206 g207))) (join (join g208 (join g209 g210)) (join g211 (join g212 g213)))) (join (join (join g214 (join g215 g216)) (join g217 (join g218 g219))) (join (join g220 (join g221 g222)) (join g223 (join g224 g225)))))) (join (join (join (join (join g226 g227) (join g228 (join g229 g230))) (join (join g231 (join g232 g233)) (join g234 (join g235 g236)))) (join (join (join g237 g238) (join g239 (join g240 g241))) (join (join g242 (join g243 g244)) (join g245 (join g246 g247))))) (join (join (join (join g248 g249) (join g250 (join g251 g252))) (join (join g253 (join g254 g255)) (join g256 (join g257 g258)))) (join (join (join g259 (join g260 g261)) (join g262 (join g263 g264))) (join (join g265 (join g266 g267)) (join g268 (join g269 g270))))))) (join (join (join (join (join (join g271 g272) (join g273 (join g274 g275))) (join (join g276 (join g277 g278)) (join g279 (join g280 g281)))) (join (join (join g282 g283) (join g284 (join g285 g286))) (join (join g287 (join g288 g289)) (join g290 (join g291 g292))))) (join (join (join (join g293 g294) (join g295 (join g296 g297))) (join (join g298 (join g299 g300)) (join g301 (join g302 g303)))) (join (join (join g304 (join g305 g306)) (join g307 (join g308 g309))) (join (join g310 (join g311 g312)) (join g313 (join g314 g315)))))) (join (join (join (join (join g316 g317) (join g318 (join g319 g320))) (join (join g321 (join g322 g323)) (join g324 (join g325 g326)))) (join (join (join g327 (join g328 g329)) (join g330 (join g331 g332))) (join (join g333 (join g334 g335)) (join g336 (join g337 g338))))) (join (join (join (join g339 g340) (join g341 (join g342 g343))) (join (join g344 (join g345 g346)) (join g347 (join g348 g349)))) (join (join (join g350 (join g351 g352)) (join g353 (join g354 g355))) (join (join g356 (join g357 g358)) (join g359 (join g360 g361)))))))))
end DivisorBlock

theorem OMA.solution : OMA.R_oeis_a141406_R2_H1_R1.H2 := by
  intro k l u _ _
  exact DivisorBlock.allRoots k l u
