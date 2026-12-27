import OMAStatements.S_arxiv_2602_21578
/-
Equivariant log concavity for both configuration-space presentations

The conjecture is due to Benjamin Homan (arXiv:2602.21578, Conjecture 1.1).
Homan's Theorem 1.2 covers total degrees at most 19. The cyclic construction
here is motivated by Hersh and Reiner (arXiv:1505.04196, Section 2) and
A. A. Klyachko, Lie elements in the tensor algebra (1974).

A guide to the proof

1. Count.connected_embedding compares any monomial representations on two
sets of jointly transitive pairs with prescribed cycle counts. Each free
orbit of lines in the target can accommodate one source orbit. To obtain
enough free orbits we bound the sum of nonidentity fixed point counts.
The estimates come first, with exact finite inequalities checked by kernel
reduction. The recurrence is proved by formal power series. Symmetries act
freely on the labels, so we count lifts from their cyclic quotients.

2. Words.vb constructs a permutation basis of the single algebra over ℂ.
A permutation contributes one line per cycle, multiplied over the cycles.
Weighted sums of paths give the cycle lines, up to rotation. Forest
evaluations give the dimension bound in the opposite direction.
A pair of permutations therefore indexes a tensor product basis vector.

3. The connected embeddings give local raising and lowering maps by
averaging retractions. Words.D acts on one joint orbit at a time, with
signs set by the two degrees of the other factors. The cross terms of
the commutator cancel. The resulting weight identity gives injectivity
by induction on the left degree.

4. The selected projection retains exactly the required bidegree with
full support. Words.front and Words.back identify that subspace with
the complexification of the given quotient. We iterate the lowering
map and descend the injection to ℚ by scalar specialization.
-/
namespace OMA.S_arxiv_2602_21578.Estimate
open Finset

-- Use private definitions for finite certificates to check them sequentially.
private def initial19 : PLift (∀ g : Fin 20, ∀ h : Fin 10, 2*h.val ≤ g.val+1 →
    4^g.val * (9:ℕ).descFactorial h.val ≤ 2*(19:ℕ).descFactorial g.val) := ⟨by decide +kernel⟩
private def initial20 : PLift (∀ g : Fin 21, ∀ h : Fin 11, 2*h.val ≤ g.val+1 →
    4^g.val * (10:ℕ).descFactorial h.val ≤ 2*(20:ℕ).descFactorial g.val) := ⟨by decide +kernel⟩

theorem falling (s g t h : ℕ) (hs : 19 ≤ s) (hg : g ≤ s) (ht : 2*t ≤ s)
    (hh : 2*h ≤ g+1) (hb : h ≤ t) :
    4^g * t.descFactorial h ≤ 2 * s.descFactorial g := by
  induction s using Nat.strong_induction_on generalizing g t h with
  | h s ih =>
    by_cases e : s = 19
    · subst s
      exact (Nat.mul_le_mul_left _ (Nat.descFactorial_le h (show t ≤ 9 by omega))).trans
        (initial19.down ⟨g,by omega⟩ ⟨h,by omega⟩ hh)
    by_cases e' : s = 20
    · subst s
      exact (Nat.mul_le_mul_left _ (Nat.descFactorial_le h (show t ≤ 10 by omega))).trans
        (initial20.down ⟨g,by omega⟩ ⟨h,by omega⟩ hh)
    match g with
    | 0 =>
      rw [show h=0 by omega]
      simp
    | 1 =>
      have : h ≤ 1 := by omega
      interval_cases h <;> simp <;> omega
    | g+2 =>
      obtain ⟨s,rfl⟩ : ∃ k, s = k+2 := ⟨s-2,by omega⟩
      have hs' : 19 ≤ s := by omega
      rw [Nat.succ_descFactorial_succ,Nat.succ_descFactorial_succ,pow_add]
      by_cases hz : h = 0
      · subst h
        have z := ih s (by omega) g 0 0 hs' (by omega) (by omega) (by omega) (by omega)
        simp only [Nat.descFactorial_zero,mul_one] at z ⊢
        calc
          _ ≤ (2 * s.descFactorial g) * ((s+2)*(s+1)) :=
            Nat.mul_le_mul z (by nlinarith)
          _ = _ := by ring
      · obtain ⟨h,rfl⟩ : ∃ k, h=k+1 := ⟨h-1,by omega⟩
        obtain ⟨t,rfl⟩ : ∃ k, t=k+1 := ⟨t-1,by omega⟩
        have z := ih s (by omega) g t h hs' (by omega) (by omega) (by omega) (by omega)
        rw [Nat.succ_descFactorial_succ]
        calc
          _ = (4^g * t.descFactorial h)*(16*(t+1)) := by ring
          _ ≤ (2*s.descFactorial g)*((s+2)*(s+1)) := Nat.mul_le_mul z (by nlinarith)
          _ = _ := by ring


def inner (g d t : ℕ) :=
  ∑ h ∈ range (t+1), if d*h+1 ≤ g+d then t.choose h * t.descFactorial h else 0

def byLength (s g d : ℕ) :=
  ∑ t ∈ range (s/d+1), s.choose (d*t) * inner g d t * d^(t+1)

def major (s g : ℕ) :=
  ∑ j ∈ range (2*s-1), byLength s g (j+2)

theorem inner_le {s g d t : ℕ} (hs : 19 ≤ s) (hg : g ≤ s) (hd : 2 ≤ d) (ht : d*t ≤ s) :
    4^g * inner g d t ≤ 2^t * (2*s.descFactorial g) := by
  rw [inner, ← Nat.sum_range_choose,Finset.mul_sum,Finset.sum_mul]
  apply sum_le_sum
  intro h hmem
  split
  next hle =>
    have b := Nat.mul_le_mul_right t hd
    have l : 2*h ≤ g+1 := by
      by_cases hz : h=0
      · omega
      have hh : 1 ≤ h := by omega
      nlinarith
    have z := falling s g t h hs hg (b.trans ht) l (Nat.le_of_lt_succ (mem_range.mp hmem))
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ z
  next => simp

theorem two_mul_power (d : ℕ) (hd : 2 ≤ d) : 2*d ≤ 2^d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d hd ih => rw [pow_succ]; omega

theorem spaced_sum_le {s d : ℕ} (hd : 2 ≤ d) :
    (∑ t ∈ range (s/d+1), s.choose (d*t)*2^(d*t)) ≤ 3^s := by
  let f := fun k => s.choose k * 2^k
  let T := range (s/d+1)
  have e : (∑ x ∈ T.image (fun t => d*t), f x) = ∑ t ∈ T, f (d*t) :=
    sum_image (fun i _ j _ eq => Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) eq)
  change (∑ t ∈ T, f (d*t)) ≤ _
  rw [← e]
  have sub : T.image (fun t => d*t) ⊆ range (s+1) := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    rw [mem_range,Nat.lt_succ_iff,mul_comm]
    exact (Nat.le_div_iff_mul_le (by omega)).mp (Nat.le_of_lt_succ (mem_range.mp ht))
  refine (sum_le_sum_of_subset sub).trans_eq ?_
  rw [show (3:ℕ) = 2+1 by rfl,add_pow]
  simp [f,mul_comm]

theorem byLength_le {s g d : ℕ} (hs : 19 ≤ s) (hg : g ≤ s) (hd : 2 ≤ d) :
    4^g * byLength s g d ≤ 3^s * (2*s.descFactorial g*d) := by
  refine le_trans ?_ (Nat.mul_le_mul_right _ (spaced_sum_le (s:=s) hd))
  rw [byLength,Finset.mul_sum,Finset.sum_mul]
  apply sum_le_sum
  intro t ht
  have ht' := (Nat.le_div_iff_mul_le (by omega : 0<d)).mp (Nat.le_of_lt_succ (mem_range.mp ht))
  have h := inner_le hs hg hd ((mul_comm d t).trans_le ht')
  have z : 2^t*d^t ≤ 2^(d*t) := by
    rw [← mul_pow,pow_mul]
    exact Nat.pow_le_pow_left (two_mul_power d hd) t
  calc
    _ = s.choose (d*t) * (4^g * inner g d t) * d^t*d := by ring
    _ ≤ s.choose (d*t) * (2^t * (2*s.descFactorial g)) * d^t*d := by gcongr
    _ = s.choose (d*t) * (2^t*d^t) * (2*s.descFactorial g*d) := by ring
    _ ≤ _ := by gcongr

theorem major_le {s g : ℕ} (hs : 19 ≤ s) (hg : g ≤ s) :
    4^g * major s g ≤ 8*s^2*3^s*s.descFactorial g := by
  rw [major,Finset.mul_sum]
  calc
    _ ≤ ∑ _j ∈ range (2*s-1), 3^s * (2*s.descFactorial g*(2*s)) := by
      apply sum_le_sum
      intro j hj
      have := mem_range.mp hj
      refine (byLength_le hs hg (show 2 ≤ j+2 by omega)).trans ?_
      gcongr
      omega
    _ = (2*s-1) * (3^s * (2*s.descFactorial g*(2*s))) := by simp
    _ ≤ (2*s) * (3^s * (2*s.descFactorial g*(2*s))) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

def pol (s : ℕ) := 8*s^2*(2*s+1)*(s+1)*(s+2)

theorem pol_le (s : ℕ) (hs : 88 ≤ s) : pol s * 3^s ≤ 4^s := by
  induction s,hs using Nat.le_induction with
  | base => decide +kernel
  | succ s hs ih =>
    have hp : pol (s+1) * 3 ≤ pol s * 4 := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hs
      unfold pol
      ring_nf
      omega
    calc
      _ = pol (s+1) * 3 * 3^s := by ring
      _ ≤ pol s * 4 * 3^s := Nat.mul_le_mul_right _ hp
      _ = pol s * 3^s * 4 := by ring
      _ ≤ 4^s * 4 := Nat.mul_le_mul_right _ ih
      _ = _ := (pow_succ _ _).symm

theorem combined_le (s g r a : ℕ) (hs : 20 ≤ s) (hgr : g+r=s) (hr : 0<r) (ha : r<a) :
    4^g * ((a+1)*major s g + s*major (s-1) g) ≤
      16*s^2*3^s*s.descFactorial g*(a+1) := by
  have h : s * (s-1).descFactorial g = s.descFactorial g * r := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s≠0 by omega)
    change (s+1) * s.descFactorial g = _
    rw [← Nat.succ_descFactorial,show s+1-g=r by omega,mul_comm]
  have h₁ := major_le (s:=s) (g:=g) (by omega) (by omega)
  have h₂ := major_le (s:=s-1) (g:=g) (by omega) (by omega)
  calc
    _ = 4^g * major s g * (a+1) + 4^g * major (s-1) g * s := by ring
    _ ≤ 8*s^2*3^s*s.descFactorial g*(a+1) + 8*(s-1)^2*3^(s-1)*(s-1).descFactorial g*s :=
      Nat.add_le_add (Nat.mul_le_mul_right _ h₁) (Nat.mul_le_mul_right _ h₂)
    _ = 8*s^2*3^s*s.descFactorial g*(a+1) + 8*(s-1)^2*3^(s-1)*(s.descFactorial g*r) := by
      rw [← h]; ring
    _ ≤ 8*s^2*3^s*s.descFactorial g*(a+1) + 8*s^2*3^s*(s.descFactorial g*(a+1)) := by
      gcongr <;> omega
    _ = _ := by ring

theorem middle_le (s g r a : ℕ) (u : ℕ) (hs : u*(2*s+1)*(s+1)*(s+2) ≤ 4^s) (hgr : g+r=s) (hr : 0<r) (ha : r<a) :
    u*(s+a)*(r+1)*(r+2) ≤ 4^g*(a+r-1).choose r*(a+r) := by
  have h : 4^r ≤ 2*r*(a+r-1).choose r := by
    refine (Nat.four_pow_le_two_mul_self_mul_centralBinom r hr).trans ?_
    exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega))
  have h' : (s+a)*4^r ≤ (2*s+1)*((a+r-1).choose r*(a+r)) := by
    calc
      _ ≤ (s+a)*(2*r*(a+r-1).choose r) := Nat.mul_le_mul_left _ h
      _ = ((s+a)*(2*r))*(a+r-1).choose r := by ring
      _ ≤ ((2*s+1)*(a+r))*(a+r-1).choose r :=
        Nat.mul_le_mul_right _ (by nlinarith [Nat.mul_le_mul_right a (show r ≤ s by omega)])
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_right _ (show 0<4^r by positivity)
  calc
    _ = u*((s+a)*4^r)*(r+1)*(r+2) := by ring
    _ ≤ u*((2*s+1)*((a+r-1).choose r*(a+r)))*(s+1)*(s+2) := by gcongr <;> omega
    _ = u*(2*s+1)*(s+1)*(s+2) * ((a+r-1).choose r * (a+r)) := by ring
    _ ≤ 4^s * ((a+r-1).choose r * (a+r)) := Nat.mul_le_mul_right _ hs
    _ = _ := by rw [show (4:ℕ)^s = 4^g * 4^r from hgr ▸ (pow_add 4 g r)]; ring

theorem compare (s g r a : ℕ) (u : ℕ) (hs : u*(2*s+1)*(s+1)*(s+2) ≤ 4^s) (hgr : g+r=s) (hr : 0<r) (ha : r<a)
    (h : 4^g * ((a+1)*major s g + s*major (s-1) g) ≤
      2*u*s.descFactorial g*(a+1)) :
    ((a+1)*major s g + s*major (s-1) g)*(s+a)*a*(r+1) ≤
      (a+r-1).choose r*(a+r)*(a*(a+1)-r*(r+1))*s.descFactorial g := by
  have h' := middle_le s g r a u hs hgr hr ha
  have gap : 2*a*(a+1) ≤ (r+2)*(a*(a+1)-r*(r+1)) := by
    rw [Nat.mul_sub_left_distrib]
    have l : (r+1)*(r+2) ≤ a*(a+1) := Nat.mul_le_mul (by omega) (by omega)
    have t := Nat.mul_le_mul_left r l
    have le : 2*a*(a+1)+(r+2)*(r*(r+1)) ≤ (r+2)*(a*(a+1)) := by linarith
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0<4^g by positivity)
  rw [← mul_assoc,← mul_assoc,← mul_assoc]
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h))).trans ?_
  calc
    _ = u*(s+a)*(r+1) * (2*a*(a+1)) * s.descFactorial g := by ring
    _ ≤ u*(s+a)*(r+1) * ((r+2)*(a*(a+1)-r*(r+1))) * s.descFactorial g := by gcongr
    _ = u*(s+a)*(r+1)*(r+2) * (a*(a+1)-r*(r+1)) * s.descFactorial g := by ring
    _ ≤ 4^g*(a+r-1).choose r*(a+r)*(a*(a+1)-r*(r+1))*s.descFactorial g := by gcongr
    _ = _ := by ring
theorem large (s g r a : ℕ) (hs : 88 ≤ s) (hgr : g+r=s) (hr : 0<r) (ha : r<a) :
    ((a+1)*major s g + s*major (s-1) g)*(s+a)*a*(r+1) ≤
      (a+r-1).choose r*(a+r)*(a*(a+1)-r*(r+1))*s.descFactorial g := by
  refine compare s g r a (8*s^2*3^s) ?_ hgr hr ha ?_
  · convert pol_le s hs using 1
    unfold pol
    ring
  · convert combined_le s g r a (by omega) hgr hr ha using 1
    ring

def OK (s g r a : ℕ) :=
  ((a+1)*major s g + s*major (s-1) g)*(s+a)*a*(r+1) ≤
      (a+r-1).choose r*(a+r)*(a*(a+1)-r*(r+1))*s.descFactorial g

theorem mono {s g r a b : ℕ} (hs : r ≤ s) (hr : r < b) (hba : b ≤ a)
    (h : OK s g r b) : OK s g r a := by
  let L x := (x+1)*major s g+s*major (s-1) g
  let D x := x*(x+1)-r*(r+1)
  have l : L a * (b+1) ≤ L b * (a+1) := by
    unfold L
    rw [add_mul _ _ (b+1),add_mul _ _ (a+1),mul_right_comm (a+1),mul_right_comm (b+1),mul_comm (a+1) (b+1)]
    gcongr
  have t : (s+a)*(b+r) ≤ (s+b)*(a+r) := by
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hs
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le hba
    nlinarith
  have d : D b * (a*(a+1)) ≤ D a * (b*(b+1)) := by
    unfold D
    rw [Nat.mul_sub_right_distrib,Nat.mul_sub_right_distrib,mul_comm (b*(b+1))]
    exact Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (by gcongr)) _
  have h₁ : L a*(s+a)*a*(r+1) * (b*(b+1)*(s+b)) ≤
      L b*(s+b)*b*(r+1) * ((a+1)*(s+a)*a) := by
    convert Nat.mul_le_mul_right ((s+a)*a*(r+1)*b*(s+b)) l using 1 <;> ring
  have h₂ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.choose_le_choose r
    (show b+r-1 ≤ a+r-1 by omega)) t) d
  unfold OK at h ⊢
  apply Nat.le_of_mul_le_mul_right _ (show 0<b*(b+1)*(s+b) by
    have : 0<b := by omega
    positivity)
  refine h₁.trans ((Nat.mul_le_mul_right _ h).trans ?_)
  unfold D at h₂
  convert Nat.mul_le_mul_right (s.descFactorial g) h₂ using 1 <;> first | rfl | ring

end OMA.S_arxiv_2602_21578.Estimate
namespace OMA.S_arxiv_2602_21578.Estimate
def cut (s g : ℕ) : ℕ :=
  if s < 22 then
    let rows : List (List ℕ) := [
      [],
      [],
      [11, 21],
      [13, 15, 27],
      [15, 16, 16, 28],
      [16, 17, 15, 16, 23],
      [18, 18, 16, 15, 15, 19],
      [20, 19, 17, 16, 15, 14, 16],
      [21, 21, 19, 18, 16, 15, 14, 14],
      [23, 23, 20, 19, 17, 16, 15, 14, 13],
      [25, 24, 22, 21, 19, 18, 16, 15, 14, 13],
      [26, 26, 23, 22, 20, 19, 18, 0, 0, 0, 0],
      [28, 27, 25, 24, 22, 21, 0, 0, 0, 0, 0, 0],
      [30, 29, 27, 26, 24, 23, 0, 0, 0, 0, 0, 0, 0],
      [31, 31, 28, 27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [33, 32, 30, 29, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [34, 34, 32, 31, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [36, 36, 0, 33, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [38, 37, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [40, 39, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 41, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 43, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
    ((rows[s]?).getD [])[g]?.getD 0
  else 0
end OMA.S_arxiv_2602_21578.Estimate
namespace OMA.S_arxiv_2602_21578.Estimate
open Finset

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => total f k + f k

theorem total_eq (f : ℕ → ℕ) (n : ℕ) : total f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, sum_range_succ, ih]

def allUpTo (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => allUpTo f k && f k

theorem allUpTo_sound {f : ℕ → Bool} {n : ℕ} (h : allUpTo f n = true)
    (i : ℕ) (hi : i<n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allUpTo, Bool.and_eq_true] at h
    by_cases e : i=n
    · exact e.symm ▸ h.2
    · exact ih h.1 (by omega)

def bin (n k : ℕ) := n.descFactorial k / k.factorial
theorem bin_eq (n k : ℕ) : bin n k = n.choose k := by
  rw [bin,Nat.descFactorial_eq_factorial_mul_choose,Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]

def fastInner (g d t : ℕ) :=
  total (fun h => bin t h * t.descFactorial h) (min (t+1) ((g+d-1)/d+1))

theorem fastInner_eq (g d t : ℕ) (hd : 0 < d) : fastInner g d t = inner g d t := by
  have e (h : ℕ) : d*h+1 ≤ g+d ↔ h ≤ (g+d-1)/d := by
    rw [Nat.le_div_iff_mul_le hd,mul_comm h]
    omega
  rw [fastInner,total_eq,inner]
  symm
  refine Eq.trans (Finset.sum_subset (s₁:=range (min (t+1) ((g+d-1)/d+1))) (s₂:=range (t+1))
    (Finset.range_mono (min_le_left _ _)) ?_).symm ?_
  · intro h h₁ h₂
    rw [if_neg]
    have := mem_range.mp h₁
    rw [e]
    simp only [mem_range] at h₂
    omega
  · apply Finset.sum_congr rfl
    intro h hh
    rw [if_pos,bin_eq]
    exact (e h).mpr (by have := mem_range.mp hh; omega)

def fastMajor (s g : ℕ) :=
  total (fun j =>
    let d := j+2
    if s<d then d else
      total (fun t => bin s (d*t) * d^(t+1) * fastInner g d t) (s/d+1)) (2*s-1)
theorem fastMajor_eq (s g : ℕ) : fastMajor s g = major s g := by
  rw [fastMajor,total_eq,major]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only
  split
  next h =>
    have e : inner g (j+2) 0=1 := by simp [inner]
    simp [byLength,Nat.div_eq_of_lt h,e]
  rw [total_eq,byLength]
  apply Finset.sum_congr rfl
  intro t _
  rw [bin_eq,fastInner_eq g (j+2) t (by omega),mul_right_comm]

-- Reuse upper bounds at the right endpoints of intervals.
private def atEdge (s g : ℕ) (f : ℕ → Bool) : Bool :=
  if s < 22 then f g
  else if g = 0 then f 0
  else if g ≤ 2 then f 2
  else if g ≤ 4 then f 4
  else if g ≤ 6 then f 6
  else if g ≤ 8 then f 8
  else if g ≤ 16 then f 16
  else f (s-1)

private theorem atEdge_sound {s g : ℕ} {f : ℕ → Bool} (hg : g<s)
    (h : atEdge s g f = true) : ∃ p, g ≤ p ∧ f p = true := by
  unfold atEdge at h
  split_ifs at h <;> refine ⟨_,?_,h⟩ <;> omega

private theorem major_mono {i j : ℕ} (h : i ≤ j) {s : ℕ} : major s i ≤ major s j := by
  unfold major byLength inner
  apply sum_le_sum
  intro d _
  apply sum_le_sum
  intro t _
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_left
  apply sum_le_sum
  intro k _
  split_ifs <;> omega

def checkAt (s g : ℕ) : Bool :=
  let r := s - g
  let a := max (r+1) (cut s g-s)
  atEdge s g fun p => decide (((a+1)*fastMajor s p + s*fastMajor (s-1) p)*(s+a)*a*(r+1) ≤
      bin (a+r-1) r*(a+r)*(a*(a+1)-r*(r+1))*s.descFactorial g)

theorem checkAt_sound {s g r a : ℕ} (h : checkAt s g = true)
    (hgr : g+r=s) (hr : 0<r) (ha : r<a) (hn : cut s g ≤ s+a) : OK s g r a := by
  unfold checkAt at h
  obtain ⟨p,he,h⟩ := atEdge_sound (by omega) h
  simp only [decide_eq_true_eq,fastMajor_eq,bin_eq,show s-g=r by omega] at h
  apply mono (by omega) (b:=max (r+1) (cut s g-s)) (by omega) (by omega)
  unfold OK
  apply le_trans _ h
  gcongr <;> exact major_mono he

def scale (s : ℕ) :=
  ∑ j ∈ range (2*s-1), ∑ t ∈ range (s/(j+2)+1),
    s.choose ((j+2)*t) * (2*(j+2))^t * (j+2)

def fastScale (s : ℕ) :=
  total (fun j => total (fun t =>
    bin s ((j+2)*t) * (2*(j+2))^t * (j+2)) (s/(j+2)+1)) (2*s-1)
theorem fastScale_eq (s : ℕ) : fastScale s = scale s := by
  simp only [fastScale,total_eq,bin_eq,scale]

theorem scaled {s g : ℕ} (hs : 19 ≤ s) (hg : g ≤ s) :
    4^g * major s g ≤ 2*scale s*s.descFactorial g := by
  rw [major,scale,Finset.mul_sum,Finset.mul_sum,Finset.sum_mul]
  apply sum_le_sum
  intro j _
  rw [byLength,Finset.mul_sum,Finset.mul_sum,Finset.sum_mul]
  apply sum_le_sum
  intro t ht
  have ht' := (Nat.le_div_iff_mul_le (by omega : 0<j+2)).mp (Nat.le_of_lt_succ (mem_range.mp ht))
  have h := inner_le hs hg (show 2≤j+2 by omega) ((mul_comm (j+2) t).trans_le ht')
  calc
    _ = s.choose ((j+2)*t) * (4^g * inner g (j+2) t) * (j+2)^t*(j+2) := by ring
    _ ≤ s.choose ((j+2)*t) * (2^t * (2*s.descFactorial g)) * (j+2)^t*(j+2) := by gcongr
    _ = _ := by rw [mul_pow]; ring

def checkScale (s : ℕ) :=
  decide ((fastScale s + fastScale (s-1))*(2*s+1)*(s+1)*(s+2) ≤ 4^s)

theorem checkScale_sound {s g r a : ℕ} (h : checkScale s = true)
    (hs : 44 ≤ s) (hgr : g+r=s) (hr : 0<r) (ha : r<a) : OK s g r a := by
  simp only [checkScale,decide_eq_true_eq,fastScale_eq] at h
  refine compare s g r a _ h hgr hr ha ?_
  have hs' : s * (s-1).descFactorial g = s.descFactorial g * r := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s≠0 by omega)
    change (s+1) * s.descFactorial g = _
    rw [← Nat.succ_descFactorial,show s+1-g=r by omega,mul_comm]
  have h₁ := scaled (s:=s) (g:=g) (by omega) (by omega)
  have h₂ := scaled (s:=s-1) (g:=g) (by omega) (by omega)
  calc
    _ = 4^g * major s g * (a+1) + 4^g * major (s-1) g * s := by ring
    _ ≤ 2*scale s*s.descFactorial g*(a+1) + 2*scale (s-1)*(s-1).descFactorial g*s :=
      Nat.add_le_add (Nat.mul_le_mul_right _ h₁) (Nat.mul_le_mul_right _ h₂)
    _ = 2*scale s*s.descFactorial g*(a+1) + 2*scale (s-1)*(s.descFactorial g*r) := by
      rw [← hs']; ring
    _ ≤ 2*scale s*s.descFactorial g*(a+1) + 2*scale (s-1)*(s.descFactorial g*(a+1)) := by
      gcongr; omega
    _ = _ := by ring


private def batch (f : ℕ → Bool) (x n : ℕ) := allUpTo (fun j => f (x+j)) n

private theorem batch_merge {f : ℕ → Bool} {x y a b : ℕ} (m : ℕ)
    (l : batch f x a = true) (r : batch f y b = true)
    (hy : x+a=y) (hm : a+b=m) : batch f x m = true := by
  have h (g : ℕ → Bool) (n : ℕ) (e : ∀ i, i<n → g i=true) :
      allUpTo g n = true := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [allUpTo,Bool.and_eq_true]
      exact ⟨ih fun i hi => e i (by omega), e _ (by omega)⟩
  unfold batch at *
  apply h
  intro i hi
  by_cases t : i<a
  · exact allUpTo_sound l i t
  have z := allUpTo_sound r (i-a) (by omega)
  rwa [show y+(i-a)=x+i by omega] at z

private def checkRow (s : ℕ) := allUpTo (checkAt s) s
set_option maxHeartbeats 1000000 in
private def scales44_44 : PLift (batch checkScale 44 8 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
private def scales44_52 : PLift (batch checkScale 52 8 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
private def scales44_60 : PLift (batch checkScale 60 8 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
private def scales44_68 : PLift (batch checkScale 68 6 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
private def scales44_74 : PLift (batch checkScale 74 6 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
private def scales44_80 : PLift (batch checkScale 80 4 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
private def scales44_84 : PLift (batch checkScale 84 4 = true) := ⟨by decide +kernel⟩
private theorem scales44 : batch checkScale 44 44 = true :=
  batch_merge 44
    (batch_merge 24
      (scales44_44.down)
      (batch_merge 16
        (scales44_52.down)
        (scales44_60.down) rfl rfl) rfl rfl)
    (batch_merge 20
      (batch_merge 12
        (scales44_68.down)
        (scales44_74.down) rfl rfl)
      (batch_merge 8
        (scales44_80.down)
        (scales44_84.down) rfl rfl) rfl rfl) rfl rfl
set_option maxHeartbeats 1000000 in
private def verifiedBand_2 : PLift (batch checkRow 2 10 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
private def verifiedBand_12 : PLift (batch checkRow 12 5 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
private def verifiedBand_17 : PLift (batch checkRow 17 4 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
private def verifiedBand_21 : PLift (batch checkRow 21 3 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
private def verifiedBand_24 : PLift (batch checkRow 24 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
private def verifiedBand_26 : PLift (batch checkRow 26 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
private def verifiedBand_28 : PLift (batch checkRow 28 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
private def verifiedBand_30 : PLift (batch checkRow 30 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
private def verifiedBand_31 : PLift (batch checkRow 31 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
private def verifiedBand_32 : PLift (batch checkRow 32 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
private def verifiedBand_33 : PLift (batch checkRow 33 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
private def verifiedBand_34 : PLift (batch checkRow 34 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
private def verifiedBand_35 : PLift (batch checkRow 35 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
private def verifiedBand_36 : PLift (batch checkRow 36 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
private def verifiedBand_37 : PLift (batch checkRow 37 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
private def verifiedBand_38 : PLift (batch checkRow 38 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
private def verifiedBand_39 : PLift (batch checkRow 39 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
private def verifiedBand_40 : PLift (batch checkRow 40 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
private def verifiedBand_41 : PLift (batch checkRow 41 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
private def verifiedBand_42 : PLift (batch checkRow 42 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
private def verifiedBand_43 : PLift (batch checkRow 43 1 = true) := ⟨by decide +kernel⟩
private theorem verifiedBand : batch checkRow 2 42 = true :=
  batch_merge 42
    (batch_merge 31
      (batch_merge 24
        (batch_merge 15
          (verifiedBand_2.down)
          (verifiedBand_12.down) rfl rfl)
        (batch_merge 9
          (verifiedBand_17.down)
          (batch_merge 5
            (verifiedBand_21.down)
            (verifiedBand_24.down) rfl rfl) rfl rfl) rfl rfl)
      (batch_merge 7
        (batch_merge 4
          (verifiedBand_26.down)
          (verifiedBand_28.down) rfl rfl)
        (batch_merge 3
          (verifiedBand_30.down)
          (batch_merge 2
            (verifiedBand_31.down)
            (verifiedBand_32.down) rfl rfl) rfl rfl) rfl rfl) rfl rfl)
    (batch_merge 11
      (batch_merge 5
        (batch_merge 2
          (verifiedBand_33.down)
          (verifiedBand_34.down) rfl rfl)
        (batch_merge 3
          (verifiedBand_35.down)
          (batch_merge 2
            (verifiedBand_36.down)
            (verifiedBand_37.down) rfl rfl) rfl rfl) rfl rfl)
      (batch_merge 6
        (batch_merge 3
          (verifiedBand_38.down)
          (batch_merge 2
            (verifiedBand_39.down)
            (verifiedBand_40.down) rfl rfl) rfl rfl)
        (batch_merge 3
          (verifiedBand_41.down)
          (batch_merge 2
            (verifiedBand_42.down)
            (verifiedBand_43.down) rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl

theorem uniform {s g r a : ℕ} (hs : 2 ≤ s) (hgr : g+r=s) (hr : 0<r) (ha : r<a)
    (hn : cut s g ≤ s+a) : OK s g r a := by
  by_cases h₁ : 88 ≤ s
  · exact large s g r a h₁ hgr hr ha
  by_cases h₂ : 44 ≤ s
  · have h := scales44
    unfold batch at h
    have e := allUpTo_sound h (s-44) (by omega)
    rw [show 44+(s-44)=s by omega] at e
    exact checkScale_sound e h₂ hgr hr ha
  have l := verifiedBand
  unfold batch at l
  have t := allUpTo_sound l (s-2) (by omega)
  rw [show 2+(s-2)=s by omega] at t
  unfold checkRow at t
  exact checkAt_sound (allUpTo_sound t g (by omega)) hgr hr ha hn

end OMA.S_arxiv_2602_21578.Estimate
namespace OMA.S_arxiv_2602_21578.Estimate
open Finset

def shift (d k x : ℕ) :=
  if x>d*k then 0 else if d=2 then bin k (d*k-x) else min (d^k) (bin (d*k) x)

def sharp (n s g : ℕ) :=
  total (fun j =>
    let d := j+2
    if n%d=0 then
      let m := n/d
      total (fun t =>
        let L := (bin (m-1) t)^2 * shift d (m-t) (n-s)
        L * total (fun h => bin t h * t.descFactorial h * d^h *
          shift d (t+1-h) (s-g+1)) (min t ((g+d-1)/d)+1)) (s/d+1)
    else 0) (min n (2*s) - 1)

def small (n s g : ℕ) :=
  let a := n-s
  let r := s-g
  decide ((sharp n s g + sharp n (s-1) g)*n*a*(a+1)*(r+1) ≤
      bin n s * bin (a+r-1) r*(a+r)*(a*(a+1)-r*(r+1))*s.descFactorial g)

def low (s g : ℕ) := max 7 (s+(s-g)+1)

def testS (s : ℕ) : Bool :=
  allUpTo (fun g => allUpTo (fun k => small (low s g + k) s g) (cut s g - low s g)) s

set_option maxHeartbeats 1000000 in
private def verifiedSharp_2 : PLift (batch testS 2 4 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
private def verifiedSharp_6 : PLift (batch testS 6 3 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
private def verifiedSharp_9 : PLift (batch testS 9 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
private def verifiedSharp_11 : PLift (batch testS 11 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
private def verifiedSharp_13 : PLift (batch testS 13 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
private def verifiedSharp_15 : PLift (batch testS 15 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
private def verifiedSharp_17 : PLift (batch testS 17 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 1000000 in
private def verifiedSharp_19 : PLift (batch testS 19 3 = true) := ⟨by decide +kernel⟩
private theorem verifiedSharp : batch testS 2 20 = true :=
  batch_merge 20
    (batch_merge 11
      (batch_merge 7
        (verifiedSharp_2.down)
        (verifiedSharp_6.down) rfl rfl)
      (batch_merge 4
        (verifiedSharp_9.down)
        (verifiedSharp_11.down) rfl rfl) rfl rfl)
    (batch_merge 9
      (batch_merge 4
        (verifiedSharp_13.down)
        (verifiedSharp_15.down) rfl rfl)
      (batch_merge 5
        (verifiedSharp_17.down)
        (verifiedSharp_19.down) rfl rfl) rfl rfl) rfl rfl

theorem sharpCheck {n s g r a : ℕ} (hn : 7 ≤ n) (hsa : s+a=n) (hs : 2 ≤ s)
    (hgr : g+r=s) (hr : 0 < r) (ha : r < a) (h : n < cut s g) :
    (sharp n s g + sharp n (s-1) g)*n*a*(a+1)*(r+1) ≤
      n.choose s * (a+r-1).choose r*(a+r)*(a*(a+1)-r*(r+1))*s.descFactorial g := by
  have hs' : s<22 := by
    by_contra! e
    simp [cut,e.not_gt] at h
  have e : testS s = true := by
    have t := verifiedSharp
    unfold batch at t
    have z := allUpTo_sound t (s-2) (by omega)
    rwa [show 2+(s-2)=s by omega] at z
  have hb : low s g ≤ n := by unfold low; omega
  unfold testS at e
  have z := allUpTo_sound (allUpTo_sound e g (by omega)) (n-low s g) (by omega)
  rw [show low s g+(n-low s g)=n by omega] at z
  simpa only [small,decide_eq_true_eq,bin_eq,show n-s=a by omega,show s-g=r by omega] using z
end OMA.S_arxiv_2602_21578.Estimate
namespace OMA.S_arxiv_2602_21578.Estimate
open Finset

abbrev Table := ℕ → ℕ → ℕ → ℕ

def step (C : Table) : Table
  | 0, _, _ => 0
  | 1, a, b => if a=1 ∧ b=1 then 1 else 0
  | n+2, a, b =>
    if a=0 ∨ b=0 then 0 else
      (n+1)*C (n+1) a b + C (n+1) (a-1) b + C (n+1) a (b-1) +
      total (fun k => total (fun x => total (fun y =>
        C (k+1) (x+1) (y+1) * C (n-k) (a-(x+1)) (b-(y+1))) (b-1)) (a-1)) n

def evalTable : ℕ → Table
  | 0 => fun _ _ _ => 0
  | f+1 => step (evalTable f)

theorem evalTable_eq {C : Table} (hc : C = step C) {f n : ℕ} (hf : n  ≤  f) :
    evalTable f n = C n := by
  induction f generalizing n with
  | zero =>
    obtain rfl : n=0 := by omega
    rw [hc]
    rfl
  | succ f ih =>
    funext a b
    conv_rhs => rw [hc]
    rw [evalTable]
    match n with
    | 0 | 1 => rfl
    | n+2 =>
      simp only [step,ih (show n+1  ≤  f by omega)]
      congr 2
      rw [total_eq,total_eq]
      apply sum_congr rfl
      intro k hk
      have hl := mem_range.mp hk
      rw [ih (show k+1  ≤  f by omega),ih (show n-k  ≤  f by omega)]

def lifts (d : ℕ) : ℕ → ℕ → ℕ
  | 0, a => if a=0 then 1 else 0
  | k+1, a => total (fun i => if d.gcd i  ≤  a then lifts d k (a-d.gcd i) else 0) d

def symCount (C : Table) (n a b : ℕ) :=
  total (fun j =>
    let d := j+2
    let m := n/d
    if n%d=0 then total (fun x => total (fun y =>
      C m (x+1) (y+1) * d^(m-1-x-y) * lifts d (x+1) a * lifts d (y+1) b) m) m
    else 0) (n-1)

def exactTest (C : Table) (n a b : ℕ) :=
  (symCount C n a b + symCount C n (a+1) (b-1)) + C n (a+1) (b-1)  ≤  C n a b

def casesSmall (n : ℕ) :=
  allUpTo (fun a => allUpTo (fun b =>
    if 2 ≤ b ∧ b ≤ a ∧ a+b ≤ n+1 then
      let C := evalTable 6
      decide (symCount C n a b + symCount C n (a+1) (b-1) + C n (a+1) (b-1)  ≤  C n a b)
    else true) (n+1)) (n+1)

set_option maxHeartbeats 1000000 in
private def checkSmall : PLift (allUpTo casesSmall 7 = true) := ⟨by decide +kernel⟩

theorem exactSmall (n a b : ℕ) (hn : n  ≤  6) (ha : b  ≤  a) (hb : 2  ≤  b)
    (hg : a+b  ≤  n+1) : exactTest (evalTable 6) n a b := by
  have he := allUpTo_sound checkSmall.down n (by omega)
  unfold casesSmall at he
  have e := allUpTo_sound (allUpTo_sound he a (by omega)) b (by omega)
  simpa only [if_pos (show 2 ≤ b ∧ b ≤ a ∧ a+b ≤ n+1 from ⟨hb,ha,hg⟩), decide_eq_true_eq,exactTest] using e

theorem small_bound {C : Table} (hc : C = step C) {n a b : ℕ} (hn : n ≤ 6)
    (ha : b ≤ a) (hb : 2 ≤ b) (hg : a+b ≤ n+1) : exactTest C n a b := by
  have he (x y : ℕ) : symCount (evalTable 6) n x y = symCount C n x y := by
    unfold symCount
    rw [total_eq,total_eq]
    apply sum_congr rfl
    intro j _
    simp only [evalTable_eq hc ((Nat.div_le_self n (j+2)).trans hn)]
  have hs := exactSmall n a b hn ha hb hg
  unfold exactTest at hs ⊢
  rw [he,he,evalTable_eq hc hn] at hs
  exact hs
end OMA.S_arxiv_2602_21578.Estimate
namespace OMA.S_arxiv_2602_21578.Estimate
open Finset

theorem choose_internal {d i : ℕ} (hi : 0 < i) (hd : i < d) : d ≤ d.choose i := by
  have aux (j : ℕ) (hj : 1 ≤ j) (h : j ≤ d/2) : d ≤ d.choose j := by
    induction j,hj using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  by_cases h : i ≤ d/2
  · exact aux i hi h
  rw [← Nat.choose_symm hd.le]
  exact aux _ (by omega) (by omega)

theorem gcd_fiber {d : ℕ} (hd : 0<d) (i : ℕ) :
    ((range d).filter (fun j => d.gcd j = i)).card ≤ d.choose i := by
  by_cases h : 0 < i ∧ i < d
  · exact (card_filter_le _ _).trans (by rw [card_range]; exact choose_internal h.1 h.2)
  by_cases he : i=d
  · subst i
    rw [Nat.choose_self]
    apply card_le_one.mpr
    have aux {j : ℕ} (hj : j ∈ (range d).filter (fun k => d.gcd k = d)) : j = 0 := by
      obtain ⟨e,g⟩ := mem_filter.mp hj
      have l := Nat.gcd_dvd_right d j
      rw [g] at l
      exact (Nat.eq_zero_of_dvd_of_lt l (mem_range.mp e))
    intro i hi j hj
    exact (aux hi).trans (aux hj).symm
  have hz : (range d).filter (fun j => d.gcd j = i) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro j hj
    have hg := (mem_filter.mp hj).2
    have hl := Nat.gcd_le_left j hd
    have hp := Nat.gcd_pos_of_pos_left j hd
    omega
  rw [hz,card_empty]
  omega

theorem lifts_choose {d : ℕ} (hd : 0<d) (k a : ℕ) :
    lifts d k a ≤ (d*k).choose a := by
  induction k generalizing a with
  | zero =>
    rw [lifts]
    split
    · subst a; simp
    · exact Nat.zero_le _
  | succ k ih =>
    rw [lifts,total_eq,mul_add,mul_one,add_comm (d*k),Nat.add_choose_eq,
      Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have aux (j : ℕ) :
        (if d.gcd j ≤ a then lifts d k (a-d.gcd j) else 0) =
        ∑ i ∈ range (a+1), if d.gcd j=i then lifts d k (a-i) else 0 := by
      simp only [Finset.sum_ite_eq,mem_range,Nat.lt_succ_iff]
    simp_rw [aux]
    rw [sum_comm]
    apply sum_le_sum
    intro i _
    rw [← sum_filter,sum_const,smul_eq_mul]
    exact Nat.mul_le_mul (gcd_fiber hd i) (ih _)

theorem lifts_power (d k a : ℕ) : lifts d k a ≤ d^k := by
  induction k generalizing a with
  | zero => rw [lifts,pow_zero]; split <;> omega
  | succ k ih =>
    rw [lifts,total_eq,pow_succ']
    calc
      _ ≤ ∑ _i ∈ range d, d^k := sum_le_sum fun _ _ => by split; exact ih _; exact Nat.zero_le _
      _ = _ := by simp

theorem lifts_two (k a : ℕ) :
    lifts 2 k a = if a ≤ 2*k then k.choose (2*k-a) else 0 := by
  induction k generalizing a with
  | zero =>
    rw [lifts]; simp
  | succ k ih =>
    rw [lifts,total_eq,Finset.sum_range_succ, Finset.sum_range_one]
    simp only [show Nat.gcd 2 0 = 2 by decide,show Nat.gcd 2 1 = 1 by decide,ih]
    by_cases hz : a = 0
    · subst a
      rw [Nat.choose_eq_zero_of_lt (by omega : k+1 < 2*(k+1)-0)]
      simp
    by_cases hb : 2*(k+1) < a
    · rw [if_neg (show ¬ a ≤ 2*(k+1) by omega), if_pos (show 2≤a by omega),
        if_neg (show ¬ a-2 ≤ 2*k by omega), if_pos (show 1≤a by omega),
        if_neg (show ¬ a-1 ≤ 2*k by omega), add_zero]
    rw [if_pos (show a ≤ 2*(k+1) by omega),if_pos (show 1≤a by omega)]
    by_cases ht : a=2*(k+1)
    · subst a
      rw [if_pos (show 2 ≤ 2*(k+1) by omega), if_pos (show 2*(k+1)-2 ≤ 2*k by omega),
        if_neg (show ¬ 2*(k+1)-1 ≤ 2*k by omega),show 2*k-(2*(k+1)-2)=0 by omega]
      simp
    rw [if_pos (show a-1 ≤ 2*k by omega),show 2*(k+1)-a = (2*k-(a-1))+1 by omega,
      Nat.choose_succ_succ]
    by_cases h1 : a=1
    · subst a
      rw [if_neg (by omega : ¬2≤(1:ℕ)), Nat.choose_eq_zero_of_lt (by omega : k < (2*k-(1-1))+1)]
      simp
    rw [if_pos (show 2≤a by omega),if_pos (show a-2 ≤ 2*k by omega),
      show 2*k-(a-2)=2*k-(a-1)+1 by omega,add_comm]

theorem lifts_gap {d k a : ℕ} (hd : 0<d) (h : lifts d k a ≠ 0) :
    a = d*k ∨ 2*a+d ≤ 2*(d*k) := by
  induction k generalizing a with
  | zero =>
    by_cases ha : a=0
    · exact Or.inl (by simp [ha])
    · simp [lifts,ha] at h
  | succ k ih =>
    rw [lifts,total_eq] at h
    obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have he : d.gcd i ≤ a := by
      by_contra hn
      rw [if_neg hn] at hi
      contradiction
    rw [if_pos he] at hi
    have hs : d.gcd i = d ∨ 2*(d.gcd i) ≤ d := by
      obtain ⟨u,hu⟩ := Nat.gcd_dvd_left d i
      have pos : u ≠ 0 := by intro hz; rw [hz,mul_zero] at hu; omega
      by_cases hu' : u=1
      · rw [hu',mul_one] at hu
        exact Or.inl hu.symm
      exact Or.inr ((Nat.mul_le_mul_right _ (show 2 ≤ u by omega)).trans_eq
        ((Nat.mul_comm u _).trans hu.symm))
    have z := ih hi
    rw [mul_add,mul_one]
    omega

theorem lifts_shift {d : ℕ} (hd : 0<d) (k a : ℕ) : lifts d k a ≤ shift d k a := by
  have h := lifts_choose hd k a
  rw [shift]
  split
  next e =>
    rw [Nat.choose_eq_zero_of_lt e] at h
    exact h
  next e =>
    split
    next h2 =>
      subst d
      rw [lifts_two,if_pos (by omega : a ≤ 2*k),bin_eq]
    next =>
      rw [bin_eq]
      exact le_min (lifts_power d k a) h

theorem split_choose (x y i j : ℕ) :
    x.choose i * y.choose j ≤ (x+y).choose (i+j) := by
  rw [Nat.add_choose_eq]
  exact single_le_sum (f := fun p : ℕ × ℕ => x.choose p.1*y.choose p.2)
    (fun _ _ => Nat.zero_le _) (show (i,j) ∈ antidiagonal (i+j) by simp)

theorem block_choose (d m t : ℕ) (hd : 2 ≤ d) (ht : t ≤ m) :
    ((m-1).choose t)^2 ≤ (d*m).choose (d*t) := by
  have hc := Nat.choose_le_choose t (show m-1 ≤ m by omega)
  induction d,hd using Nat.le_induction with
  | base =>
    rw [two_mul,two_mul,pow_two]
    exact (Nat.mul_le_mul hc hc).trans (split_choose _ _ _ _)
  | succ d hd ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    exact ih.trans ((Nat.le_mul_of_pos_right _ (Nat.choose_pos ht)).trans (split_choose _ _ _ _))

theorem lift_choose {n d m s t : ℕ} (hd : 2 ≤ d) (hn : d*m=n)
    (hs : s ≤ n) (ht : t ≤ m) (hdt : d*t ≤ s) :
    ((m-1).choose t)^2*lifts d (m-t) (n-s) ≤ n.choose s * s.choose (d*t) := by
  have l := lifts_choose (show 0<d by omega) (m-t) (n-s)
  rw [Nat.mul_sub_left_distrib,hn,← Nat.choose_symm (show n-s ≤ n-d*t by omega),
      show n-d*t-(n-s)=s-d*t by omega] at l
  have e := block_choose d m t hd ht
  rw [hn] at e
  exact (Nat.mul_le_mul e l).trans_eq (Nat.choose_mul hdt).symm

end OMA.S_arxiv_2602_21578.Estimate

namespace OMA.S_arxiv_2602_21578.Estimate
open Finset
variable {s n g : ℕ} {C : Table}

theorem change_range {u v : ℕ} {f r : ℕ → ℕ} (p : ℕ → ℕ)
    (inj : ∀ i j, i < u → j < u → f i ≠ 0 → f j ≠ 0 → p i = p j → i=j)
    (fit : ∀ i, i < u → f i ≠ 0 → p i  <  v ∧ f i ≤ r (p i)) :
    ∑ i ∈ range u, f i ≤ ∑ j ∈ range v, r j := by
  let S := (range u).filter (fun i => f i ≠ 0)
  have sub : S.image p ⊆ range v := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have ⟨e,h⟩ := mem_filter.mp hi
    exact mem_range.mpr (fit i (mem_range.mp e) h).1
  have ih : Set.InjOn p S := by
    intro i hi j hj
    have ⟨a,b⟩ := mem_filter.mp hi
    have ⟨c,d⟩ := mem_filter.mp hj
    exact inj i j (mem_range.mp a) (mem_range.mp c) b d
  refine le_trans ?_ (sum_le_sum_of_subset (f:=r) sub)
  rw [sum_image ih]
  calc
    _ = ∑ i ∈ S, f i := by
      symm
      apply sum_subset (filter_subset _ _)
      intro i hi h
      by_contra e
      exact h (mem_filter.mpr ⟨hi,e⟩)
    _ ≤ _ := sum_le_sum (fun i hi => (fit i (mem_range.mp (mem_filter.mp hi).1)
      (mem_filter.mp hi).2).2)

def restricted (n s g : ℕ) (E : ℕ → ℕ → ℕ → ℕ) :=
  ∑ j ∈ range (min n (2*s)-1),
    if n%(j+2) = 0 then
      ∑ t ∈ range (s/(j+2)+1), ∑ h ∈ range (min t ((g+(j+2)-1)/(j+2))+1), E (j+2) t h
    else 0

def supported (C : Table) := ∀ m x y, C m (x+1) (y+1) ≠ 0 → x+y+1 ≤ m

theorem reindex (hc : supported C) (hs : 0 < s) (hn : s ≤ n) (hg : g ≤ s)
    (E : ℕ → ℕ → ℕ → ℕ)
    (bound : ∀ d m t h, 2 ≤ d → d*m = n → d*t ≤ s → t < m → h ≤ t → d*h+1 ≤ g+d →
      C m (m-t) (t+1-h) * d^h * lifts d (m-t) (n-s) * lifts d (t+1-h) (s-g+1) ≤ E d t h) :
    symCount C n (n-s) (s-g+1) ≤ restricted n s g E := by
  simp only [symCount,total_eq,restricted]
  apply change_range id (by intro i j _ _ _ _ e; exact e)
  intro j hj hz
  let d := j+2
  have hd : 2 ≤ d := by unfold d; omega
  have hz' : n%d = 0 := by
    by_contra h
    exact hz (if_neg h)
  rw [if_pos hz'] at hz
  let m := n/d
  have hdm : d*m = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hz')
  have hx (x : ℕ) (l : x < m) (hl : lifts d (x+1) (n-s) ≠ 0) :
      d ≤ 2*s ∧ d*(m-1-x) ≤ s := by
    have gap := lifts_gap (show 0 < d by omega) hl
    have e : d*(x+1) + d*(m-1-x) = n := by
      rw [← mul_add,show x+1+(m-1-x)=m by omega,hdm]
    have e' : d*(m-1-x) = 0 ∨ d ≤ d*(m-1-x) := by
      by_cases a : m-1-x=0
      · left; rw [a,mul_zero]
      · exact Or.inr (Nat.le_mul_of_pos_right _ (by omega))
    omega
  constructor
  · obtain ⟨x,hx',e⟩ := exists_ne_zero_of_sum_ne_zero hz
    obtain ⟨y,_,f⟩ := exists_ne_zero_of_sum_ne_zero e
    have he : lifts d (x+1) (n-s) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul f)
    have := (hx x (mem_range.mp hx') he).1
    change j  <  _
    unfold d at this
    omega
  · simp only [id_eq, if_pos (show n%(j+2) = 0 from hz')]
    apply change_range (fun x => m-1-x)
    · intro x y lx ly _ _ he
      change x < m at lx
      change y < m at ly
      omega
    intro x lx f
    change x < m at lx
    obtain ⟨y,_,e⟩ := exists_ne_zero_of_sum_ne_zero f
    have hli : lifts d (x+1) (n-s) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul e)
    have hs' := (hx x lx hli).2
    let t := m-1-x
    constructor
    · apply Nat.lt_succ_of_le
      apply (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr
      rw [mul_comm]
      exact hs'
    apply change_range (fun y => t-y)
    · intro y z _ _ hy hz e
      have a := hc m x y (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hy)))
      have b := hc m x z (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hz)))
      unfold t at e
      omega
    intro y ly hy
    have c := hc m x y (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hy)))
    let h := t-y
    have ll : lifts d (y+1) (s-g+1) ≠ 0 := right_ne_zero_of_mul hy
    have hl := lifts_gap (show 0 < d by omega) ll
    have et : m-t=x+1 := by unfold t; omega
    have eh : t+1-h=y+1 := by unfold h t; omega
    have em : d*(y+1) + d*h = d*t+d := by rw [← mul_add,show y+1+h=t+1 by omega,mul_add,mul_one]
    have ke : d*h+1 ≤ g+d := by
      have el := lifts_gap (show 0 < d by omega) hli
      have eu : d*t+d*(x+1) = n := by rw [← mul_add,show t+(x+1)=m by omega,hdm]
      omega
    constructor
    · apply Nat.lt_succ_of_le
      apply le_min (Nat.sub_le _ _)
      apply (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr
      rw [mul_comm]
      change d*h ≤ g+d-1
      omega
    · have H := bound d m t h hd hdm hs' (by unfold t; omega) (Nat.sub_le _ _) ke
      rw [et,eh] at H
      exact H
end OMA.S_arxiv_2602_21578.Estimate
namespace OMA.S_arxiv_2602_21578.Estimate
open Finset
variable {s n g : ℕ} {C : Table}

def smallTree (C : Table) := ∀ m t h, t < m → h ≤ t →
  C m (m-t) (t+1-h) ≤ ((m-1).choose t)^2*t.choose h*t.descFactorial h

theorem sym_sharp (hc : supported C) (hu : smallTree C)
    (hs : 0 < s) (hn : s ≤ n) (hg : g ≤ s) :
    symCount C n (n-s) (s-g+1) ≤ sharp n s g := by
  let E := fun d t h =>
    ((n/d-1).choose t)^2 * shift d (n/d-t) (n-s) *
      (t.choose h*t.descFactorial h*d^h*shift d (t+1-h) (s-g+1))
  have eq : sharp n s g = restricted n s g E := by
    simp only [restricted,sharp,E,total_eq,bin_eq,mul_sum]
  rw [eq]
  apply reindex hc hs hn hg
  intro d m t h hd e _ ht hh _
  have hd' : 0 < d := by omega
  have em : n/d=m := by rw [← e,Nat.mul_div_cancel_left _ hd']
  unfold E
  rw [em]
  refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ (hu m t h ht hh))
     (lifts_shift hd' _ _)) (lifts_shift hd' _ _)) ?_
  exact le_of_eq (by ring)

theorem sym_major (hc : supported C) (hu : smallTree C)
    (hs : 0 < s) (hn : s ≤ n) (hg : g ≤ s) :
    symCount C n (n-s) (s-g+1) ≤ n.choose s * major s g := by
  let E := fun d t h =>
    n.choose s * (s.choose (d*t)*(t.choose h*t.descFactorial h)*d^(t+1))
  refine (reindex hc hs hn hg E ?_).trans ?_
  · intro d m t h hd e hdt ht hh _
    apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (hu m t h ht hh))) (lifts_power _ _ _))
    have l := Nat.mul_le_mul_right (t.choose h*t.descFactorial h*d^(t+1))
      (lift_choose hd e hn ht.le hdt)
    rw [show d^(t+1)=d^h*d^(t+1-h) by rw [←pow_add,show h+(t+1-h)=t+1 by omega]] at l
    unfold E
    rw [show d^(t+1)=d^h*d^(t+1-h) by rw [←pow_add,show h+(t+1-h)=t+1 by omega]]
    refine le_trans ?_ (l.trans ?_) <;> exact le_of_eq (by ring)
  · unfold major restricted
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset (range_mono
      (show min n (2*s)-1 ≤ 2*s-1 by omega)))
    apply sum_le_sum
    intro j _
    split
    · unfold byLength
      rw [mul_sum]
      apply sum_le_sum
      intro t _
      simp only [inner,mul_sum,sum_mul]
      refine le_trans ?_ (sum_le_sum_of_subset (range_mono
        (show min t ((g+(j+2)-1)/(j+2))+1 ≤ t+1 by omega)))
      apply sum_le_sum
      intro h he
      have ht := mem_range.mp he
      have le := (Nat.le_div_iff_mul_le (show 0 < j+2 by omega)).mp
        (show h ≤ (g+(j+2)-1)/(j+2) by omega)
      rw [mul_comm] at le
      rw [if_pos (show (j+2)*h+1 ≤ g+(j+2) by omega)]
    · exact Nat.zero_le _
end OMA.S_arxiv_2602_21578.Estimate
namespace OMA.S_arxiv_2602_21578.Estimate
open Finset
variable {s n g : ℕ} {C : Table}

theorem lifts_one {d : ℕ} (hd : 0 < d) : lifts d 1 1 = d.totient := by
  rw [lifts,total_eq,Nat.totient_eq_card_coprime]
  conv_rhs => rw [show ∀ S : Finset ℕ, S.card = ∑ _ ∈ S, (1 : ℕ) from fun S => by simp,sum_filter]
  apply sum_congr rfl
  intro i _
  have h := Nat.gcd_pos_of_pos_left i hd
  rw [lifts]
  by_cases e : d.Coprime i
  · simp [e]
  · have ne : d.gcd i ≠ 1 := e
    simp [e,show ¬d.gcd i ≤ 1 by omega]

theorem sym_end (hc : supported C) (hu : smallTree C) (hn : 1 ≤ n) :
    symCount C n n 1 + 1 ≤ n := by
  have bnd (d m : ℕ) (hd : 2 ≤ d) (hm : d*m=n) :
      ∑ x ∈ range m, ∑ y ∈ range m,
        C m (x+1) (y+1)*d^(m-1-x-y)*lifts d (x+1) n*lifts d (y+1) 1 ≤ d.totient := by
    have hp : 0 < m := by by_contra! h; rw [show m=0 by omega,mul_zero] at hm; omega
    have hdp : 0 < d := by omega
    rw [sum_eq_single_of_mem (m-1) (mem_range.mpr (by omega))]
    · rw [sum_eq_single_of_mem 0 (mem_range.mpr hp)]
      · have e := hu m 0 0 hp le_rfl
        simp at e
        have el := lifts_choose hdp m n
        rw [hm,Nat.choose_self] at el
        simp only [Nat.sub_add_cancel hp,zero_add,tsub_self,pow_zero,mul_one,lifts_one hdp]
        exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul e el)) (by simp)
      · intro y _ hy
        have e : C m (m-1+1) (y+1) = 0 := by
          by_contra h
          have := hc _ _ _ h
          omega
        rw [e,zero_mul,zero_mul,zero_mul]
    · intro x hx he
      have l := mem_range.mp hx
      have e : lifts d (x+1) n = 0 := by
        by_contra h
        have := lifts_gap hdp h
        have : d*(x+1) < d*m := Nat.mul_lt_mul_of_pos_left (by omega) hdp
        omega
      simp [e]
  let D := n.divisors.erase 1
  have e : ∑ d ∈ D, d.totient + 1 = n := by
    simpa only [D,Nat.totient_one,Nat.sum_totient] using
      sum_erase_add _ Nat.totient (show 1 ∈ n.divisors from Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩)
  refine le_trans (Nat.add_le_add_right ?_ 1) e.le
  rw [symCount,total_eq]
  have sub : ((range (n-1)).image (fun j => j+2)).filter (· ∣ n) ⊆ D := by
    intro d hd
    obtain ⟨h,l⟩ := mem_filter.mp hd
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact mem_erase.mpr ⟨by omega,Nat.mem_divisors.mpr ⟨l,by omega⟩⟩
  refine le_trans ?_ (sum_le_sum_of_subset (f:=Nat.totient) sub)
  rw [sum_filter,sum_image (by intro x _ y _ e; exact Nat.add_right_cancel e)]
  apply sum_le_sum
  intro j _
  simp only [total_eq,Nat.dvd_iff_mod_eq_zero]
  split
  next h =>
    have he := Nat.dvd_of_mod_eq_zero h
    exact bnd _ _ (by omega) (Nat.mul_div_cancel' he)
  · exact Nat.zero_le _
end OMA.S_arxiv_2602_21578.Estimate
namespace OMA.S_arxiv_2602_21578.Estimate
open Finset
variable {s n g r a : ℕ} {C : Table}

def gain (n s g r a : ℕ) :=
  n.choose s * (a+r-1).choose r*(a+r)*(a*(a+1)-r*(r+1))*s.descFactorial g

def bigTree (C : Table) := ∀ n s g r a, s+a=n → g+r=s → 0 < r → r < a →
    C n (a+1) r ≤ C n a (r+1) ∧
    gain n s g r a ≤ (C n a (r+1)-C n (a+1) r)*n*a*(a+1)*(r+1)

theorem end_gain (hc : supported C) (hu : smallTree C)
    (hn : 7 ≤ n) :
    (symCount C n (n-1) 2 + symCount C n n 1)*n*(n-1)*n*2 ≤ gain n 1 0 1 (n-1) := by
  have l := sym_major (n:=n) (s:=1) (g:=0) hc hu (by decide) (by omega) (by decide)
  have e : major 1 0 = 2 := by
    simp [major,byLength,inner,sum_range_succ]
  rw [e,Nat.choose_one_right] at l
  change symCount C n (n-1) 2 ≤ _ at l
  have b := sym_end hc hu (by omega : 1 ≤ n)
  have c : symCount C n (n-1) 2 + symCount C n n 1 ≤ 3*n-1 := by omega
  refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
     (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ c)))) ?_
  simp only [gain,Nat.choose_one_right,Nat.descFactorial_zero,Nat.sub_add_cancel (by omega : 1 ≤ n),
    mul_one,one_mul]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 3*(7+k)-1=20+3*k by omega, show 7+k-1=6+k by omega,
    show (6+k)*(7+k)-(1+1)=40+13*k+k^2 by
      apply Nat.sub_eq_of_eq_add
      ring]
  ring_nf
  omega

theorem major_gain (hc : supported C) (hu : smallTree C)
    (hs : 2 ≤ s) (hsa : s+a=n) (hgr : g+r=s) (hr : 0 < r) (_ha : r < a)
    (ok : OK s g r a) :
    (symCount C n a (r+1) + symCount C n (a+1) r)*n*a*(a+1)*(r+1) ≤ gain n s g r a := by
  have p := sym_major (s:=s) (g:=g) (n:=n) hc hu (by omega) (by omega) (by omega)
  have q := sym_major (s:=s-1) (g:=g) (n:=n) hc hu (by omega) (by omega) (by omega)
  rw [show n-s=a by omega,show s-g=r by omega] at p
  rw [show n-(s-1)=a+1 by omega,show s-1-g+1=r by omega] at q
  have h := Nat.choose_succ_right_eq n (s-1)
  rw [show s-1+1=s by omega,show n-(s-1)=a+1 by omega] at h
  unfold OK at ok
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (Nat.add_le_add p q))))).trans ?_
  refine le_trans ?_ ((Nat.mul_le_mul_left (n.choose s) ok).trans ?_)
  · rw [hsa]
    apply le_of_eq
    linear_combination (norm:=ring) (major (s-1) g*n*a*(r+1)) * h.symm
  · unfold gain
    exact le_of_eq (by ring)
end OMA.S_arxiv_2602_21578.Estimate
namespace OMA.S_arxiv_2602_21578.Estimate
open Finset
variable {s n g r a b : ℕ} {C : Table}

theorem sufficient (hc : supported C) (hu : smallTree C) (hl : bigTree C)
    (hn : 7 ≤ n) (hsa : s+a=n) (hgr : g+r=s) (hr : 0 < r) (ha : r < a)
    (h : s=1 ∨ OK s g r a ∨
      (sharp n s g+sharp n (s-1) g)*n*a*(a+1)*(r+1) ≤ gain n s g r a) :
    exactTest C n a (r+1) := by
  have c : (symCount C n a (r+1) + symCount C n (a+1) r)*n*a*(a+1)*(r+1) ≤ gain n s g r a := by
    by_cases e : s=1
    · have l := end_gain hc hu hn
      rw [show n-1=a by omega] at l
      rw [e,show r=1 by omega,show g=0 by omega,show a+1=n by omega]
      exact l
    rcases h.resolve_left e with h|h
    · exact major_gain hc hu (by omega) hsa hgr hr ha h
    have p := sym_sharp (s:=s) (g:=g) (n:=n) hc hu (by omega) (by omega) (by omega)
    have q := sym_sharp (s:=s-1) (g:=g) (n:=n) hc hu (by omega) (by omega) (by omega)
    rw [show n-s=a by omega,show s-g=r by omega] at p
    rw [show n-(s-1)=a+1 by omega,show s-1-g+1=r by omega] at q
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.add_le_add p q))))).trans h
  have ⟨p,q⟩ := hl n s g r a hsa hgr hr ha
  have l := Nat.le_of_mul_le_mul_right (c.trans q) (by omega)
  have l := Nat.le_of_mul_le_mul_right l (by omega)
  have l := Nat.le_of_mul_le_mul_right l (by omega)
  have l := Nat.le_of_mul_le_mul_right l (by omega)
  unfold exactTest
  rw [Nat.add_sub_cancel]
  omega
end OMA.S_arxiv_2602_21578.Estimate
namespace OMA.S_arxiv_2602_21578.Estimate
variable {n a b : ℕ} {C : Table}

theorem comparison (hc : C = step C) (hp : supported C) (hu : smallTree C)
    (hl : bigTree C) (ha : b ≤ a) (hb : 2 ≤ b) (hg : a+b ≤ n+1) :
    exactTest C n a b := by
  by_cases h : n ≤ 6
  · exact small_bound hc h ha hb hg
  obtain ⟨r,rfl⟩ : ∃ r, b=r+1 := ⟨b-1,by omega⟩
  let s := n-a
  let g := s-r
  have eq : s+a=n := by omega
  have e : g+r=s := by omega
  apply sufficient hp hu hl (by omega) eq e (by omega) (by omega)
  by_cases h1 : s=1
  · exact .inl h1
  by_cases h2 : n < cut s g
  · exact .inr (.inr (sharpCheck (by omega) eq (by omega) e (by omega) (by omega) h2))
  exact .inr (.inl (uniform (by omega) e (by omega) (by omega) (by omega)))
end OMA.S_arxiv_2602_21578.Estimate
namespace OMA.S_arxiv_2602_21578.Estimate

abbrev Forest := ℕ → Table
structure Laws (F : Forest) : Prop where
  empty : ∀ n a b, F 0 n a b = if n=0 ∧ a=0 ∧ b=0 then 1 else 0
  nz : ∀ k a b, F (k+1) 0 a b = 0
  left : ∀ k n b, F (k+1) n 0 b = 0
  right : ∀ k n a, F (k+1) n a 0 = 0
  recu : ∀ k n a b,
    (k+1)*F (k+1) (n+1) (a+1) (b+1) =
      (k+1)*(F k n a b + F (k+1) n a (b+1) + F (k+1) n (a+1) b +
        F (k+2) n (a+1) (b+1)) + n * F (k+1) n (a+1) (b+1)

namespace Laws
variable {F : Forest} (f : Laws F) {n k a b : ℕ}
include f

theorem support (e : F k n a b ≠ 0) : k ≤ a ∧ k ≤ b ∧ a+b ≤ n+k := by
  induction n generalizing k a b with
  | zero =>
    cases k
    · simp [f.empty] at e
      omega
    · exact (e (f.nz _ _ _)).elim
  | succ n ih =>
    match k,a,b with
    | 0,a,b => simp [f.empty] at e
    | k+1,0,b => exact (e (f.left _ _ _)).elim
    | k+1,a+1,0 => exact (e (f.right _ _ _)).elim
    | k+1,a+1,b+1 =>
      have he := mul_ne_zero (Nat.succ_ne_zero k) e
      rw [f.recu] at he
      by_contra h
      have e₁ : F k n a b = 0 := by by_contra l; have := ih l; omega
      have e₂ : F (k+1) n a (b+1) = 0 := by by_contra l; have := ih l; omega
      have e₃ : F (k+1) n (a+1) b = 0 := by by_contra l; have := ih l; omega
      have e₄ : F (k+2) n (a+1) (b+1) = 0 := by by_contra l; have := ih l; omega
      have e₅ : F (k+1) n (a+1) (b+1) = 0 := by by_contra l; have := ih l; omega
      simp [e₁,e₂,e₃,e₄,e₅] at he

theorem supp : supported (F 1) := by
  intro m x y h
  have := f.support h
  omega

theorem top (h : a+b=n+k) :
    n * F k n a b = k * n.choose a * n.choose b := by
  induction n generalizing a b k with
  | zero =>
    by_cases e : a=0
    · by_cases l : b=0
      · simp [show k=0 by omega]
      simp [Nat.choose_eq_zero_of_lt (show 0 < b by omega)]
    simp [Nat.choose_eq_zero_of_lt (show 0 < a by omega)]
  | succ n ih =>
    match k,a,b with
    | 0,a,b => simp [f.empty]
    | k+1,0,b => simp [f.left,Nat.choose_eq_zero_of_lt (show n+1 < b by omega)]
    | k+1,a+1,0 => simp [f.right,Nat.choose_eq_zero_of_lt (show n+1 < a+1 by omega)]
    | k+1,a+1,b+1 =>
      have e : F (k+1) n (a+1) (b+1) = 0 := by
        by_contra z
        have := f.support z
        omega
      have q := f.recu k n a b
      rw [e,mul_zero,add_zero] at q
      have r := Nat.eq_of_mul_eq_mul_left (by omega : 0 < k+1) q
      rw [r]
      by_cases hn : n=0
      · subst n
        simp only [f.nz,add_zero]
        cases k with
        | zero =>
          simp [show a=0 by omega,show b=0 by omega,f.empty]
        | succ k =>
          rw [f.nz]
          by_cases he : a=0
          · simp [Nat.choose_eq_zero_of_lt (show 1 < b+1 by omega)]
          simp [Nat.choose_eq_zero_of_lt (show 1 < a+1 by omega)]
      apply Nat.eq_of_mul_eq_mul_left (show 0 < n by omega)
      rw [←mul_assoc, mul_comm n (n+1),mul_assoc,mul_add n,mul_add n,mul_add n,
        ih (k:=k) (by omega),ih (k:=k+1) (a:=a) (by omega),
        ih (k:=k+1) (a:=a+1) (by omega),ih (k:=k+2) (by omega)]
      have u := Nat.add_one_mul_choose_eq n a
      have v := Nat.add_one_mul_choose_eq n b
      rw [Nat.choose_succ_succ'] at u v
      rw [Nat.choose_succ_succ',Nat.choose_succ_succ']
      have w : a+b=n+k := by omega
      linear_combination (norm:=ring)
        (n.choose b+n.choose (b+1)) * u.symm +
        (n.choose a+n.choose (a+1)) * v.symm +
        ((n.choose a+n.choose (a+1))*(n.choose b+n.choose (b+1))) * w.symm

end Laws
end OMA.S_arxiv_2602_21578.Estimate
namespace OMA.S_arxiv_2602_21578.Estimate.Laws
variable {F : Forest} (f : Laws F) {n k a b : ℕ}

def W (n h : ℕ) := (n-1).choose h * (n-1).descFactorial h

theorem W_rec (n h : ℕ) : W n (h+1) + n*W n h ≤ W (n+1) (h+1) := by
  cases n with
  | zero => simp [W]
  | succ n =>
    simp only [W,Nat.add_sub_cancel,Nat.choose_succ_succ']
    rw [add_mul (n.choose h),add_comm]
    apply Nat.add_le_add
    · rw [Nat.succ_descFactorial_succ]; exact le_of_eq (by ring)
    · exact Nat.mul_le_mul_left _ (Nat.descFactorial_le _ (by omega))

include f

theorem upper {m h N : ℕ} (e : N+h=m) (eq : a+b=N+k) :
    F k m a b ≤ W m h * F k N a b := by
  induction m generalizing N h a b k with
  | zero => simp [show h=0 by omega,show N=0 by omega,W]
  | succ n ih =>
    match k,a,b,h,N with
    | 0,_,_,_,_ => simp [f.empty]
    | k+1,0,_,_,_ => simp [f.left]
    | k+1,_+1,0,_,_ => simp [f.right]
    | k+1,a+1,b+1,0,N => simp [W,show N=n+1 by omega]
    | k+1,a+1,b+1,h+1,0 =>
      have z : F (k+1) (n+1) (a+1) (b+1) = 0 := by
        by_contra l
        have := f.support l
        omega
      rw [z]; exact Nat.zero_le _
    | k+1,a+1,b+1,h+1,N+1 =>
      have e' : N+(h+1)=n := by omega
      have l₁ := ih (a:=a) (b:=b) (k:=k) e' (by omega)
      have l₂ := ih (a:=a) (b:=b+1) (k:=k+1) e' (by omega)
      have l₃ := ih (a:=a+1) (b:=b) (k:=k+1) e' (by omega)
      have l₄ := ih (a:=a+1) (b:=b+1) (k:=k+2) e' (by omega)
      have l₅ := ih (show N+1+h=n by omega) eq
      have z : F (k+1) N (a+1) (b+1) = 0 := by
        by_contra l
        have := f.support l
        omega
      have q := f.recu k N a b
      rw [z,mul_zero,add_zero] at q
      have r := Nat.eq_of_mul_eq_mul_left (by omega : 0 < k+1) q
      have l := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add l₁ l₂) l₃) l₄
      rw [←mul_add,←mul_add,←mul_add,←r] at l
      apply Nat.le_of_mul_le_mul_left _ (show 0 < k+1 by omega)
      rw [f.recu]
      have d := Nat.mul_le_mul_left n l₅
      have p := Nat.le_mul_of_pos_left (n*(W n h * F (k+1) (N+1) (a+1) (b+1)))
        (show 0 < k+1 by omega)
      refine (Nat.add_le_add (Nat.mul_le_mul_left _ l) (d.trans p)).trans ?_
      rw [←mul_add,←mul_assoc n,←add_mul]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (W_rec _ _))
end OMA.S_arxiv_2602_21578.Estimate.Laws
namespace OMA.S_arxiv_2602_21578.Estimate.Laws
variable {F : Forest} (f : Laws F) {n k a b : ℕ}
include f

theorem narayana (x y : ℕ) :
    F 1 (x+y+1) (x+1) (y+1) * (x+1)*(y+1) = (x+y+1)*((x+y).choose y)^2 := by
  have e := f.top (n:=x+y+1) (k:=1) (a:=x+1) (b:=y+1) (by omega)
  have hx := Nat.add_one_mul_choose_eq (x+y) x
  have hy := Nat.add_one_mul_choose_eq (x+y) y
  rw [←Nat.choose_symm (show x ≤ x+y by omega),show x+y-x=y by omega] at hx
  apply Nat.eq_of_mul_eq_mul_left (show 0 < x+y+1 by omega)
  rw [←mul_assoc,←mul_assoc,e,one_mul]
  calc
    _ = ((x+y+1).choose (x+1)*(x+1))*((x+y+1).choose (y+1)*(y+1)) := by ring
    _ = _ := by rw [←hx,←hy]; ring

theorem base_le (x y : ℕ) :
    F 1 (x+y+1) (x+1) (y+1) ≤ ((x+y).choose y)^2 := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < y+1 by omega)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < x+1 by omega)
  rw [mul_right_comm _ (y+1),f.narayana,mul_assoc,mul_comm (_^2)]
  exact Nat.mul_le_mul_right _ (by nlinarith)

theorem small_tree : smallTree (F 1) := by
  intro m t h ht hh
  let x := m-t-1
  let y := t-h
  have eq : x+y+1+h=m := by omega
  rw [show m-t=x+1 by omega,show t+1-h=y+1 by omega]
  refine (f.upper eq (by omega)).trans ((Nat.mul_le_mul_left _ (f.base_le x y)).trans ?_)
  have e := Nat.choose_mul (n:=m-1) hh
  rw [show m-1-h=x+y by omega,show t-h=y by omega] at e
  rw [W,Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose]
  apply le_of_eq
  calc
    _ = ((m-1).choose h * (x+y).choose y)^2*h.factorial := by ring
    _ = _ := by rw [←e]; ring
end OMA.S_arxiv_2602_21578.Estimate.Laws
namespace OMA.S_arxiv_2602_21578.Estimate.Laws
variable {F : Forest} (f : Laws F) {n k a b : ℕ}
include f

theorem symm (k n a b : ℕ) : F k n a b = F k n b a := by
  induction n generalizing k a b with
  | zero =>
    cases k
    · simp [f.empty,and_comm]
    simp [f.nz]
  | succ n ih =>
    match k,a,b with
    | 0,a,b => simp [f.empty]
    | k+1,0,b => rw [f.left,f.right]
    | k+1,a+1,0 => rw [f.right,f.left]
    | k+1,a+1,b+1 =>
      apply Nat.eq_of_mul_eq_mul_left (show 0 < k+1 by omega)
      rw [f.recu,f.recu,ih k a b,ih (k+1) a (b+1),ih (k+1) (a+1) b,
        ih (k+2) (a+1) (b+1),ih (k+1) (a+1) (b+1)]
      ring
def Increasing (F : Forest) (n : ℕ) := ∀ k a b, b < a → F k n (a+1) b ≤ F k n a (b+1)

theorem inc_next (h : Increasing F n) (he : b < a) (k : ℕ) (hb : 0 < b) :
    (k+1)*F (k+1) (n+1) (a+1) b +
      n*(F (k+1) n a (b+1)-F (k+1) n (a+1) b) ≤
    (k+1)*F (k+1) (n+1) a (b+1) := by
  obtain ⟨u,rfl⟩ : ∃ u, a=u+1 := ⟨a-1,by omega⟩
  obtain ⟨v,rfl⟩ : ∃ v, b=v+1 := ⟨b-1,by omega⟩
  have e₁ := h k u v (by omega)
  have e₂ := h (k+1) (u+1) (v+1) he
  have e₃ := h (k+2) (u+1) (v+1) he
  have e₄ := h (k+1) (u+1) v (by omega)
  have e₅ : F (k+1) n (u+1) (v+1) ≤ F (k+1) n u (v+1+1) := by
    by_cases l : v+1 < u
    · exact h _ _ _ l
    rw [show u=v+1 by omega,f.symm (k+1) n (v+1+1) (v+1)]
  rw [f.recu,f.recu,add_assoc,←mul_add,Nat.add_sub_of_le e₂]
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  omega

theorem inc (n : ℕ) : Increasing F n := by
  induction n with
  | zero =>
    intro k a b h
    cases k
    · simp [f.empty]
    simp [f.nz]
  | succ n ih =>
    intro k a b h
    cases k with
    | zero => simp [f.empty]
    | succ k =>
      by_cases e : b=0
      · simp [e,f.right]
      apply Nat.le_of_mul_le_mul_left _ (show 0 < k+1 by omega)
      exact (Nat.le_add_right _ _).trans (f.inc_next ih h k (by omega))
end OMA.S_arxiv_2602_21578.Estimate.Laws
namespace OMA.S_arxiv_2602_21578.Estimate.Laws
variable {F : Forest} (f : Laws F) {n g s a r : ℕ}

theorem factor (hs : s+a=n) (hg : g+r=s) (_ha : r < a) :
    n.descFactorial (g+1) * (a+r-1).choose r = n.choose s * s.descFactorial g * a := by
  have e₁ := Nat.choose_mul (n:=n) (show g+1 ≤ s+1 by omega)
  have e₂ := Nat.choose_succ_right_eq n s
  rw [show n-(g+1)=a+r-1 by omega,show s+1-(g+1)=r by omega] at e₁
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
    mul_assoc,←e₁]
  rw [Nat.factorial_succ]
  have e₃ := Nat.add_one_mul_choose_eq s g
  rw [show n-s=a by omega] at e₂
  calc
    _ = n.choose (s+1) * ((s+1).choose (g+1)*(g+1))*g.factorial := by ring
    _ = n.choose (s+1)*(s+1)*(g.factorial*s.choose g) := by rw [← e₃]; ring
    _ = _ := by rw [e₂]; ring

include f
theorem fall (ha : r < a) (hr : 0 < r) (g : ℕ) :
    (a+r+g).descFactorial (g+1) * (F 1 (a+r) a (r+1) - F 1 (a+r) (a+1) r) ≤
    (a+r+g)*(F 1 (a+r+g) a (r+1) - F 1 (a+r+g) (a+1) r) := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [←add_assoc,Nat.succ_descFactorial_succ,mul_assoc]
    apply Nat.mul_le_mul_left
    apply le_trans ih
    have e := f.inc_next (f.inc (a+r+g)) ha 0 hr
    simp only [zero_add,one_mul] at e
    omega

theorem ratio (ha : r < a) (hr : 0 < r) :
    F 1 (a+r) (a+1) r * (a*(a+1)) = F 1 (a+r) a (r+1) * (r*(r+1)) := by
  have e := f.narayana a (r-1)
  have d := f.narayana (a-1) r
  have h := Nat.choose_succ_right_eq (a+r-1) (r-1)
  rw [show a+(r-1)=a+r-1 by omega,show a+r-1+1=a+r by omega,
    show r-1+1=r by omega] at e
  rw [show a-1+r=a+r-1 by omega,show a+r-1+1=a+r by omega,show a-1+1=a by omega] at d
  rw [show r-1+1=r by omega,show a+r-1-(r-1)=a by omega] at h
  apply Nat.eq_of_mul_eq_mul_right (show 0 < a*r by exact Nat.mul_pos (by omega) hr)
  calc
    _ = (F 1 (a+r) (a+1) r * (a+1) * r) * a^2 := by ring
    _ = (a+r)*((a+r-1).choose (r-1)*a)^2 := by rw [e]; ring
    _ = (F 1 (a+r) a (r+1) * a * (r+1)) * r^2 := by rw [←h,d]; ring
    _ = _ := by ring

theorem big_tree : bigTree (F 1) := by
  intro n s g r a hs hg hr ha
  refine ⟨f.inc n 1 _ _ ha,?_⟩
  have c := f.fall ha hr g
  rw [show a+r+g=n by omega] at c
  have d := f.narayana (a-1) r
  rw [show a-1+r=a+r-1 by omega,show a+r-1+1=a+r by omega,show a-1+1=a by omega] at d
  have e : (F 1 (a+r) a (r+1) - F 1 (a+r) (a+1) r)*(a*(a+1)) =
            F 1 (a+r) a (r+1)*(a*(a+1)-r*(r+1)) := by
    rw [Nat.sub_mul,f.ratio ha hr,Nat.mul_sub]
  refine le_trans ?_ ((Nat.mul_le_mul_right (a*(a+1)*(r+1)) c).trans
     (le_of_eq (by ring)))
  apply le_of_eq
  apply Nat.eq_of_mul_eq_mul_right (show 0 < a by omega)
  let l := a*(a+1)-r*(r+1)
  calc
    _ = (n.choose s*s.descFactorial g*a)*(a+r-1).choose r*(a+r)*l := by unfold gain l; ring
    _ = n.descFactorial (g+1)*((a+r)*((a+r-1).choose r)^2)*l := by
      rw [←factor hs hg ha]; ring
    _ = n.descFactorial (g+1)*(F 1 (a+r) a (r+1)*l)*(r+1)*a := by rw [←d]; ring
    _ = _ := by unfold l; rw [←e]; ring
end OMA.S_arxiv_2602_21578.Estimate.Laws
noncomputable section
namespace OMA.S_arxiv_2602_21578.Estimate
open PowerSeries
abbrev Three (R : Type) := PowerSeries (PowerSeries (PowerSeries R))
namespace Series
variable {R : Type} [CommSemiring R]

def x : Three R := C X
def y : Three R := C (C X)
def θ (f : Three R) := X * derivative _ f
def at3 (f : Three R) (n a b : ℕ) := coeff b (coeff a (coeff n f))
def build (f : ℕ → ℕ → ℕ → R) : Three R :=
  mk fun n => mk fun a => mk fun b => f n a b

theorem at_build (f : ℕ → ℕ → ℕ → R) (n a b : ℕ) :
    at3 (build f) n a b = f n a b := by simp [at3,build]

theorem ext3 {p q : Three R} (h : ∀ n a b, at3 p n a b = at3 q n a b) : p=q := by
  apply PowerSeries.ext
  intro n
  apply PowerSeries.ext
  intro a
  apply PowerSeries.ext
  exact h n a

theorem at_add (p q : Three R) (n a b : ℕ) :
    at3 (p+q) n a b = at3 p n a b + at3 q n a b := by simp [at3]

theorem at_scale (p : Three R) (k n a b : ℕ) :
    at3 (k • p) n a b = k • at3 p n a b := by
  simp only [at3,map_nsmul]

theorem at_z (p : Three R) (n a b : ℕ) :
    at3 (X*p) (n+1) a b = at3 p n a b := by rw [at3,coeff_succ_X_mul,at3]
theorem at_x (p : Three R) (n a b : ℕ) :
    at3 (x*p) n (a+1) b = at3 p n a b := by rw [at3,x,coeff_C_mul,coeff_succ_X_mul,at3]
theorem at_y (p : Three R) (n a b : ℕ) :
    at3 (y*p) n a (b+1) = at3 p n a b := by rw [at3,y,coeff_C_mul,coeff_C_mul,coeff_succ_X_mul,at3]

theorem at_one (n a b : ℕ) : at3 (1 : Three R) n a b =
    if n=0 ∧ a=0 ∧ b=0 then 1 else 0 := by
  simp only [at3,coeff_one,apply_ite (coeff a),apply_ite (coeff b),map_zero]
  split_ifs <;> simp_all

theorem at_theta (p : Three R) (n a b : ℕ) :
    at3 (θ p) n a b = n • at3 p n a b := by
  cases n with
  | zero => simp [θ,at3,coeff_zero_X_mul]
  | succ n =>
    rw [θ,at_z,at3,coeff_derivative,←Nat.cast_succ,←nsmul_eq_mul',
        map_nsmul,map_nsmul]
    rfl

theorem at_mul (p q : Three R) (n a b : ℕ) :
    at3 (p*q) n a b = ∑ i ∈ Finset.range (n+1), ∑ u ∈ Finset.range (a+1),
      ∑ v ∈ Finset.range (b+1), at3 p i u v * at3 q (n-i) (a-u) (b-v) := by
  simp only [at3,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,map_sum]

def Ric (p : Three R) := p = X * (x*y + x*p + y*p + p*p + θ p)

theorem peel {p : Three R} (h : Ric p) (k : ℕ) :
    (k+1) • p^(k+1) =
    X * ((k+1) • (x*(y*p^k) + x*p^(k+1) + y*p^(k+1) + p^(k+2)) + θ (p^(k+1))) := by
  calc
    _ = (k+1) • (p * p^k) := by rw [pow_succ']
    _ = (k+1) • ((X*(x*y+x*p+y*p+p*p+θ p)) * p^k) := by
      conv_lhs => arg 2; lhs; rw [show p=_ from h]
    _ = _ := by
      rw [θ,θ,derivative_pow,Nat.add_sub_cancel]
      simp only [nsmul_eq_mul,Nat.cast_add,Nat.cast_one,pow_succ]
      ring

def forest (p : Three ℕ) : Forest := fun k => at3 (p^k)

theorem laws {p q : Three ℕ} (h : Ric p) (e : p=X*(x*(y*q))) : Laws (forest p) where
  empty := by intro n a b; rw [forest,pow_zero,at_one]
  nz := by
    intro k a b
    rw [forest,pow_succ',e]
    simp only [at3,mul_assoc,coeff_zero_X_mul,map_zero]
  left := by
    intro k n b
    rw [forest,pow_succ',e]
    rw [show X*(x*(y*q))=x*(X*(y*q)) by ring,mul_assoc]
    simp only [at3,x,coeff_C_mul,coeff_zero_X_mul,map_zero]
  right := by
    intro k n a
    rw [forest,pow_succ',e]
    rw [show X*(x*(y*q))=y*(X*(x*q)) by ring,mul_assoc]
    simp only [at3,y,coeff_C_mul,coeff_zero_X_mul]
  recu := by
    intro k n a b
    have l := congrArg (fun g => at3 g (n+1) (a+1) (b+1)) (peel h k)
    simpa only [at_scale,at_z,at_x,at_y,at_add,at_theta,smul_eq_mul,forest] using l
end Series
end OMA.S_arxiv_2602_21578.Estimate
namespace OMA.S_arxiv_2602_21578.Estimate.Series
open Finset PowerSeries
variable {p q : Three ℕ}

theorem two (h : Ric p) (e : p=X*(x*(y*q))) (n a b : ℕ) :
    forest p 2 (n+1) (a+1) (b+1) =
    total (fun k => total (fun u => total (fun v =>
      forest p 1 (k+1) (u+1) (v+1) * forest p 1 (n-k) (a-u) (b-v)) b) a) n := by
  have f := laws h e
  have eq (i j l : ℕ) : forest p 1 (i+1) (j+1) (l+1) = at3 q i j l := by
    rw [forest,pow_one,e,at_z,at_x,at_y]
  have eq' (i j l : ℕ) : at3 p i j l = forest p 1 i j l := by rw [forest,pow_one]
  have fix : p^2 = X*(x*(y*(q*p))) := by
    rw [pow_two]
    conv_lhs => lhs; rw [e]
    simp only [mul_assoc]
  rw [forest,fix,at_z,at_x,at_y,at_mul]
  simp only [total_eq,eq,eq']
  rw [sum_range_succ]
  simp only [tsub_self,f.nz,mul_zero,sum_const_zero,add_zero]
  apply sum_congr rfl
  intro i _
  rw [sum_range_succ]
  simp only [tsub_self,f.left,mul_zero,sum_const_zero,add_zero]
  apply sum_congr rfl
  intro j _
  rw [sum_range_succ]
  simp only [tsub_self,f.right,mul_zero,add_zero]

theorem step_eq (h : Ric p) (e : p=X*(x*(y*q))) : forest p 1 = step (forest p 1) := by
  have f := laws h e
  funext n a b
  match n,a,b with
  | 0,a,b => rw [f.nz,step]
  | 1,0,b => simp [step,f.left]
  | 1,a+1,0 => simp [step,f.right]
  | 1,a+1,b+1 =>
    have l := f.recu 0 0 a b
    simpa [f.empty,f.nz,step] using l
  | n+2,0,b => simp [step,f.left]
  | n+2,a+1,0 => simp [step,f.right]
  | n+2,a+1,b+1 =>
    have l := f.recu 0 (n+1) a b
    simp only [zero_add,one_mul,f.empty,Nat.succ_ne_zero,false_and,ite_false] at l
    rw [l,two h e]
    simp only [step,Nat.succ_ne_zero,or_self,ite_false,Nat.add_sub_cancel,Nat.add_sub_add_right]
    ring
end OMA.S_arxiv_2602_21578.Estimate.Series
namespace OMA.S_arxiv_2602_21578.Estimate.Series
open PowerSeries

theorem theta_mul {R : Type} [CommSemiring R] (p q : Three R) :
    θ (p*q) = θ p*q + p*θ q := by
  simp only [θ,Derivation.leibniz,smul_eq_mul]
  ring

theorem logarithmic {f p : Three ℚ} (hn : f ≠ 0)
    (h : θ f = X*(x*(y*f) + x*θ f + y*θ f + θ (θ f))) (e : θ f = p*f) :
    Ric p := by
  apply mul_right_cancel₀ hn
  rw [←e,h]
  conv_lhs =>
    rw [e,theta_mul,e]
  ring

noncomputable def liftQ : Three ℕ →+* Three ℚ :=
  PowerSeries.map (PowerSeries.map (PowerSeries.map (Nat.castRingHom ℚ)))

theorem at_liftQ (p : Three ℕ) (n a b : ℕ) :
    at3 (liftQ p) n a b = ((at3 p n a b : ℕ) : ℚ) := by simp [at3,liftQ,coeff_map]

theorem liftQ_inj : Function.Injective liftQ := by
  intro p q h
  apply ext3
  intro n a b
  have e := congrArg (fun t => at3 t n a b) h
  simpa [at_liftQ] using e

theorem liftQ_theta (p : Three ℕ) : liftQ (θ p) = θ (liftQ p) := by
  apply ext3
  intro n a b
  simp [at_liftQ,at_theta,nsmul_eq_mul]

theorem natural {p : Three ℕ} (h : Ric (liftQ p)) : Ric p := by
  apply liftQ_inj
  rw [map_mul,map_add,map_add,map_add,map_add,map_mul,map_mul,map_mul,map_mul,liftQ_theta]
  simpa only [liftQ,x,y,map_X,map_C] using (show liftQ p = _ from h)
end OMA.S_arxiv_2602_21578.Estimate.Series
namespace OMA.S_arxiv_2602_21578.Estimate.Series
open PowerSeries

noncomputable def allSeries (A : ℕ → ℕ → ℕ) : Three ℚ :=
  build fun n a b => A n a * (A n b : ℚ) / n.factorial

variable {A : ℕ → ℕ → ℕ}
theorem nonzero (h : A 0 0 = 1) : allSeries A ≠ 0 := by
  intro e
  have l := congrArg (fun p => at3 p 0 0 0) e
  simp only [allSeries,at_build,h] at l
  simp [at3] at l

theorem unrestricted (z : ∀ n, A (n+1) 0 = 0)
    (recA : ∀ n a, A (n+1) (a+1) = A n a + n*A n (a+1)) :
    θ (allSeries A) = X*(x*(y*allSeries A) + x*θ (allSeries A) +
      y*θ (allSeries A) + θ (θ (allSeries A))) := by
  apply ext3
  intro n a b
  cases n with
  | zero => rw [at_theta,zero_smul,at3,coeff_zero_X_mul,map_zero,map_zero]
  | succ n =>
    rw [at_theta,at_z,at_add,at_add,at_add,at_theta,at_theta]
    have zn (k : ℕ) : (n:ℚ) * (A n 0 * (A n k : ℚ) / n.factorial) = 0 := by
      cases n <;> simp [z]
    have zn' (k : ℕ) : (n:ℚ) * (A n k * (A n 0 : ℚ) / n.factorial) = 0 := by
      cases n <;> simp [z]
    have x0 (q : Three ℚ) (b : ℕ) : at3 (x*q) n 0 b=0 := by
      rw [x,at3,coeff_C_mul,coeff_zero_X_mul,map_zero]
    have y0 (q : Three ℚ) (a : ℕ) : at3 (y*q) n a 0=0 := by
      rw [y,at3,coeff_C_mul,coeff_C_mul,coeff_zero_X_mul]
    match a,b with
    | 0,0 => simp [x0,y0,allSeries,at_build,z,nsmul_eq_mul,zn]
    | 0,b+1 => simp [x0,at_y,at_theta,allSeries,at_build,z,nsmul_eq_mul,zn]
    | a+1,0 => simp [y0,at_x,at_theta,allSeries,at_build,z,nsmul_eq_mul,zn']
    | a+1,b+1 =>
      simp only [at_x,at_y,at_theta,allSeries,at_build,recA,nsmul_eq_mul,Nat.factorial_succ]
      push_cast
      have hp : (n.factorial : ℚ) ≠ 0 := by positivity
      field_simp
      ring
end OMA.S_arxiv_2602_21578.Estimate.Series
namespace OMA.S_arxiv_2602_21578.Estimate.Series
open PowerSeries Finset

def SplitAt (A : ℕ → ℕ → ℕ) (T : Table) := ∀ n a b,
  A (n+1) a * A (n+1) b =
    ∑ i ∈ range (n+1), ∑ u ∈ range (a+1), ∑ v ∈ range (b+1),
      n.choose i * T (i+1) u v * (A (n-i) (a-u) * A (n-i) (b-v))

variable {A : ℕ → ℕ → ℕ} {T G : Table}
theorem decompose (h : SplitAt A T) (e : ∀ n u v, T (n+1) u v=n.factorial*G (n+1) u v)
    (z : ∀ a b, G 0 a b = 0) :
    θ (allSeries A) = liftQ (build G) * allSeries A := by
  apply ext3
  intro n a b
  rw [at_theta,at_mul]
  cases n with
  | zero => simp [at_liftQ,at_build,z]
  | succ n =>
    rw [sum_range_succ']
    simp only [at_liftQ,allSeries,at_build,z,Nat.cast_zero,zero_mul,sum_const_zero,add_zero,
      Nat.add_sub_add_right]
    have hh := congrArg (fun t : ℕ => (t : ℚ)) (h n a b)
    push_cast at hh
    rw [nsmul_eq_mul,Nat.factorial_succ,Nat.cast_mul, hh, ←mul_div_assoc, mul_div_mul_left _ _
      (by positivity : ((n+1:ℕ):ℚ) ≠ 0)]
    simp only [sum_div]
    refine sum_congr rfl ?_
    intro i hi
    have hp : (n.choose i : ℚ) * i.factorial * (n-i).factorial = n.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show i ≤ n from Nat.le_of_lt_succ (mem_range.mp hi))
    refine sum_congr rfl ?_
    intro u _
    refine sum_congr rfl ?_
    intro v _
    rw [e,Nat.cast_mul]
    have hl : ((n-i).factorial : ℚ) ≠ 0 := by positivity
    have hr : (n.factorial : ℚ) ≠ 0 := by positivity
    field_simp
    rw [←hp]
    ring
end OMA.S_arxiv_2602_21578.Estimate.Series
noncomputable section
namespace OMA.S_arxiv_2602_21578.Count
open Equiv
open scoped Classical
variable {α β : Type}

def Invar (p : Perm α) (f : α → Bool) := ∀ i, f (p i) = f i

def classes (p : Perm α) : Setoid α where
  r i j := ∀ f, Invar p f → f i = f j
  iseqv := ⟨fun _ _ _ => rfl,fun h f hf => (h f hf).symm,
    fun h l f hf => (h f hf).trans (l f hf)⟩

abbrev Cycles (p : Perm α) := Quotient (classes p)
abbrev Paint (p : Perm α) := {f : α → Bool // Invar p f}

def cyc (p : Perm α) := Nat.card (Cycles p)

def paintEquiv (p : Perm α) : Paint p ≃ (Cycles p → Bool) where
  toFun f := Quotient.lift f.val (fun _ _ h => h f.val f.property)
  invFun f := ⟨fun i => f (Quotient.mk (classes p) i),
    fun i => congrArg f (Quotient.sound (fun g hg => hg i))⟩
  left_inv _ := rfl
  right_inv f := by funext i; induction i using Quotient.inductionOn; rfl

theorem paints [Finite α] (p : Perm α) : Nat.card (Paint p) = 2^cyc p := by
  rw [Nat.card_congr (paintEquiv p),Nat.card_fun]
  simp [cyc]

theorem cyc_pos [Finite α] [Nonempty α] (p : Perm α) : 0 < cyc p := by
  have : Nonempty (Cycles p) := ⟨Quotient.mk (classes p) (Classical.arbitrary α)⟩
  exact Nat.card_pos

theorem cyc_eq [Finite α] [Finite β] (p : Perm α) (q : Perm β)
    (e : Paint p ≃ Paint q) : cyc p = cyc q := by
  apply Nat.pow_right_injective (a:=2) (by decide)
  dsimp only
  rw [←paints,←paints,Nat.card_congr e]

theorem cyc_congr [Finite α] [Finite β] (e : α ≃ β) (p : Perm α) :
    cyc (e.permCongr p) = cyc p := by
  apply cyc_eq
  refine ⟨fun f => ⟨fun i => f.val (e i),fun i => ?_⟩,
    fun g => ⟨fun i => g.val (e.symm i),fun i => ?_⟩,?_,?_⟩
  · simpa [permCongr_apply] using f.property (e i)
  · simpa [permCongr_apply] using g.property (e.symm i)
  · intro f; ext i; simp
  · intro g; ext i; simp
end OMA.S_arxiv_2602_21578.Count
namespace OMA.S_arxiv_2602_21578.Count
open Equiv
open scoped Classical
noncomputable section
variable {n : ℕ}

abbrev ins (i : Fin (n+1)) (p : Perm (Fin n)) := Perm.decomposeFin.symm (i,p)

theorem head (i : Fin (n+1)) (p : Perm (Fin n)) (f : Fin (n+1) → Bool) :
    Invar (ins i p) f ↔ f i=f 0 ∧ Invar p (fun j => f j.succ) := by
  have aux (e : f i=f 0) (a : Fin (n+1)) : f (swap 0 i a) = f a := by
    rw [swap_apply_def]
    split_ifs with h l
    · rwa [h]
    · rw [l,e]
    · rfl
  constructor
  · intro h
    have e : f i=f 0 := by simpa only [ins,Perm.decomposeFin_symm_apply_zero] using h 0
    refine ⟨e,fun j => ?_⟩
    simpa only [ins,Perm.decomposeFin_symm_apply_succ,aux e] using h j.succ
  · rintro ⟨e,l⟩ j
    cases j using Fin.cases with
    | zero => simpa only [ins,Perm.decomposeFin_symm_apply_zero] using e
    | succ j => simpa only [ins,Perm.decomposeFin_symm_apply_succ,aux e] using l j

theorem insert_succ (i : Fin n) (p : Perm (Fin n)) : cyc (ins i.succ p) = cyc p := by
  apply cyc_eq
  refine ⟨fun f => ⟨fun j => f.val j.succ, ((head _ _ _).mp f.property).2⟩,
    fun g => ⟨Fin.cases (g.val i) g.val, (head _ _ _).mpr ?_⟩,?_,?_⟩
  · simp only [Fin.cases_succ,Fin.cases_zero,true_and]
    exact g.property
  · intro f
    apply Subtype.ext
    funext j
    cases j using Fin.cases with
    | zero => exact ((head _ _ _).mp f.property).1
    | succ j => rfl
  · intro g; rfl

theorem insert_zero (p : Perm (Fin n)) : cyc (ins 0 p) = cyc p + 1 := by
  have eq : Paint (ins 0 p) ≃ Bool × Paint p := by
    refine ⟨fun f => (f.val 0,⟨fun j => f.val j.succ, ((head _ _ _).mp f.property).2⟩),
      fun g => ⟨Fin.cases g.1 g.2.val, (head _ _ _).mpr ⟨rfl,?_⟩⟩,?_,?_⟩
    · exact g.2.property
    · intro f
      apply Subtype.ext
      funext j
      cases j using Fin.cases <;> rfl
    · intro g; rfl
  apply Nat.pow_right_injective (a:=2) (by decide)
  dsimp only
  rw [←paints,Nat.card_congr eq,Nat.card_prod,paints,pow_succ,mul_comm]
  simp
end
end OMA.S_arxiv_2602_21578.Count
namespace OMA.S_arxiv_2602_21578.Count
open Equiv Finset
open scoped Classical
noncomputable section

abbrev Has (α : Type) (a : ℕ) := {p : Perm α // cyc p = a}
def A (n a : ℕ) := Nat.card (Has (Fin n) a)

theorem has_card {α : Type} [Finite α] {n : ℕ} (e : α ≃ Fin n) (a : ℕ) :
    Nat.card (Has α a) = A n a :=
  Nat.card_congr (e.permCongr.subtypeEquiv (by intro p; simp [cyc_congr]))

theorem A_eq (n a : ℕ) : A n a = ∑ p : Perm (Fin n), if cyc p=a then 1 else 0 := by
  rw [A,Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp

theorem A_zero : A 0 0 = 1 := by
  have z (p : Perm (Fin 0)) : cyc p=0 := by
    have : IsEmpty (Cycles p) := ⟨fun i => by induction i using Quotient.inductionOn with
      | _ i => exact Fin.elim0 i⟩
    simp [cyc]
  simp [A_eq,z]

theorem A_pos (n : ℕ) : A (n+1) 0=0 := by
  rw [A_eq]
  apply sum_eq_zero
  intro p _
  exact if_neg (cyc_pos p).ne'

theorem A_rec (n a : ℕ) : A (n+1) (a+1) = A n a + n*A n (a+1) := by
  simp only [A_eq]
  rw [←Equiv.sum_comp Perm.decomposeFin.symm,Fintype.sum_prod_type,Fin.sum_univ_succ]
  change (∑ p : Perm (Fin n), if cyc (ins 0 p) = a+1 then 1 else 0) +
    (∑ i : Fin n, ∑ p : Perm (Fin n), if cyc (ins i.succ p) = a+1 then 1 else 0) = _
  simp [insert_zero,insert_succ]
end
end OMA.S_arxiv_2602_21578.Count
namespace OMA.S_arxiv_2602_21578.Count
open Equiv Finset
open scoped Classical
noncomputable section
variable {α : Type}

abbrev On (s : Finset α) := {i // i ∈ s}
abbrev Off (s : Finset α) := {i // i ∉ s}

def glue (s : Finset α) (p : Perm (On s)) (q : Perm (Off s)) : Perm α where
  toFun i := if h : i ∈ s then p ⟨i,h⟩ else (q ⟨i,h⟩).val
  invFun i := if h : i ∈ s then p.symm ⟨i,h⟩ else (q.symm ⟨i,h⟩).val
  left_inv i := by
    dsimp only
    by_cases h : i ∈ s
    · rw [dif_pos h,dif_pos (p ⟨i,h⟩).property]; simp
    · rw [dif_neg h,dif_neg (q ⟨i,h⟩).property]; simp
  right_inv i := by
    dsimp only
    by_cases h : i ∈ s
    · rw [dif_pos h,dif_pos (p.symm ⟨i,h⟩).property]; simp
    · rw [dif_neg h,dif_neg (q.symm ⟨i,h⟩).property]; simp

variable {s : Finset α} {p : Perm (On s)} {q : Perm (Off s)}

theorem glue_in (i : On s) : glue s p q i = (p i).val := by
  simp only [glue,Equiv.coe_fn_mk,dif_pos i.property]

theorem glue_out (i : Off s) : glue s p q i = (q i).val := by
  simp only [glue,Equiv.coe_fn_mk,dif_neg i.property]

theorem glue_inj {p' : Perm (On s)} {q' : Perm (Off s)}
    (e : glue s p q = glue s p' q') : p=p' ∧ q=q' := by
  constructor
  · ext i
    rw [←glue_in (q:=q),e,glue_in]
  · ext i
    rw [←glue_out (p:=p),e,glue_out]

theorem glue_exists (g : Perm α) (h : ∀ i, g i ∈ s ↔ i ∈ s) :
    ∃ p q, glue s p q = g := by
  let P := g.subtypePerm h
  let Q := g.subtypePerm (p:=fun i => i ∉ s) (fun i => not_congr (h i))
  refine ⟨P,Q,?_⟩
  ext i
  by_cases e : i ∈ s
  · exact glue_in (p:=P) (q:=Q) ⟨i,e⟩
  · exact glue_out (p:=P) (q:=Q) ⟨i,e⟩

def joinColor (s : Finset α) (f : On s → Bool) (g : Off s → Bool) (i : α) :=
  if h : i ∈ s then f ⟨i,h⟩ else g ⟨i,h⟩

@[simp] theorem join_in (f : On s → Bool) (g : Off s → Bool) (i : On s) :
    joinColor s f g i = f i := by simp [joinColor,i.property]
@[simp] theorem join_out (f : On s → Bool) (g : Off s → Bool) (i : Off s) :
    joinColor s f g i = g i := by simp [joinColor,i.property]

theorem invar_on {f : α → Bool} (h : Invar (glue s p q) f) :
    Invar p (fun i => f i) := by
  intro i
  simpa only [glue_in] using h i
theorem invar_off {f : α → Bool} (h : Invar (glue s p q) f) :
    Invar q (fun i => f i) := by
  intro i
  simpa only [glue_out] using h i
theorem invar_join {f : On s → Bool} {g : Off s → Bool} (a : Invar p f) (b : Invar q g) :
    Invar (glue s p q) (joinColor s f g) := by
  intro i
  by_cases e : i ∈ s
  · rw [glue_in (i:=⟨i,e⟩),join_in,a]; simp [joinColor,e]
  · rw [glue_out (i:=⟨i,e⟩),join_out,b]; simp [joinColor,e]

theorem cyc_glue [Finite α] (p : Perm (On s)) (q : Perm (Off s)) :
    cyc (glue s p q) = cyc p + cyc q := by
  have e : Paint (glue s p q) ≃ Paint p × Paint q := by
    refine ⟨fun f => (⟨_,invar_on f.property⟩,⟨_,invar_off f.property⟩),
      fun g => ⟨_,invar_join g.1.property g.2.property⟩,?_,?_⟩
    · intro f
      apply Subtype.ext
      funext i
      dsimp [joinColor]
      split <;> rfl
    · intro g
      apply Prod.ext <;> apply Subtype.ext <;> funext i <;> simp
  apply Nat.pow_right_injective (a:=2) (by decide)
  dsimp only
  rw [←paints,Nat.card_congr e,Nat.card_prod,paints,paints,pow_add]
end
end OMA.S_arxiv_2602_21578.Count
namespace OMA.S_arxiv_2602_21578.Count
open Equiv Finset
open scoped Classical
noncomputable section
variable {α β : Type}
abbrev Duo (α : Type) := Perm α × Perm α

def Joint (p : Duo α) := ∀ f : α → Bool, Invar p.1 f → Invar p.2 f → ∀ i j, f i=f j

def relabel (e : α ≃ β) : Duo α ≃ Duo β := Equiv.prodCongr e.permCongr e.permCongr

theorem joint_map (e : α ≃ β) (p : Duo α) : Joint (relabel e p) ↔ Joint p := by
  constructor
  · intro h f g k i j
    have l := h (fun i => f (e.symm i)) (by intro i; simpa [relabel,permCongr_apply] using g (e.symm i))
      (by intro i; simpa [relabel,permCongr_apply] using k (e.symm i)) (e i) (e j)
    simpa using l
  · intro h f g k i j
    have l := h (fun i => f (e i)) (by intro i; simpa [relabel,permCongr_apply] using g (e i))
      (by intro i; simpa [relabel,permCongr_apply] using k (e i)) (e.symm i) (e.symm j)
    simpa using l

def join (s : Finset α) (p : Duo (On s)) (q : Duo (Off s)) : Duo α :=
  (glue s p.1 q.1,glue s p.2 q.2)

variable [Fintype α]

def piece (i : α) (p : Duo α) : Finset α :=
  univ.filter fun j => ∀ f, Invar p.1 f → Invar p.2 f → f j=f i

theorem mem_piece {i j : α} {p : Duo α} :
    j ∈ piece i p ↔ ∀ f, Invar p.1 f → Invar p.2 f → f j=f i := by
  simp [piece]

theorem self_piece (i : α) (p : Duo α) : i ∈ piece i p := mem_piece.mpr (fun _ _ _ => rfl)

variable {s : Finset α} {i : α}
theorem join_piece (hi : i ∈ s) (p : Duo (On s)) (q : Duo (Off s)) :
    piece i (join s p q)=s ↔ Joint p := by
  constructor
  · intro e f l r j k
    let g := fun _ : Off s => false
    have h (z : On s) : f z = f ⟨i,hi⟩ := by
      have a : z.val ∈ piece i (join s p q) := by rw [e]; exact z.property
      have b := mem_piece.mp a (joinColor s f g)
        (invar_join l (by intro; rfl)) (invar_join r (by intro; rfl))
      rw [join_in,join_in (i:=⟨i,hi⟩)] at b
      exact b
    exact (h j).trans (h k).symm
  · intro h
    ext j
    rw [mem_piece]
    constructor
    · intro a
      by_contra e
      let f := fun _ : On s => true
      let g := fun _ : Off s => false
      have b := a (joinColor s f g)
        (invar_join (by intro; rfl) (by intro; rfl)) (invar_join (by intro; rfl) (by intro; rfl))
      simp [joinColor,e,hi,f,g] at b
    · intro l f a b
      exact h (fun z => f z) (invar_on a) (invar_on b) ⟨j,l⟩ ⟨i,hi⟩

abbrev Connected (α : Type) := {p : Duo α // Joint p}

def joinEquiv (hi : i ∈ s) : Connected (On s) × Duo (Off s) ≃ {p : Duo α // piece i p=s} :=
  Equiv.ofBijective (fun t => ⟨join s t.1.val t.2,(join_piece hi _ _).mpr t.1.property⟩) (by
    constructor
    · rintro ⟨⟨⟨a,b⟩,h⟩,c,d⟩ ⟨⟨⟨a',b'⟩,h'⟩,c',d'⟩ e
      have ⟨ea,ec⟩ := glue_inj (congrArg (fun z => z.val.1) e)
      have ⟨eb,ed⟩ := glue_inj (congrArg (fun z => z.val.2) e)
      dsimp only at ea eb ec ed
      subst a' b' c' d'
      rfl
    · rintro ⟨⟨a,b⟩,e⟩
      have ha (j : α) : a j ∈ s ↔ j ∈ s := by
        rw [←e,mem_piece,mem_piece]
        exact ⟨fun l f x y => (x j).symm.trans (l f x y),fun l f x y => (x j).trans (l f x y)⟩
      have hb (j : α) : b j ∈ s ↔ j ∈ s := by
        rw [←e,mem_piece,mem_piece]
        exact ⟨fun l f x y => (y j).symm.trans (l f x y),fun l f x y => (y j).trans (l f x y)⟩
      obtain ⟨l,r,rfl⟩ := glue_exists a ha
      obtain ⟨u,v,rfl⟩ := glue_exists b hb
      exact ⟨(⟨(l,u),(join_piece hi (l,u) (r,v)).mp e⟩,r,v),rfl⟩)
end
end OMA.S_arxiv_2602_21578.Count
namespace OMA.S_arxiv_2602_21578.Count
open Equiv Finset
open scoped Classical
noncomputable section
variable {α β X Y : Type} [Fintype α] [Fintype β] [Fintype X] [Fintype Y]

def mass (f : X → Duo α) (a b : ℕ) :=
  ∑ i : X, if cyc (f i).1=a ∧ cyc (f i).2=b then 1 else 0
abbrev Spec (α : Type) (a b : ℕ) :=
  {p : Connected α // cyc p.val.1=a ∧ cyc p.val.2=b}

def T (n a b : ℕ) := Nat.card (Spec (Fin n) a b)

theorem mass_all [DecidableEq α] {n : ℕ} (e : α ≃ Fin n) (a b : ℕ) :
    mass (α:=α) (fun p : Duo α => p) a b = A n a*A n b := by
  rw [←has_card e,←has_card e,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    Fintype.card_subtype,Fintype.card_subtype,mass,Fintype.sum_prod_type]
  rw [Finset.card_eq_sum_ones,Finset.card_eq_sum_ones,Finset.sum_mul]
  simp only [Finset.mul_sum,one_mul,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases l : cyc i=a <;> simp [l]

theorem mass_connected [DecidableEq α] {n : ℕ} (e : α ≃ Fin n) (a b : ℕ) :
    mass (α:=α) (fun p : Connected α => p.val) a b = T n a b := by
  let E : Connected α ≃ Connected (Fin n) := (relabel e).subtypeEquiv
    (by intro p; exact (joint_map _ _).symm)
  have d : Spec α a b ≃ Spec (Fin n) a b := E.subtypeEquiv (by
    intro i
    change _ ↔ cyc (e.permCongr i.val.1)=a ∧ cyc (e.permCongr i.val.2)=b
    rw [cyc_congr,cyc_congr])
  rw [T,←Nat.card_congr d,Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp [mass]

omit [Fintype α] [Fintype β] in
theorem mass_prod (f : X → Duo α) (g : Y → Duo β) (a b : ℕ) :
    (∑ x : X, ∑ y : Y, if cyc (f x).1 + cyc (g y).1 = a ∧ cyc (f x).2 + cyc (g y).2 = b
      then 1 else 0) =
      ∑ u ∈ range (a+1), ∑ v ∈ range (b+1), mass f u v * mass g (a-u) (b-v) := by
  simp only [mass,Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s:=range (a+1)) (t:=range (b+1))]
  simp_rw [Finset.sum_comm (s:=range (a+1)) (t:=univ (α:=X))]
  rw [Finset.sum_comm (s:=range (b+1)) (t:=univ (α:=X))]
  apply sum_congr rfl
  intro i _
  simp_rw [Finset.sum_comm (s:=range (a+1)) (t:=univ (α:=Y))]
  rw [Finset.sum_comm (s:=range (b+1)) (t:=univ (α:=Y))]
  apply sum_congr rfl
  intro j _
  simp only [ite_mul,one_mul,zero_mul]
  by_cases u : cyc (f i).1 ≤ a
  · by_cases v : cyc (f i).2 ≤ b
    · rw [sum_eq_single_of_mem (cyc (f i).2) (mem_range.mpr (by omega))]
      · rw [sum_eq_single_of_mem (cyc (f i).1) (mem_range.mpr (by omega))]
        · split_ifs <;> omega
        · intro w _ h; simp [Ne.symm h]
      · intro w _ h; simp [Ne.symm h]
    · rw [if_neg (by omega),eq_comm]
      apply sum_eq_zero
      intro w hw
      have := mem_range.mp hw
      simp [show cyc (f i).2 ≠ w by omega]
  · rw [if_neg (by omega),eq_comm]
    apply sum_eq_zero
    intro w hw
    apply sum_eq_zero
    intro t ht
    have := mem_range.mp ht
    simp [show cyc (f i).1 ≠ t by omega]
end
end OMA.S_arxiv_2602_21578.Count
namespace OMA.S_arxiv_2602_21578.Count
open Equiv Finset
open scoped Classical
noncomputable section
variable {α : Type} [Fintype α]

theorem per_set [DecidableEq α] (s : Finset α) (i : α) (hi : i ∈ s) (a b : ℕ)
    {m n : ℕ} (hm : s.card=m) (hn : Fintype.card α-m=n) :
    mass (fun p : {p : Duo α // piece i p=s} => p.val) a b =
      ∑ u ∈ range (a+1), ∑ v ∈ range (b+1), T m u v * (A n (a-u) * A n (b-v)) := by
  let L : On s ≃ Fin m := Fintype.equivFinOfCardEq (by simpa [On] using hm)
  let R : Off s ≃ Fin n := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl]
    simpa [hm] using hn)
  rw [mass,←Equiv.sum_comp (joinEquiv hi),Fintype.sum_prod_type]
  change (∑ p : Connected (On s), ∑ q : Duo (Off s),
    if cyc (glue s p.val.1 q.1)=a ∧ cyc (glue s p.val.2 q.2)=b then 1 else 0) = _
  simp only [cyc_glue]
  rw [mass_prod (fun p : Connected (On s) => p.val) (fun q : Duo (Off s) => q)]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  exact congrArg₂ (· * ·) (mass_connected L u v) (mass_all R (a-u) (b-v))
end
end OMA.S_arxiv_2602_21578.Count
namespace OMA.S_arxiv_2602_21578.Count
open Equiv Finset
open scoped Classical
noncomputable section

theorem rooted (n a b : ℕ) :
    A (n+1) a*A (n+1) b =
    ∑ j ∈ range (n+1), ∑ u ∈ range (a+1), ∑ v ∈ range (b+1),
      n.choose j * T (j+1) u v * (A (n-j) (a-u) * A (n-j) (b-v)) := by
  let i := (0 : Fin (n+1))
  let S := univ.erase i
  have sc : S.card = n := by simp [S]
  let L := fun p : Duo (Fin (n+1)) => (piece i p).erase i
  have l : Set.MapsTo L (↑(univ : Finset (Duo (Fin (n+1))))) (↑S.powerset) := by
    intro p _
    exact mem_powerset.mpr (erase_subset_erase _ (subset_univ _))
  rw [←mass_all (Equiv.refl (Fin (n+1))),mass,←sum_fiberwise_of_maps_to l,sum_powerset,sc]
  apply sum_congr rfl
  intro j hj
  let D := ∑ u ∈ range (a+1), ∑ v ∈ range (b+1),
    T (j+1) u v * (A (n-j) (a-u)*A (n-j) (b-v))
  have k : ∀ t ∈ powersetCard j S, i ∉ t ∧ t.card=j := by
    intro t ht
    have ⟨s,e⟩ := mem_powersetCard.mp ht
    exact ⟨fun h => notMem_erase i _ (s h),e⟩
  refine Eq.trans (b:=∑ _ ∈ powersetCard j S,D) (sum_congr rfl ?_) ?_
  · intro t ht
    have ⟨h,e⟩ := k t ht
    have he (p : Duo (Fin (n+1))) : L p=t ↔ piece i p=insert i t := by
      constructor
      · intro eq; rw [←eq]; exact (insert_erase (self_piece _ _)).symm
      · intro eq; simp [L,eq,h]
    have r := per_set (insert i t) i (mem_insert_self _ _) a b
      (show (insert i t).card = j+1 by rw [card_insert_of_notMem h,e])
      (show Fintype.card (Fin (n+1))-(j+1)=n-j by simp)
    rw [Finset.sum_subtype _ (p:=fun p => piece i p=insert i t) (by intro p; simp [he p])]
    exact r
  · rw [sum_const,card_powersetCard,sc,smul_eq_mul]
    simp only [D,mul_sum,mul_assoc]
end
end OMA.S_arxiv_2602_21578.Count
namespace OMA.S_arxiv_2602_21578.Count
open Equiv Finset
open scoped Classical
noncomputable section
variable {α : Type} [Fintype α] {a b : ℕ}

instance act : MulAction (Perm α) (Spec α a b) where
  smul g p := ⟨⟨relabel g p.val.val,(joint_map g p.val.val).mpr p.val.property⟩,by
    change cyc (g.permCongr p.val.val.1)=a ∧ cyc (g.permCongr p.val.val.2)=b
    rw [cyc_congr,cyc_congr]; exact p.property⟩
  one_smul p := by
    apply Subtype.ext
    apply Subtype.ext
    change relabel (1 : Perm α) p.val.val=p.val.val
    ext i <;> rfl
  mul_smul g h p := by
    apply Subtype.ext
    apply Subtype.ext
    change relabel (g*h) p.val.val=relabel g (relabel h p.val.val)
    ext i <;> rfl

theorem fixed_iff (g : Perm α) (p : Spec α a b) :
    g • p=p ↔ (∀ i, g (p.val.val.1 i)=p.val.val.1 (g i)) ∧
      (∀ i, g (p.val.val.2 i)=p.val.val.2 (g i)) := by
  constructor
  · intro e
    have h : relabel g p.val.val=p.val.val := congrArg (fun s => s.val.val) e
    constructor
    · intro i
      have l := congrArg (fun t => t.1 (g i)) h
      simpa [relabel,permCongr_apply] using l
    · intro i
      have l := congrArg (fun t => t.2 (g i)) h
      simpa [relabel,permCongr_apply] using l
  · rintro ⟨l,r⟩
    apply Subtype.ext
    apply Subtype.ext
    change relabel g p.val.val=p.val.val
    apply Prod.ext
    · ext i; simp [relabel,l]
    · ext i; simp [relabel,r]

theorem fix_trivial {g : Perm α} {p : Spec α a b} (h : g • p=p)
    {i : α} (hi : g i=i) : g=1 := by
  obtain ⟨l,r⟩ := (fixed_iff g p).mp h
  let f := fun j => decide (g j=j)
  have L : Invar p.val.val.1 f := by intro j; simp [f,l]
  have R : Invar p.val.val.2 f := by intro j; simp [f,r]
  ext j
  have := p.val.property f L R j i
  simpa [f,hi] using this
end
end OMA.S_arxiv_2602_21578.Count
namespace OMA.S_arxiv_2602_21578.Count
open Equiv Finset MulAction
open scoped Classical
noncomputable section

theorem id_fixes (G Y : Type) [Group G] [Fintype Y] [MulAction G Y] :
    Fintype.card (fixedBy Y (1 : G)) = Fintype.card Y := by
  apply Fintype.card_congr
  exact ⟨fun t => t.val,fun y => ⟨y,one_smul G y⟩,fun _ => rfl,fun _ => rfl⟩

theorem free_dvd (G Y : Type) [Group G] [Fintype G] [Fintype Y] [MulAction G Y]
    (h : ∀ (g : G) (y : Y), g • y=y → g=1) : Fintype.card G ∣ Fintype.card Y := by
  have e := sum_card_fixedBy_eq_card_orbits_mul_card_group G Y
  rw [sum_eq_single_of_mem 1 (mem_univ _),id_fixes] at e
  · rw [e]; exact dvd_mul_left _ _
  · intro g _ ne
    apply Fintype.card_eq_zero_iff.mpr
    exact ⟨fun t => ne (h g t.val t.property)⟩

def G (n a b : ℕ) := if n=0 then 0 else T n a b / (n-1).factorial

theorem normalized (n a b : ℕ) : T (n+1) a b = n.factorial*G (n+1) a b := by
  let i : Fin (n+1) := 0
  let H := stabilizer (Perm (Fin (n+1))) i
  have e : Fintype.card H = n.factorial := by
    have m := card_orbit_mul_card_stabilizer_eq_card_group (Perm (Fin (n+1))) i
    have h : Fintype.card (orbit (Perm (Fin (n+1))) i) = n+1 := by
      rw [←Nat.card_eq_fintype_card, orbit_eq_univ, Nat.card_eq_fintype_card]
      simp
    rw [h,Fintype.card_perm,Fintype.card_fin,Nat.factorial_succ] at m
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) m
  have d : n.factorial ∣ T (n+1) a b := by
    rw [T,Nat.card_eq_fintype_card,←e]
    apply free_dvd
    intro g p h
    exact Subtype.ext (fix_trivial (g:=g.val) (p:=p) h (i:=i) g.property)
  simp only [G,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,Nat.mul_div_cancel' d]

theorem G_left (n b : ℕ) : G n 0 b = 0 := by
  cases n with
  | zero => simp [G]
  | succ n =>
    have : IsEmpty (Spec (Fin (n+1)) 0 b) :=
      ⟨fun p => (cyc_pos p.val.val.1).ne' p.property.1⟩
    simp [G,T]

theorem G_right (n a : ℕ) : G n a 0 = 0 := by
  cases n with
  | zero => simp [G]
  | succ n =>
    have : IsEmpty (Spec (Fin (n+1)) a 0) :=
      ⟨fun p => (cyc_pos p.val.val.2).ne' p.property.2⟩
    simp [G,T]
end
end OMA.S_arxiv_2602_21578.Count
namespace OMA.S_arxiv_2602_21578.Count
open Estimate Estimate.Series
open scoped Classical
noncomputable section

theorem equation : Ric (build G) :=
  natural (logarithmic (nonzero A_zero) (unrestricted A_pos A_rec)
    (decompose (show SplitAt A T from rooted) normalized (by simp [G])))

theorem shifted : build G =
    PowerSeries.X * (x * (y * build (fun n a b => G (n+1) (a+1) (b+1)))) := by
  apply ext3
  intro n a b
  match n,a,b with
  | 0,a,b => simp [G,at3,build,PowerSeries.coeff_zero_X_mul]
  | n+1,0,b =>
    rw [at_build,G_left,at_z,at3,x,PowerSeries.coeff_C_mul,PowerSeries.coeff_zero_X_mul,map_zero]
  | n+1,a+1,0 =>
    rw [at_build,G_right,at_z,at_x,at3,y,PowerSeries.coeff_C_mul,PowerSeries.coeff_C_mul,
      PowerSeries.coeff_zero_X_mul]
  | n+1,a+1,b+1 => rw [at_build,at_z,at_x,at_y,at_build]

theorem premises : G = step G ∧ supported G ∧ smallTree G ∧ bigTree G := by
  have f := laws equation shifted
  have e : forest (build G) 1=G := by funext n a b; rw [forest,pow_one,at_build]
  rw [←e]
  exact ⟨step_eq equation shifted,f.supp,f.small_tree,f.big_tree⟩
end
end OMA.S_arxiv_2602_21578.Count
namespace OMA.S_arxiv_2602_21578.Count
open Estimate
theorem bound {n a b : ℕ} (ha : b ≤ a) (hb : 2 ≤ b) (hg : a+b ≤ n+1) :
    exactTest G n a b :=
  comparison premises.1 premises.2.1 premises.2.2.1 premises.2.2.2 ha hb hg
end OMA.S_arxiv_2602_21578.Count
namespace OMA.S_arxiv_2602_21578.Count
open Equiv
open scoped Classical
noncomputable section
variable {α : Type}

def cls (p : Perm α) : α → Cycles p := Quotient.mk (classes p)

@[simp] theorem cls_out (p : Perm α) (i : Cycles p) : cls p i.out=i := Quotient.out_eq i

theorem equal_color (p : Perm α) {i j : α} (e : cls p i=cls p j)
    {f : α → Bool} (hf : Invar p f) : f i=f j :=
  (show ∀ f, Invar p f → f i=f j from Quotient.exact e) f hf

@[simp] theorem cls_apply (p : Perm α) (i : α) : cls p (p i)=cls p i :=
  Quotient.sound (fun _ h => h i)

theorem cls_pow (p : Perm α) (n : ℕ) (i : α) : cls p ((p^n) i)=cls p i := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',Perm.mul_apply,cls_apply,ih]

def Regular (p : Perm α) := ∀ n i, (p^n) i=i → p^n=1

variable {d : ℕ} [NeZero d] {p : Perm α}
def wheel (p : Perm α) (d : ℕ) [NeZero d] (u : Cycles p × ZMod d) :=
  (p^u.2.val) u.1.out

theorem wheel_more (h : orderOf p=d) (c : Cycles p) (z : ZMod d) :
    wheel p d (c,z+1) = p (wheel p d (c,z)) := by
  change (p^(z+1).val) _ = p ((p^z.val) _)
  rw [←Perm.mul_apply,←pow_succ']
  have e : p^(z+1).val = p^(z.val+1) := by
    rw [pow_eq_pow_iff_modEq,h,←ZMod.natCast_eq_natCast_iff]
    simp
  rw [e]

theorem wheel_bij (h : orderOf p=d) (hp : Regular p) : Function.Bijective (wheel p d) := by
  constructor
  · rintro ⟨a,x⟩ ⟨b,y⟩ e
    change (p^x.val) a.out = (p^y.val) b.out at e
    have c := congrArg (cls p) e
    rw [cls_pow,cls_pow,cls_out,cls_out] at c
    subst b
    have aux (x y : ZMod d) (l : y.val ≤ x.val)
        (e : (p^x.val) a.out = (p^y.val) a.out) : x=y := by
      have eq := hp (x.val-y.val) a.out (by
        apply (p^y.val).injective
        rw [←Perm.mul_apply,←pow_add,Nat.add_sub_of_le l,e])
      have dvd := orderOf_dvd_of_pow_eq_one eq
      rw [h] at dvd
      have z := Nat.eq_zero_of_dvd_of_lt dvd (lt_of_le_of_lt (Nat.sub_le _ _) x.val_lt)
      exact ZMod.val_injective d (by omega)
    have : x=y := (le_total y.val x.val).elim (fun l => aux x y l e)
      (fun l => (aux y x l e.symm).symm)
    rw [this]
  · intro i
    let f := fun j => decide (j ∈ Set.range (wheel p d))
    have hf : Invar p f := by
      intro j
      apply decide_eq_decide.mpr
      constructor
      · rintro ⟨⟨c,z⟩,e⟩
        exact ⟨(c,z-1),p.injective (by rw [←wheel_more h,sub_add_cancel]; exact e)⟩
      · rintro ⟨⟨c,z⟩,rfl⟩
        exact ⟨(c,z+1),wheel_more h c z⟩
    have e := equal_color p (cls_out p (cls p i)) hf
    have hh : f (cls p i).out=true := decide_eq_true (show _ ∈ Set.range (wheel p d) from
      ⟨(cls p i,0),by simp [wheel]⟩)
    exact of_decide_eq_true (e.symm.trans hh)

theorem wheel_card [Finite α] (h : orderOf p=d) (hp : Regular p) :
    cyc p*d = Nat.card α := by
  have e := Nat.card_congr (Equiv.ofBijective _ (wheel_bij h hp))
  rwa [Nat.card_prod,Nat.card_eq_fintype_card (α:=ZMod d),ZMod.card] at e
end
end OMA.S_arxiv_2602_21578.Count
namespace OMA.S_arxiv_2602_21578.Count
open Equiv
open scoped Classical
noncomputable section
variable {d : ℕ}

def turn (z : ZMod d) : Perm (ZMod d) := Equiv.addRight z

theorem turn_pow (z : ZMod d) (n : ℕ) (x : ZMod d) :
    (turn z ^ n) x = x + n • z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Perm.mul_apply,ih,add_smul,one_smul,←add_assoc]
    rfl

theorem turn_regular (z : ZMod d) : Regular (turn z) := by
  intro n i h
  rw [turn_pow,add_eq_left] at h
  ext j
  rw [turn_pow,h,add_zero]; rfl

theorem turn_order (z : ZMod d) : orderOf (turn z)=addOrderOf z := by
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    ext i
    rw [turn_pow,addOrderOf_nsmul_eq_zero,add_zero]; rfl
  · apply addOrderOf_dvd_of_nsmul_eq_zero
    have h := turn_pow z (orderOf (turn z)) 0
    simpa [pow_orderOf_eq_one] using h.symm

theorem turn_cyc [NeZero d] (z : ZMod d) : cyc (turn z)=d.gcd z.val := by
  have hp := addOrderOf_pos z
  let : NeZero (addOrderOf z) := ⟨hp.ne'⟩
  have e := wheel_card (turn_order z) (turn_regular z)
  rw [Nat.card_eq_fintype_card,ZMod.card] at e
  apply Nat.eq_of_mul_eq_mul_right hp
  rw [e]
  have l := ZMod.addOrderOf_coe z.val (NeZero.ne d)
  rw [ZMod.natCast_zmod_val] at l
  rw [l,Nat.mul_div_cancel' (Nat.gcd_dvd_left d z.val)]
end
end OMA.S_arxiv_2602_21578.Count
namespace OMA.S_arxiv_2602_21578.Count
open Equiv
open scoped Classical
noncomputable section
variable {α : Type} {d : ℕ}

def skew (p : Perm α) (u : α → ZMod d) : Perm (α × ZMod d) where
  toFun t := (p t.1,t.2+u t.1)
  invFun t := (p.symm t.1,t.2-u (p.symm t.1))
  left_inv := by intro t; simp
  right_inv := by intro t; simp

abbrev Extra (p : Perm α) := {i // i ≠ (cls p i).out}

def potential (p : Perm α) (w : Extra p → ZMod d) (i : α) :=
  if h : i ≠ (cls p i).out then w ⟨i,h⟩ else 0
@[simp] theorem potential_out (p : Perm α) (w : Extra p → ZMod d) (c : Cycles p) :
    potential p w c.out=0 := by simp [potential]

def reconstruct (p : Perm α) (t : (Extra p → ZMod d) × (Cycles p → ZMod d)) (i : α) :=
  potential p t.1 (p i) - potential p t.1 i +
    if p i=(cls p i).out then t.2 (cls p i) else 0

theorem prop [Finite α] (p : Perm α) (P : α → Prop) (h : ∀ i, P i → P (p i)) :
    ∀ i, P (p i) ↔ P i := by
  let e : {i // P i} → {i // P i} := fun i => ⟨p i,h i i.property⟩
  have he := Finite.surjective_of_injective (f:=e)
    (by intro i j l; exact Subtype.ext (p.injective (congrArg Subtype.val l)))
  intro i
  refine ⟨fun l => ?_,h i⟩
  obtain ⟨j,hj⟩ := he ⟨p i,l⟩
  have eq : j.val=i := p.injective (congrArg Subtype.val hj)
  exact eq ▸ j.property

theorem propagate [Finite α] (p : Perm α) (P : α → Prop) (h : ∀ i, P i → P (p i))
    (e : ∀ c : Cycles p, P c.out) : ∀ i, P i := by
  let f := fun i => decide (P i)
  have hf : Invar p f := by intro i; exact decide_eq_decide.mpr (prop p P h i)
  intro i
  exact of_decide_eq_true ((equal_color p (cls_out p (cls p i)) hf).symm.trans
    (decide_eq_true (e _)))

theorem reconstruct_inj [Finite α] (p : Perm α) :
    Function.Injective (reconstruct (d:=d) p) := by
  rintro ⟨w,s⟩ ⟨v,t⟩ e
  have q : ∀ i, potential p w i=potential p v i := by
    refine propagate p _ ?_ (by intro c; simp)
    intro i hi
    by_cases a : p i=(cls p i).out
    · rw [a,potential_out,potential_out]
    have l := congrFun e i
    simp only [reconstruct,if_neg a,add_zero,hi] at l
    exact sub_left_inj.mp l
  have ew : w=v := by
    funext i
    simpa [potential,i.property] using q i.val
  subst v
  have es : s=t := by
    funext c
    have l := congrFun e (p.symm c.out)
    have ec : cls p (p.symm c.out) = c := by rw [←cls_apply p (p.symm c.out)]; simp
    simpa [reconstruct,ec] using l
  rw [es]
end
end OMA.S_arxiv_2602_21578.Count
namespace OMA.S_arxiv_2602_21578.Count
open Equiv
open scoped Classical
noncomputable section
variable {α : Type} [Finite α] {d : ℕ} [NeZero d]

theorem extra_card (p : Perm α) : Nat.card (Extra p)+cyc p=Nat.card α := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite (Cycles p)
  have e : {i // i=(cls p i).out} ≃ Cycles p :=
    ⟨fun i => cls p i, fun c => ⟨c.out,by simp⟩,
      fun i => Subtype.ext i.property.symm, fun c => cls_out p c⟩
  change Nat.card {i // ¬ i=(cls p i).out} + Nat.card (Cycles p) = Nat.card α
  rw [←Nat.card_congr e]
  simp only [Nat.card_eq_fintype_card]
  rw [add_comm,Fintype.card_subtype_compl]
  have := Fintype.card_subtype_le (fun i => i=(cls p i).out)
  omega

theorem cyc_le (p : Perm α) : cyc p ≤ Nat.card α := by
  have := extra_card p; omega

theorem reconstruct_bij (p : Perm α) : Function.Bijective (reconstruct (d:=d) p) := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite (Cycles p)
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨reconstruct_inj p,?_⟩
  rw [←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card]
  rw [Nat.card_prod,Nat.card_fun,Nat.card_fun,Nat.card_fun,←pow_add]
  exact congrArg ((Nat.card (ZMod d))^·) (extra_card p)
end
end OMA.S_arxiv_2602_21578.Count
namespace OMA.S_arxiv_2602_21578.Count
open Equiv
open scoped Classical
noncomputable section
variable {α : Type} [Finite α] {d : ℕ} {p : Perm α}
  {w : Extra p → ZMod d} {s : Cycles p → ZMod d}

theorem follow (f : Paint (skew p (reconstruct p (w,s)))) (z : ZMod d) (i : α) :
    f.val (i,z+potential p w i) = f.val ((cls p i).out,z) := by
  revert i
  refine propagate p _ ?_ (by intro c; simp)
  intro i hi
  rw [cls_apply]
  by_cases l : p i=(cls p i).out
  · rw [l,potential_out,add_zero]
  have e := f.property (i,z+potential p w i)
  simp only [skew,coe_fn_mk,reconstruct,if_neg l,add_zero] at e
  rw [show z+potential p w i+(potential p w (p i)-potential p w i)=
    z+potential p w (p i) by abel] at e
  exact e.trans hi

theorem winding (f : Paint (skew p (reconstruct p (w,s)))) (c : Cycles p) :
    Invar (turn (s c)) (fun z => f.val (c.out,z)) := by
  intro z
  let i := p.symm c.out
  have l : p i=c.out := p.apply_symm_apply _
  have t : cls p i=c := by rw [←cls_apply p i,l,cls_out]
  have e := f.property (i,z+potential p w i)
  simp only [skew,coe_fn_mk,reconstruct,l,t,potential_out,ite_true] at e
  rw [show z+potential p w i+(0-potential p w i+s c)=z+s c by abel, follow, t] at e
  exact e

def paintSkew (p : Perm α) (w : Extra p → ZMod d) (s : Cycles p → ZMod d) :
    Paint (skew p (reconstruct p (w,s))) ≃ ((c : Cycles p) → Paint (turn (s c))) where
  toFun f c := ⟨_,winding f c⟩
  invFun g := ⟨fun i => (g (cls p i.1)).val (i.2-potential p w i.1),by
    rintro ⟨i,z⟩
    let F := fun c => (g c).val
    change F (cls p (p i)) (z+reconstruct p (w,s) i-potential p w (p i)) = F (cls p i) (z-potential p w i)
    rw [cls_apply,reconstruct]
    split
    · rw [show z+(potential p w (p i)-potential p w i+s (cls p i))-potential p w (p i)
        = z-potential p w i+s (cls p i) by abel]
      exact (g (cls p i)).property (z-potential p w i)
    · congr 1; abel⟩
  left_inv f := by
    apply Subtype.ext
    funext ⟨i,z⟩
    exact (follow f (z-potential p w i) i).symm.trans (by rw [sub_add_cancel])
  right_inv g := by
    funext c
    apply Subtype.ext
    funext z
    let F := fun c => (g c).val
    change F (cls p c.out) (z-potential p w c.out)=F c z
    rw [cls_out,potential_out,sub_zero]

theorem skew_cyc [NeZero d] [Fintype (Cycles p)] (w : Extra p → ZMod d)
    (s : Cycles p → ZMod d) :
    cyc (skew p (reconstruct p (w,s))) = ∑ c, d.gcd (s c).val := by
  apply Nat.pow_right_injective (a:=2) (by decide)
  dsimp only
  rw [←paints,Nat.card_congr (paintSkew p w s),Nat.card_pi,←Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro c _
  rw [paints,turn_cyc]
end
end OMA.S_arxiv_2602_21578.Count
namespace OMA.S_arxiv_2602_21578.Count
open Equiv Finset Estimate
open scoped Classical
noncomputable section
variable {α : Type} {d : ℕ} [NeZero d]

def headTail (d k : ℕ) [NeZero d] :
    Fin d × (Fin k → ZMod d) ≃ (Fin (k+1) → ZMod d) where
  toFun t := Fin.cases (t.1.val : ZMod d) t.2
  invFun f := (⟨(f 0).val,(f 0).val_lt⟩,fun j => f j.succ)
  left_inv := by
    rintro ⟨i,f⟩
    simp [ZMod.val_natCast_of_lt i.isLt]
  right_inv := by
    intro f; funext i; cases i using Fin.cases <;> simp

theorem cycles_sum (k x : ℕ) :
    (∑ f : Fin k → ZMod d, if (∑ j, d.gcd (f j).val)=x then 1 else 0) = lifts d k x := by
  induction k generalizing x with
  | zero => simp [lifts,eq_comm]
  | succ k ih =>
    rw [←Equiv.sum_comp (headTail d k),Fintype.sum_prod_type,lifts,total_eq,←Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    simp only [Fin.sum_univ_succ,headTail,coe_fn_mk,Fin.cases_zero,
      Fin.cases_succ,ZMod.val_natCast_of_lt i.isLt]
    split
    · rw [←ih]
      apply sum_congr rfl
      intro f _
      split_ifs <;> omega
    · apply sum_eq_zero
      intro f _
      rw [if_neg (by omega)]

theorem cycles_sum' [Fintype α] [DecidableEq α] (x : ℕ) :
    (∑ f : α → ZMod d, if (∑ j, d.gcd (f j).val)=x then 1 else 0) =
    lifts d (Nat.card α) x := by
  let e := Fintype.equivFin α
  rw [Nat.card_eq_fintype_card,←cycles_sum,←Equiv.sum_comp (e.arrowCongr (Equiv.refl (ZMod d)))]
  apply sum_congr rfl
  intro f _
  rw [←Equiv.sum_comp e]
  simp

theorem skew_count [Fintype α] (p : Perm α) (x : ℕ) :
    Nat.card {u : α → ZMod d // cyc (skew p u)=x} =
      d^(Nat.card α-cyc p)*lifts d (cyc p) x := by
  let := Fintype.ofFinite (Cycles p)
  have h : Nat.card (Extra p) = Nat.card α-cyc p := by have := extra_card p; omega
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,card_eq_sum_ones,sum_filter,
     ←Equiv.sum_comp (Equiv.ofBijective _ (reconstruct_bij (d:=d) p)),Fintype.sum_prod_type]
  simp only [Equiv.ofBijective_apply,skew_cyc,sum_const,card_univ,smul_eq_mul,
    Fintype.card_fun,ZMod.card]
  rw [←Nat.card_eq_fintype_card,h]
  exact congrArg (d^(Nat.card α-cyc p)*·) (cycles_sum' (α:=Cycles p) (d:=d) x)
end
end OMA.S_arxiv_2602_21578.Count
namespace OMA.S_arxiv_2602_21578.Count
open Equiv
open scoped Classical
noncomputable section
variable {α β : Type} {d : ℕ}

def roll (α : Type) (d : ℕ) : Perm (α × ZMod d) := skew 1 (fun _ => 1)

theorem skew_injective {p q : Perm α} {u v : α → ZMod d} (e : skew p u = skew q v) :
    p=q ∧ u=v := by
  have h i : (p i,u i)=(q i,v i) := by
    simpa [skew] using DFunLike.congr_fun e (i,0)
  exact ⟨Equiv.ext (fun i => congrArg Prod.fst (h i)),funext (fun i => congrArg Prod.snd (h i))⟩

theorem commutes_skew (p : Perm α) (u : α → ZMod d) (x : α × ZMod d) :
    skew p u (roll α d x) = roll α d (skew p u x) := by
  change (p x.1,x.2+1+u x.1) = (p x.1,x.2+u x.1+1)
  rw [add_right_comm]

theorem as_skew [NeZero d] [Finite α] (f : Perm (α × ZMod d))
    (h : ∀ x, f (roll α d x)=roll α d (f x)) :
    ∃ (p : Perm α) (u : α → ZMod d), f=skew p u := by
  let v := fun i => (f (i,0)).1
  let u := fun i => (f (i,0)).2
  have e (i : α) (n : ℕ) : f (i,n)=(v i,(n:ZMod d)+u i) := by
    induction n with
    | zero => simp [v,u]
    | succ n ih =>
      rw [Nat.cast_succ]
      change f (roll α d (i,n))=_
      rw [h,ih]
      change (v i,(n:ZMod d)+u i+1) = _
      rw [add_right_comm]
  have g (i : α) (z : ZMod d) : f (i,z)=(v i,z+u i) := by
    simpa only [ZMod.natCast_zmod_val] using e i z.val
  have l : Function.Injective v := by
    intro i j a
    have k : f (i,-u i)=f (j,-u j) := by rw [g,g,a,neg_add_cancel,neg_add_cancel]
    exact congrArg Prod.fst (f.injective k)
  exact ⟨Equiv.ofBijective v (Finite.injective_iff_bijective.mp l),u,
    Equiv.ext (fun t => g t.1 t.2)⟩
end
end OMA.S_arxiv_2602_21578.Count
namespace OMA.S_arxiv_2602_21578.Count
open Equiv
open scoped Classical
noncomputable section
variable {n d m : ℕ}
abbrev Uniform (n d : ℕ) := {g : Perm (Fin n) // Regular g ∧ orderOf g=d}

variable [NeZero d]
theorem uniform_dvd (g : Uniform n d) : d ∣ n := by
  have e := wheel_card g.property.2 g.property.1
  rw [Nat.card_fin] at e
  exact ⟨cyc g.val,by rw [mul_comm,e]⟩

theorem coordinate (g : Uniform n d) (e : d*m=n) :
    ∃ l : Fin m × ZMod d ≃ Fin n, ∀ t, l (roll (Fin m) d t)=g.val (l t) := by
  have a := wheel_card g.property.2 g.property.1
  rw [Nat.card_fin,mul_comm] at a
  have c : cyc g.val=m := Nat.eq_of_mul_eq_mul_left (NeZero.pos _) (a.trans e.symm)
  let := Fintype.ofFinite (Cycles g.val)
  let l : Fin m ≃ Cycles g.val := (Fintype.equivFinOfCardEq (by rw [←Nat.card_eq_fintype_card]; exact c)).symm
  let r := Equiv.ofBijective _ (wheel_bij g.property.2 g.property.1)
  exact ⟨(Equiv.prodCongr l (Equiv.refl _)).trans r,fun t => wheel_more g.property.2 (l t.1) t.2⟩

theorem uniform_card (e : d*m=n) :
    Fintype.card (Uniform n d) * (m.factorial*d^m) ≤ n.factorial := by
  choose L he using fun g : Uniform n d => coordinate g e
  let f : Uniform n d × (Perm (Fin m) × (Fin m → ZMod d)) → (Fin m × ZMod d ≃ Fin n) :=
    fun t => (skew t.2.1 t.2.2).trans (L t.1)
  have equiv (g : Uniform n d) (u : Perm (Fin m) × (Fin m → ZMod d)) (x) :
      f (g,u) (roll (Fin m) d x)=g.val (f (g,u) x) := by
    change L g (skew u.1 u.2 (roll (Fin m) d x)) = g.val (L g (skew u.1 u.2 x))
    rw [commutes_skew,he]
  have inj : Function.Injective f := by
    rintro ⟨g,u⟩ ⟨h,v⟩ eq
    have gh : g=h := by
      apply Subtype.ext
      ext i
      obtain ⟨x,rfl⟩ := (f (g,u)).surjective i
      rw [←equiv,eq,equiv]
    subst h
    have q : skew u.1 u.2 = skew v.1 v.2 :=
      Equiv.ext (fun x => (L g).injective (DFunLike.congr_fun eq x))
    exact Prod.ext rfl (Prod.ext (skew_injective q).1 (skew_injective q).2)
  let l : Fin m × ZMod d ≃ Fin n := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_prod,ZMod.card,Fintype.card_fin,mul_comm,e])
  have b := Fintype.card_le_of_injective f inj
  rw [Fintype.card_congr (Equiv.equivCongr l (Equiv.refl (Fin n)))] at b
  simpa [Fintype.card_perm,Fintype.card_prod,Fintype.card_fun,ZMod.card] using b
end
end OMA.S_arxiv_2602_21578.Count
namespace OMA.S_arxiv_2602_21578.Count
open Equiv Finset MulAction
open scoped Classical
noncomputable section
variable {n d m a b : ℕ}

abbrev Upstairs (p : Perm (Fin m)) (d x : ℕ) := {u : Fin m → ZMod d // cyc (skew p u)=x}

abbrev Catalogue (m d a b : ℕ) := Σ x : Fin m, Σ y : Fin m, Σ p : Spec (Fin m) (x.val+1) (y.val+1),
    Upstairs p.val.val.1 d a × Upstairs p.val.val.2 d b

def unpack (t : Catalogue m d a b) : Duo (Fin m × ZMod d) :=
  (skew t.2.2.1.val.val.1 t.2.2.2.1.val,skew t.2.2.1.val.val.2 t.2.2.2.2.val)

variable [NeZero d]

omit [NeZero d] in
theorem descends (p q : Perm (Fin m)) (u v : Fin m → ZMod d)
    (h : Joint (skew p u,skew q v)) : Joint (p,q) := by
  intro f g k i j
  exact h (fun t => f t.1) (fun t => g t.1) (fun t => k t.1) (i,0) (j,0)

theorem coor {g : Perm (Fin n)} (l : Fin m × ZMod d ≃ Fin n)
    (hl : ∀ t, l (roll (Fin m) d t)=g (l t))
    {p : Perm (Fin n)} (hp : ∀ i, g (p i)=p (g i)) :
    ∃ (r : Perm (Fin m)) (u : Fin m → ZMod d), l.symm.permCongr p=skew r u := by
  apply as_skew
  intro x
  apply l.injective
  simp only [permCongr_apply,symm_symm,apply_symm_apply,hl,hp]

theorem fin_cyc (hm : 0 < m) (p : Perm (Fin m)) : ∃ i : Fin m, cyc p=i.val+1 := by
  have : NeZero m := ⟨hm.ne'⟩
  have h := cyc_le p
  rw [Nat.card_fin] at h
  have hp := cyc_pos p
  exact ⟨⟨cyc p-1,by omega⟩,(Nat.sub_add_cancel hp).symm⟩

theorem encode (hm : 0 < m) {g : Perm (Fin n)} (l : Fin m × ZMod d ≃ Fin n)
    (hl : ∀ t, l (roll (Fin m) d t)=g (l t))
    (p : fixedBy (Spec (Fin n) a b) g) :
    ∃ t : Catalogue m d a b, unpack t=relabel l.symm p.val.val.val := by
  have ⟨h₁,h₂⟩ := (fixed_iff g p.val).mp p.property
  obtain ⟨r,u,er⟩ := coor l hl h₁
  obtain ⟨s,v,es⟩ := coor l hl h₂
  have e : Joint (skew r u,skew s v) := by
    rw [←er,←es]
    exact (joint_map _ _).mpr p.val.val.property
  obtain ⟨x,hx⟩ := fin_cyc hm r
  obtain ⟨y,hy⟩ := fin_cyc hm s
  have hu : cyc (skew r u)=a := by rw [←er,cyc_congr,p.val.property.1]
  have hv : cyc (skew s v)=b := by rw [←es,cyc_congr,p.val.property.2]
  refine ⟨⟨x,y,⟨⟨(r,s),descends _ _ _ _ e⟩,hx,hy⟩,⟨u,hu⟩,⟨v,hv⟩⟩,?_⟩
  exact Prod.ext er.symm es.symm

theorem encode_le (hm : 0 < m) (g : Uniform n d) (e : d*m=n) :
    Fintype.card (fixedBy (Spec (Fin n) a b) g.val) ≤ Fintype.card (Catalogue m d a b) := by
  obtain ⟨l,hl⟩ := coordinate g e
  choose t ht using encode (a:=a) (b:=b) hm l hl
  apply Fintype.card_le_of_injective t
  intro p q h
  exact Subtype.ext (Subtype.ext (Subtype.ext ((relabel l.symm).injective
    ((ht p).symm.trans ((congrArg unpack h).trans (ht q))))))
end
end OMA.S_arxiv_2602_21578.Count
namespace OMA.S_arxiv_2602_21578.Count
open Equiv Finset Estimate MulAction
open scoped Classical
noncomputable section

def tally (d m a b : ℕ) :=
  ∑ x ∈ range m, ∑ y ∈ range m, G m (x+1) (y+1)*d^(m-1-x-y)*lifts d (x+1) a*lifts d (y+1) b

variable {n d m a b : ℕ} [NeZero d]
theorem per_xy (x y : Fin m) (a b : ℕ) :
    (∑ p : Spec (Fin m) (x.val+1) (y.val+1),
      Fintype.card (Upstairs p.val.val.1 d a × Upstairs p.val.val.2 d b)) =
      T m (x.val+1) (y.val+1) * (d^(m-(x.val+1))*lifts d (x.val+1) a *
        (d^(m-(y.val+1))*lifts d (y.val+1) b)) := by
  rw [T,Nat.card_eq_fintype_card,←card_univ,←smul_eq_mul,←sum_const]
  apply sum_congr rfl
  intro p _
  rw [Fintype.card_prod,←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card,
    skew_count,skew_count,p.property.1,p.property.2,Nat.card_fin]

theorem tally_card (hm : 0 < m) (e : d*m=n) :
    n*Fintype.card (Catalogue m d a b) ≤ (m.factorial*d^m)*tally d m a b := by
  simp only [Catalogue,Fintype.card_sigma,per_xy,tally,←Fin.sum_univ_eq_sum_range,mul_sum]
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro y _
  have h := normalized (m-1) (x.val+1) (y.val+1)
  rw [Nat.sub_add_cancel hm] at h
  have l : m.factorial=m*(m-1).factorial := by
    have z := Nat.factorial_succ (m-1)
    rwa [Nat.sub_add_cancel hm] at z
  rw [h,l,←e]
  have eq : d * d^(m-(x.val+1)) * d^(m-(y.val+1)) ≤ d^m * d^(m-1-x.val-y.val) := by
    rw [←pow_succ',←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (NeZero.pos _) (by omega)
  have q := Nat.mul_le_mul_right (m*(m-1).factorial*G m (x.val+1) (y.val+1)*
    lifts d (x.val+1) a * lifts d (y.val+1) b) eq
  refine le_trans ?_ (q.trans ?_) <;> exact le_of_eq (by ring)

def points (n a b : ℕ) (g : Perm (Fin n)) :=
  Fintype.card (fixedBy (Spec (Fin n) a b) g)

theorem tally_all (hn : 0 < n) (e : d*m=n) (a b : ℕ) :
    ∑ g : Uniform n d, points n a b g.val ≤ (n-1).factorial*tally d m a b := by
  have hm : 0 < m := by by_contra! h; rw [show m=0 by omega,mul_zero] at e; omega
  refine (sum_le_sum (fun g _ => encode_le (a:=a) (b:=b) hm g e)).trans ?_
  rw [sum_const,card_univ,smul_eq_mul]
  have l : n.factorial=n*(n-1).factorial := by
    have z := Nat.factorial_succ (n-1)
    rwa [Nat.sub_add_cancel hn] at z
  apply Nat.le_of_mul_le_mul_left _ hn
  rw [mul_left_comm]
  refine (Nat.mul_le_mul_left _ (tally_card hm e)).trans ?_
  rw [←mul_assoc,←mul_assoc n,←l]
  exact Nat.mul_le_mul_right _ (uniform_card e)
end
end OMA.S_arxiv_2602_21578.Count
namespace OMA.S_arxiv_2602_21578.Count
open Equiv Finset Estimate MulAction
open scoped Classical
noncomputable section
variable {n a b : ℕ}

theorem regular_fixed {g : Perm (Fin n)} (h : points n a b g ≠ 0) : Regular g := by
  obtain ⟨p⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero h :
    0 < Fintype.card (fixedBy (Spec (Fin n) a b) g))
  intro k i e
  apply fix_trivial (p:=p.val) _ e
  clear e
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',mul_smul,ih]; exact p.property

theorem fixed_sum (hn : 0 < n) (a b : ℕ) :
    ∑ g : Perm (Fin n), points n a b g ≤
      (n-1).factorial * (G n a b + symCount G n a b) := by
  have p (g : Perm (Fin n)) (l : g ≠ 1) : 2 ≤ orderOf g := by
    have h := orderOf_pos g
    have e : orderOf g ≠ 1 := mt orderOf_eq_one_iff.mp l
    omega
  let S := {g : Perm (Fin n) | Regular g ∧ g ≠ 1}.toFinset
  have memS (g : Perm (Fin n)) : g ∈ S ↔ Regular g ∧ g ≠ 1 := by simp [S]
  have eq : ∑ g ∈ S, points n a b g =
      ∑ g ∈ univ.erase 1, points n a b g := by
    apply sum_subset
    · intro g hg
      exact mem_erase.mpr ⟨((memS g).mp hg).2,mem_univ _⟩
    · intro g hg he
      by_contra l
      exact he ((memS g).mpr ⟨regular_fixed l,(mem_erase.mp hg).1⟩)
  have sub : Set.MapsTo (fun g : Perm (Fin n) => orderOf g-2) (↑S) (↑(range (n-1))) := by
    intro g hg
    have ⟨h,l⟩ := (memS g).mp hg
    let : NeZero (orderOf g) := ⟨(orderOf_pos g).ne'⟩
    have le := Nat.le_of_dvd hn (uniform_dvd (d:=orderOf g) ⟨g,h,rfl⟩)
    have := p g l
    exact mem_range.mpr (show orderOf g-2 < n-1 by omega)
  rw [←sum_erase_add _ _ (mem_univ 1),←eq,add_comm,mul_add]
  apply Nat.add_le_add
  · have eid : points n a b 1 = Fintype.card (Spec (Fin n) a b) := by
      apply Fintype.card_congr
      exact ⟨fun t => t.val,fun y => ⟨y,one_smul _ y⟩,fun _ => rfl,fun _ => rfl⟩
    rw [eid,←Nat.card_eq_fintype_card]
    change T n a b ≤ _
    have l := normalized (n-1) a b
    rw [Nat.sub_add_cancel hn] at l
    exact l.le
  rw [←sum_fiberwise_of_maps_to sub]
  simp only [symCount,total_eq,mul_sum]
  apply sum_le_sum
  intro j _
  have e : ∀ g : Perm (Fin n), g ∈ S.filter (fun g => orderOf g-2=j) ↔
      Regular g ∧ orderOf g=j+2 := by
    intro g
    rw [mem_filter,memS]
    constructor
    · rintro ⟨⟨l,k⟩,q⟩
      have := p g k
      exact ⟨l,by omega⟩
    · rintro ⟨l,h⟩
      exact ⟨⟨l,fun r => by rw [r,orderOf_one] at h; omega⟩,by omega⟩
  rw [sum_subtype _ e]
  split
  next h => exact tally_all hn (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)) a b
  next h =>
    have : IsEmpty (Uniform n (j+2)) :=
      ⟨fun g => h (Nat.mod_eq_zero_of_dvd (uniform_dvd g))⟩
    simp
end
end OMA.S_arxiv_2602_21578.Count

namespace OMA.S_arxiv_2602_21578

noncomputable section
open MulAction
open scoped Classical

variable {G X Y : Type} [Group G] [Fintype G] [Fintype X] [Fintype Y]
  [MulAction G X] [MulAction G Y]

abbrev Orbs (G X : Type) [Group G] [MulAction G X] := orbitRel.Quotient G X
def Full (q : Orbs G Y) : Prop := Fintype.card (orbit G q.out) = Fintype.card G

theorem double_card_bound (G Y : Type) [Group G] [Fintype G] [Fintype Y] [MulAction G Y] :
    2 * Fintype.card Y ≤ (Fintype.card (Orbs G Y) + Fintype.card {q : Orbs G Y // Full q}) *
      Fintype.card G := by
  have per (q : Orbs G Y) : 2 * Fintype.card (orbit G q.out) ≤
      (1 + if Full q then 1 else 0) * Fintype.card G := by
    have h := card_orbit_mul_card_stabilizer_eq_card_group G q.out
    by_cases e : Full q
    · simp only [if_pos e, show Fintype.card (orbit G q.out) = _ from e]
      omega
    · have hst : 2 ≤ Fintype.card (stabilizer G q.out) := by
        have pos := Fintype.card_pos (α := stabilizer G q.out)
        by_contra! hlt
        rw [show Fintype.card (stabilizer G q.out) = 1 by omega, mul_one] at h
        exact e h
      simp only [if_neg e, add_zero, one_mul]
      rw [mul_comm]
      exact (Nat.mul_le_mul_left _ hst).trans_eq h
  have h := Finset.sum_le_sum (s := Finset.univ) fun q _ => per q
  rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_one, ← Finset.card_filter, ← Fintype.card_subtype] at h
  rw [Fintype.card_congr (selfEquivSigmaOrbits G Y), Fintype.card_sigma]
  exact h

theorem match_free
    (h : (∑ g : G, Fintype.card (fixedBy X g)) + (∑ g : G, Fintype.card (fixedBy Y g))
        ≤ 2 * Fintype.card Y) :
    ∃ y : Orbs G X → Y, Function.Injective (fun p : Orbs G X × G => p.2 • y p.1) := by
  rw [sum_card_fixedBy_eq_card_orbits_mul_card_group,
    sum_card_fixedBy_eq_card_orbits_mul_card_group, ← Nat.add_mul] at h
  have e := Nat.le_of_mul_le_mul_right (h.trans (double_card_bound G Y)) Fintype.card_pos
  have ec : Fintype.card (Orbs G X) ≤ Fintype.card {q : Orbs G Y // Full q} := by
    change Fintype.card (Orbs G X) + Fintype.card (Orbs G Y) ≤ _ at e
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le ec
  refine ⟨fun i => (f i).val.out, ?_⟩
  rintro ⟨i,g⟩ ⟨j,k⟩ he
  change g • (f i).val.out = k • (f j).val.out at he
  have eq : i = j := by
    apply f.injective
    apply Subtype.ext
    have hq := congrArg (Quotient.mk (orbitRel G Y)) he
    simpa only [orbitRel.Quotient.quotient_smul_eq, Quotient.out_eq] using hq
  subst j
  let L : G → orbit G (f i).val.out := fun a => ⟨a • (f i).val.out, a, rfl⟩
  have sur : Function.Surjective L := by
    rintro ⟨_,a,rfl⟩
    exact ⟨a,rfl⟩
  have bij := (Fintype.bijective_iff_surjective_and_card L).mpr ⟨sur, (f i).property.symm⟩
  have eg : g = k := bij.1 (Subtype.ext he)
  subst k
  rfl

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

def MonomialOn (A : Representation K G V) (b : Module.Basis X K V) : Prop :=
  ∀ (g : G) (x : X), ∃ u : Kˣ, A g (b x) = u • b (g • x)

omit [Fintype G] [Fintype X] in
theorem coord_transport {A : Representation K G V} {b : Module.Basis X K V}
    (ha : MonomialOn A b) (i : X) (g : G) (v : V)
    (h : b.coord (g • i) (A g v) = 0) : b.coord i v = 0 := by
  obtain ⟨u,hu⟩ := ha g i
  have hd : (b.coord (g • i)).comp (A g) = (u : K) • b.coord i := by
    apply b.ext
    intro j
    by_cases e : i = j
    · subst j
      simp [hu, Units.smul_def, Module.Basis.coord_apply]
    · obtain ⟨w,hw⟩ := ha g j
      have ne : g • j ≠ g • i := fun q => e (MulAction.injective g q).symm
      simp [hw, Units.smul_def, Module.Basis.coord_apply,
        Ne.symm ne, e]
  change ((b.coord (g • i)).comp (A g)) v = 0 at h
  rw [hd, LinearMap.smul_apply, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left u.ne_zero

theorem monomial_embedding {A : Representation K G V} {B : Representation K G W}
    {b : Module.Basis X K V} {c : Module.Basis Y K W}
    (ha : MonomialOn A b) (hb : MonomialOn B c)
    (h : (∑ g : G, Fintype.card (fixedBy X g)) + (∑ g : G, Fintype.card (fixedBy Y g))
        ≤ 2 * Fintype.card Y) :
    ∃ f : V →ₗ[K] W, Function.Injective f ∧ ∀ (g : G) (v : V), f (A g v) = B g (f v) := by
  obtain ⟨y,hy⟩ := match_free h
  let z (p : Orbs G X × G) := B p.2 (c (y p.1))
  let L (p : Orbs G X × G) := (b.coord p.1.out).comp (A p.2⁻¹)
  have hz : LinearIndependent K z := by
    choose u hu using fun p : Orbs G X × G => hb p.2 (y p.1)
    have hh := (c.linearIndependent.comp _ hy).units_smul u
    have eq : z = fun p : Orbs G X × G => u p • c (p.2 • y p.1) := funext hu
    rw [eq]
    exact hh
  let f : V →ₗ[K] W := ∑ p, (L p).smulRight (z p)
  refine ⟨f, ?_, ?_⟩
  · refine (injective_iff_map_eq_zero f).2 ?_
    intro v hv
    simp only [f, LinearMap.sum_apply, LinearMap.smulRight_apply] at hv
    have eq := Fintype.linearIndependent_iff.mp hz (fun p => L p v) hv
    apply b.ext_elem
    intro x
    let q : Orbs G X := Quotient.mk _ x
    have hmem : x ∈ orbit G q.out := by
      rw [← orbitRel.Quotient.orbit_eq_orbit_out q Quotient.out_eq']
      exact orbitRel.Quotient.mem_orbit.mpr rfl
    obtain ⟨g,hg⟩ := hmem
    rw [map_zero, Finsupp.zero_apply]
    apply coord_transport ha x g⁻¹ v
    have hg' : g⁻¹ • x = q.out := by rw [← hg, inv_smul_smul]
    rw [hg']
    exact eq (q,g)
  · intro g v
    simp only [f, LinearMap.sum_apply, LinearMap.smulRight_apply, map_sum, map_smul]
    symm
    apply Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl _) (Equiv.mulLeft g))
    rintro ⟨q,k⟩
    change (b.coord q.out) (A k⁻¹ v) • B g (B k (c (y q))) =
      (b.coord q.out) (A (g*k)⁻¹ (A g v)) • B (g*k) (c (y q))
    rw [mul_inv_rev, ← Module.End.mul_apply, ← map_mul,
        ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]

end
end OMA.S_arxiv_2602_21578
namespace OMA.S_arxiv_2602_21578.Count
open Equiv Finset Estimate MulAction
open scoped Classical
noncomputable section
variable {n a b : ℕ}

theorem card_eq (hn : 0 < n) (a b : ℕ) :
    Fintype.card (Spec (Fin n) a b) = (n-1).factorial*G n a b := by
  rw [←Nat.card_eq_fintype_card]
  have l := normalized (n-1) a b
  rw [Nat.sub_add_cancel hn] at l
  exact l

theorem weight_zero (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (l : n+1 < a+b) : IsEmpty (Spec (Fin n) a b) := by
  apply Fintype.card_eq_zero_iff.mp
  rw [card_eq hn]
  have e : G n a b = 0 := by
    by_contra t
    have q := premises.2.1 n (a-1) (b-1)
    rw [Nat.sub_add_cancel ha,Nat.sub_add_cancel hb] at q
    have := q t
    omega
  rw [e,mul_zero]

theorem two_orbits (hn : 0 < n) (ha : b ≤ a) (hb : 2 ≤ b) :
    (∑ g : Perm (Fin n), points n (a+1) (b-1) g) +
      (∑ g : Perm (Fin n), points n a b g) ≤ 2*Fintype.card (Spec (Fin n) a b) := by
  by_cases hg : a+b ≤ n+1
  · have l := bound ha hb hg
    unfold exactTest at l
    refine (Nat.add_le_add (fixed_sum hn _ _) (fixed_sum hn _ _)).trans ?_
    rw [←mul_add,card_eq hn,mul_left_comm 2]
    exact Nat.mul_le_mul_left _ (by omega)
  have := weight_zero (a:=a) (b:=b) hn (by omega) (by omega) (by omega)
  have := weight_zero (a:=a+1) (b:=b-1) hn (by omega) (by omega) (by omega)
  simp [points]

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
theorem connected_embedding (hn : 0 < n) (ha : b ≤ a) (hb : 2 ≤ b)
    {A : Representation K (Perm (Fin n)) V} {B : Representation K (Perm (Fin n)) W}
    {x : Module.Basis (Spec (Fin n) (a+1) (b-1)) K V}
    {y : Module.Basis (Spec (Fin n) a b) K W}
    (hx : MonomialOn A x) (hy : MonomialOn B y) :
    ∃ f : V →ₗ[K] W, Function.Injective f ∧
      ∀ (g : Perm (Fin n)) (v : V), f (A g v)=B g (f v) :=
  monomial_embedding hx hy (two_orbits hn ha hb)
end
end OMA.S_arxiv_2602_21578.Count

namespace OMA.S_arxiv_2602_21578.Flag
noncomputable section
open scoped Classical
variable {m : ℕ}
abbrev R (m : ℕ) := ExteriorAlgebra ℂ (Fin m → ℂ)
abbrev Lab (m : ℕ) := Equiv.Perm (Fin m)

def peak (v : Lab m) (e : Edge m) := max (v e.1) (v e.2)
def dir (v : Lab m) (e : Edge m) : ℂ :=
  if v e.1 < v e.2 then 1 else if v e.2 < v e.1 then -1 else 0

def sc (v : Lab m) (w : Word m) : ℂ :=
  if (w.map (peak v)).Nodup then (w.map (dir v)).prod else 0

def letter (p : Bool) (e : Edge m) : R m :=
  if p then ExteriorAlgebra.ι ℂ (Pi.basisFun ℂ (Fin m) e.2 - Pi.basisFun ℂ (Fin m) e.1) else 1

def spin (p : Bool) (w : Word m) := (w.map (letter p)).prod
def flagValue (p : Bool) (v : Lab m) (w : Word m) := sc v w • spin p w

theorem sc_perm (v : Lab m) {w z : Word m} (h : w.Perm z) : sc v w = sc v z := by
  unfold sc
  simp only [(h.map (peak v)).nodup_iff, (h.map (dir v)).prod_eq]

theorem sc_loop (v : Lab m) (a : Fin m) (w : Word m) : sc v ((a,a)::w) = 0 := by
  simp [sc,dir]

theorem sc_square (v : Lab m) (e : Edge m) (w : Word m) : sc v (e::e::w) = 0 := by
  simp [sc]

theorem sc_flip (v : Lab m) (a b : Fin m) (w : Word m) :
    sc v ((b,a)::w) = - sc v ((a,b)::w) := by
  have h : peak v (b,a) = peak v (a,b) := max_comm _ _
  have t : dir v (b,a) = - dir v (a,b) := by
    rcases lt_trichotomy (v a) (v b) with l|l|l
    · simp [dir, l, l.not_gt]
    · simp [dir, l]
    · simp [dir, l, l.not_gt]
  simp only [sc,List.map_cons,h,t,List.prod_cons]
  split <;> simp

theorem sc_three_max (v : Lab m) (a b c : Fin m) (w : Word m)
    (l : v a < v c) (k : v b < v c) :
    sc v ((a,b)::(b,c)::w) + sc v ((b,c)::(c,a)::w) + sc v ((c,a)::(a,b)::w) = 0 := by
  have e : peak v (b,c) = peak v (c,a) := by
    simp [peak,max_eq_right k.le,max_eq_left l.le]
  have u : dir v (b,c) = 1 := by simp [dir,k]
  have t : dir v (c,a) = -1 := by simp [dir,l,l.not_gt]
  rw [sc_perm v (List.Perm.swap (a,b) (c,a) w)]
  simp only [sc,List.map_cons,List.prod_cons,e,t,u]
  rw [if_neg (show ¬ (peak v (c,a)::peak v (c,a)::w.map (peak v)).Nodup by simp)]
  split <;> ring

theorem sc_three (v : Lab m) (a b c : Fin m) (w : Word m)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    sc v ((a,b)::(b,c)::w) + sc v ((b,c)::(c,a)::w) + sc v ((c,a)::(a,b)::w) = 0 := by
  rcases lt_or_gt_of_ne (v.injective.ne hab) with l|l
  · rcases lt_or_gt_of_ne (v.injective.ne hbc) with k|k
    · exact sc_three_max v a b c w (l.trans k) k
    · convert sc_three_max v c a b w k l using 1
      abel
  · rcases lt_or_gt_of_ne (v.injective.ne hca) with k|k
    · convert sc_three_max v b c a w l k using 1
      abel
    · exact sc_three_max v a b c w k (l.trans k)

theorem spin_append (p : Bool) (u w : Word m) :
    spin p (u++w) = spin p u * spin p w := by simp [spin]

theorem spin_flip (a b : Fin m) : letter true (b,a) = - letter true (a,b) := by
  simp [letter,neg_sub]

theorem spin_swap (e f : Edge m) :
    letter true f * letter true e = - (letter true e * letter true f) := by
  exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)

theorem spin_three (p : Bool) (a b c : Fin m) :
    letter p (a,b) * letter p (b,c) = letter p (b,c) * letter p (c,a) := by
  cases p
  · rfl
  have e : letter true (c,a) = -letter true (b,c) - letter true (a,b) := by
    simp only [letter,if_true,map_sub]
    abel
  have z : letter true (b,c) * letter true (b,c) = 0 := ExteriorAlgebra.ι_sq_zero _
  rw [e, mul_sub, mul_neg, z, neg_zero, zero_sub, spin_swap (a,b), neg_neg]


theorem context (p : Bool) (v : Lab m) (A w B : Word m) :
    flagValue p v (A ++ w ++ B) =
    sc v (w ++ (B ++ A)) • (spin p A * spin p w * spin p B) := by
  unfold flagValue
  rw [spin_append, spin_append, List.append_assoc, sc_perm v (List.perm_append_comm (l₁:=A)),
      List.append_assoc]

theorem swap_value (p : Bool) (v : Lab m) (A B : Word m) (e f : Edge m) :
    flagValue p v (A ++ [e,f] ++ B) +
      (if p then (1 : ℚ) else -1) • flagValue p v (A ++ [f,e] ++ B) = 0 := by
  rw [context,context]
  simp only [List.cons_append, List.nil_append]
  rw [sc_perm v (List.Perm.swap e f (B++A))]
  cases p
  · simp [spin,letter]
  · simp only [spin, List.map_cons, List.map_nil, List.prod_cons,List.prod_nil,mul_one]
    rw [spin_swap e f]
    simp

theorem flip_value (p : Bool) (v : Lab m) (A B : Word m) (a b : Fin m) :
    flagValue p v (A ++ [(a,b)] ++ B) +
      (if p then (-1 : ℚ) else 1) • flagValue p v (A ++ [(b,a)] ++ B) = 0 := by
  rw [context,context]
  simp only [List.cons_append, List.nil_append]
  rw [sc_flip v a b]
  cases p
  · simp [spin,letter]
  · simp only [spin,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    rw [spin_flip a b]
    simp

theorem three_value (p : Bool) (v : Lab m) (A B : Word m) (a b c : Fin m)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    flagValue p v (A ++ [(a,b),(b,c)] ++ B) + flagValue p v (A ++ [(b,c),(c,a)] ++ B) +
    flagValue p v (A ++ [(c,a),(a,b)] ++ B) = 0 := by
  rw [context,context,context]
  simp only [List.cons_append, List.nil_append, spin, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil,mul_one]
  rw [spin_three p a b c, spin_three p b c a, ← add_smul, ← add_smul,
      sc_three v a b c (B ++ A) hab hbc hca, zero_smul]


def supp (w : Word m) : Set (Fin m) := {x | UsesLabel x w}
theorem supp_append (w z : Word m) : supp (w ++ z) = supp w ∪ supp z := by
  ext x
  simp only [supp,Set.mem_ofPred_eq,UsesLabel,List.mem_append,Set.mem_union]
  aesop

def colors (w : Word m) : Set (Fin m → Fin m) := {f | ∀ e ∈ w, f e.1 = f e.2}
theorem colors_append (w z : Word m) : colors (w ++ z) = colors w ∩ colors z := by
  ext x
  simp only [colors,Set.mem_ofPred_eq,Set.mem_inter_iff,List.forall_mem_append]

theorem flag_relation (p : Bool) (v : Lab m) (A B : Word m) (r : List (ℚ × Word m))
    (hr : RingRelation p m r) (P : ℕ → Set (Fin m) → Set (Fin m → Fin m) → Prop) :
    (r.map fun (q,w) =>
       q • (if P w.length (supp w) (colors w) then flagValue p v (A ++ w ++ B) else 0)).sum = 0 := by
  rcases hr with ⟨a,rfl⟩ | ⟨e,rfl⟩ | ⟨a,b,rfl⟩ | ⟨e,f,rfl⟩ | ⟨a,b,c,hab,hbc,hca,rfl⟩
  · have e : flagValue p v (A ++ [(a,a)] ++ B) = 0 := by rw [context]; simp [sc_loop]
    simp only [List.map_cons,List.sum_cons,e,ite_self,smul_zero,List.map_nil,List.sum_nil,add_zero]
  · have g : flagValue p v (A ++ [e,e] ++ B) = 0 := by rw [context]; simp [sc_square]
    simp only [List.map_cons,List.sum_cons,g,ite_self,smul_zero,List.map_nil,List.sum_nil,add_zero]
  · have hs : supp [(b,a)] = supp [(a,b)] := by ext; simp [supp,UsesLabel,or_comm]
    have hc : colors [(b,a)] = colors [(a,b)] := by ext; simp [colors,eq_comm]
    simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,List.length_cons,
      List.length_nil,add_zero,one_smul,hs,hc]
    split
    · exact flip_value p v A B a b
    · simp
  · have hs : supp [f,e] = supp [e,f] := by ext; simp [supp,UsesLabel]; tauto
    have hc : colors [f,e] = colors [e,f] := by ext; simp [colors,and_comm]
    simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,List.length_cons,
      List.length_nil,add_zero,one_smul,hs,hc]
    split
    · exact swap_value p v A B e f
    · simp
  · have s1 : supp [(b,c),(c,a)] = supp [(a,b),(b,c)] := by
      ext; simp [supp,UsesLabel]; tauto
    have s2 : supp [(c,a),(a,b)] = supp [(a,b),(b,c)] := by
      ext; simp [supp,UsesLabel]; tauto
    have t1 : colors [(b,c),(c,a)] = colors [(a,b),(b,c)] := by
      ext; simp [colors]; grind
    have t2 : colors [(c,a),(a,b)] = colors [(a,b),(b,c)] := by
      ext; simp [colors]; grind
    simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,List.length_cons,
      List.length_nil,add_zero,one_smul,s1,s2,t1,t2]
    split
    · rw [← add_assoc]
      exact three_value p v A B a b c hab hbc hca
    · simp

variable {W : Type} [AddCommGroup W] [Module ℚ W] {i j : ℕ}

abbrev Pieces (m : ℕ) := Set (Fin m → Fin m)

def pairAt (p : Bool) (v z : Lab m) (P : Pieces m → Pieces m → Prop)
    (b : R m →ₗ[ℚ] R m →ₗ[ℚ] W) (x y : Word m) : W :=
  if supp x ∪ supp y = Set.univ ∧ P (colors x) (colors y) then
    b (flagValue p v x) (flagValue p z y)
  else 0

def freeAt (p : Bool) (v z : Lab m) (P : Pieces m → Pieces m → Prop)
    (b : R m →ₗ[ℚ] R m →ₗ[ℚ] W) : FreeSpace m i j →ₗ[ℚ] W :=
  Finsupp.linearCombination ℚ (fun w : WordPair m i j => pairAt p v z P b w.val.1 w.val.2)

theorem freeAt_word (p : Bool) (v z : Lab m) (P : Pieces m → Pieces m → Prop)
    (b : R m →ₗ[ℚ] R m →ₗ[ℚ] W) (x y : Word m) :
    freeAt p v z P b (wordPairVector m i j x y) =
      if x.length = i ∧ y.length = j then pairAt p v z P b x y else 0 := by
  unfold wordPairVector
  split <;> simp [freeAt]

theorem freeAt_ker (p : Bool) (v z : Lab m) (P : Pieces m → Pieces m → Prop)
    (b : R m →ₗ[ℚ] R m →ₗ[ℚ] W) :
    relationSpace p m i j ≤ LinearMap.ker (freeAt p v z P b) := by
  apply Submodule.span_le.mpr
  intro x hx
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  rcases hx with ⟨l,r,⟨a,ha⟩,rfl⟩ | ⟨A,B,r,t,ht,rfl⟩ | ⟨l,A,B,t,ht,rfl⟩
  · have ne : supp l ∪ supp r ≠ Set.univ := by
      rw [← supp_append]
      intro h
      exact ha (show a ∈ supp (l ++ r) from h.symm ▸ Set.mem_univ a)
    rw [freeAt_word]
    simp [pairAt,ne]
  · let J := fun (d : ℕ) (s : Set (Fin m)) (k : Pieces m) =>
        (A.length+d+B.length = i ∧ r.length = j) ∧
        ((supp A ∪ s ∪ supp B) ∪ supp r = Set.univ ∧ P (colors A ∩ k ∩ colors B) (colors r))
    let L : R m →ₗ[ℚ] W := b.flip (flagValue p z r)
    have h := congrArg L (flag_relation p v A B t ht J)
    rw [map_zero] at h
    refine Eq.trans ?_ h
    rw [map_list_sum,map_list_sum,List.map_map,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    rintro ⟨q,w⟩ _
    simp only [Function.comp_apply, map_smul, freeAt_word,pairAt,List.length_append,
      supp_append,colors_append,J,L,apply_ite, map_zero,LinearMap.flip_apply]
    split_ifs <;> simp_all only [and_self,not_true_eq_false, and_false,false_and]
  · let J := fun (d : ℕ) (s : Set (Fin m)) (k : Pieces m) =>
        (l.length = i ∧ A.length+d+B.length = j) ∧
        (supp l ∪ (supp A ∪ s ∪ supp B) = Set.univ ∧ P (colors l) (colors A ∩ k ∩ colors B))
    let L : R m →ₗ[ℚ] W := b (flagValue p v l)
    have h := congrArg L (flag_relation p z A B t ht J)
    rw [map_zero] at h
    refine Eq.trans ?_ h
    rw [map_list_sum,map_list_sum,List.map_map,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    rintro ⟨q,w⟩ _
    simp only [Function.comp_apply, map_smul, freeAt_word,pairAt,List.length_append,
      supp_append,colors_append,J,L,apply_ite,map_zero]
    split_ifs <;> simp_all only [and_self,not_true_eq_false, and_false,false_and]

def quotientAt (p : Bool) (v z : Lab m) (P : Pieces m → Pieces m → Prop)
    (b : R m →ₗ[ℚ] R m →ₗ[ℚ] W) : FIHomology p m i j →ₗ[ℚ] W :=
  (relationSpace p m i j).liftQ (freeAt p v z P b) (freeAt_ker p v z P b)
end
end OMA.S_arxiv_2602_21578.Flag

namespace OMA.S_arxiv_2602_21578.Flag
noncomputable section
open ExteriorAlgebra
variable {M : Type} [AddCommGroup M] [Module ℂ M]

def diff {k : ℕ} (x : Fin (k+1) → M) : Fin k → M := fun i => x i.succ - x i.castSucc

theorem telescope {k : ℕ} (x : Fin (k+1) → M) (j : Fin (k+1)) :
    ι ℂ (x j) * ιMulti ℂ k (diff x) = ιMulti ℂ (k+1) x := by
  induction k with
  | zero =>
    have e : j = 0 := by omega
    simp [e, ιMulti_succ_apply]
  | succ k ih =>
    let t := Matrix.vecTail x
    have ht : Matrix.vecTail (diff x) = diff t := rfl
    have h0 : diff x 0 = t 0 - x 0 := rfl
    rw [ιMulti_succ_apply (diff x), ht, h0, ιMulti_succ_apply x]
    change _ = ι ℂ (x 0) * ιMulti ℂ (k+1) t
    cases j using Fin.cases with
    | zero =>
      rw [map_sub, ← mul_assoc, mul_sub, ι_sq_zero, sub_zero, mul_assoc, ih t 0]
    | succ j =>
      change ι ℂ (t j) * _ = _
      rw [← mul_assoc, eq_neg_of_add_eq_zero_left (ι_add_mul_swap (t j) (t 0 - x 0)),
        neg_mul, mul_assoc, ih t j, map_sub, sub_mul, neg_sub]
      have hz : ι ℂ (t 0) * ιMulti ℂ (k+1) t = 0 := by
        rw [ιMulti_succ_apply, ← mul_assoc, ι_sq_zero, zero_mul]
      rw [hz,sub_zero]

def vol (m : ℕ) : R m := ιMulti ℂ m (Pi.basisFun ℂ (Fin m))

theorem vol_ne_zero (m : ℕ) : vol m ≠ 0 := by
  let b := Pi.basisFun ℂ (Fin m)
  intro h
  have e : exteriorPower.ιMulti ℂ m b = 0 := Subtype.ext h
  have hd := congrArg (exteriorPower.alternatingMapLinearEquiv b.det) e
  simp [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti] at hd
  exact b.det_ne_zero hd

def path {n : ℕ} (w : Lab (n+1)) : Word (n+1) :=
  List.ofFn fun i : Fin n => (w i.castSucc, w i.succ)

theorem spin_path {n : ℕ} (w : Lab (n+1)) :
    ι ℂ (Pi.basisFun ℂ (Fin (n+1)) 0) * spin true (path w) =
      Equiv.Perm.sign w • vol (n+1) := by
  let b := Pi.basisFun ℂ (Fin (n+1))
  have h := telescope (b ∘ w) (w.symm 0)
  rw [(ιMulti ℂ (n+1)).map_perm b w] at h
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at h
  change _ = Equiv.Perm.sign w • ιMulti ℂ (n+1) b
  rw [← h]
  congr 1
  simp only [spin, path, List.map_ofFn, ιMulti_apply]
  rfl

end
end OMA.S_arxiv_2602_21578.Flag

namespace OMA.S_arxiv_2602_21578
noncomputable section
open scoped Classical
open Finset

variable {I J K : Type} [Fintype I] [Fintype J] [DecidableEq J] [Field K]

/-- A bit records the decision to put a new label on the left. For an upward
edge the inverse descent occurs with a left insertion, otherwise on the right. -/
def stepWeight (q : K) (up left : Bool) := if left = up then q else 1
def sideSign (K : Type) [Field K] (left : Bool) : K := if left then -1 else 1
def pathSign (K : Type) [Field K] (up : Bool) : K := if up then 1 else -1

theorem insertion_sum (h : I → J) (hc : Fintype.card I = Fintype.card J)
    (up : I → Bool) (q : I → K) :
    (∑ bits : J → Bool, (∏ j, sideSign K (bits j)) *
        ∏ i, stepWeight (q i) (up i) (bits (h i))) =
      (∏ i, (1 - q i)) * (if Function.Bijective h then ∏ i, pathSign K (up i) else 0) := by
  let L (j : J) (b : Bool) := sideSign K b *
      ∏ i ∈ univ.filter (fun i => h i = j), stepWeight (q i) (up i) b
  have factor (bits : J → Bool) :
      (∏ j, L j (bits j)) = (∏ j, sideSign K (bits j)) *
        ∏ i, stepWeight (q i) (up i) (bits (h i)) := by
    unfold L
    rw [prod_mul_distrib]
    congr 1
    rw [← prod_fiberwise univ h (fun i => stepWeight (q i) (up i) (bits (h i)))]
    apply prod_congr rfl
    intro j _
    apply prod_congr rfl
    intro i hi
    rw [(mem_filter.mp hi).2]
  simp_rw [← factor]
  rw [← Fintype.prod_sum L]
  by_cases hb : Function.Bijective h
  · rw [if_pos hb, ← prod_mul_distrib]
    symm
    apply Fintype.prod_equiv (Equiv.ofBijective h hb)
    intro i
    have hf : univ.filter (fun j => h j = h i) = {i} := by
      ext j
      simp [hb.1.eq_iff]
    change _ = ∑ b, L (h i) b
    simp only [L, hf, prod_singleton, Fintype.sum_bool]
    cases up i <;> simp [stepWeight, pathSign, sideSign] <;> ring
  · rw [if_neg hb, mul_zero]
    have hn : ¬ Function.Surjective h := fun e =>
      hb ((Fintype.bijective_iff_surjective_and_card h).mpr ⟨e,hc⟩)
    unfold Function.Surjective at hn
    push Not at hn
    obtain ⟨j,hj⟩ := hn
    apply prod_eq_zero (mem_univ j)
    have hf : univ.filter (fun i => h i = j) = ∅ := by
      ext i
      simp [hj i]
    simp [L, hf, sideSign]
end
end OMA.S_arxiv_2602_21578
namespace OMA.S_arxiv_2602_21578
noncomputable section
open Finset
open scoped Classical
namespace Flag

variable {n : ℕ}
abbrev Order (n : ℕ) := Equiv.Perm (Fin (n+1))

theorem vmax (a b : Fin (n+1)) : (max a b).val = max a.val b.val := by
  rcases le_total a b with h|h
  · rw [max_eq_right h, max_eq_right (show a.val ≤ b.val from h)]
  · rw [max_eq_left h, max_eq_left (show b.val ≤ a.val from h)]

def height (w : Order n) (i : Fin n) : Fin n :=
  (max (w i.castSucc) (w i.succ)).pred (by
    have h : w i.castSucc ≠ w i.succ := w.injective.ne Fin.castSucc_lt_succ.ne
    intro he
    apply h
    apply le_antisymm
    · exact (le_max_left _ _).trans (he.le.trans (Fin.zero_le _))
    · exact (le_max_right _ _).trans (he.le.trans (Fin.zero_le _)))

theorem height_spec (w : Order n) (i : Fin n) :
    (height w i).succ = max (w i.castSucc) (w i.succ) := Fin.succ_pred _ _

def Valley (w : Order n) := ∀ a b c : Fin (n+1), a < b → b < c →
    w b < w a ∨ w b < w c

theorem valley_of_bij {w : Order n} (h : Function.Bijective (height w)) : Valley w := by
  intro a b c hab hbc
  by_contra! he
  have ha := lt_of_le_of_ne he.1 (w.injective.ne hab.ne)
  have hc := lt_of_le_of_ne he.2 (w.injective.ne hbc.ne')
  obtain ⟨j,hj,hm⟩ := exists_max_image (Icc a c) w ⟨b, mem_Icc.mpr ⟨hab.le,hbc.le⟩⟩
  have hb := hm b (mem_Icc.mpr ⟨hab.le,hbc.le⟩)
  obtain ⟨haj,hjc⟩ := mem_Icc.mp hj
  have e1 : a ≠ j := fun e => (ha.trans_le hb).ne (congrArg w e)
  have e2 : c ≠ j := fun e => (hc.trans_le hb).ne (congrArg w e)
  have hj1 : a.val < j.val := show a < j from lt_of_le_of_ne haj e1
  have hj2 : j.val < c.val := show j < c from lt_of_le_of_ne hjc (Ne.symm e2)
  let l : Fin n := ⟨j.val-1,by omega⟩
  let r : Fin n := ⟨j.val,by omega⟩
  have el : l.succ = j := Fin.ext (show j.val-1+1=j.val by omega)
  have er : r.castSucc = j := rfl
  have hl := hm l.castSucc (mem_Icc.mpr ⟨show a.val ≤ j.val-1 by omega,show j.val-1 ≤ c.val by omega⟩)
  have hr := hm r.succ (mem_Icc.mpr ⟨show a.val ≤ j.val+1 by omega,show j.val+1 ≤ c.val by omega⟩)
  have eq : height w l = height w r := by
    rw [← Fin.succ_inj, height_spec, height_spec, el, er, max_eq_right hl, max_eq_left hr]
  have : j.val-1=j.val := congrArg Fin.val (h.injective eq)

  omega

theorem bij_of_valley {w : Order n} (h : Valley w) : Function.Bijective (height w) := by
  have H (i j : Fin n) (hij : i < j) (eq : height w i = height w j) : False := by
    have e := congrArg Fin.succ eq
    rw [height_spec, height_spec] at e
    have ne1 := w.injective.ne (Fin.castSucc_lt_castSucc_iff.mpr hij).ne
    have ne2 := w.injective.ne (Fin.succ_lt_succ_iff.mpr hij).ne
    have ne3 := w.injective.ne ((Fin.castSucc_lt_castSucc_iff.mpr hij).trans Fin.castSucc_lt_succ).ne
    by_cases he : i.succ = j.castSucc
    · have v := h i.castSucc i.succ j.succ Fin.castSucc_lt_succ (Fin.succ_lt_succ_iff.mpr hij)
      rw [← he] at e
      simp only [Fin.ext_iff, Fin.lt_def, vmax] at e ne1 ne2 ne3 v
      omega
    · have ne4 := w.injective.ne he
      simp only [Fin.ext_iff, vmax] at e ne1 ne2 ne3 ne4
      omega
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  intro i j e
  rcases lt_trichotomy i j with h|h|h
  · exact (H i j h e).elim
  · exact h
  · exact (H j i h e.symm).elim

def Fits (w : Order n) (bits : Fin n → Bool) : Prop :=
  ∀ (a : Fin (n+1)) (b : Fin n), a < b.succ →
    (w.symm b.succ < w.symm a ↔ bits b = true)

theorem fits_valley {w : Order n} {bits : Fin n → Bool} (h : Fits w bits) : Valley w := by
  intro i j k hij hjk
  by_contra! he
  have hi := lt_of_le_of_ne he.1 (w.injective.ne hij.ne)
  have hk := lt_of_le_of_ne he.2 (w.injective.ne hjk.ne')
  obtain ⟨b,hb⟩ := Fin.exists_succ_eq.mpr (ne_of_gt ((Fin.zero_le _).trans_lt hi))
  rw [← hb] at hi hk
  have f := h (w i) b hi
  have g := h (w k) b hk
  rw [hb, w.symm_apply_apply, w.symm_apply_apply] at f g
  exact hij.not_gt (f.mpr (g.mp hjk))

theorem valley_fits {w : Order n} (h : Valley w) :
    Fits w (fun b => decide (w.symm b.succ < w.symm 0)) := by
  intro a b hab
  simp only [decide_eq_true_eq]
  by_cases e : a = 0
  · rw [e]
  have ne := w.symm.injective.ne hab.ne
  have nz := w.symm.injective.ne (Fin.succ_ne_zero b)
  constructor
  · intro l
    by_contra! hl
    have v := h _ _ _ (lt_of_le_of_ne hl nz.symm) l
    simp only [w.apply_symm_apply] at v
    exact v.elim (Fin.not_lt_zero _) hab.not_gt
  · intro l
    by_contra! hl
    have v := h _ _ _ (lt_of_le_of_ne hl ne) l
    simp only [w.apply_symm_apply] at v
    exact v.elim hab.not_gt (Fin.not_lt_zero _)

theorem unique_fits {w v : Order n} {bits : Fin n → Bool} (h : Fits w bits) (h' : Fits v bits) :
    w = v := by
  have lt (a b : Fin (n+1)) (l : a < b) :
      w.symm b < w.symm a ↔ v.symm b < v.symm a := by
    obtain ⟨j,rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) l))
    exact (h _ j l).trans (h' _ j l).symm
  have mon : StrictMono (fun i => v.symm (w i)) := by
    intro i j hij
    rcases lt_or_gt_of_ne (w.injective.ne hij.ne) with l|l
    · have a := (lt _ _ l)
      rw [w.symm_apply_apply, w.symm_apply_apply] at a
      exact lt_of_le_of_ne (le_of_not_gt (fun p => hij.not_gt (a.mpr p)))
        (v.symm.injective.ne l.ne)
    · exact (lt _ _ l).mp (by simpa)
  apply Equiv.ext
  intro i
  exact v.symm.injective (mon.apply_eq.trans (v.symm_apply_apply i).symm)

def code (bits : Fin n → Bool) (a : Fin (n+1)) : ℤ :=
  if (Fin.cases (motive := fun _ => Bool) false bits a) = true then -(a.val : ℤ) else a.val

theorem code_lt (bits : Fin n → Bool) (a : Fin (n+1)) (b : Fin n) (hab : a < b.succ) :
    code bits b.succ < code bits a ↔ bits b = true := by
  have hh (x y : Bool) : ((if x = true then -(b.succ.val : ℤ) else (b.succ.val : ℤ)) <
      (if y = true then -(a.val : ℤ) else (a.val : ℤ))) ↔ x = true := by
    change a.val < b.succ.val at hab
    cases x <;> cases y <;> simp only [Bool.false_eq_true, ↓reduceIte, iff_false, iff_true] <;> omega
  exact hh (bits b) (Fin.cases (motive := fun _ => Bool) false bits a)

theorem exists_fits (bits : Fin n → Bool) : ∃ w : Order n, Fits w bits := by
  have inj : Function.Injective (code bits) := by
    intro a b e
    unfold code at e
    apply Fin.ext
    split_ifs at e <;> omega
  let e := Equiv.ofInjective _ inj
  let _ : Fintype (Set.range (code bits)) := Fintype.ofEquiv _ e
  let d := Fintype.orderIsoFinOfCardEq (Set.range (code bits))
    (show Fintype.card (Set.range (code bits)) = n+1 by rw [← Fintype.card_congr e, Fintype.card_fin])
  refine ⟨d.toEquiv.trans e.symm, ?_⟩
  intro a b l
  change d.symm (e b.succ) < d.symm (e a) ↔ _
  rw [d.symm.lt_iff_lt]
  exact code_lt bits a b l

def pick (bits : Fin n → Bool) : Order n := (exists_fits bits).choose
theorem fits_pick (bits : Fin n → Bool) : Fits (pick bits) bits :=
  (exists_fits bits).choose_spec
theorem pick_inj : Function.Injective (@pick n) := by
  intro a b h
  funext i
  have e := fits_pick a 0 i (Fin.succ_pos _)
  rw [h] at e
  exact Bool.eq_iff_iff.mpr (e.symm.trans (fits_pick b 0 i (Fin.succ_pos _)))

def up (w : Order n) (i : Fin n) := decide (w i.castSucc < w i.succ)

variable {K : Type} [Field K]

def eval (K : Type) [Field K] (w : Order n) : K :=
  if Function.Bijective (height w) then ∏ i, pathSign K (up w i) else 0

def coeff (q : Fin n → K) (c w : Order n) : K :=
  ∏ i, if w.symm (c i.succ) < w.symm (c i.castSucc) then q i else 1

theorem coeff_pick (q : Fin n → K) (c : Order n) (bits : Fin n → Bool) :
    coeff q c (pick bits) = ∏ i, stepWeight (q i) (up c i) (bits (height c i)) := by
  apply prod_congr rfl
  intro i _
  have h := height_spec c i
  rcases lt_or_gt_of_ne (c.injective.ne (Fin.castSucc_lt_succ (i:=i)).ne) with l|l
  · rw [max_eq_right l.le] at h
    have e := fits_pick bits (c i.castSucc) (height c i) (by rw [h]; exact l)
    rw [h] at e
    simp [up, stepWeight, e, l]
  · rw [max_eq_left l.le] at h
    have e := fits_pick bits (c i.succ) (height c i) (by rw [h]; exact l)
    rw [h] at e
    have ne := (pick bits).symm.injective.ne l.ne
    have ee : (pick bits).symm (c i.succ) < (pick bits).symm (c i.castSucc) ↔
        bits (height c i) = false := by
      rw [← Bool.not_eq_true, ← e]
      exact ⟨fun f => f.not_gt, fun f => lt_of_le_of_ne (le_of_not_gt f) ne⟩
    simp [up, stepWeight, ee, l.not_gt]

theorem eval_pick (K : Type) [Field K] (bits : Fin n → Bool) :
    eval K (pick bits) = ∏ j, sideSign K (bits j) := by
  have hb := bij_of_valley (fits_valley (fits_pick bits))
  rw [eval, if_pos hb]
  apply Fintype.prod_equiv (Equiv.ofBijective _ hb)
  intro i
  change pathSign K (up (pick bits) i) = sideSign K (bits (height (pick bits) i))
  have h := height_spec (pick bits) i
  rcases lt_or_gt_of_ne ((pick bits).injective.ne (Fin.castSucc_lt_succ (i:=i)).ne) with l|l
  · rw [max_eq_right l.le] at h
    have e := fits_pick bits (pick bits i.castSucc) (height (pick bits) i) (by rw [h]; exact l)
    rw [h, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at e
    have en := mt e.mpr (Fin.castSucc_lt_succ (i:=i)).not_gt
    simp [sideSign, up, pathSign, l, en]
  · rw [max_eq_left l.le] at h
    have e := fits_pick bits (pick bits i.succ) (height (pick bits) i) (by rw [h]; exact l)
    rw [h, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at e
    simp [sideSign, up, pathSign, l.not_gt, e.mp Fin.castSucc_lt_succ]

theorem projection (q : Fin n → K) (c : Order n) :
    ∑ w : Order n, eval K w * coeff q c w = (∏ i, (1-q i)) * eval K c := by
  have eq : ∑ w : Order n, eval K w * coeff q c w =
      ∑ bits : Fin n → Bool, eval K (pick bits) * coeff q c (pick bits) := by
    rw [← sum_image (f := fun w => eval K w * coeff q c w) pick_inj.injOn]
    symm
    apply sum_subset (subset_univ _)
    intro w _ hw
    have hn : ¬Function.Bijective (height w) := by
      intro h
      exact hw (mem_image.mpr ⟨_,mem_univ _,unique_fits (fits_pick _) (valley_fits (valley_of_bij h))⟩)
    rw [eval, if_neg hn, zero_mul]
  rw [eq]
  simp_rw [eval_pick, coeff_pick]
  exact insertion_sum (height c) rfl (up c) q
end Flag
end
end OMA.S_arxiv_2602_21578
namespace OMA.S_arxiv_2602_21578.Flag
noncomputable section
open Finset
open scoped Classical
variable {n : ℕ} {K : Type} [Field K]

theorem turn (a b : Fin (n+1)) (ne : a ≠ b) (z : K) :
    (if (finRotate (n+1)).symm b < (finRotate (n+1)).symm a then z else 1) *
      (if b = 0 then z else 1) =
    (if b < a then z else 1) * (if a = 0 then z else 1) := by
  have hs : (finRotate (n+1)).symm 0 = Fin.last n :=
    (finRotate _).symm_apply_eq.mpr finRotate_last.symm
  by_cases ha : a = 0
  · subst a
    have hb := Ne.symm ne
    have h : (finRotate (n+1)).symm b < Fin.last n :=
      lt_of_le_of_ne (Fin.le_last _) (by rw [← hs]; exact (finRotate _).symm.injective.ne hb)
    rw [hs, if_pos h, if_neg hb, if_neg (Fin.not_lt_zero _), if_pos rfl, mul_one, one_mul]
  by_cases hb : b = 0
  · subst b
    rw [hs, if_neg (not_lt_of_ge (Fin.le_last _)), if_pos rfl, if_pos (Fin.pos_iff_ne_zero.mpr ha),
      if_neg ha, one_mul, mul_one]
  have hl : (finRotate (n+1)).symm b < (finRotate (n+1)).symm a ↔ b < a := by
    rw [Fin.lt_def, coe_finRotate_symm_of_ne_zero hb, coe_finRotate_symm_of_ne_zero ha, Fin.lt_def]
    have h1 := Fin.val_ne_zero_iff.mpr hb
    have h2 := Fin.val_ne_zero_iff.mpr ha
    omega
  simp only [hl, if_neg ha, if_neg hb]

theorem coeff_rotate (q : K) (hq : q^(n+1)=1) (c w : Order n) :
    coeff (fun i => q^(i.val+1)) c ((finRotate (n+1)).trans w) =
    q * coeff (fun i => q^(i.val+1)) c w := by
  let p := c.trans w.symm
  let u := p.symm 0
  let f (i : Fin (n+1)) := if p i = 0 then q^i.val else 1
  let g (i : Fin (n+1)) := if p i = 0 then q^(i.val+1) else 1
  have he (i : Fin (n+1)) : p i = 0 ↔ i = u := (p.eq_symm_apply).symm
  have ef : ∏ i, f i = q^u.val := by simp [f, he]
  have eg : ∏ i, g i = q^(u.val+1) := by simp [g, he]
  rw [Fin.prod_univ_succ, show f 0 = 1 by simp [f], one_mul] at ef
  rw [Fin.prod_univ_castSucc, show g (Fin.last _) = 1 by simp [g,hq], mul_one] at eg
  have e : coeff (fun i => q^(i.val+1)) c ((finRotate (n+1)).trans w) * q^u.val =
      coeff (fun i => q^(i.val+1)) c w * q^(u.val+1) := by
    rw [← ef, ← eg, coeff, coeff, ← prod_mul_distrib, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    exact turn _ _ (p.injective.ne (Fin.castSucc_lt_succ (i:=i)).ne) (q^(i.val+1))
  have hn : q ≠ 0 := by
    intro hz
    simp [hz] at hq
  apply mul_right_cancel₀ (pow_ne_zero u.val hn)
  rw [e,pow_succ]
  ring

theorem coeff_cycle (q : K) (hq : q^(n+1)=1) (c w : Order n) (k : Fin (n+1)) :
    coeff (fun i => q^(i.val+1)) c ((finCycle k).trans w) =
    q^k.val * coeff (fun i => q^(i.val+1)) c w := by
  induction k using Fin.induction with
  | zero =>
    have e : finCycle (0 : Fin (n+1)) = Equiv.refl _ := by
      apply Equiv.ext
      intro i
      simp
    rw [e, Equiv.refl_trans, Fin.val_zero, pow_zero, one_mul]
  | succ i ih =>
    have e : finCycle i.succ = (finRotate (n+1)).trans (finCycle i.castSucc) := by
      apply Equiv.ext
      intro j
      simp [Fin.coeSucc_eq_succ, add_assoc, add_comm (1 : Fin (n+1))]
    rw [e, Equiv.trans_assoc, coeff_rotate q hq, ih, Fin.val_succ, Fin.val_castSucc, pow_succ]
    ring
end
end OMA.S_arxiv_2602_21578.Flag
namespace OMA.S_arxiv_2602_21578.Flag
noncomputable section
open Finset
open scoped Classical
variable {n : ℕ} {K : Type} [Field K]

abbrev Rooted (n : ℕ) := {r : Order n // r 0 = 0}

def rootEquiv (n : ℕ) : Rooted n × Fin (n+1) ≃ Order n where
  toFun t := (finCycle t.2).trans t.1.val
  invFun w := (⟨(finCycle (w.symm 0)).trans w,by simp⟩, -(w.symm 0))
  left_inv := by
    rintro ⟨⟨w,hw⟩,j⟩
    have e : w.symm 0 = 0 := w.symm_apply_eq.mpr hw.symm
    apply Prod.ext
    · apply Subtype.ext
      apply Equiv.ext
      intro i
      simp [e]
    · simp [e]
  right_inv := by
    intro w
    apply Equiv.ext
    intro i
    simp

def vec (K : Type) [Field K] (w : Order n) : Order n → K := fun v => eval K (w.trans v)
def cyclic (q : K) (w : Order n) : Order n → K :=
  ∑ i : Fin (n+1), q^i.val • vec K ((finCycle i).trans w)

theorem eval_of_zero (K : Type) [Field K] (w : Order n) (h : w 0 = 0) :
    eval K w = if w = Equiv.refl _ then 1 else 0 := by
  by_cases he : w = Equiv.refl _
  · subst w
    have hb : Function.Bijective (height (Equiv.refl (Fin (n+1)))) := by
      apply bij_of_valley
      exact fun _ _ _ _ l => Or.inr l
    rw [eval, if_pos hb, if_pos rfl]
    exact prod_eq_one (fun i _ => by simp [pathSign, up])
  have hf : ¬ Function.Bijective (height w) := by
    intro hb
    have e : w.symm 0 = 0 := w.symm_apply_eq.mpr h.symm
    apply he
    apply unique_fits (valley_fits (valley_of_bij hb))
    intro a b l
    simp [e, l.not_gt]
  rw [eval, if_neg hf, if_neg he]

theorem rooted_independent (K : Type) [Field K] (n : ℕ) :
    LinearIndependent K (fun r : Rooted n => vec K r.val) := by
  rw [Fintype.linearIndependent_iff]
  intro f h r
  have e := congrFun h r.val.symm
  simp only [Finset.sum_apply, Pi.smul_apply, vec, Pi.zero_apply, smul_eq_mul] at e
  rw [sum_eq_single r] at e
  · rw [eval_of_zero K _ (show (r.val.trans r.val.symm) 0 = 0 by simp)] at e
    simpa using e
  · intro s _ ne
    have hz : (s.val.trans r.val.symm) 0 = 0 := by
      rw [Equiv.trans_apply, s.property]
      exact r.val.symm_apply_eq.mpr r.property.symm
    have neq : s.val.trans r.val.symm ≠ Equiv.refl _ := by
      intro he
      apply ne
      apply Subtype.ext
      apply Equiv.ext
      intro i
      have m : r.val.symm (s.val i) = i := DFunLike.congr_fun he i
      exact r.val.symm_apply_eq.mp m
    rw [eval_of_zero K _ hz, if_neg neq, mul_zero]
  · simp

theorem vector_identity (q : K) (hq : q^(n+1) = 1) (c : Order n) :
    (∑ r : Rooted n, coeff (fun i => q^(i.val+1)) c r.val • cyclic q r.val) =
      (∏ i : Fin n, (1-q^(i.val+1))) • vec K c := by
  let Q (i : Fin n) := q^(i.val+1)
  calc
    _ = ∑ w : Order n, coeff Q c w • vec K w := by
      rw [← Equiv.sum_comp (rootEquiv n) (fun w => coeff Q c w • vec K w), Fintype.sum_prod_type]
      apply sum_congr rfl
      intro r _
      rw [cyclic, Finset.smul_sum]
      apply sum_congr rfl
      intro i _
      change _ = coeff Q c ((finCycle i).trans r.val) • _
      unfold Q
      rw [coeff_cycle q hq, smul_smul, mul_comm]
      rfl
    _ = _ := by
      funext v
      simp only [Finset.sum_apply, Pi.smul_apply, vec, smul_eq_mul]
      refine Eq.trans ?_ (projection Q (c.trans v))
      apply Fintype.sum_equiv (Equiv.mulLeft v)
      intro w
      change coeff Q c w * eval K (w.trans v) =
        eval K (w.trans v) * coeff Q (c.trans v) (w.trans v)
      rw [mul_comm]
      simp only [coeff, Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_apply_apply]

theorem cyclic_independent (q : K) (hq : IsPrimitiveRoot q (n+1)) :
    LinearIndependent K (fun r : Rooted n => cyclic q r.val) := by
  apply linearIndependent_iff_card_le_finrank_span.mpr
  refine (linearIndependent_iff_card_eq_finrank_span.mp (rooted_independent K n)).le.trans ?_
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨r,rfl⟩
  have ne : (∏ i : Fin n, (1-q^(i.val+1))) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr
      (hq.pow_ne_one_of_pos_of_lt (Nat.succ_ne_zero i.val) (Nat.succ_lt_succ i.isLt)).symm
  apply (Submodule.smul_mem_iff _ ne).mp
  rw [← vector_identity q hq.pow_eq_one]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩))
end
end OMA.S_arxiv_2602_21578.Flag

namespace OMA.S_arxiv_2602_21578.Flag
noncomputable section
open scoped Classical
variable {n : ℕ}

theorem sc_path (w v : Order n) : sc v (path w) = vec ℂ w v := by
  let r := w.trans v
  let s (i : Fin n) := (w i.castSucc,w i.succ)
  have hs : peak v ∘ s = Fin.succ ∘ height r := by
    funext i
    exact (height_spec r i).symm
  have hd : dir v ∘ s = fun i => pathSign ℂ (up r i) := by
    funext i
    rcases lt_or_gt_of_ne (r.injective.ne (Fin.castSucc_lt_succ (i:=i)).ne) with l|l
    · change dir v (w i.castSucc,w i.succ) = _
      change v (w i.castSucc) < v (w i.succ) at l
      simp [dir,pathSign,up,r,l]
    · change dir v (w i.castSucc,w i.succ) = _
      change v (w i.succ) < v (w i.castSucc) at l
      simp [dir,pathSign,up,r,l,l.not_gt]
  have hb : Function.Injective (Fin.succ ∘ height r) ↔ Function.Bijective (height r) := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun h => ⟨fun _ _ e => h (congrArg Fin.succ e),rfl⟩,
      fun h => Fin.succ_injective _ |>.comp h.1⟩
  change sc v (List.ofFn s) = eval ℂ r
  simp only [sc, List.map_ofFn, hs, hd, List.nodup_ofFn, hb, List.prod_ofFn, eval]


def multiplier (p : Bool) (w : Order n) : ℂ :=
  if p then ((Equiv.Perm.sign w : ℤ) : ℂ) else 1

theorem multiplier_sq (p : Bool) (w : Order n) :
    multiplier p w * multiplier p w = 1 := by
  cases p
  · simp [multiplier]
  rcases Int.units_eq_one_or (Equiv.Perm.sign w) with h|h <;> simp [multiplier,h]

theorem read_path (p : Bool) (n : ℕ) :
    ∃ f : R (n+1) →ₗ[ℂ] ℂ, ∀ w v : Order n,
      f (flagValue p v (path w)) = multiplier p w * vec ℂ w v := by
  cases p
  · have : Nontrivial (R (n+1)) := ⟨_,_,vol_ne_zero (n+1)⟩
    obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℂ (one_ne_zero (α := R (n+1)))
    refine ⟨f, fun w v => ?_⟩
    have hl : ∀ s : Word (n+1), spin false s = 1 := by
      intro s
      induction s with
      | nil => rfl
      | cons x s ih => change letter false x * spin false s = 1; simp [letter,ih]
    simp [flagValue,sc_path,hl,hf,multiplier]
  · obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℂ (vol_ne_zero (n+1))
    let l := LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (Pi.basisFun ℂ (Fin (n+1)) 0))
    refine ⟨f.comp l, fun w v => ?_⟩
    rw [flagValue, sc_path, map_smul, LinearMap.comp_apply]
    change _ • f (_ * _) = _
    rw [spin_path, Units.smul_def, map_zsmul, hf]
    simp [multiplier, zsmul_eq_mul, mul_comm]

theorem path_support (w : Order n) (hn : 0 < n) :
    supp (path w) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨a,rfl⟩ := w.surjective x
  change ∃ e ∈ List.ofFn (fun i : Fin n => (w i.castSucc,w i.succ)),
    w a = e.1 ∨ w a = e.2
  cases a using Fin.cases with
  | zero =>
    let j : Fin n := ⟨0,hn⟩
    exact ⟨_, List.mem_ofFn.mpr ⟨j,rfl⟩, Or.inl rfl⟩
  | succ j => exact ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩, Or.inr rfl⟩

theorem read_pair (p : Bool) (hn : 0 < n) (v : Order n) :
    ∃ L : FIHomology p (n+1) n 0 →ₗ[ℚ] ℂ, ∀ w : Order n,
      L ((relationSpace p (n+1) n 0).mkQ (wordPairVector (n+1) n 0 (path w) [])) =
        multiplier p w * vec ℂ w v := by
  obtain ⟨f,hf⟩ := read_path p n
  have : Nontrivial (R (n+1)) := ⟨_,_,vol_ne_zero (n+1)⟩
  obtain ⟨g,hg⟩ := Module.Projective.exists_dual_eq_one ℂ (one_ne_zero (α := R (n+1)))
  let b : R (n+1) →ₗ[ℚ] R (n+1) →ₗ[ℚ] ℂ :=
    (f.restrictScalars ℚ).smulRight (g.restrictScalars ℚ)
  let P : Pieces (n+1) → Pieces (n+1) → Prop := fun _ _ => True
  refine ⟨quotientAt p v v P b, fun w => ?_⟩
  change freeAt p v v P b (wordPairVector (n+1) n 0 (path w) []) = _
  have he : flagValue p v [] = 1 := by simp [flagValue,sc,spin]
  have hl : (path w).length = n := List.length_ofFn
  rw [freeAt_word,if_pos ⟨hl,rfl⟩,pairAt,if_pos ⟨by rw [path_support w hn,Set.univ_union],trivial⟩,he]
  change f _ * g 1 = _
  rw [hf,hg,mul_one]

open scoped TensorProduct

abbrev Top (p : Bool) (n : ℕ) := ℂ ⊗[ℚ] FIHomology p (n+1) n 0

def pathClass (p : Bool) (w : Order n) : Top p n :=
  multiplier p w • ((1 : ℂ) ⊗ₜ[ℚ] (relationSpace p (n+1) n 0).mkQ
    (wordPairVector (n+1) n 0 (path w) []))

def cycleClass (p : Bool) (q : ℂ) (w : Order n) : Top p n :=
  ∑ i : Fin (n+1), q^i.val • pathClass p ((finCycle i).trans w)

theorem cycleClass_independent (p : Bool) (hn : 0 < n) (q : ℂ)
    (hq : IsPrimitiveRoot q (n+1)) :
    LinearIndependent ℂ (fun r : Rooted n => cycleClass p q r.val) := by
  rw [Fintype.linearIndependent_iff]
  intro f h
  apply Fintype.linearIndependent_iff.mp (cyclic_independent q hq) f
  funext v
  obtain ⟨L,hL⟩ := read_pair p hn v
  let F := L.liftBaseChange ℂ
  have e (w : Order n) : F (pathClass p w) = vec ℂ w v := by
    rw [pathClass, map_smul]
    simp only [F,LinearMap.liftBaseChange_one_tmul,hL,smul_eq_mul,← mul_assoc,
      multiplier_sq,one_mul]
  have e' (w : Order n) : F (cycleClass p q w) = cyclic q w v := by
    simp only [cycleClass,map_sum,map_smul,e,cyclic,Finset.sum_apply,Pi.smul_apply]
  have he := congrArg F h
  simp only [map_sum,map_smul,e',map_zero] at he
  simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] using he

end
end OMA.S_arxiv_2602_21578.Flag


namespace OMA.S_arxiv_2602_21578.Flag
noncomputable section
open scoped Classical
variable {m n : ℕ}

structure Closed (P : Word m → Prop) : Prop where
  loop : ∀ a w, P ((a,a)::w)
  square : ∀ e w, P (e::e::w)
  swap : ∀ (A B : Word m) e f, P (A ++ e::f::B) ↔ P (A ++ f::e::B)
  flip : ∀ (A B : Word m) a b, P (A ++ (a,b)::B) ↔ P (A ++ (b,a)::B)
  three : ∀ a b c w, a ≠ b → b ≠ c → c ≠ a →
    P ((b,c)::(c,a)::w) → P ((c,a)::(a,b)::w) → P ((a,b)::(b,c)::w)

def Good (w : Word m) := (∀ e ∈ w, e.1 < e.2) ∧ (w.map Prod.snd).Nodup
def cost (w : Word m) : ℕ := (w.map fun e => (max e.1 e.2).val).sum
def orient (e : Edge m) : Edge m := (min e.1 e.2, max e.1 e.2)

theorem cost_perm {w s : Word m} (h : w.Perm s) : cost w = cost s :=
  (h.map _).sum_eq
theorem cost_orient (w : Word m) : cost (w.map orient) = cost w := by
  unfold cost
  rw [List.map_map]
  congr 2
  funext e
  change (max (min e.1 e.2) (max e.1 e.2)).val = _
  rw [max_eq_right ((min_le_left _ _).trans (le_max_left _ _))]

theorem repeat_snd {w : Word m} (h : ¬(w.map Prod.snd).Nodup) :
    ∃ a b c z, w.Perm ((a,b)::(c,b)::z) := by
  induction w with
  | nil => simp at h
  | cons e w ih =>
    by_cases he : e.2 ∈ w.map Prod.snd
    · obtain ⟨f,hf,ef⟩ := List.mem_map.mp he
      obtain ⟨A,B,rfl⟩ := List.append_of_mem hf
      refine ⟨e.1,e.2,f.1,A++B,?_⟩
      have ff : (f.1,e.2) = f := by rw [← ef]
      rw [ff]
      exact List.perm_middle.cons _
    · obtain ⟨a,b,c,z,hz⟩ := ih (by simpa [he] using h)
      refine ⟨a,b,c,e::z,(hz.cons e).trans ?_⟩
      exact (List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)

namespace Closed
variable {P : Word m → Prop} (h : Closed P)
include h

theorem perm_aux {w z : Word m} (hp : w.Perm z) (u : Word m) :
    P (u ++ w) ↔ P (u ++ z) := by
  induction hp generalizing u with
  | nil => rfl
  | cons e _ ih => simpa using ih (u ++ [e])
  | swap x y l => exact h.swap u l y x
  | trans _ _ i j => exact (i u).trans (j u)
theorem perm {w z : Word m} (hp : w.Perm z) : P w ↔ P z := h.perm_aux hp []

theorem orient_aux (w u : Word m) : P (u ++ w) ↔ P (u ++ w.map orient) := by
  induction w generalizing u with
  | nil => rfl
  | cons e w ih =>
    have e1 : P (u ++ e::w) ↔ P (u ++ e::w.map orient) := by simpa using ih (u++[e])
    rw [List.map_cons,e1]
    rcases le_total e.1 e.2 with l|l
    · simp only [orient,min_eq_left l,max_eq_right l]
    · simp only [orient,min_eq_right l,max_eq_left l]
      exact h.flip u _ _ _

theorem straighten (base : ∀ w, Good w → P w) (w : Word m) : P w := by
  suffices s : ∀ d, ∀ z : Word m, cost z = d → P z from s _ w rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro z hz
    apply (show P z ↔ P (z.map orient) from h.orient_aux z []).mpr
    let t := z.map orient
    change P t
    have ht : cost t = d := (cost_orient z).trans hz
    by_cases hl : ∃ a, (a,a) ∈ t
    · obtain ⟨a,ha⟩ := hl
      obtain ⟨A,B,he⟩ := List.append_of_mem ha
      rw [he]
      exact (h.perm List.perm_middle).mpr (h.loop a _)
    have dir : ∀ e ∈ t, e.1 < e.2 := by
      intro e he
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp he
      apply lt_of_le_of_ne min_le_max
      intro eq
      apply hl
      refine ⟨(orient x).1,?_⟩
      change (min x.1 x.2, min x.1 x.2) ∈ t
      exact (show (min x.1 x.2, min x.1 x.2) = orient x from Prod.ext rfl eq) ▸ he
    by_cases hd : (t.map Prod.snd).Nodup
    · exact base t ⟨dir,hd⟩
    obtain ⟨a,b,c,r,hp⟩ := repeat_snd hd
    have l : a < b := dir (a,b) (hp.mem_iff.mpr (by simp))
    have k : c < b := dir (c,b) (hp.mem_iff.mpr (by simp))
    apply (h.perm hp).mpr
    by_cases e : a=c
    · subst c
      exact h.square _ _
    apply (h.flip [(a,b)] r c b).mpr
    apply h.three a b c r l.ne k.ne' (Ne.symm e)
    all_goals
      refine ih _ ?_ _ rfl
      rw [← ht,cost_perm hp]
      have u : (max c a).val < b.val := max_lt k l
      simp only [cost,List.map_cons,List.sum_cons,max_eq_right l.le,max_eq_right k.le,
        max_eq_left k.le]
      omega
end Closed

abbrev Parents (n : ℕ) := (i : Fin n) → Fin (i.val+1)
def parent {n : ℕ} (t : Parents n) (i : Fin n) : Edge (n+1) :=
  (⟨(t i).val, (t i).isLt.trans_le (Nat.succ_le_succ i.isLt.le)⟩,i.succ)

theorem card_parents (n : ℕ) : Fintype.card (Parents n) = n.factorial := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  simpa using (Fin.prod_univ_eq_prod_range (fun i => i+1) n).trans
    (Finset.prod_range_add_one_eq_factorial n)

theorem Good.subset {w : Word (n+1)} (h : Good w) :
    (w.map Prod.snd).toFinset ⊆ Finset.univ.erase (0 : Fin (n+1)) := by
  intro x hx
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  exact Finset.mem_erase.mpr ⟨ne_of_gt ((Fin.zero_le _).trans_lt (h.1 e he)), Finset.mem_univ _⟩

theorem Good.bound {w : Word (n+1)} (h : Good w) : w.length ≤ n := by
  have e := Finset.card_le_card h.subset
  rw [List.toFinset_card_of_nodup h.2,List.length_map,Finset.card_erase_of_mem (Finset.mem_univ _)] at e
  simpa using e

theorem Good.full {w : Word (n+1)} (h : Good w) (hl : w.length = n) :
    ∃ t : Parents n, w.Perm (List.ofFn (parent t)) := by
  have e := Finset.eq_of_subset_of_card_le h.subset (by
    rw [List.toFinset_card_of_nodup h.2,List.length_map,Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp [hl])
  have h1 (i : Fin n) : ∃ a : Fin (n+1), (a,i.succ) ∈ w := by
    have hh : i.succ ∈ (w.map Prod.snd).toFinset := by rw [e]; simp
    obtain ⟨⟨a,b⟩,he,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hh)
    exact ⟨a, show (a,i.succ) ∈ w from (show b=i.succ from eq) ▸ he⟩
  choose a ha using h1
  let t : Parents n := fun i => ⟨(a i).val,h.1 _ (ha i)⟩
  have ht (i : Fin n) : parent t i ∈ w := ha i
  have hn : (List.ofFn (parent t)).Nodup := List.nodup_ofFn.mpr
    fun i j eq => Fin.succ_inj.mp (congrArg Prod.snd eq)
  have sub : List.ofFn (parent t) ⊆ w := by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact ht i
  exact ⟨t, ((hn.subperm sub).perm_of_length_le (by simp [hl])).symm⟩

variable {V : Type} [AddCommGroup V] [Module ℚ V]

def Respects (p : Bool) (f : Word m → V) : Prop :=
  ∀ A B t, RingRelation p m t →
    (t.map fun r => r.1 • f (A ++ r.2 ++ B)).sum = 0

theorem Respects.closed {p : Bool} {f : Word m → V} (h : Respects p f)
    (S : Submodule ℚ V) : Closed (fun w => f w ∈ S) := by
  have pn {x y : V} (e : x+y=0) : x ∈ S ↔ y ∈ S := by
    rw [eq_neg_of_add_eq_zero_left e, S.neg_mem_iff]
  have mn {x y : V} (e : x+ -y=0) : x ∈ S ↔ y ∈ S := by
    rw [eq_neg_of_add_eq_zero_left e, neg_neg]
  constructor
  · intro a w
    have e := h [] w [(1,[(a,a)])] (Or.inl ⟨a,rfl⟩)
    simp at e
    rw [e]
    exact S.zero_mem
  · intro e w
    have z := h [] w [(1,[e,e])] (Or.inr (Or.inl ⟨e,rfl⟩))
    simp at z
    rw [z]
    exact S.zero_mem
  · intro A B e g
    have z := h A B [(1,[e,g]),(if p then 1 else -1,[g,e])]
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨e,g,rfl⟩))))
    cases p <;> simp at z
    · exact mn z
    · exact pn z
  · intro A B a b
    have z := h A B [(1,[(a,b)]),(if p then -1 else 1,[(b,a)])]
      (Or.inr (Or.inr (Or.inl ⟨a,b,rfl⟩)))
    cases p <;> simp at z
    · exact pn z
    · exact mn z
  · intro a b c w hab hbc hca e g
    have z := h [] w [(1,[(a,b),(b,c)]),(1,[(b,c),(c,a)]),(1,[(c,a),(a,b)])]
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨a,b,c,hab,hbc,hca,rfl⟩))))
    simp at z
    exact (pn z).mpr (S.add_mem e g)

def gen (p : Bool) (i j : ℕ) (u v : Word m) : FIHomology p m i j :=
  (relationSpace p m i j).mkQ (wordPairVector m i j u v)

theorem gen_left (p : Bool) (i j : ℕ) (v : Word m) :
    Respects p (fun u => gen p i j u v) := by
  intro A B t ht
  have mem : (t.map fun r => r.1 • wordPairVector m i j (A ++ r.2 ++ B) v).sum ∈
      relationSpace p m i j :=
    Submodule.subset_span (Or.inr (Or.inl ⟨A,B,v,t,ht,rfl⟩))
  have h := (Submodule.Quotient.mk_eq_zero _).mpr mem
  change (relationSpace p m i j).mkQ _ = 0 at h
  simpa only [map_list_sum,List.map_map,Function.comp_def,map_smul,gen] using h

theorem gen_right (p : Bool) (i j : ℕ) (u : Word m) :
    Respects p (gen p i j u) := by
  intro A B t ht
  have mem : (t.map fun r => r.1 • wordPairVector m i j u (A ++ r.2 ++ B)).sum ∈
      relationSpace p m i j :=
    Submodule.subset_span (Or.inr (Or.inr ⟨u,A,B,t,ht,rfl⟩))
  have h := (Submodule.Quotient.mk_eq_zero _).mpr mem
  change (relationSpace p m i j).mkQ _ = 0 at h
  simpa only [map_list_sum,List.map_map,Function.comp_def,map_smul,gen] using h

theorem gen_spans {p : Bool} {i j : ℕ} (S : Submodule ℚ (FIHomology p m i j))
    (h : ∀ u v : Word m, gen p i j u v ∈ S) : S = ⊤ := by
  apply top_unique
  intro x hx
  clear hx
  obtain ⟨y,rfl⟩ := (relationSpace p m i j).mkQ_surjective x
  induction y using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact S.zero_mem
  | add a b ha hb => rw [map_add]; exact S.add_mem ha hb
  | single w q =>
    have e := h w.val.1 w.val.2
    have hw : wordPairVector m i j w.val.1 w.val.2 = Finsupp.single w 1 :=
      dif_pos w.property
    unfold gen at e
    rw [hw] at e
    have he := S.smul_mem q e
    rw [← map_smul, Finsupp.smul_single,smul_eq_mul,mul_one] at he
    exact he


def treeVec (p : Bool) (t : Parents n) : FIHomology p (n+1) n 0 :=
  gen p n 0 (List.ofFn (parent t)) []

theorem tree_span (p : Bool) (n : ℕ) :
    Submodule.span ℚ (Set.range (@treeVec n p)) = ⊤ := by
  let S := Submodule.span ℚ (Set.range (@treeVec n p))
  apply gen_spans
  intro u v
  by_cases hv : v = []
  · subst v
    have c := (gen_left (m:=n+1) p n 0 []).closed S
    refine c.straighten ?_ u
    intro w hw
    by_cases he : w.length = n
    · obtain ⟨t,ht⟩ := hw.full he
      exact (c.perm ht).mpr (Submodule.subset_span ⟨t,rfl⟩)
    · simp [gen,wordPairVector,he]
  · have hn : v.length ≠ 0 := by simpa using hv
    simp [gen,wordPairVector,hn]

theorem tree_dim (p : Bool) (n : ℕ) :
    Module.finrank ℚ (FIHomology p (n+1) n 0) ≤ n.factorial := by
  have h := finrank_range_le_card (R := ℚ) (@treeVec n p)
  rw [Set.finrank,tree_span,finrank_top,card_parents] at h
  exact h

theorem tree_finite (p : Bool) (n : ℕ) : FiniteDimensional ℚ (FIHomology p (n+1) n 0) := by
  exact Module.Finite.of_fg_top (Submodule.fg_def.mpr ⟨_,Set.finite_range (@treeVec n p),tree_span p n⟩)
end
end OMA.S_arxiv_2602_21578.Flag

namespace OMA.S_arxiv_2602_21578.Flag
noncomputable section
open scoped Classical TensorProduct
variable {m n i j : ℕ}

def rename (g : Equiv.Perm (Fin m)) (w : Word m) : Word m :=
  w.map fun e => (g e.1, g e.2)

theorem rename_rel {p : Bool} (g : Equiv.Perm (Fin m)) {t : List (ℚ × Word m)}
    (h : RingRelation p m t) :
    RingRelation p m (t.map (fun r => (r.1,rename g r.2))) := by
  rcases h with ⟨a,rfl⟩ | ⟨e,rfl⟩ | ⟨a,b,rfl⟩ | ⟨e,f,rfl⟩ | ⟨a,b,c,hab,hbc,hca,rfl⟩
  · exact Or.inl ⟨g a,rfl⟩
  · exact Or.inr (Or.inl ⟨(g e.1,g e.2),rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨g a,g b,rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(g e.1,g e.2),(g f.1,g f.2),rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      ⟨g a,g b,g c,g.injective.ne hab,g.injective.ne hbc,g.injective.ne hca,rfl⟩)))

theorem rename_vec (g : Equiv.Perm (Fin m)) (x y : Word m) :
    permuteFree g (wordPairVector m i j x y) =
      wordPairVector m i j (rename g x) (rename g y) := by
  by_cases h : x.length = i ∧ y.length = j
  · have hh : (rename g x).length = i ∧ (rename g y).length = j := by simpa [rename]
    rw [wordPairVector, dif_pos h, wordPairVector, dif_pos hh]
    simp [permuteFree,permuteWordPair,rename]
  · simp [wordPairVector,rename,h]

theorem rename_space (p : Bool) (g : Equiv.Perm (Fin m)) :
    relationSpace p m i j ≤ (relationSpace p m i j).comap (permuteFree g) := by
  apply Submodule.span_le.mpr
  intro x hx
  rw [SetLike.mem_coe,Submodule.mem_comap]
  rcases hx with ⟨l,r,⟨a,ha⟩,rfl⟩ | ⟨A,B,r,t,ht,rfl⟩ | ⟨l,A,B,t,ht,rfl⟩
  · rw [rename_vec]
    apply Submodule.subset_span
    refine Or.inl ⟨_,_,⟨g a,?_⟩,rfl⟩
    unfold rename
    rw [← List.map_append]
    rintro ⟨e,he,he'⟩
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    exact ha ⟨f,hf,he'.imp (fun z => g.injective z) (fun z => g.injective z)⟩
  · apply Submodule.subset_span
    refine Or.inr (Or.inl ⟨rename g A,rename g B,rename g r,_,rename_rel g ht,?_⟩)
    simp only [map_list_sum,List.map_map,Function.comp_def,map_smul,rename_vec,rename,List.map_append]
  · apply Submodule.subset_span
    refine Or.inr (Or.inr ⟨rename g l,rename g A,rename g B,_,rename_rel g ht,?_⟩)
    simp only [map_list_sum,List.map_map,Function.comp_def,map_smul,rename_vec,rename,List.map_append]

def act (p : Bool) (m i j : ℕ) :
    Representation ℚ (Equiv.Perm (Fin m)) (FIHomology p m i j) where
  toFun g := Submodule.mapQ _ _ (permuteFree g) (rename_space p g)
  map_one' := by
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := (relationSpace p m i j).mkQ_surjective x
    change (relationSpace p m i j).mkQ (permuteFree 1 v) = (relationSpace p m i j).mkQ v
    have h : @permuteFree m i j 1 = LinearMap.id := by
      ext w
      have e : permuteWordPair 1 w = w := by
        apply Subtype.ext
        simp [permuteWordPair]
      simp [permuteFree,e]
    rw [h]
    rfl
  map_mul' g k := by
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := (relationSpace p m i j).mkQ_surjective x
    change (relationSpace p m i j).mkQ (permuteFree (g*k) v) =
      (relationSpace p m i j).mkQ (permuteFree g (permuteFree k v))
    have h : @permuteFree m i j (g*k) = (permuteFree g).comp (permuteFree k) := by
      ext w
      have e : permuteWordPair (g*k) w = permuteWordPair g (permuteWordPair k w) := by
        apply Subtype.ext
        simp [permuteWordPair, List.map_map,Function.comp_def]
      simp [permuteFree,e]
    rw [h]
    rfl

def actC (p : Bool) (m i j : ℕ) :
    Representation ℂ (Equiv.Perm (Fin m)) (ℂ ⊗[ℚ] FIHomology p m i j) :=
  (Module.End.baseChangeHom ℚ ℂ (FIHomology p m i j)).toMonoidHom.comp (act p m i j)

theorem actC_class (p : Bool) (i j : ℕ) (g : Equiv.Perm (Fin m))
    (x y : Word m) :
    actC p m i j g ((1 : ℂ) ⊗ₜ[ℚ] (relationSpace p m i j).mkQ (wordPairVector m i j x y)) =
      (1 : ℂ) ⊗ₜ[ℚ] (relationSpace p m i j).mkQ (wordPairVector m i j (rename g x) (rename g y)) := by
  change (1 : ℂ) ⊗ₜ[ℚ] (relationSpace p m i j).mkQ (permuteFree g (wordPairVector m i j x y)) = _
  rw [rename_vec]
end
end OMA.S_arxiv_2602_21578.Flag

namespace OMA.S_arxiv_2602_21578.Flag
noncomputable section
open scoped Classical TensorProduct
variable {n : ℕ}

theorem card_rooted (n : ℕ) : Fintype.card (Rooted n) = n.factorial := by
  have e := Fintype.card_congr (rootEquiv n)
  rw [Fintype.card_prod,Fintype.card_perm,Fintype.card_fin,Nat.factorial_succ,mul_comm] at e
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) e

end
end OMA.S_arxiv_2602_21578.Flag

namespace OMA.S_arxiv_2602_21578.Descend
noncomputable section
open scoped TensorProduct Classical

theorem replace_scalar {X Y : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y] (f g : X →ₗ[ℂ] Y) (c : ℂ)
    (hf : Function.Injective ⇑(f+c • g)) :
    ∃ t : ℚ, Function.Injective ⇑(f+(t : ℂ) • g) := by
  obtain ⟨l,hl⟩ := (f+c • g).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  let a (t : ℚ) := (c-(t : ℂ))⁻¹
  have ia : Function.Injective a := by
    intro s t hs
    simpa [a] using hs
  have fin := Module.End.finite_hasEigenvalue (l.comp g)
  obtain ⟨t,ht⟩ := (fin.preimage ia.injOn).exists_notMem
  refine ⟨t, (injective_iff_map_eq_zero _).mpr ?_⟩
  intro x hx
  by_contra hn
  have e : (c - (t : ℂ)) • (l.comp g) x = x := by
    have e1 : l ((f+c • g) x) = x := DFunLike.congr_fun hl x
    have e2 : l ((f+(t : ℂ) • g) x) = 0 := by rw [hx,map_zero]
    simp only [LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul] at e1 e2
    rw [LinearMap.comp_apply, sub_smul]
    exact (show _ = (l (f x) + c • l (g x)) - (l (f x) + (t : ℂ) • l (g x)) by abel).trans
      (by rw [e1,e2,sub_zero])
  have he : c-(t : ℂ) ≠ 0 := by
    intro h
    rw [h,zero_smul] at e
    exact hn e.symm
  apply ht
  change Module.End.HasEigenvalue (l.comp g) (a t)
  apply Module.End.hasEigenvalue_of_hasEigenvector (x:=x)
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
  refine ⟨?_,hn⟩
  exact (inv_smul_eq_iff₀ he).mpr e.symm |>.symm

variable {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  {I : Type}

def coeffMap (W : Type) [AddCommGroup W] [Module ℚ W] (l : ℂ →ₗ[ℚ] ℚ) :
    ℂ ⊗[ℚ] W →ₗ[ℚ] W := (TensorProduct.lid ℚ W).toLinearMap.comp (l.rTensor W)

theorem coeffMap_tmul (l : ℂ →ₗ[ℚ] ℚ) (a : ℂ) (w : W) :
    coeffMap W l (a ⊗ₜ[ℚ] w) = l a • w := by simp [coeffMap]

theorem coeffMap_natural (l : ℂ →ₗ[ℚ] ℚ) (B : Module.End ℚ W) (w : ℂ ⊗[ℚ] W) :
    coeffMap W l (B.baseChange ℂ w) = B (coeffMap W l w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul a w => simp [coeffMap_tmul]
  | add x y hx hy => simp only [map_add,hx,hy]

theorem support (b : Module.Basis I ℚ ℂ) (u : ℂ ⊗[ℚ] W) :
    ∃ s : Finset I, ∀ t : Finset I, s ⊆ t →
      ∑ i ∈ t, (b i) ⊗ₜ[ℚ] coeffMap W (b.coord i) u = u := by
  induction u using TensorProduct.induction_on with
  | zero => exact ⟨∅,fun _ _ => by simp⟩
  | add x y hx hy =>
    obtain ⟨s,hs⟩ := hx
    obtain ⟨t,ht⟩ := hy
    refine ⟨s ∪ t, fun r hr => ?_⟩
    simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib,
      hs r (Finset.union_subset_iff.mp hr).1, ht r (Finset.union_subset_iff.mp hr).2]
  | tmul c w =>
    refine ⟨(b.repr c).support,fun t ht => ?_⟩
    have he : ∑ i ∈ t, b.coord i c • b i = c := by
      refine Eq.trans ?_ (b.linearCombination_repr c)
      rw [Finsupp.linearCombination_apply,Finsupp.sum]
      simp only [Module.Basis.coord_apply]
      symm
      apply Finset.sum_subset ht
      intro i _ hi
      rw [Finsupp.notMem_support_iff.mp hi,zero_smul]
    simp only [coeffMap_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, he]


variable [FiniteDimensional ℚ V]

abbrev BC (X : Type) [AddCommGroup X] [Module ℚ X] := ℂ ⊗[ℚ] X

def extract (f : BC V →ₗ[ℂ] BC W) (l : ℂ →ₗ[ℚ] ℚ) : V →ₗ[ℚ] W :=
  (coeffMap W l).comp ((f.restrictScalars ℚ).comp (TensorProduct.mk ℚ ℂ V 1))

theorem expand (b : Module.Basis I ℚ ℂ) (f : BC V →ₗ[ℂ] BC W) :
    ∃ s : Finset I, f = ∑ i ∈ s, b i • (extract f (b.coord i)).baseChange ℂ := by
  let e := Module.finBasis ℚ V
  choose T hT using fun j => support b (f ((1 : ℂ) ⊗ₜ[ℚ] e j))
  let S := Finset.univ.biUnion T
  refine ⟨S,?_⟩
  let g := ∑ i ∈ S, b i • (extract f (b.coord i)).baseChange ℂ
  let J := TensorProduct.mk ℚ ℂ V 1
  have he : (f.restrictScalars ℚ).comp J = (g.restrictScalars ℚ).comp J := by
    apply e.ext
    intro j
    change f ((1 : ℂ) ⊗ₜ[ℚ] e j) = g ((1 : ℂ) ⊗ₜ[ℚ] e j)
    have h := hT j S (Finset.subset_biUnion_of_mem T (Finset.mem_univ j))
    simp only [g,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.baseChange_tmul,
      TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    exact h.symm
  apply TensorProduct.AlgebraTensorModule.ext
  intro a x
  have hx : f ((1 : ℂ) ⊗ₜ[ℚ] x) = g ((1 : ℂ) ⊗ₜ[ℚ] x) := DFunLike.congr_fun he x
  have e' : a ⊗ₜ[ℚ] x = a • ((1 : ℂ) ⊗ₜ[ℚ] x) := by
    rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  change f _ = g _
  rw [e',map_smul,map_smul,hx]

omit [FiniteDimensional ℚ V] in
theorem injective_of_base {f : V →ₗ[ℚ] W} (h : Function.Injective ⇑(f.baseChange ℂ)) :
    Function.Injective f := by
  intro x y he
  have e : (1 : ℂ) ⊗ₜ[ℚ] x = (1 : ℂ) ⊗ₜ[ℚ] y := h (by simp [he])
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero (α := ℂ))
  simpa [coeffMap_tmul,hl] using congrArg (coeffMap V l) e

theorem replace_all (S : Submodule ℚ (V →ₗ[ℚ] W)) (g : I → (V →ₗ[ℚ] W))
    (hg : ∀ i, g i ∈ S) (b : I → ℂ) (s : Finset I) (u : V →ₗ[ℚ] W)
    (hu : u ∈ S)
    (hinj : Function.Injective ⇑(u.baseChange ℂ + ∑ i ∈ s, b i • (g i).baseChange ℂ)) :
    ∃ v ∈ S, Function.Injective v := by
  induction s using Finset.induction_on generalizing u with
  | empty =>
    rw [Finset.sum_empty,add_zero] at hinj
    exact ⟨u,hu,injective_of_base hinj⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, add_comm (b i • _), ← add_assoc] at hinj
    obtain ⟨t,ht⟩ := replace_scalar _ _ _ hinj
    refine ih (u+t • g i) (S.add_mem hu (S.smul_mem t (hg i))) ?_
    rw [LinearMap.baseChange_add, LinearMap.baseChange_smul, add_right_comm]
    simpa only [Rat.cast_smul_eq_qsmul] using ht

omit [FiniteDimensional ℚ V] in
def intertwining {G : Type} (A : G → Module.End ℚ V) (B : G → Module.End ℚ W) :
    Submodule ℚ (V →ₗ[ℚ] W) where
  carrier := {v | ∀ a x, v (A a x) = B a (v x)}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg a x
    simp only [LinearMap.add_apply,map_add,hf a x,hg a x]
  smul_mem' := by
    intro t f hf a x
    simp only [LinearMap.smul_apply,map_smul,hf a x]

theorem descent {G : Type} (A : G → Module.End ℚ V) (B : G → Module.End ℚ W)
    (f : BC V →ₗ[ℂ] BC W) (hf : Function.Injective f)
    (eq : ∀ a x, f ((A a).baseChange ℂ x) = (B a).baseChange ℂ (f x)) :
    ∃ v : V →ₗ[ℚ] W, Function.Injective v ∧ ∀ a x, v (A a x) = B a (v x) := by
  let b := Module.Basis.ofVectorSpace ℚ ℂ
  let S := intertwining A B
  have hg (l : ℂ →ₗ[ℚ] ℚ) : extract f l ∈ S := by
    intro a x
    change coeffMap W l (f ((1 : ℂ) ⊗ₜ[ℚ] A a x)) =
      B a (coeffMap W l (f ((1 : ℂ) ⊗ₜ[ℚ] x)))
    rw [← LinearMap.baseChange_tmul, eq, coeffMap_natural]
  obtain ⟨s,hs⟩ := expand b f
  have hi : Function.Injective ⇑((0 : V →ₗ[ℚ] W).baseChange ℂ +
      ∑ i ∈ s, b i • (extract f (b.coord i)).baseChange ℂ) := by
    rw [← hs,LinearMap.baseChange_zero,zero_add]
    exact hf
  obtain ⟨v,hv,h⟩ := replace_all S (fun i => extract f (b.coord i)) (fun i => hg _)
    b s 0 S.zero_mem hi
  exact ⟨v,h,hv⟩
end
end OMA.S_arxiv_2602_21578.Descend

namespace OMA.S_arxiv_2602_21578
noncomputable section
open scoped TensorProduct Classical
open _root_.OMA.S_arxiv_2602_21578.Flag

theorem finite_words (n i j : ℕ) : Finite (WordPair n i j) := by
  let construct : (Fin i → Edge n) × (Fin j → Edge n) → WordPair n i j :=
    fun x => ⟨(List.ofFn x.1,List.ofFn x.2),List.length_ofFn,List.length_ofFn⟩
  apply Finite.of_surjective construct
  rintro ⟨⟨a,b⟩,ha,hb⟩
  change a.length = i at ha
  change b.length = j at hb
  subst i j
  exact ⟨(a.get,b.get),Subtype.ext (Prod.ext (List.ofFn_get a) (List.ofFn_get b))⟩

theorem finite_homology (p : Bool) (n i j : ℕ) :
    FiniteDimensional ℚ (FIHomology p n i j) := by
  have := finite_words n i j
  unfold FIHomology FreeSpace
  infer_instance

abbrev Graded (p : Bool) (n i j : ℕ) := ℂ ⊗[ℚ] FIHomology p n i j

theorem of_complex {p : Bool} {n i j k l : ℕ}
    (f : Graded p n i l →ₗ[ℂ] Graded p n j k) (hi : Function.Injective f)
    (he : ∀ g x, f (actC p n i l g x) = actC p n j k g (f x)) :
    HasEquivariantInjection p n i j k l := by
  have := finite_homology p n i l
  obtain ⟨v,hv,eq⟩ := Descend.descent (act p n i l) (act p n j k) f hi he
  refine ⟨v,hv,?_⟩
  intro g a b e
  change v (act p n i l g ((relationSpace p n i l).mkQ a)) =
    act p n j k g ((relationSpace p n j k).mkQ b)
  rw [eq,e]

end
end OMA.S_arxiv_2602_21578

namespace OMA.S_arxiv_2602_21578.Words
open _root_.OMA.S_arxiv_2602_21578.Flag
open scoped Classical
noncomputable section
variable {n : ℕ}

abbrev Raw (n : ℕ) := Word n →₀ ℂ
def atom (w : Word n) : Raw n := Finsupp.single w 1

def rel (p : Bool) (n : ℕ) : Submodule ℂ (Raw n) :=
  Submodule.span ℂ {x | ∃ A B : Word n, ∃ t, RingRelation p n t ∧
    x = (t.map fun r => r.1 • atom (A ++ r.2 ++ B)).sum}

abbrev Q (p : Bool) (n : ℕ) := Raw n ⧸ rel p n
def q (p : Bool) (w : Word n) : Q p n := (rel p n).mkQ (atom w)

theorem q_ok (p : Bool) (n : ℕ) : Respects p (q p (n:=n)) := by
  intro A B t h
  have m : (t.map fun r => r.1 • atom (A ++ r.2 ++ B)).sum ∈ rel p n :=
    Submodule.subset_span ⟨A,B,t,h,rfl⟩
  have e := (Submodule.Quotient.mk_eq_zero _).mpr m
  change (rel p n).mkQ _ = 0 at e
  simpa only [map_list_sum,List.map_map,Function.comp_def,map_rat_smul,q] using e

theorem induction {p : Bool} {T : Q p n → Prop} (x : Q p n)
    (z : T 0) (a : ∀ v w, T v → T w → T (v+w))
    (s : ∀ (k : ℂ) w, T w → T (k • w)) (b : ∀ w, T (q p w)) : T x := by
  obtain ⟨x,rfl⟩ := (rel p n).mkQ_surjective x
  induction x using Finsupp.induction_linear with
  | zero => rwa [map_zero]
  | add v w hv hw => rw [map_add]; exact a _ _ hv hw
  | single w k =>
    have e := s k _ (b w)
    simpa only [q,atom,←map_smul,Finsupp.smul_single,smul_eq_mul,mul_one] using e

variable {p : Bool} {V : Type} [AddCommGroup V] [Module ℂ V] [Module ℚ V]

omit [Module ℚ V] in
theorem raw_apply (f : Word n → V) (w : Word n) :
    Finsupp.linearCombination ℂ f (atom w)=f w := by simp [atom]

def liftQ {f : Word n → V} (h : Respects p f) : Q p n →ₗ[ℂ] V :=
  (rel p n).liftQ (Finsupp.linearCombination ℂ f) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨A,B,t,ht,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,map_list_sum,List.map_map]
    simpa only [Function.comp_def,map_rat_smul,raw_apply] using h A B t ht)

theorem liftQ_apply {f : Word n → V} (h : Respects p f) (w : Word n) :
    liftQ h (q p w)=f w := raw_apply f w

def left (p : Bool) (w : Word n) : Module.End ℂ (Q p n) :=
  liftQ (f:=fun u => q p (w++u)) (by
    intro A B t h
    simpa only [List.append_assoc] using q_ok p n (w++A) B t h)

theorem left_apply (p : Bool) (w u : Word n) : left p w (q p u) = q p (w++u) :=
  raw_apply (fun u => q p (w++u)) u

theorem extQ {f g : Module.End ℂ (Q p n)} (h : ∀ w, f (q p w)=g (q p w)) : f=g := by
  apply LinearMap.ext
  intro x
  induction x using induction with
  | z => simp
  | a v w hv hw => rw [map_add,map_add,hv,hw]
  | s k v e => rw [map_smul,map_smul,e]
  | b w => exact h w

theorem left_nil (p : Bool) : left p ([] : Word n) = 1 := by
  apply extQ; intro w; rw [left_apply,List.nil_append]; rfl
theorem left_mul (p : Bool) (w u : Word n) : left p (w++u) = left p w * left p u := by
  apply extQ; intro z; rw [Module.End.mul_apply,left_apply,left_apply,left_apply,List.append_assoc]

def ringOf (p : Bool) (n : ℕ) : Subalgebra ℂ (Module.End ℂ (Q p n)) :=
  Submodule.toSubalgebra (Submodule.span ℂ (Set.range (left p (n:=n))))
    (by rw [←left_nil]; exact Submodule.subset_span ⟨_,rfl⟩)
    (by
      intro x y hx hy
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨w,rfl⟩ := hx
        induction hy using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨z,rfl⟩ := hy
          rw [←left_mul]
          exact Submodule.subset_span ⟨_,rfl⟩
        | zero => simp
        | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
        | smul k x _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h
      | zero => simp
      | add x z _ _ hx hz => rw [add_mul]; exact Submodule.add_mem _ hx hz
      | smul k x _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h)
end
end OMA.S_arxiv_2602_21578.Words

namespace OMA.S_arxiv_2602_21578.Words
open _root_.OMA.S_arxiv_2602_21578.Flag
open scoped Classical
noncomputable section
variable {n : ℕ} {p : Bool}
def Alg (p : Bool) (n : ℕ) := ↥(ringOf p n)
instance : Ring (Alg p n) := inferInstanceAs (Ring ↥(ringOf p n))
instance : Algebra ℂ (Alg p n) := inferInstanceAs (Algebra ℂ ↥(ringOf p n))
instance : Algebra ℚ (Alg p n) := inferInstanceAs (Algebra ℚ ↥(ringOf p n))
instance : IsScalarTower ℚ ℂ (Alg p n) := inferInstanceAs (IsScalarTower ℚ ℂ ↥(ringOf p n))

def wv (p : Bool) (w : Word n) : Alg p n :=
  ⟨left p w,Submodule.subset_span (R:=ℂ) (s:=Set.range (left p (n:=n))) ⟨w,rfl⟩⟩

@[simp] theorem wv_nil : wv p ([] : Word n)=1 := Subtype.ext (left_nil p)
theorem wv_mul (p : Bool) (w z : Word n) : wv p (w++z) = wv p w * wv p z :=
  Subtype.ext (left_mul p w z)

theorem wv_ok (p : Bool) (n : ℕ) : Respects p (wv p (n:=n)) := by
  intro A B t ht
  let f : Alg p n →ₗ[ℂ] Module.End ℂ (Q p n) := (ringOf p n).val.toLinearMap
  apply (show Function.Injective f from Subtype.val_injective)
  rw [map_zero]
  apply extQ
  intro u
  let g := (LinearMap.applyₗ (R:=ℂ) (M₂:=Q p n) (q p u)).comp f
  change g _ = 0
  have e (w : Word n) : g (wv p w) = q p (w++u) := left_apply p _ _
  rw [map_list_sum,List.map_map]
  simpa only [Function.comp_def,map_rat_smul,e,List.append_assoc] using q_ok p n A (B++u) t ht

theorem span_all (p : Bool) (n : ℕ) :
    Submodule.span ℂ (Set.range (wv p (n:=n))) = ⊤ := by
  let f : Alg p n →ₗ[ℂ] Module.End ℂ (Q p n) := (ringOf p n).val.toLinearMap
  apply Submodule.map_injective_of_injective (show Function.Injective f from Subtype.val_injective)
  rw [Submodule.map_span,←Set.range_comp,Submodule.map_top]
  have e : f ∘ wv p = left p := rfl
  rw [e]
  ext x
  change x ∈ (ringOf p n) ↔ ∃ y : Alg p n, y.val=x
  exact ⟨fun h => ⟨⟨x,h⟩,rfl⟩,by rintro ⟨y,rfl⟩; exact y.property⟩

theorem inductionAlg {T : Alg p n → Prop} (x : Alg p n)
    (b : ∀ w, T (wv p w)) (z : T 0) (a : ∀ v w, T v → T w → T (v+w))
    (s : ∀ (k : ℂ) w, T w → T (k • w)) : T x := by
  have h : x ∈ Submodule.span ℂ (Set.range (wv p (n:=n))) := by rw [span_all]; trivial
  induction h using Submodule.span_induction with
  | mem y hy => obtain ⟨w,rfl⟩ := hy; exact b w
  | zero => exact z
  | add v w _ _ hv hw => exact a v w hv hw
  | smul k v _ hv => exact s k v hv

variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module ℚ V]
def draw {f : Word n → V} (h : Respects p f) : Alg p n →ₗ[ℂ] V :=
  (liftQ h).comp ((LinearMap.applyₗ (R:=ℂ) (M₂:=Q p n) (q p [])).comp
     (ringOf p n).val.toLinearMap)

@[simp] theorem draw_apply {f : Word n → V} (h : Respects p f) (w : Word n) :
    draw h (wv p w) = f w := by
  change liftQ h (left p w (q p []))=_
  rw [left_apply,List.append_nil,liftQ_apply]
end
end OMA.S_arxiv_2602_21578.Words

namespace OMA.S_arxiv_2602_21578.Words
open _root_.OMA.S_arxiv_2602_21578.Flag
open Equiv
open scoped Classical
noncomputable section
variable {n i j : ℕ} {p : Bool} {s t : Set (Fin n)}

def eps (p : Bool) : ℂ := if p then -1 else 1
theorem eps_sq (p : Bool) : eps p*eps p=1 := by cases p <;> simp [eps]
theorem eps_ne (p : Bool) : eps p ≠ 0 := by cases p <;> simp [eps]

theorem swap (p : Bool) (x y : Edge n) :
    wv p [x]*wv p [y] = eps p • (wv p [y]*wv p [x]) := by
  rw [←wv_mul,←wv_mul]
  have h := wv_ok p n [] [] [(1,[x,y]),(if p then 1 else -1,[y,x])]
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨x,y,rfl⟩))))
  cases p
  · simp [eps] at h ⊢; rw [← sub_eq_zero,sub_eq_add_neg]; exact h
  · simp [eps] at h ⊢
    rw [←sub_eq_zero,sub_neg_eq_add]; exact h

theorem swap_left (p : Bool) (x : Edge n) (v : Word n) :
    wv p [x] * wv p v = eps p ^ v.length • (wv p v * wv p [x]) := by
  induction v with
  | nil => simp
  | cons y v ih =>
    rw [show y::v=[y]++v from rfl,wv_mul,←mul_assoc,swap,smul_mul_assoc,
      mul_assoc,ih,mul_smul_comm,smul_smul,List.length_append,List.length_singleton,
      Nat.add_comm 1,pow_succ',mul_assoc]

theorem swap_words (p : Bool) (u v : Word n) :
    wv p u*wv p v = eps p^(u.length*v.length) • (wv p v*wv p u) := by
  induction u with
  | nil => simp
  | cons x u ih =>
    rw [show x::u=[x]++u from rfl,wv_mul,mul_assoc,ih,mul_smul_comm,
      ←mul_assoc (wv p [x]),swap_left,smul_mul_assoc,smul_smul,mul_assoc,
      List.length_append,List.length_singleton,add_mul,one_mul,pow_add,mul_comm (eps p ^ (u.length * v.length))]

def cell (p : Bool) (s : Set (Fin n)) (i : ℕ) : Submodule ℂ (Alg p n) :=
  Submodule.span ℂ {x | ∃ w : Word n, supp w=s ∧ w.length=i ∧ x=wv p w}

theorem enters (p : Bool) (w : Word n) : wv p w ∈ cell p (supp w) w.length :=
  Submodule.subset_span ⟨w,rfl,rfl,rfl⟩

theorem enters_nil (p : Bool) : (1 : Alg p n) ∈ cell p ∅ 0 := by
  have h : supp ([] : Word n) = ∅ := by ext; simp [supp,UsesLabel]
  simpa [h] using enters p ([] : Word n)

theorem mul_cell {x y : Alg p n} (hx : x ∈ cell p s i) (hy : y ∈ cell p t j) :
    x*y ∈ cell p (s ∪ t) (i+j) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,rfl,rfl,rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v,rfl,rfl,rfl⟩ := hy
      rw [←wv_mul,←supp_append,←List.length_append]
      exact enters p _
    | zero => simp
    | add x y _ _ a b => rw [mul_add]; exact Submodule.add_mem _ a b
    | smul k z _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ k h
  | zero => simp
  | add x y _ _ a b => rw [add_mul]; exact Submodule.add_mem _ a b
  | smul k z _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ k h

theorem cell_comm {x y : Alg p n} (hx : x ∈ cell p s i) (hy : y ∈ cell p t j) :
    x*y=eps p^(i*j) • (y*x) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,rfl,rfl,rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v,rfl,rfl,rfl⟩ := hy
      exact swap_words p w v
    | zero => simp
    | add x y _ _ a b => rw [mul_add,add_mul,a,b,smul_add]
    | smul k z _ h => rw [mul_smul_comm,smul_mul_assoc,h,smul_comm]
  | zero => simp
  | add x y _ _ a b => rw [add_mul,mul_add,a,b,smul_add]
  | smul k z _ h => rw [smul_mul_assoc,mul_smul_comm,h,smul_comm]
end
end OMA.S_arxiv_2602_21578.Words

namespace OMA.S_arxiv_2602_21578.Words
open _root_.OMA.S_arxiv_2602_21578.Flag
open Equiv
open scoped Classical
noncomputable section
variable {m n i : ℕ} {p : Bool} {s : Set (Fin n)}

theorem same {t : List (ℚ × Word n)} (h : RingRelation p n t) :
    ∃ k s, ∀ r ∈ t, r.2.length=k ∧ supp r.2=s := by
  rcases h with ⟨a,rfl⟩ | ⟨e,rfl⟩ | ⟨a,b,rfl⟩ | ⟨e,f,rfl⟩ | ⟨a,b,c,_,_,_,rfl⟩
  · exact ⟨1,supp [(a,a)],by simp⟩
  · exact ⟨2,supp [e,e],by simp⟩
  · have l : supp [(b,a)]=supp [(a,b)] := by ext; simp [supp,UsesLabel,or_comm]
    exact ⟨1,supp [(a,b)],by simp [l]⟩
  · have l : supp [f,e]=supp [e,f] := by ext; simp [supp,UsesLabel]; tauto
    exact ⟨2,supp [e,f],by simp [l]⟩
  · have l : supp [(b,c),(c,a)]=supp [(a,b),(b,c)] := by ext; simp [supp,UsesLabel]; tauto
    have k : supp [(c,a),(a,b)]=supp [(a,b),(b,c)] := by ext; simp [supp,UsesLabel]; tauto
    exact ⟨2,supp [(a,b),(b,c)],by simp [l,k]⟩

theorem cut_ok (p : Bool) (J : ℕ → Set (Fin n) → Prop) :
    Respects p (fun w => if J w.length (supp w) then wv p w else 0) := by
  intro A B t ht
  obtain ⟨k,s,h⟩ := same ht
  by_cases e : J (A.length+k+B.length) (supp A ∪ s ∪ supp B)
  · refine Eq.trans ?_ (wv_ok p n A B t ht)
    apply congrArg List.sum
    apply List.map_congr_left
    intro x hx
    dsimp only
    rw [if_pos]
    rwa [List.length_append,List.length_append,supp_append,supp_append,(h x hx).1,(h x hx).2]
  · apply List.sum_eq_zero
    intro x hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    dsimp only
    rw [if_neg,smul_zero]
    rwa [List.length_append,List.length_append,supp_append,supp_append,(h r hr).1,(h r hr).2]

def cut (p : Bool) (J : ℕ → Set (Fin n) → Prop) := draw (n:=n) (V:=Alg p n) (p:=p) (f:=fun w => if J w.length (supp w) then wv p w else 0) (cut_ok p J)

theorem cut_cell (J : ℕ → Set (Fin n) → Prop) {x : Alg p n} (h : x ∈ cell p s i) :
    cut p J x = if J i s then x else 0 := by
  induction h using Submodule.span_induction with
  | mem y hy => obtain ⟨w,rfl,rfl,rfl⟩ := hy; exact draw_apply (cut_ok p J) w
  | zero => simp
  | add a b _ _ e f => rw [map_add,e,f]; split <;> simp
  | smul k a _ e => rw [map_smul,e]; split <;> simp
end
end OMA.S_arxiv_2602_21578.Words

namespace OMA.S_arxiv_2602_21578.Words
open _root_.OMA.S_arxiv_2602_21578.Flag
open Equiv
open scoped Classical
noncomputable section
variable {n m : ℕ}

def push (i : Fin n → Fin m) (w : Word n) : Word m := w.map (Prod.map i i)
def addChild (w : Word n) : Fin (n+1) → Word (n+1) :=
  Fin.cases (push Fin.succ w) (fun i => (i.succ,0)::push Fin.succ w)

def pb : {n : ℕ} → Lab n → Word n
  | 0,_ => []
  | _+1,t => addChild (pb (Perm.decomposeFin t).2) (Perm.decomposeFin t).1

theorem pb_ins (i : Fin (n+1)) (p : Lab n) :
    pb (Perm.decomposeFin.symm (i,p))=addChild (pb p) i := by
  rw [pb,Equiv.apply_symm_apply]

def assign {M : Type} [AddCommGroup M] (x : Fin n → M) (e : Edge n) := x e.2 - x e.1

theorem push_map {M : Type} [AddCommGroup M] (x : Fin n → M) (w : Word n) (z : M) :
    (push Fin.succ w).map (assign (Fin.cases z x)) = w.map (assign x) := by
  rw [push,List.map_map]
  rfl

theorem realize {M : Type} [AddCommGroup M] (t : Lab n) (l : List M) (h : l.length=(pb t).length) :
    ∃ x : Fin n → M, (pb t).map (assign x)=l := by
  induction n generalizing l with
  | zero =>
    rw [pb] at h ⊢
    exact ⟨fun _ => 0,(List.eq_nil_of_length_eq_zero h).symm⟩
  | succ n ih =>
    obtain ⟨⟨i,p⟩,rfl⟩ := Perm.decomposeFin.symm.surjective t
    rw [pb_ins] at h ⊢
    cases i using Fin.cases with
    | zero =>
      change l.length=(push Fin.succ (pb p)).length at h
      rw [push,List.length_map] at h
      obtain ⟨x,hx⟩ := ih p l h
      exact ⟨Fin.cases 0 x,(push_map x (pb p) 0).trans hx⟩
    | succ i =>
      change l.length=((i.succ,0)::push Fin.succ (pb p)).length at h
      rw [List.length_cons,push,List.length_map] at h
      cases l with
      | nil => simp at h
      | cons z l =>
        obtain ⟨x,hx⟩ := ih p l (Nat.succ.inj h)
        refine ⟨Fin.cases (z+x i) x,?_⟩
        change (_::push Fin.succ (pb p)).map _=_
        rw [List.map_cons,push_map,hx]
        simp [assign]
end
end OMA.S_arxiv_2602_21578.Words

namespace OMA.S_arxiv_2602_21578.Words
open _root_.OMA.S_arxiv_2602_21578.Flag
open Equiv
open scoped Classical
noncomputable section
variable {m n k : ℕ} {p : Bool}

theorem push_rel (g : Fin m ↪ Fin n) {t : List (ℚ × Word m)}
    (h : RingRelation p m t) :
    RingRelation p n (t.map (fun r => (r.1,push g r.2))) := by
  rcases h with ⟨a,rfl⟩ | ⟨e,rfl⟩ | ⟨a,b,rfl⟩ | ⟨e,f,rfl⟩ | ⟨a,b,c,hab,hbc,hca,rfl⟩
  · exact Or.inl ⟨g a,rfl⟩
  · exact Or.inr (Or.inl ⟨(g e.1,g e.2),rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨g a,g b,rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(g e.1,g e.2),(g f.1,g f.2),rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      ⟨g a,g b,g c,g.injective.ne hab,g.injective.ne hbc,g.injective.ne hca,rfl⟩)))

theorem push_ok (p : Bool) (g : Fin m ↪ Fin n) :
    Respects p (fun w => wv p (push g w)) := by
  intro A B t h
  simpa only [List.map_map,Function.comp_def,push,List.map_append] using
    wv_ok p n (push g A) (push g B) _ (push_rel g h)

def along (p : Bool) (g : Fin m ↪ Fin n) := draw (n:=m) (V:=Alg p n) (p:=p) (f:=fun w => wv p (push g w)) (push_ok p g)
@[simp] theorem along_wv (g : Fin m ↪ Fin n) (w : Word m) : along p g (wv p w)=wv p (push g w) :=
  draw_apply (push_ok p g) w

@[simp] theorem along_one (g : Fin m ↪ Fin n) : along p g 1=1 := by
  rw [←wv_nil,along_wv]; exact wv_nil

theorem along_mul (g : Fin m ↪ Fin n) (x y : Alg p m) :
    along p g (x*y)=along p g x*along p g y := by
  induction x using inductionAlg with
  | b w =>
    induction y using inductionAlg with
    | b z => rw [←wv_mul,along_wv,along_wv,along_wv,←wv_mul,push,List.map_append]; rfl
    | z => simp
    | a v u a b => rw [mul_add,map_add,map_add,mul_add,a,b]
    | s k v h => rw [mul_smul_comm,map_smul,h,map_smul,mul_smul_comm]
  | z => simp
  | a v u a b => rw [add_mul,map_add,map_add,add_mul,a,b]
  | s k v h => rw [smul_mul_assoc,map_smul,h,map_smul,smul_mul_assoc]

theorem along_comp (g : Fin m ↪ Fin n) (f : Fin k ↪ Fin m) (x : Alg p k) :
    along p g (along p f x)=along p (f.trans g) x := by
  induction x using inductionAlg with
  | b w => rw [along_wv,along_wv,along_wv,push,push,List.map_map]; rfl
  | z => simp
  | a v u a b => rw [map_add,map_add,map_add,a,b]
  | s k v h => rw [map_smul,map_smul,map_smul,h]

def rho (p : Bool) (n : ℕ) : Representation ℂ (Lab n) (Alg p n) where
  toFun g := along p g.toEmbedding
  map_one' := by
    apply LinearMap.ext
    intro x
    change along p (1 : Lab n).toEmbedding x=x
    induction x using inductionAlg with
    | b w => rw [along_wv,push,show Prod.map (1 : Lab n).toEmbedding (1 : Lab n).toEmbedding = (id : Edge n → Edge n) from rfl,List.map_id]
    | z => exact map_zero _
    | a v u a b => rw [map_add,a,b]
    | s k v h => rw [map_smul,h]
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    exact (along_comp g.toEmbedding h.toEmbedding x).symm
end
end OMA.S_arxiv_2602_21578.Words

namespace OMA.S_arxiv_2602_21578.Words
open _root_.OMA.S_arxiv_2602_21578.Flag
open Equiv
open scoped Classical
noncomputable section
variable {n i : ℕ} {p : Bool}

def degPart (p : Bool) (m i : ℕ) :=
  Submodule.span ℂ {x | ∃ w : Word m, w.length=i ∧ x=wv p w}
def pt (p : Bool) (t : Parents n) := wv p (List.ofFn (parent t))

theorem span_good (p : Bool) (n i : ℕ) (S : Submodule ℂ (Alg p n))
    (h : ∀ w : Word n, Good w → w.length=i → wv p w ∈ S) :
    degPart p n i ≤ S := by
  let J : ℕ → Set (Fin n) → Prop := fun k _ => k=i
  have c := (cut_ok p J).closed (S.restrictScalars ℚ)
  apply Submodule.span_le.mpr
  rintro _ ⟨w,hw,rfl⟩
  have a := c.straighten (fun w hw => by
    try dsimp only
    by_cases e : w.length=i
    · rw [if_pos (show J w.length (supp w) from e)]; exact h w hw e
    · rw [if_neg (show ¬ J w.length (supp w) from e)]; exact S.zero_mem) w
  try dsimp only at a
  rw [if_pos (show J w.length (supp w) from hw)] at a; exact a

theorem top_le (p : Bool) (n : ℕ) :
    degPart p (n+1) n ≤ Submodule.span ℂ (Set.range (@pt n p)) := by
  apply span_good
  intro w hw h
  obtain ⟨t,e⟩ := hw.full h
  let S := Submodule.span ℂ (Set.range (@pt n p))
  have c := (wv_ok p (n+1)).closed (S.restrictScalars ℚ)
  exact (c.perm e).mpr (show pt p t ∈ S from Submodule.subset_span ⟨_,rfl⟩)

theorem above (p : Bool) (w : Word (n+1)) (h : n < w.length) : wv p w=0 := by
  have e : degPart p (n+1) w.length ≤ ⊥ := span_good p _ _ _ (by
    intro v hv he
    have := hv.bound
    omega)
  exact (Submodule.mem_bot ℂ).mp (e (Submodule.subset_span ⟨w,rfl,rfl⟩))
end
end OMA.S_arxiv_2602_21578.Words

namespace OMA.S_arxiv_2602_21578.Words
open _root_.OMA.S_arxiv_2602_21578.Flag
open Equiv
open scoped Classical TensorProduct
noncomputable section
variable {n k m : ℕ} {p : Bool}

theorem view_ok (p : Bool) (n : ℕ) : Respects p (fun w : Word (n+1) => (1:ℂ) ⊗ₜ[ℚ] gen p n 0 w []) := by
  let L : FIHomology p (n+1) n 0 →ₗ[ℚ] Top p n := TensorProduct.mk ℚ ℂ _ 1
  change Respects p (fun w : Word (n+1) => L (gen p n 0 w []))
  exact (by
    intro A B t h
    have e := congrArg L (gen_left (m:=n+1) p n 0 [] A B t h)
    simpa only [map_list_sum,List.map_map,Function.comp_def,map_smul,map_zero] using e)

def view (p : Bool) (n : ℕ) : Alg p (n+1) →ₗ[ℂ] Top p n := draw (view_ok p n)

theorem view_apply (p : Bool) (w : Word (n+1)) :
    view p n (wv p w) = (1:ℂ) ⊗ₜ[ℚ] gen p n 0 w [] := by
  exact draw_apply (view_ok p n) w

def unitPath (p : Bool) (w : Order n) := multiplier p w • wv p (path w)
def node (p : Bool) (q : ℂ) (w : Order n) :=
  ∑ j : Fin (n+1), q^j.val • unitPath p ((finCycle j).trans w)

theorem view_node (p : Bool) (q : ℂ) (w : Order n) :
    view p n (node p q w) = cycleClass p q w := by
  simp only [node,map_sum,map_smul,unitPath,view_apply,cycleClass,pathClass,gen]

theorem node_cell (p : Bool) (q : ℂ) (hn : 0 < n) (w : Order n) :
    node p q w ∈ cell p Set.univ n := by
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  apply Submodule.smul_mem
  have l := enters p (path ((finCycle j).trans w))
  rw [path_support _ hn,show (path ((finCycle j).trans w)).length=n from List.length_ofFn] at l
  exact l

theorem node_span (p : Bool) (q : ℂ) (hn : 0 < n) (hq : IsPrimitiveRoot q (n+1))
    (w : Word (n+1)) (hw : w.length=n) :
    wv p w ∈ Submodule.span ℂ (Set.range (fun r : Rooted n => node p q r.val)) := by
  let f := fun r : Rooted n => node p q r.val
  let U := Submodule.span ℂ (Set.range f)
  let W := Submodule.span ℂ (Set.range (@pt n p))
  have hl : LinearIndependent ℂ f := by
    apply LinearIndependent.of_comp (view p n)
    simp only [Function.comp_def,f,view_node]
    exact cycleClass_independent p hn q hq
  have le : U ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨r,rfl⟩
    apply top_le
    apply Submodule.sum_mem
    intro j _
    apply Submodule.smul_mem
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨_,List.length_ofFn,rfl⟩
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have h : U=W := by
    apply Submodule.eq_of_le_of_finrank_le le
    have d := finrank_range_le_card (R:=ℂ) (@pt n p)
    rw [Set.finrank,card_parents] at d
    unfold U
    rw [finrank_span_eq_card hl,card_rooted]
    exact d
  change wv p w ∈ U
  rw [h]
  exact top_le p n (Submodule.subset_span ⟨w,hw,rfl⟩)
end
end OMA.S_arxiv_2602_21578.Words

namespace OMA.S_arxiv_2602_21578.Words
open Equiv Equiv.Perm
open scoped Classical
open scoped Fin.CommRing
noncomputable section
variable {m n : ℕ}

structure Chart (g : Perm (Fin m)) (e : Fin (n+1) ↪ Fin m) : Prop where
  support : (g.support : Set (Fin m)) = Set.range e
  next : ∀ i, g (e i)=e (i+1)

variable {g : Perm (Fin m)} {e f : Fin (n+1) ↪ Fin m}

theorem Chart.card (h : Chart g e) : g.support.card=n+1 := by
  have he : g.support=Finset.univ.map e := by
    ext i
    change i ∈ (g.support : Set (Fin m)) ↔ _
    rw [h.support]; simp
  rw [he,Finset.card_map,Finset.card_univ,Fintype.card_fin]

theorem Chart.power (h : Chart g e) (i : Fin (n+1)) (j : ℕ) :
    (g^j) (e i) = e (i+(j : Fin (n+1))) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ',Perm.mul_apply,ih,h.next,Nat.cast_succ,add_assoc]

theorem Chart.rotate (h : Chart g e) (k : Chart g f) :
    ∃ j, f=(finCycle j).toEmbedding.trans e := by
  have l : f 0 ∈ Set.range e := by rw [←h.support,k.support]; exact Set.mem_range_self _
  obtain ⟨j,hj⟩ := l
  refine ⟨j,?_⟩
  apply Function.Embedding.ext; intro i
  have q := k.power 0 i.val
  rw [←hj,h.power] at q
  change f i=e (i+j)
  simpa [add_comm j] using q.symm

theorem get_chart (hg : IsCycle g) (hn : g.support.card=n+1) : ∃ e : Fin (n+1) ↪ Fin m, Chart g e := by
  obtain ⟨x,hx⟩ := hg.nonempty_support
  have a := mem_support.mp hx
  have o : orderOf g=n+1 := hg.orderOf.trans hn
  let e : Fin (n+1) ↪ Fin m := ⟨fun i => (g^i.val) x,by
    intro i j h
    have l : g^i.val=g^j.val := hg.pow_eq_pow_iff.mpr ⟨x,a,h⟩
    rw [pow_inj_mod,o,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at l
    exact Fin.ext l⟩
  refine ⟨e,?_,?_⟩
  · ext y
    change y ∈ g.support ↔ _
    rw [mem_support]
    constructor
    · intro hy
      obtain ⟨i,rfl⟩ := hg.exists_pow_eq a hy
      refine ⟨⟨i%(n+1),Nat.mod_lt _ (Nat.succ_pos n)⟩,?_⟩
      change (g^(i%(n+1))) x = _
      rw [←o,pow_mod_orderOf]
    · rintro ⟨i,rfl⟩ b
      apply a
      apply (g^i.val).injective
      rw [←Perm.mul_apply,←pow_succ,pow_succ',Perm.mul_apply]
      exact b
  · intro i
    change g ((g^i.val) x)=(g^(i+1).val) x
    rw [←Perm.mul_apply,←pow_succ']
    have r : g^(i.val+1)=g^(i+1).val := by
      rw [pow_eq_pow_iff_modEq,o]
      exact (show i.val+1 ≡ (i+1).val [MOD n+1] from by
        rw [←ZMod.natCast_eq_natCast_iff]
        rw [Fin.val_add]
        simp)
    rw [r]
end
end OMA.S_arxiv_2602_21578.Words

namespace OMA.S_arxiv_2602_21578.Words
open Equiv Equiv.Perm
open scoped Classical
noncomputable section
variable {m n k : ℕ}

theorem via_support (e : Fin m ↪ Fin k) (g : Perm (Fin m)) :
    (g.viaEmbedding e).support = g.support.map e := by
  ext i
  rw [mem_support,Finset.mem_map]
  by_cases h : i ∈ Set.range e
  · obtain ⟨i,rfl⟩ := h
    simp [viaEmbedding_apply,e.injective.eq_iff]
  · rw [viaEmbedding_apply_of_notMem _ _ _ h]
    exact iff_of_false (by simp) (fun ⟨a,_,ha⟩ => h ⟨a,ha⟩)

theorem via_chart (e : Fin m ↪ Fin k) {g : Perm (Fin m)} {f : Fin (n+1) ↪ Fin m}
    (h : Chart g f) : Chart (g.viaEmbedding e) (f.trans e) := by
  constructor
  · rw [via_support,Finset.coe_map,h.support,←Set.range_comp]
    rfl
  · intro i
    change g.viaEmbedding e (e (f i))=e (f (i+1))
    rw [viaEmbedding_apply,h.next]

theorem via_cycle (e : Fin m ↪ Fin k) {g : Perm (Fin m)} (h : IsCycle g) :
    IsCycle (g.viaEmbedding e) :=
  by
    let : DecidablePred (fun i => i ∈ Set.range e) := fun _ => Classical.propDecidable _
    exact h.extendDomain (Equiv.ofInjective e e.injective)

theorem via_product (e : Fin m ↪ Fin k) (g h : Perm (Fin m)) :
    (g*h).viaEmbedding e=g.viaEmbedding e*h.viaEmbedding e :=
  map_mul (viaEmbeddingHom e) g h

theorem make_chart (f : Fin (n+1) ↪ Fin m) (hn : 0 < n) :
    ∃ g : Perm (Fin m), IsCycle g ∧ Chart g f := by
  let g := finRotate (n+1)
  refine ⟨g.viaEmbedding f,via_cycle _ (isCycle_finRotate_of_le (by omega)),?_,?_⟩
  · rw [via_support,support_finRotate_of_le (by omega)]
    ext; simp
  · intro i
    rw [viaEmbedding_apply]
    simp [g]
end
end OMA.S_arxiv_2602_21578.Words

namespace OMA.S_arxiv_2602_21578.Words
open scoped Classical
noncomputable section
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def PropTo (x y : V) := ∃ a : ℂ, a ≠ 0 ∧ x=a • y
namespace PropTo
variable {x y z : V}
theorem refl (x : V) : PropTo x x := ⟨1,one_ne_zero,(one_smul _ _).symm⟩
theorem symm (h : PropTo x y) : PropTo y x := by
  obtain ⟨a,ha,rfl⟩ := h
  exact ⟨a⁻¹,inv_ne_zero ha,(inv_smul_smul₀ ha _).symm⟩
theorem trans (h : PropTo x y) (k : PropTo y z) : PropTo x z := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := k
  exact ⟨a*b,mul_ne_zero ha hb,(mul_smul _ _ _).symm⟩
theorem mem (h : PropTo x y) {S : Submodule ℂ V} (k : y ∈ S) : x ∈ S := by
  obtain ⟨a,_,rfl⟩ := h
  exact S.smul_mem _ k
theorem map (h : PropTo x y) (f : V →ₗ[ℂ] W) : PropTo (f x) (f y) := by
  obtain ⟨a,ha,rfl⟩ := h
  exact ⟨a,ha,map_smul _ _ _⟩
theorem mul {R : Type} [Ring R] [Algebra ℂ R] {u v x y : R} (a : PropTo u v) (b : PropTo x y) :
    PropTo (u*x) (v*y) := by
  obtain ⟨r,hr,rfl⟩ := a
  obtain ⟨s,hs,rfl⟩ := b
  exact ⟨r*s,mul_ne_zero hr hs,by rw [smul_mul_assoc,mul_smul_comm,smul_smul]⟩
end PropTo
end
end OMA.S_arxiv_2602_21578.Words

namespace OMA.S_arxiv_2602_21578.Words
open _root_.OMA.S_arxiv_2602_21578.Flag
open Equiv
open scoped Classical
noncomputable section
variable {m n k : ℕ} {p : Bool}

def prim (n : ℕ) : ℂ := Classical.choose (HasEnoughRootsOfUnity.exists_primitiveRoot ℂ (n+1))
theorem prim_ok (n : ℕ) : IsPrimitiveRoot (prim n) (n+1) :=
  Classical.choose_spec (HasEnoughRootsOfUnity.exists_primitiveRoot ℂ (n+1))

def arc (p : Bool) (e : Fin (n+1) ↪ Fin m) :=
  along p e (node p (prim n) 1)

theorem transformed (p : Bool) (g w : Order n) :
    along p g.toEmbedding (unitPath p w) = multiplier p g • unitPath p (w.trans g) := by
  have eq : push g.toEmbedding (path w) = path (w.trans g) := by
    rw [push,path,List.map_ofFn]; rfl
  have e : multiplier p (w.trans g)=multiplier p g * multiplier p w := by
    change multiplier p (g*w)=_
    cases p <;> simp [multiplier,map_mul]
  rw [unitPath,map_smul,along_wv,eq,unitPath,e,smul_smul,←mul_assoc,multiplier_sq,one_mul]

theorem arc_trans (p : Bool) (e : Fin (n+1) ↪ Fin m) (g : Order n) :
    PropTo (arc p (g.toEmbedding.trans e)) (along p e (node p (prim n) g)) := by
  have q : along p g.toEmbedding (node p (prim n) 1) = multiplier p g • node p (prim n) g := by
    rw [node,node,map_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,transformed,smul_comm]; rfl
  have h : multiplier p g ≠ 0 := left_ne_zero_of_mul ((multiplier_sq p g).trans_ne one_ne_zero)
  exact ⟨multiplier p g,h,by rw [arc,←along_comp,q,map_smul]⟩
theorem node_turn (p : Bool) (q : ℂ) (hq : q^(n+1) = 1)
    (w : Order n) (j : Fin (n+1)) :
    q^j.val • node p q ((finCycle j).trans w) = node p q w := by
  rw [node,node,Finset.smul_sum]
  apply Fintype.sum_equiv (Equiv.addRight j)
  intro i
  change q^j.val • q^i.val • unitPath p _ = q^(i+j).val • unitPath p ((finCycle (i+j)).trans w)
  have e : (finCycle i).trans ((finCycle j).trans w) = (finCycle (i+j)).trans w := by
    apply Equiv.ext
    intro x
    simp [add_assoc]
  have powe (a : ℕ) : q^(a % (n+1)) = q^a := by
    conv_rhs => rw [← Nat.mod_add_div a (n+1), pow_add, pow_mul, hq, one_pow,mul_one]
  rw [e, smul_smul, mul_comm, ← pow_add, Fin.val_add, powe]

theorem arc_same (p : Bool) {g : Lab m} {e f : Fin (n+1) ↪ Fin m}
    (a : Chart g e) (b : Chart g f) : PropTo (arc p e) (arc p f) := by
  obtain ⟨j,rfl⟩ := a.rotate b
  have h := node_turn p (prim n) (prim_ok n).pow_eq_one 1 j
  have hz : prim n ≠ 0 := by
    intro e
    have hh := (prim_ok n).pow_eq_one
    simp [e] at hh
  have l : PropTo (node p (prim n) 1) (node p (prim n) (finCycle j)) :=
    ⟨_,pow_ne_zero j.val hz,h.symm⟩
  exact (l.map (along p e)).trans (arc_trans p e (finCycle j)).symm
end
end OMA.S_arxiv_2602_21578.Words

namespace OMA.S_arxiv_2602_21578.Count
open Equiv Equiv.Perm Finset
open scoped Classical
noncomputable section
variable {α : Type} [Fintype α]

def deg (p : Perm α) := Fintype.card α-cyc p

theorem cyc_one (α : Type) [Fintype α] : cyc (1 : Perm α) = Fintype.card α := by
  let e : Paint (1 : Perm α) ≃ (α → Bool) :=
    ⟨fun f => f.val,fun f => ⟨f,fun _ => rfl⟩,fun _ => rfl,fun _ => rfl⟩
  apply Nat.pow_right_injective (a:=2) (by decide)
  dsimp only
  rw [←paints,Nat.card_congr e,Nat.card_fun]
  simp

@[simp] theorem deg_one : deg (1 : Perm α) = 0 := by simp [deg,cyc_one]

omit [Fintype α] in
theorem invar_pow {p : Perm α} {f : α → Bool} (h : Invar p f) (i : α) (n : ℕ) :
    f ((p^n) i)=f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',Perm.mul_apply,h,ih]

variable [DecidableEq α] {p q : Perm α}

theorem deg_cycle (h : IsCycle p) : deg p=p.support.card-1 := by
  obtain ⟨i,hi⟩ := h.nonempty_support
  have l (f : Paint p) (j : α) (hj : j ∈ p.support) : f.val j=f.val i := by
    obtain ⟨n,rfl⟩ := h.exists_pow_eq (mem_support.mp hi) (mem_support.mp hj)
    exact invar_pow f.property _ _
  let e : Paint p ≃ Bool × (Off p.support → Bool) := by
    refine ⟨fun f => (f.val i,fun j => f.val j),fun t =>
      ⟨joinColor p.support (fun _ => t.1) t.2,?_⟩,?_,?_⟩
    · intro j
      by_cases hj : j ∈ p.support
      · simp [joinColor,hj,mem_support.mp hj]
      · rw [notMem_support.mp hj]
    · intro f; apply Subtype.ext; funext j
      simp only [joinColor]
      split
      next hj => exact (l _ _ hj).symm
      rfl
    · intro t
      apply Prod.ext
      · simp [joinColor,hi]
      · funext j; simp [joinColor,j.property]
  have t : cyc p = (Fintype.card α-p.support.card)+1 := by
    apply Nat.pow_right_injective (a:=2) (by decide)
    dsimp only
    rw [←paints,Nat.card_congr e,Nat.card_prod,Nat.card_fun,pow_succ,mul_comm]
    have ho : Fintype.card (Off p.support) = Fintype.card α-p.support.card := by
      rw [show Fintype.card (Off p.support) = Fintype.card α-Fintype.card (On p.support) from Fintype.card_subtype_compl _]
      rw [show Fintype.card (On p.support) = p.support.card from Fintype.card_coe _]
    rw [Nat.card_eq_fintype_card (α:=Off p.support),ho]; simp
  have := card_le_univ p.support
  unfold deg
  omega

theorem deg_mul (h : Perm.Disjoint p q) : deg (p*q)=deg p+deg q := by
  let s := p.support
  let a := p.subtypePerm (p:=fun i => i ∈ s) (by intro i; simp [s])
  have eq (i : α) (hi : i ∈ s) : q i=i := (h i).resolve_left (mem_support.mp hi)
  let b := q.subtypePerm (p:=fun i => i ∉ s) (by
    intro i
    simp only [not_iff_not]
    exact ⟨fun l => (q.injective (eq (q i) l)) ▸ l,fun l => by rwa [eq i l]⟩)
  have ep : p=glue s a 1 := by
    ext1 i
    by_cases l : i ∈ s
    · rw [glue_in (i:=⟨i,l⟩)]; rfl
    · rw [glue_out (i:=⟨i,l⟩)]; exact notMem_support.mp l
  have eq' : q=glue s 1 b := by
    ext1 i
    by_cases l : i ∈ s
    · rw [glue_in (i:=⟨i,l⟩)]; exact eq i l
    · rw [glue_out (i:=⟨i,l⟩)]; rfl
  have e : p*q = glue s a b := by
    ext1 i
    rw [Perm.mul_apply]
    by_cases l : i ∈ s
    · rw [eq i l,glue_in (i:=⟨i,l⟩)]; rfl
    · have k : q i ∉ s := (b ⟨i,l⟩).property
      rw [notMem_support.mp k,glue_out (i:=⟨i,l⟩)]; rfl
  have ha := cyc_le a
  have hb := cyc_le b
  have hc : Fintype.card (Off s)=Fintype.card α-Fintype.card (On s) := Fintype.card_subtype_compl _
  have hd : Fintype.card (On s) ≤ Fintype.card α := Fintype.card_subtype_le _
  rw [Nat.card_eq_fintype_card] at ha hb
  unfold deg
  rw [e,cyc_glue,ep,eq',cyc_glue,cyc_glue,cyc_one,cyc_one]
  change cyc a ≤ Fintype.card (On s) at ha
  change cyc b ≤ Fintype.card (Off s) at hb
  omega
end
end OMA.S_arxiv_2602_21578.Count

namespace OMA.S_arxiv_2602_21578.Words
open _root_.OMA.S_arxiv_2602_21578.Flag
open Equiv Equiv.Perm _root_.OMA.S_arxiv_2602_21578.Count
open scoped Classical
noncomputable section
variable {m n k : ℕ} {p : Bool}

theorem supp_push (e : Fin n → Fin m) (w : Word n) : supp (push e w) = e '' supp w := by
  ext x
  simp only [supp,Set.mem_ofPred_eq,UsesLabel,push,List.mem_map,Set.mem_image]
  constructor
  · rintro ⟨_,⟨a,h,rfl⟩,rfl|rfl⟩
    · exact ⟨_,⟨a,h,Or.inl rfl⟩,rfl⟩
    · exact ⟨_,⟨a,h,Or.inr rfl⟩,rfl⟩
  · rintro ⟨_,⟨a,h,rfl|rfl⟩,rfl⟩
    · exact ⟨_,⟨a,h,rfl⟩,Or.inl rfl⟩
    · exact ⟨_,⟨a,h,rfl⟩,Or.inr rfl⟩

theorem along_cell (e : Fin n ↪ Fin m) {x : Alg p n} {s : Set (Fin n)} {i : ℕ}
    (h : x ∈ cell p s i) : along p e x ∈ cell p (e '' s) i := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,rfl,rfl,rfl⟩ := hx
    rw [along_wv,←supp_push]
    simpa only [push,List.length_map] using enters p (push e w)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

variable {g : Lab m}

theorem canonical (hg : g.IsCycle) :
    ∃ e : Fin (g.support.card-1+1) ↪ Fin m, Chart g e :=
  get_chart hg (by have := hg.two_le_card_support; omega)

def line (p : Bool) (g : Lab m) : Alg p m :=
  if h : g.IsCycle then arc p (canonical h).choose else 1

theorem line_arc (p : Bool) (hg : g.IsCycle) {e : Fin (n+1) ↪ Fin m} (h : Chart g e) :
    PropTo (line p g) (arc p e) := by
  have t : n = g.support.card-1 := by rw [h.card]; omega
  subst n
  rw [line,dif_pos hg]
  exact arc_same _ (canonical hg).choose_spec h

theorem line_cell (p : Bool) (hg : g.IsCycle) :
    line p g ∈ cell p g.support (deg g) := by
  obtain ⟨e,h⟩ := canonical hg
  apply (line_arc p hg h).mem
  have l := along_cell e (node_cell p (prim (g.support.card-1)) (by have := hg.two_le_card_support; omega) 1)
  rw [Set.image_univ,←h.support] at l
  rw [deg_cycle hg]
  exact l

theorem along_line (p : Bool) (e : Fin m ↪ Fin k) (hg : g.IsCycle) :
    PropTo (along p e (line p g)) (line p (g.viaEmbedding e)) := by
  obtain ⟨f,h⟩ := canonical hg
  refine ((line_arc p hg h).map (along p e)).trans ?_
  rw [arc,along_comp]
  exact (line_arc p (via_cycle e hg) (via_chart e h)).symm
end
end OMA.S_arxiv_2602_21578.Words

namespace OMA.S_arxiv_2602_21578.Words
open _root_.OMA.S_arxiv_2602_21578.Flag
open Equiv Equiv.Perm _root_.OMA.S_arxiv_2602_21578.Count
open scoped Classical
noncomputable section
variable {m n k : ℕ} {p : Bool} {g h : Lab n}

theorem line_comm (p : Bool) (g h : Lab n) :
    PropTo (line p g*line p h) (line p h*line p g) := by
  by_cases l : g.IsCycle
  · by_cases r : h.IsCycle
    · exact ⟨_,pow_ne_zero _ (eps_ne _),cell_comm (line_cell p l) (line_cell p r)⟩
    · rw [show line p h=1 from dif_neg r,mul_one,one_mul]; exact .refl _
  · rw [show line p g=1 from dif_neg l,mul_one,one_mul]; exact .refl _

theorem reorder (p : Bool) {u v : List (Lab n)} (h : u.Perm v) :
    PropTo (u.map (line p)).prod (v.map (line p)).prod := by
  induction h with
  | nil => exact .refl _
  | cons x _ ih => simp only [List.map_cons,List.prod_cons]; exact (PropTo.refl _).mul ih
  | swap x y l =>
    simp only [List.map_cons,List.prod_cons,←mul_assoc]
    exact (line_comm p y x).mul (.refl _)
  | trans _ _ a b => exact a.trans b

def vec (p : Bool) (g : Lab n) := (g.cycleFactorsFinset.toList.map (line p)).prod
@[simp] theorem vec_one (p : Bool) : vec p (1 : Lab n) = 1 := by simp [vec]
theorem vec_cycle (p : Bool) (hg : g.IsCycle) : vec p g = line p g := by
  simp [vec,hg.cycleFactorsFinset_eq_singleton]

theorem vec_mul (p : Bool) (hd : Perm.Disjoint g h) : PropTo (vec p (g*h)) (vec p g * vec p h) := by
  have t : (g*h).cycleFactorsFinset.toList.Perm
      (g.cycleFactorsFinset.toList ++ h.cycleFactorsFinset.toList) := by
    apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) _).mpr
    · intro a; simp [hd.cycleFactorsFinset_mul_eq_union]
    · apply List.Nodup.append (Finset.nodup_toList _) (Finset.nodup_toList _)
      intro a ha hb
      exact Finset.disjoint_left.mp hd.disjoint_cycleFactorsFinset
        (Finset.mem_toList.mp ha) (Finset.mem_toList.mp hb)
  simpa only [List.map_append,List.prod_append,vec] using reorder p t

theorem vec_cell (p : Bool) (g : Lab n) : vec p g ∈ cell p g.support (deg g) := by
  induction g using cycle_induction_on with
  | base_one => simpa using (enters_nil (n:=n) p)
  | base_cycles g hg => rw [vec_cycle p hg]; exact line_cell p hg
  | induction_disjoint g h d _ a b =>
    apply (vec_mul p d).mem
    rw [d.support_mul,Finset.coe_union,deg_mul d]
    exact mul_cell a b

theorem via_disjoint (e : Fin n ↪ Fin m) (d : Perm.Disjoint g h) :
    Perm.Disjoint (g.viaEmbedding e) (h.viaEmbedding e) := by
  rw [disjoint_iff_disjoint_support,via_support,via_support,Finset.disjoint_map]
  exact disjoint_iff_disjoint_support.mp d

theorem via_one (e : Fin n ↪ Fin m) : (1 : Lab n).viaEmbedding e=1 :=
  map_one (viaEmbeddingHom e)

theorem via_deg (e : Fin n ↪ Fin m) (g : Lab n) : deg (g.viaEmbedding e)=deg g := by
  induction g using cycle_induction_on with
  | base_one => simp [via_one]
  | base_cycles g hg => rw [deg_cycle (via_cycle e hg),via_support,Finset.card_map,deg_cycle hg]
  | induction_disjoint g h d _ a b => rw [via_product,deg_mul (via_disjoint e d),deg_mul d,a,b]

theorem along_vec (p : Bool) (e : Fin n ↪ Fin m) (g : Lab n) :
    PropTo (along p e (vec p g)) (vec p (g.viaEmbedding e)) := by
  induction g using cycle_induction_on with
  | base_one => simp only [via_one,vec_one,along_one]; exact .refl _
  | base_cycles g hg =>
    rw [vec_cycle p hg,vec_cycle p (via_cycle e hg)]
    exact along_line p e hg
  | induction_disjoint g h d _ a b =>
    apply ((vec_mul p d).map (along p e)).trans
    rw [along_mul,via_product]
    exact (a.mul b).trans (vec_mul p (via_disjoint e d)).symm
end
end OMA.S_arxiv_2602_21578.Words

namespace OMA.S_arxiv_2602_21578.Words
open _root_.OMA.S_arxiv_2602_21578.Flag
open Equiv Equiv.Perm _root_.OMA.S_arxiv_2602_21578.Count
open scoped Classical
noncomputable section
variable {m n k : ℕ} {p : Bool}

theorem enumerate (s : Finset (Fin n)) (h : s.card=m) :
    ∃ e : Fin m ↪ Fin n, Set.range e = (s : Set (Fin n)) := by
  let i := Fintype.equivFinOfCardEq (show Fintype.card s=m by simpa using h)
  let e := i.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ s))
  refine ⟨e,Set.ext fun a => ⟨?_,?_⟩⟩
  · rintro ⟨b,rfl⟩; exact (i.symm b).property
  · intro ha
    exact ⟨i ⟨a,ha⟩,congrArg Subtype.val (i.symm_apply_apply _)⟩

theorem pull_word (e : Fin (m+1) ↪ Fin n) (w : Word n) (hw : supp w = Set.range e) :
    push e (push (Function.invFun e) w)=w := by
  rw [push,push,List.map_map]
  conv_rhs => rw [←List.map_id w]
  apply List.map_congr_left
  intro a ha
  have h : ∀ i ∈ supp w, e (Function.invFun e i)=i := by
    rw [hw]
    exact fun _ hi => Function.invFun_eq hi
  exact Prod.ext (h _ ⟨a,ha,Or.inl rfl⟩) (h _ ⟨a,ha,Or.inr rfl⟩)

theorem subset_span (s : Finset (Fin n)) (i : ℕ) (hs : 2 ≤ s.card) (hi : s.card ≤ i+1)
    (S : Submodule ℂ (Alg p n)) (hv : ∀ g : Lab n, g.support=s → vec p g ∈ S) :
    cell p s i ≤ S := by
  let m := s.card-1
  have hm : 0 < m := by unfold m; omega
  obtain ⟨e,he⟩ := enumerate (m:=m+1) s (by unfold m; omega)
  apply Submodule.span_le.mpr
  rintro _ ⟨w,hw,hl,rfl⟩
  let v := push (Function.invFun e) w
  have el : v.length=i := by simp [v,push,hl]
  have h : along p e (wv p v) = wv p w := by rw [along_wv,pull_word e w (hw.trans he.symm)]
  rw [←h]
  rcases lt_or_eq_of_le (show m ≤ v.length by unfold m; omega) with lt|eq
  · rw [above p v lt,map_zero]; exact S.zero_mem
  have a : Submodule.span ℂ (Set.range (fun r : Rooted m => node p (prim m) r.val))
      ≤ S.comap (along p e) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨r,rfl⟩
    obtain ⟨g,hg,hc⟩ := make_chart (r.val.toEmbedding.trans e) hm
    have eq : g.support=s := by
      apply Finset.coe_injective
      rw [hc.support,←he]
      change Set.range (e ∘ r.val) = _
      rw [Set.range_comp, r.val.surjective.range_eq,Set.image_univ]
    have b := hv g eq
    rw [vec_cycle p hg] at b
    exact (arc_trans p e r.val).symm.mem ((line_arc p hg hc).symm.mem b)
  exact a (node_span p (prim m) hm (prim_ok m) v eq.symm)
end
end OMA.S_arxiv_2602_21578.Words

namespace OMA.S_arxiv_2602_21578.Words
open _root_.OMA.S_arxiv_2602_21578.Flag
open Equiv Equiv.Perm _root_.OMA.S_arxiv_2602_21578.Count
open scoped Classical
noncomputable section
variable {m n k : ℕ} {p : Bool}

theorem split_point (g : Lab n) (x : Fin n) : ∃ a b : Lab n,
    g=a*b ∧ Perm.Disjoint a b ∧ b x=x ∧ (insert x a.support).card ≤ deg a+1 := by
  by_cases hx : g x=x
  · exact ⟨1,g,(one_mul g).symm,disjoint_one_left g,hx,by simp⟩
  let a := g.cycleOf x
  let b := g*a⁻¹
  have d : Perm.Disjoint a b :=
    (disjoint_mul_inv_of_mem_cycleFactorsFinset (cycleOf_mem_cycleFactorsFinset_iff.mpr
      (mem_support.mpr hx))).symm
  have ax : a x ≠ x := by simpa [a,cycleOf_apply_self] using hx
  refine ⟨a,b,?_,d,(d x).resolve_left ax,?_⟩
  · rw [d.commute.eq]; simp [b]
  · rw [Finset.insert_eq_of_mem (mem_support.mpr ax),deg_cycle (show a.IsCycle from isCycle_cycleOf g hx)]
    omega

theorem split_pair (g : Lab n) (x y : Fin n) : ∃ a b : Lab n,
    g=a*b ∧ Perm.Disjoint a b ∧ b x=x ∧ b y=y ∧
    (({x,y} : Finset _) ∪ a.support).card ≤ deg a+2 := by
  obtain ⟨a,c,rfl,d,hx,ha⟩ := split_point g x
  obtain ⟨t,b,rfl,e,hy,ht⟩ := split_point c y
  have l : Perm.Disjoint a t := by
    rw [disjoint_iff_disjoint_support,e.support_mul,Finset.disjoint_union_right] at d
    exact disjoint_iff_disjoint_support.mpr d.1
  have r : Perm.Disjoint a b := by
    rw [disjoint_iff_disjoint_support,e.support_mul,Finset.disjoint_union_right] at d
    exact disjoint_iff_disjoint_support.mpr d.2
  refine ⟨a*t,b,(mul_assoc _ _ _).symm,r.mul_left e,?_,hy,?_⟩
  · exact (e.mul_apply_eq_iff.mp hx).2
  · rw [l.support_mul,deg_mul l]
    have eq : ({x,y} : Finset _) ∪ (a.support ∪ t.support) =
        (insert x a.support) ∪ (insert y t.support) := by
      ext; simp; tauto
    rw [eq]
    exact (Finset.card_union_le _ _).trans (by omega)
end
end OMA.S_arxiv_2602_21578.Words

namespace OMA.S_arxiv_2602_21578.Flag
open scoped Classical
noncomputable section
variable {n : ℕ}

def peaks (v : Lab n) (w : Word n) := (w.map (peak v)).toFinset
theorem peaks_append (v : Lab n) (w u : Word n) :
    peaks v (w++u) = peaks v w ∪ peaks v u := by simp [peaks]

theorem three_peaks (v : Lab n) (A B : Word n) (a b c : Fin n) {p : Bool}
    (e : flagValue p v (A++[(a,b),(b,c)]++B) ≠ 0) :
    peaks v [(a,b),(b,c)] = {peak v (a,b),peak v (b,c),peak v (c,a)} := by
  have h : peak v (a,b) ≠ peak v (b,c) := by
    intro l
    apply e
    rw [context]
    simp [sc,l]
  have t : peak v (c,a) = peak v (a,b) ∨ peak v (c,a) = peak v (b,c) := by
    rcases le_total (v a) (v c) with k|k
    · rcases le_total (v b) (v c) with l|l
      · right; simp [peak,max_eq_left k,max_eq_right l]
      · exact (h (by simp [peak,max_eq_right (k.trans l),max_eq_left l])).elim
    · rcases le_total (v b) (v a) with l|l
      · left; simp [peak,max_eq_right k,max_eq_left l]
      · exact (h (by simp [peak,max_eq_right l,max_eq_left (k.trans l)])).elim
  rcases t with t|t <;> ext i <;> simp [peaks,t]
  tauto

theorem tagged (p : Bool) (v : Lab n) (J : Finset (Fin n) → Prop) :
    Respects p (fun w => if J (peaks v w) then flagValue p v w else 0) := by
  intro A B r h
  have pair (e f : Edge n) : peaks v [e,f] = {peak v e,peak v f} := by simp [peaks]
  have tri (a b c : Fin n) :
      (if J (peaks v (A++[(a,b),(b,c)]++B)) then
       flagValue p v (A++[(a,b),(b,c)]++B) else 0) =
      if J (peaks v A ∪ {peak v (a,b),peak v (b,c),peak v (c,a)} ∪ peaks v B)
        then flagValue p v (A++[(a,b),(b,c)]++B) else 0 := by
    by_cases e : flagValue p v (A++[(a,b),(b,c)]++B) = 0
    · simp only [e,ite_self]
    rw [peaks_append,peaks_append,three_peaks v A B a b c e]
  rcases h with ⟨a,rfl⟩ | ⟨e,rfl⟩ | ⟨a,b,rfl⟩ | ⟨e,f,rfl⟩ | ⟨a,b,c,hab,hbc,hca,rfl⟩
  · have e : flagValue p v (A ++ [(a,a)] ++ B)=0 := by rw [context]; simp [sc_loop]
    simp only [List.map_cons,List.sum_cons,e,ite_self,smul_zero,List.map_nil,List.sum_nil,add_zero]
  · have k : flagValue p v (A ++ [e,e] ++ B)=0 := by rw [context]; simp [sc_square]
    simp only [List.map_cons,List.sum_cons,k,ite_self,smul_zero,List.map_nil,List.sum_nil,add_zero]
  · have l : peaks v [(b,a)]=peaks v [(a,b)] := by simp [peaks,peak,max_comm]
    simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,add_zero,one_smul,peaks_append,l]
    split
    · exact flip_value p v A B a b
    · simp
  · have l : peaks v [f,e]=peaks v [e,f] := by rw [pair,pair]; ext; simp [or_comm]
    simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,add_zero,one_smul,peaks_append,l]
    split
    · exact swap_value p v A B e f
    · simp
  · have l (x y z : Fin n) : ({y,z,x} : Finset _)={x,y,z} := by ext; simp; tauto
    simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,add_zero,one_smul,
      tri a b c,tri b c a,tri c a b,l (peak v (a,b)) (peak v (b,c)) (peak v (c,a)),
      (l (peak v (c,a)) (peak v (a,b)) (peak v (b,c))).symm]
    split
    · rw [←add_assoc]; exact three_value p v A B a b c hab hbc hca
    · simp
end
end OMA.S_arxiv_2602_21578.Flag

namespace OMA.S_arxiv_2602_21578.Words
open _root_.OMA.S_arxiv_2602_21578.Flag
open Equiv Finset
open scoped Classical
noncomputable section
variable {n : ℕ}

def slot (v : Lab n) (k : Fin (n+1)) : Lab (n+1) :=
  Equiv.ofBijective (Fin.cases k (k.succAbove ∘ v)) (Finite.injective_iff_bijective.mp (by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [Fin.succAbove_ne,Ne.symm (Fin.succAbove_ne _ _)]))

def trim (k : Fin (n+1)) (T : Finset (Fin (n+1))) :=
  univ.filter (fun i => k.succAbove i ∈ T)

theorem push_peaks (v : Lab n) (k : Fin (n+1)) (w : Word n) :
    (push Fin.succ w).map (peak (slot v k)) = (w.map (peak v)).map k.succAbove := by
  rw [push,List.map_map,List.map_map]
  congr 1
  funext e
  change max (k.succAbove (v e.1)) (k.succAbove (v e.2)) = k.succAbove (max (v e.1) (v e.2))
  exact ((Fin.strictMono_succAbove k).monotone.map_max).symm

theorem not_peak (v : Lab n) (k : Fin (n+1)) (w : Word n) :
    k ∉ peaks (slot v k) (push Fin.succ w) := by
  rw [peaks,push_peaks,List.mem_toFinset]
  simp [Fin.succAbove_ne]

theorem trimmed (v : Lab n) (k : Fin (n+1)) (w : Word n) :
    trim k (peaks (slot v k) (push Fin.succ w))=peaks v w := by
  rw [peaks,push_peaks]
  ext i
  simp [trim,peaks,(Fin.strictMono_succAbove k).injective.eq_iff]

theorem push_sc (v : Lab n) (k : Fin (n+1)) (w : Word n) :
    sc (slot v k) (push Fin.succ w) = sc v w := by
  have e : (push Fin.succ w).map (dir (slot v k)) = w.map (dir v) := by
    rw [push,List.map_map]
    congr 1
    funext x
    simp only [dir,Function.comp_apply,Prod.map_fst,Prod.map_snd]
    change (if k.succAbove (v x.1) < k.succAbove (v x.2) then _ else
      if k.succAbove (v x.2) < k.succAbove (v x.1) then _ else _) = _
    simp only [Fin.succAbove_lt_succAbove_iff]
  simp only [sc,push_peaks,e,List.nodup_map_iff (Fin.strictMono_succAbove _).injective]
end
end OMA.S_arxiv_2602_21578.Words

namespace OMA.S_arxiv_2602_21578.Words
open _root_.OMA.S_arxiv_2602_21578.Flag
open Equiv Finset
open scoped Classical
noncomputable section
variable {n : ℕ}

def read (v : Lab n) (J : Finset (Fin n) → Prop) (w : Word n) :=
  if J (peaks v w) then sc v w else 0

theorem read_old (v : Lab n) (k : Fin (n+1)) (J : Finset (Fin n) → Prop) (w : Word n) :
    read (slot v k) (fun t => J (trim k t)) (addChild w 0) = read v J w := by
  change read _ _ (push Fin.succ w) = _
  rw [read,read,push_sc,trimmed]

theorem read_none (v : Lab n) (k : Fin (n+1)) (J : Finset (Fin n) → Prop) (w : Word n) :
    read (slot v k) (fun t => k ∈ t ∧ J (trim k t)) (addChild w 0)=0 := by
  change read _ _ (push Fin.succ w) = _
  rw [read,if_neg (fun h => not_peak v k w h.1)]

theorem read_new (v : Lab n) (k : Fin (n+1)) (J : Finset (Fin n) → Prop) (w : Word n) (i : Fin n) :
    read (slot v k) (fun t => k ∈ t ∧ J (trim k t)) (addChild w i.succ)=
    if (v i).val < k.val then read v J w else 0 := by
  let a : Edge (n+1) := (i.succ,0)
  let z := push Fin.succ w
  let u := slot v k
  have e : peaks u (a::z)=insert (peak u a) (peaks u z) := by simp [peaks]
  have l : peak u a=max (k.succAbove (v i)) k := rfl
  have h := not_peak v k w
  change k ∉ peaks u z at h
  change read u _ (a::z)=_
  rw [read,e]
  by_cases r : (v i).val < k.val
  · have p : u a.1 < u a.2 := (Fin.succAbove_lt_iff_castSucc_lt k (v i)).mpr r
    have q : peak u a=k := max_eq_right p.le
    have y : dir u a=1 := if_pos p
    have f : trim k (insert k (peaks u z))=peaks v w := by
      rw [←trimmed v k w]
      change trim k (insert k (peaks u z))=trim k (peaks u z)
      ext j; simp [trim,Fin.succAbove_ne]
    have k' : k ∉ z.map (peak u) := fun g => h (List.mem_toFinset.mpr g)
    have c : sc u (a::z)=sc v w := by
      rw [←push_sc v k w]
      change sc u (a::z)=sc u z
      simp [sc,q,y,k']
    rw [if_pos r,q,f,c,read]
    simp
  · have p : peak u a ≠ k := by
      rw [l]
      have t : k.succAbove (v i) ≠ k := Fin.succAbove_ne _ _
      have t' : ¬ k.succAbove (v i) < k := fun h => r ((Fin.succAbove_lt_iff_castSucc_lt k (v i)).mp h)
      rwa [max_eq_left (le_of_not_gt t')]
    rw [if_neg r,if_neg]
    simp [p.symm,h]

variable {V : Type} [AddCommGroup V] [Module ℂ V]

omit [Module ℂ V] in
theorem pick (v : Lab n) (f : Fin n → V)
    (h : ∀ k : Fin (n+1), (∑ i : Fin n, if (v i).val < k.val then f i else 0) = 0)
    (i : Fin n) : f i=0 := by
  have a := h (v i).succ
  have b := h (v i).castSucc
  have t (j : Fin n) : (if (v j).val < (v i).succ.val then f j else 0) =
      (if (v j).val < (v i).castSucc.val then f j else 0) + if i=j then f j else 0 := by
    by_cases e : i=j
    · subst j; simp
    have : (v i).val ≠ (v j).val := fun q => e (v.injective (Fin.ext q))
    rw [if_neg e,add_zero]
    simp only [Fin.val_succ,Fin.val_castSucc]
    split_ifs <;> first | rfl | omega
  simp only [t,sum_add_distrib,b,zero_add,sum_ite_eq,mem_univ,ite_true] at a
  exact a
end
end OMA.S_arxiv_2602_21578.Words

namespace OMA.S_arxiv_2602_21578.Words
open _root_.OMA.S_arxiv_2602_21578.Flag
open Equiv Finset
open scoped Classical
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}

theorem separate (f : Lab n → V) (h : ∀ v J, (∑ t, read v J (pb t) • f t)=0) :
    ∀ t, f t=0 := by
  induction n with
  | zero =>
    intro t
    have e := h t (fun _ => True)
    rw [Fintype.sum_unique,Subsingleton.elim (default : Lab 0) t] at e
    simpa [read,sc,pb] using e
  | succ n ih =>
    let b := fun (i : Fin (n+1)) (t : Lab n) => f (Perm.decomposeFin.symm (i,t))
    have l (v : Lab (n+1)) (J : Finset (Fin (n+1)) → Prop) :
        (∑ t, read v J (addChild (pb t) 0) • b 0 t) +
        (∑ i : Fin n, ∑ t, read v J (addChild (pb t) i.succ) • b i.succ t)=0 := by
      have e := h v J
      rw [←Equiv.sum_comp Perm.decomposeFin.symm,Fintype.sum_prod_type,Fin.sum_univ_succ] at e
      simpa only [pb_ins] using e
    have zero (i : Fin n) : ∀ t, b i.succ t=0 := by
      apply ih
      intro v J
      apply pick v (fun i => ∑ t, read v J (pb t) • b i.succ t)
      intro k
      have e := l (slot v k) (fun s => k ∈ s ∧ J (trim k s))
      simp only [read_none,read_new,zero_smul,sum_const_zero,zero_add] at e
      refine Eq.trans ?_ e
      apply sum_congr rfl
      intro j _
      split <;> simp_all only [zero_smul,sum_const_zero]
    have z : ∀ t, b 0 t=0 := by
      apply ih
      intro v J
      have e := l (slot v 0) (fun s => J (trim 0 s))
      simpa only [read_old,zero,smul_zero,sum_const_zero,add_zero] using e
    intro t
    obtain ⟨⟨i,t⟩,rfl⟩ := Perm.decomposeFin.symm.surjective t
    cases i using Fin.cases with
    | zero => exact z t
    | succ i => exact zero i t
end
end OMA.S_arxiv_2602_21578.Words

namespace OMA.S_arxiv_2602_21578.Words
open _root_.OMA.S_arxiv_2602_21578.Flag
open Equiv Finset
open scoped Classical
noncomputable section
variable {n : ℕ}

theorem spin_nonzero (p : Bool) (t : Lab n) : spin p (pb t) ≠ 0 := by
  cases p with
  | false =>
    have l : ∀ w : Word n, spin false w = 1 := by
      intro w
      induction w with
      | nil => rfl
      | cons e w ih => change letter false e * spin false w=1; simp [ih,letter]
    rw [l]; exact one_ne_zero
  | true =>
    let m := (pb t).length
    let b := Pi.basisFun ℂ (Fin m)
    obtain ⟨x,hx⟩ := realize t (List.ofFn b) List.length_ofFn
    let F := (Pi.basisFun ℂ (Fin n)).constr ℂ x
    have e : ExteriorAlgebra.map F (spin true (pb t))=vol m := by
      have l (e : Edge n) : ExteriorAlgebra.map F (letter true e) =
          ExteriorAlgebra.ι ℂ (assign x e) := by
        simp [letter,F,assign]
      rw [spin,map_list_prod,List.map_map,vol,ExteriorAlgebra.ιMulti_apply]
      have z := congrArg (List.map (ExteriorAlgebra.ι ℂ)) hx
      rw [List.map_map,List.map_ofFn] at z
      simp only [Function.comp_def,l]
      exact congrArg List.prod z
    intro h
    rw [h,map_zero] at e
    exact vol_ne_zero m e.symm

theorem independent (p : Bool) (n : ℕ) :
    LinearIndependent ℂ (fun t : Lab n => wv p (pb t)) := by
  apply Fintype.linearIndependent_iffₛ.mpr
  intro f g h
  let x := fun t => (f t-g t) • spin p (pb t)
  have e : ∀ t, x t=0 := by
    apply separate
    intro v J
    have d := congrArg (draw (tagged p v J)) h
    rw [map_sum,map_sum] at d
    have d := sub_eq_zero.mpr d
    rw [←Finset.sum_sub_distrib] at d
    refine Eq.trans (Finset.sum_congr rfl ?_) d
    intro i _
    unfold x
    rw [map_smul,map_smul,draw_apply,read,sub_smul,smul_sub]
    split
    · rw [flagValue,smul_comm (f i),smul_comm (g i)]
    · simp
  exact fun t => sub_eq_zero.mp ((smul_eq_zero.mp (e t)).resolve_right (spin_nonzero p t))
end
end OMA.S_arxiv_2602_21578.Words

namespace OMA.S_arxiv_2602_21578.Words
open _root_.OMA.S_arxiv_2602_21578.Flag
open Equiv Equiv.Perm _root_.OMA.S_arxiv_2602_21578.Count
open scoped Classical
noncomputable section
variable {m n k : ℕ} {p : Bool}

def space (p : Bool) (n : ℕ) := Submodule.span ℂ (Set.range (@vec n p))

theorem vec_mem (p : Bool) (g : Lab n) : vec p g ∈ space p n := Submodule.subset_span ⟨_,rfl⟩

theorem edge_step (p : Bool) (e : Edge n) (g : Lab n) : wv p [e]*vec p g ∈ space p n := by
  obtain ⟨x,y⟩ := e
  by_cases h : x=y
  · subst y
    have t := wv_ok p n [] [] [(1,[(x,x)])] (.inl ⟨x,rfl⟩)
    simp at t
    simp [t]
  obtain ⟨a,b,rfl,d,hx,hy,hs⟩ := split_pair g x y
  apply ((PropTo.refl _).mul (vec_mul p d)).mem
  rw [←mul_assoc]
  let s := ({x,y} : Finset _) ∪ a.support
  have lc : 2 ≤ s.card := by
    rw [← Finset.card_pair_eq_two_iff.mpr h]
    exact Finset.card_le_card Finset.subset_union_left
  let S := (space p n).comap (LinearMap.mulRight ℂ (vec p b))
  have hs' : cell p s (1+deg a) ≤ S := by
    apply subset_span s _ lc (by unfold s; omega)
    intro t ht
    have dt : Perm.Disjoint t b := by
      rw [disjoint_iff_disjoint_support,ht,Finset.disjoint_union_left]
      exact ⟨by simp [hx,hy],disjoint_iff_disjoint_support.mp d⟩
    exact (vec_mul p dt).symm.mem (vec_mem p _)
  have hw := mul_cell (enters p [(x,y)]) (vec_cell p a)
  have hw' : supp [(x,y)] = (({x,y} : Finset _) : Set (Fin n)) := by
    ext; simp [supp,UsesLabel]
  rw [hw',←Finset.coe_union] at hw
  exact hs' hw

theorem edge_closes (p : Bool) (e : Edge n) {x : Alg p n} (hx : x ∈ space p n) :
    wv p [e]*x ∈ space p n := by
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨g,rfl⟩ := hy; exact edge_step p e g
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha

theorem word_spans (p : Bool) (w : Word n) : wv p w ∈ space p n := by
  induction w with
  | nil =>
    rw [wv_nil,←vec_one]
    exact vec_mem p 1
  | cons e w ih =>
    rw [show e::w=[e]++w from rfl,wv_mul]
    exact edge_closes p e ih

theorem spans (p : Bool) (n : ℕ) : ⊤ ≤ space p n := by
  refine le_trans (span_all p n).ge (Submodule.span_le.mpr ?_)
  rintro _ ⟨w,rfl⟩
  exact word_spans p w

instance algFinite : Module.Finite ℂ (Alg p n) :=
  Module.Finite.of_surjective (Finsupp.linearCombination ℂ (@vec n p))
    (LinearMap.range_eq_top.mp (by rw [Finsupp.range_linearCombination]; exact top_le_iff.mp (spans p n)))

def vb (p : Bool) (n : ℕ) : Module.Basis (Lab n) ℂ (Alg p n) :=
  Module.Basis.mk (linearIndependent_of_top_le_span_of_card_le_finrank
    (b:=@vec n p) (spans p n) (independent p n).fintype_card_le_finrank) (spans p n)
@[simp] theorem vb_apply (p : Bool) (g : Lab n) : vb p n g=vec p g :=
  Module.Basis.mk_apply _ _ _
end
end OMA.S_arxiv_2602_21578.Words

namespace OMA.S_arxiv_2602_21578
open scoped Classical
noncomputable section
variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]

abbrev Op (V : Type) [AddCommGroup V] [Module ℂ V] := Module.End ℂ V

def Central (A : Representation ℂ G V) (D : Op V) :=
  ∀ g v, D (A g v)=A g (D v)

structure Rail (A : Representation ℂ G V) (P : ℕ → ℕ → Submodule ℂ V) where
  S : Op V
  L : ℕ → ℕ → Op V
  D : ℕ → ℕ → Op V
  inv : ∀ v, S (S v)=v
  cs : Central A S
  cl : ∀ i j, Central A (L i j)
  cd : ∀ i j, Central A (D i j)
  flip : ∀ {i j v}, v ∈ P i j → S v ∈ P j i
  lower : ∀ {i j v}, i+2 ≤ j → v ∈ P i j → L i j v ∈ P (i+1) (j-1)
  back : ∀ {i j v}, i+2 ≤ j → v ∈ P (i+1) (j-1) → D i j v ∈ P i j
  retr : ∀ {i j v}, i+2 ≤ j → v ∈ P i j → D i j (L i j v)=v

namespace Rail
variable {A : Representation ℂ G V} {P : ℕ → ℕ → Submodule ℂ V} (r : Rail A P)
  {i j : ℕ} {v : V}

def R : ℕ → ℕ → Op V
  | 0,_ => 0
  | i+1,j => (((j:ℂ)+1-i) • (1 : Op V) + (r.L (i-1) (j+2)) * (R i (j+1))) * r.D i (j+1)

def Z : ℕ → ℕ → Op V
  | 0,_ => 0
  | i+1,j => r.L i (j+1) * r.R (i+1) j

theorem rc (i j : ℕ) : Central A (r.R i j) := by
  induction i generalizing j with
  | zero => intro g x; simp [R]
  | succ i ih =>
    intro g x
    simp only [R,Module.End.mul_apply,LinearMap.add_apply,LinearMap.smul_apply,
      Module.End.one_apply,r.cd _ _ _ _,ih (j+1) g _, r.cl _ _ _ _,map_add,map_smul]

theorem zc (i j : ℕ) : Central A (r.Z i j) := by
  cases i
  · intro g x; simp [Z]
  · intro g x
    rw [Z,Module.End.mul_apply,r.rc _ _ g x,r.cl _ _ g _,Module.End.mul_apply]

theorem rm (h : i ≤ j) (hv : v ∈ P i j) : r.R i j v ∈ P (i-1) (j+1) := by
  induction i generalizing j v with
  | zero => simp [R]
  | succ i ih =>
    have h' : i+2 ≤ j+1 := by omega
    have e : r.D i (j+1) v ∈ P i (j+1) := r.back h' hv
    simp only [R,Module.End.mul_apply,LinearMap.add_apply,LinearMap.smul_apply,
      Module.End.one_apply,Nat.add_sub_cancel]
    apply Submodule.add_mem _ (Submodule.smul_mem _ _ e)
    cases i with
    | zero => simp [R]
    | succ i =>
      have l := ih (j:=j+1) (by omega) e
      exact r.lower (by omega : i+2 ≤ j+1+1) l

theorem zm (h : i ≤ j) (hv : v ∈ P i j) : r.Z i j v ∈ P i j := by
  cases i with
  | zero => simp [Z]
  | succ i =>
    rw [Z,Module.End.mul_apply]
    exact r.lower (by omega : i+2 ≤ j+1) (r.rm h hv)

theorem rl (h : i+2 ≤ j) (hv : v ∈ P i j) :
    r.R (i+1) (j-1) (r.L i j v) = ((j:ℂ)-i) • v + r.Z i j v := by
  rw [R, Nat.sub_add_cancel (by omega : 1 ≤ j), Module.End.mul_apply,r.retr h hv,
    LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply,
    Nat.cast_sub (by omega : 1 ≤ j),Nat.cast_one,sub_add_cancel]
  rw [show j-1+2=j+1 by omega]
  cases i <;> simp [Z,R]
end Rail
end
end OMA.S_arxiv_2602_21578

namespace OMA.S_arxiv_2602_21578.Rail
noncomputable section
variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {A : Representation ℂ G V} {P : ℕ → ℕ → Submodule ℂ V} (r : Rail A P)
  {i j : ℕ} {v : V}

def F (i j : ℕ) : Op V :=
  if i+2 ≤ j then r.L i j
  else if i+1=j then r.S * (1 + r.Z i j)
  else if i=j then r.S * r.R i j
  else r.S * r.R j i * r.S

def E (i j : ℕ) : Op V :=
  if i ≤ j then r.R i j
  else if j+1=i then r.S
  else if j+2=i then r.L j i * r.S
  else r.S * r.L j i * r.S

theorem fc (i j : ℕ) : Central A (r.F i j) := by
  intro g x
  unfold F
  split_ifs <;> simp only [Module.End.mul_apply,LinearMap.add_apply,Module.End.one_apply,
    r.cs g _,r.cl _ _ g _,r.rc _ _ g _,r.zc _ _ g _,map_add]
theorem ec (i j : ℕ) : Central A (r.E i j) := by
  intro g x
  unfold E
  split_ifs <;> simp only [Module.End.mul_apply,
    r.cs g _,r.cl _ _ g _,r.rc _ _ g _]

theorem fm (hv : v ∈ P i j) : r.F i j v ∈ P (i+1) (j-1) := by
  unfold F
  split_ifs with h e q
  · exact r.lower h hv
  · subst j
    simp only [Module.End.mul_apply,LinearMap.add_apply,Module.End.one_apply,Nat.add_sub_cancel]
    exact r.flip (Submodule.add_mem _ hv (r.zm (by omega) hv))
  · subst j
    exact r.flip (r.rm le_rfl hv)
  · exact r.flip (r.rm (by omega : j ≤ i) (r.flip hv))

theorem em (hv : v ∈ P i j) : r.E i j v ∈ P (i-1) (j+1) := by
  unfold E
  split_ifs with h e q
  · exact r.rm h hv
  · subst i
    exact r.flip hv
  · subst i
    exact r.lower le_rfl (r.flip hv)
  · exact r.flip (r.lower (by omega : j+2 ≤ i) (r.flip hv))

theorem f0 (v : V) (i : ℕ) : r.F i 0 v=0 := by
  cases i <;> simp [F,R]
theorem e0 (v : V) (j : ℕ) : r.E 0 j v=0 := by simp [E,R]

theorem fe (h : i ≤ j) (v : V) :
    r.F (i-1) (j+1) (r.E i j v) = r.Z i j v := by
  rw [E,if_pos h]
  cases i with
  | zero => simp [Z,R]
  | succ i => rw [F,if_pos (by omega),Z]; rfl

theorem ef (h : i ≤ j) (hv : v ∈ P i j) :
    r.E (i+1) (j-1) (r.F i j v) = ((j:ℂ)-i) • v + r.Z i j v := by
  by_cases a : i+2 ≤ j
  · rw [F,if_pos a,E,if_pos (by omega),r.rl a hv]
  by_cases b : i+1=j
  · subst j
    rw [F,if_neg a,if_pos rfl,Nat.add_sub_cancel,E,if_neg (by omega),if_pos rfl,
      Module.End.mul_apply,r.inv,LinearMap.add_apply,Module.End.one_apply,Nat.cast_add,
      Nat.cast_one,add_sub_cancel_left,one_smul]
  have e : i=j := by omega
  subst j
  rw [F,if_neg a,if_neg b,if_pos rfl,sub_self,zero_smul,zero_add,Module.End.mul_apply]
  cases i with
  | zero => simp [R,Z]
  | succ i =>
    rw [Nat.add_sub_cancel,E,if_neg (by omega),if_neg (by omega),if_pos rfl,
      Module.End.mul_apply,r.inv,Z]
    rfl
end
end OMA.S_arxiv_2602_21578.Rail

namespace OMA.S_arxiv_2602_21578.Rail
noncomputable section
variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {A : Representation ℂ G V} {P : ℕ → ℕ → Submodule ℂ V} (r : Rail A P)
  {i j : ℕ} {v : V}

theorem negEF (h : j < i) (v : V) :
    r.E (i+1) (j-1) (r.F i j v) = r.S (r.Z j i (r.S v)) := by
  rw [F,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  cases j with
  | zero => simp [R,Z]
  | succ j =>
    rw [Nat.add_sub_cancel,E,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    simp only [Module.End.mul_apply,r.inv,Z]

theorem negFE (h : j < i) (hv : v ∈ P i j) :
    r.F (i-1) (j+1) (r.E i j v) =
    r.S (((i:ℂ)-j) • r.S v + r.Z j i (r.S v)) := by
  rw [E,if_neg h.not_ge]
  by_cases l : j+1=i
  · subst i
    rw [if_pos rfl,Nat.add_sub_cancel,F,if_neg (by omega),if_pos rfl,
      Nat.cast_add,Nat.cast_one,add_sub_cancel_left,one_smul,
      Module.End.mul_apply,LinearMap.add_apply,Module.End.one_apply]
  rw [if_neg l,←r.rl (by omega : j+2 ≤ i) (r.flip hv)]
  by_cases k : j+2=i
  · subst i
    rw [if_pos rfl,F,if_neg (by omega),if_neg (by omega),if_pos (by omega)]
    rfl
  rw [if_neg k,F,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  simp only [Module.End.mul_apply,r.inv]

theorem bracket (hv : v ∈ P i j) :
    r.E (i+1) (j-1) (r.F i j v) - r.F (i-1) (j+1) (r.E i j v) = ((j:ℂ)-i) • v := by
  rcases le_or_gt i j with h|h
  · rw [r.ef h hv,r.fe h,add_sub_cancel_right]
  rw [r.negEF h,r.negFE h hv,map_add,map_smul,r.inv,←neg_sub (i:ℂ) j,neg_smul]
  abel
end
end OMA.S_arxiv_2602_21578.Rail

namespace OMA.S_arxiv_2602_21578
open scoped Classical
noncomputable section
variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G] [Fintype G]
variable (A : Representation ℂ G V)

def average (D : Op V) : Op V :=
  (Fintype.card G : ℂ)⁻¹ • ∑ g : G, A g⁻¹ * D * A g

theorem average_apply (D : Op V) (v : V) : average A D v =
    (Fintype.card G : ℂ)⁻¹ • ∑ g : G, A g⁻¹ (D (A g v)) := by
  simp [average,LinearMap.sum_apply]

theorem avg_central (D : Op V) : Central A (average A D) := by
  intro h v
  rw [average_apply,average_apply,map_smul,map_sum]
  congr 1
  apply Fintype.sum_equiv (Equiv.mulRight h)
  intro g
  change A g⁻¹ (D (A g (A h v))) = A h (A (g*h)⁻¹ (D (A (g*h) v)))
  rw [←Module.End.mul_apply (A h),←map_mul, mul_inv_rev,←mul_assoc,mul_inv_cancel,
    one_mul,map_mul,Module.End.mul_apply]

theorem avg_value {D : Op V} {v y : V} (h : ∀ g, D (A g v)=A g y) :
    average A D v=y := by
  have e (g : G) : A g⁻¹ (D (A g v))=y := by
    rw [h,←Module.End.mul_apply,←map_mul,inv_mul_cancel,map_one]; rfl
  rw [average_apply]
  simp only [e,Finset.sum_const,Finset.card_univ,←Nat.cast_smul_eq_nsmul ℂ]
  exact inv_smul_smul₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne' : (Fintype.card G : ℂ) ≠ 0) y

def Stable (P : Submodule ℂ V) := ∀ (g : G) (v : V), v ∈ P → A g v ∈ P

def Includes (P Q : Submodule ℂ V) := ∃ f : P →ₗ[ℂ] V, Function.Injective f ∧
    (∀ v, f v ∈ Q) ∧ ∀ g (v w : P), A g v.val=w.val → f w=A g (f v)

theorem obtainLD {P Q : Submodule ℂ V} (hp : Stable A P) (h : Includes A P Q) :
    ∃ L D : Op V, Central A L ∧ Central A D ∧
      (∀ v ∈ P, L v ∈ Q) ∧ (∀ v, D v ∈ P) ∧ (∀ v ∈ P, D (L v)=v) := by
  obtain ⟨f,hi,hq,he⟩ := h
  obtain ⟨a,ha⟩ := P.subtype.exists_leftInverse_of_injective P.ker_subtype
  obtain ⟨b,hb⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let L := average A (f.comp a)
  let D := average A (P.subtype.comp b)
  have e (v : P) : L v = f v := by
    apply avg_value
    intro g
    let w : P := ⟨_,hp g v v.property⟩
    have eq : a (A g v) = w := DFunLike.congr_fun ha w
    rw [LinearMap.comp_apply,eq,he g v w rfl]
  refine ⟨L,D,avg_central _ _,avg_central _ _,?_,?_,?_⟩
  · intro v hv; rw [e ⟨v,hv⟩]; exact hq _
  · intro v
    unfold D; rw [average_apply]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ (fun g _ => hp _ _ (b _).property))
  · intro v hv
    rw [e ⟨v,hv⟩]
    apply avg_value
    intro g
    let w : P := ⟨_,hp g v hv⟩
    rw [←he g ⟨v,hv⟩ w rfl, LinearMap.comp_apply,show b (f w)=w from DFunLike.congr_fun hb w]
    rfl
end
end OMA.S_arxiv_2602_21578

namespace OMA.S_arxiv_2602_21578
open scoped Classical
noncomputable section

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G] [Fintype G]
  {A : Representation ℂ G V} {P : ℕ → ℕ → Submodule ℂ V}

theorem buildRail (S : Op V) (inv : ∀ v, S (S v)=v) (cs : Central A S)
    (flip : ∀ {i j v}, v ∈ P i j → S v ∈ P j i)
    (stab : ∀ i j, Stable A (P i j))
    (inc : ∀ i j, i+2 ≤ j → Includes A (P i j) (P (i+1) (j-1))) :
    Nonempty (Rail A P) := by
  have h (i j : ℕ) : ∃ L D : Op V, Central A L ∧ Central A D ∧
      (i+2 ≤ j → ∀ v ∈ P i j, L v ∈ P (i+1) (j-1)) ∧
      (∀ v, D v ∈ P i j) ∧ (i+2 ≤ j → ∀ v ∈ P i j, D (L v)=v) := by
    by_cases l : i+2 ≤ j
    · obtain ⟨L,D,e,f,x,y,z⟩ := obtainLD A (stab i j) (inc i j l)
      exact ⟨L,D,e,f,fun _ => x,y,fun _ => z⟩
    exact ⟨0,0,by simp [Central],by simp [Central],by simp,by simp,fun k => (l k).elim⟩
  choose L D c d x y z using h
  exact ⟨⟨S,L,D,inv,cs,c,d,flip,fun {_ _ _} l => x _ _ l _,fun {_ _ v} _ _ => y _ _ v,
    fun {_ _ _} l => z _ _ l _⟩⟩

omit [Fintype G] in
theorem trivial_inc {W : Submodule ℂ V} (A : Representation ℂ G V) :
    Includes A ⊥ W := by
  exact ⟨0,Function.injective_of_subsingleton _,by simp,by simp⟩

omit [Fintype G] in
theorem restrict_exists {W : Submodule ℂ V} (h : Stable A W) :
    ∃ B : Representation ℂ G W, ∀ g x, (B g x).val=A g x.val := by
  exact ⟨⟨⟨fun g => (A g).restrict (fun {v} => h g v),
    by ext x; simp⟩,by intro i j; ext x; simp⟩,fun _ _ => rfl⟩
end
end OMA.S_arxiv_2602_21578

namespace OMA.S_arxiv_2602_21578.Words
open _root_.OMA.S_arxiv_2602_21578.Flag
open Equiv Equiv.Perm _root_.OMA.S_arxiv_2602_21578.Count
open scoped Classical TensorProduct
noncomputable section
variable {m n k : ℕ} {p : Bool}

abbrev Pair (n : ℕ) := Duo (Fin n)
abbrev V (p : Bool) (n : ℕ) := Alg p n ⊗[ℂ] Alg p n
def pair (p : Bool) (a : Pair n) : V p n := vec p a.1 ⊗ₜ[ℂ] vec p a.2
def basis (p : Bool) (n : ℕ) : Module.Basis (Pair n) ℂ (V p n) :=
  (vb p n).tensorProduct (vb p n)
@[simp] theorem basis_apply (p : Bool) (a : Pair n) : basis p n a=pair p a := by
  rw [basis,Module.Basis.tensorProduct_apply',vb_apply,vb_apply]; rfl

def move (p : Bool) (e : Fin n ↪ Fin m) : V p n →ₗ[ℂ] V p m :=
  TensorProduct.map (along p e) (along p e)
def action (p : Bool) (n : ℕ) : Representation ℂ (Lab n) (V p n) :=
  (rho p n).tprod (rho p n)

def via (e : Fin n ↪ Fin m) (a : Pair n) : Pair m :=
  (a.1.viaEmbedding e,a.2.viaEmbedding e)

theorem move_pair (p : Bool) (e : Fin n ↪ Fin m) (a : Pair n) :
    PropTo (move p e (pair p a)) (pair p (via e a)) := by
  obtain ⟨u,hu,eu⟩ := along_vec p e a.1
  obtain ⟨v,hv,ev⟩ := along_vec p e a.2
  refine ⟨u*v,mul_ne_zero hu hv,?_⟩
  simp only [move,pair,via,TensorProduct.map_tmul,eu,ev,TensorProduct.smul_tmul',
    TensorProduct.tmul_smul,smul_smul,mul_comm v u]

theorem move_comp (p : Bool) (f : Fin m ↪ Fin k) (e : Fin n ↪ Fin m) (x : V p n) :
    move p f (move p e x) = move p (e.trans f) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [move,along_comp]
  | add _ _ a b => rw [map_add,map_add,map_add,a,b]

theorem via_perm (g : Lab n) (a : Pair n) : via g.toEmbedding a = relabel g a := by
  have h (t : Lab n) : t.viaEmbedding g.toEmbedding = g.permCongr t := by
    ext1 x
    obtain ⟨i,rfl⟩ := g.surjective x
    change t.viaEmbedding g.toEmbedding (g.toEmbedding i)=_
    rw [viaEmbedding_apply]
    simp
  exact Prod.ext (h _) (h _)

theorem action_pair (p : Bool) (g : Lab n) (a : Pair n) :
    PropTo (action p n g (pair p a)) (pair p (relabel g a)) := by
  rw [←via_perm]
  exact move_pair p g.toEmbedding a

def labels (a : Pair n) := a.1.support ∪ a.2.support
def Sep (a b : Pair n) := _root_.Disjoint (labels a) (labels b)
variable {a b : Pair n}
theorem Sep.left (h : Sep a b) : Perm.Disjoint a.1 b.1 :=
  disjoint_iff_disjoint_support.mpr (Disjoint.mono Finset.subset_union_left Finset.subset_union_left h)
theorem Sep.right (h : Sep a b) : Perm.Disjoint a.2 b.2 :=
  disjoint_iff_disjoint_support.mpr (Disjoint.mono Finset.subset_union_right Finset.subset_union_right h)

theorem pair_mul (p : Bool) (h : Sep a b) : PropTo (pair p (a*b)) (pair p a*pair p b) := by
  obtain ⟨u,hu,eu⟩ := vec_mul p h.left
  obtain ⟨v,hv,ev⟩ := vec_mul p h.right
  refine ⟨u*v,mul_ne_zero hu hv,?_⟩
  simp only [pair,Prod.fst_mul,Prod.snd_mul,Algebra.TensorProduct.tmul_mul_tmul,eu,ev,
    TensorProduct.smul_tmul',TensorProduct.tmul_smul,smul_smul,mul_comm v u]

theorem pair_comm (p : Bool) (a b : Pair n) :
    pair p a*pair p b = eps p^(deg a.1*deg b.1+deg a.2*deg b.2) • (pair p b*pair p a) := by
  simp only [pair,Algebra.TensorProduct.tmul_mul_tmul]
  rw [cell_comm (vec_cell p a.1) (vec_cell p b.1),cell_comm (vec_cell p a.2) (vec_cell p b.2),
    pow_add]
  simp only [TensorProduct.smul_tmul',TensorProduct.tmul_smul,smul_smul,mul_comm]
end
end OMA.S_arxiv_2602_21578.Words

namespace OMA.S_arxiv_2602_21578.Words
open _root_.OMA.S_arxiv_2602_21578.Flag
open Equiv Equiv.Perm _root_.OMA.S_arxiv_2602_21578.Count
open scoped Classical TensorProduct
noncomputable section
variable {m n a b i j : ℕ} {p : Bool}

def connPair (p : Bool) (n a b : ℕ) (q : Spec (Fin n) a b) := pair p q.val.val
def conn (p : Bool) (n a b : ℕ) := Submodule.span ℂ (Set.range (connPair p n a b))

theorem pair_indep (p : Bool) (n : ℕ) : LinearIndependent ℂ (@pair n p) := by
  have h := (basis p n).linearIndependent
  rwa [show ⇑(basis p n) = pair p from funext (basis_apply p)] at h

theorem atom_indep (p : Bool) (n a b : ℕ) : LinearIndependent ℂ (connPair p n a b) :=
  (pair_indep p n).comp (fun q : Spec (Fin n) a b => q.val.val)
    (Subtype.val_injective.comp Subtype.val_injective)

def atomBasis (p : Bool) (n a b : ℕ) : Module.Basis (Spec (Fin n) a b) ℂ (conn p n a b) :=
  Module.Basis.span (atom_indep p n a b)
theorem atom_val (p : Bool) (q : Spec (Fin n) a b) :
    (atomBasis p n a b q).val=pair p q.val.val := Module.Basis.coe_span_apply _ _

theorem atom_mem (p : Bool) (q : Spec (Fin n) a b) :
    pair p q.val.val ∈ conn p n a b := Submodule.subset_span ⟨q,rfl⟩
theorem conn_stable (p : Bool) (n a b : ℕ) : Stable (action p n) (conn p n a b) := by
  intro g
  suffices conn p n a b ≤ (conn p n a b).comap (action p n g) from fun _ hv => this hv
  apply Submodule.span_le.mpr
  rintro _ ⟨q,rfl⟩
  exact (action_pair p g q.val.val).mem (atom_mem p (g • q))

theorem conn_mono {A : Representation ℂ (Lab n) (conn p n a b)}
    (h : ∀ g x, (A g x).val=action p n g x.val) :
    MonomialOn A (atomBasis p n a b) := by
  intro g q
  obtain ⟨u,hu,e⟩ := action_pair p g q.val.val
  refine ⟨Units.mk0 u hu,Subtype.ext ?_⟩
  change (A g _).val = u • (atomBasis p n a b (g • q)).val
  rw [h,atom_val,atom_val]
  exact e

theorem conn_inc (p : Bool) (hn : 0 < n) (ha : b ≤ a) (hb : 2 ≤ b) :
    Includes (action p n) (conn p n (a+1) (b-1)) (conn p n a b) := by
  obtain ⟨A,hA⟩ := restrict_exists (conn_stable p n (a+1) (b-1))
  obtain ⟨B,hB⟩ := restrict_exists (conn_stable p n a b)
  obtain ⟨f,hf,he⟩ := connected_embedding hn ha hb (conn_mono hA) (conn_mono hB)
  refine ⟨(conn p n a b).subtype.comp f,Subtype.val_injective.comp hf,fun v => (f v).property,?_⟩
  intro g v w e
  have t : A g v=w := Subtype.ext ((hA g v).trans e)
  change (f w).val=action p n g (f v).val
  rw [←t,he,hB]
end
end OMA.S_arxiv_2602_21578.Words

namespace OMA.S_arxiv_2602_21578.Words
open _root_.OMA.S_arxiv_2602_21578.Flag
open Equiv Equiv.Perm _root_.OMA.S_arxiv_2602_21578.Count
open scoped Classical TensorProduct
noncomputable section
variable {m n a b i j : ℕ} {p : Bool}

def grain (p : Bool) (n i j : ℕ) : Submodule ℂ (V p n) :=
  if i < n ∧ j < n then conn p n (n-i) (n-j) else ⊥
def flipV (p : Bool) (n : ℕ) : Op (V p n) := (TensorProduct.comm ℂ _ _).toLinearMap

theorem conn_flip {x : V p n} (h : x ∈ conn p n a b) : flipV p n x ∈ conn p n b a := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q,rfl⟩ := hx
    let t : Spec (Fin n) b a := ⟨⟨q.val.val.swap,
      fun f l r => q.val.property f r l⟩,q.property.symm⟩
    exact atom_mem p t
  | zero => simp
  | add x y _ _ l r => rw [map_add]; exact Submodule.add_mem _ l r
  | smul c x _ l => rw [map_smul]; exact Submodule.smul_mem _ _ l

theorem exists_rail (p : Bool) (n : ℕ) : Nonempty (Rail (action p n) (grain p n)) := by
  apply buildRail (flipV p n)
  · intro v; simp [flipV]
  · intro g x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => rfl
    | add _ _ a b => rw [map_add,map_add,map_add,map_add,a,b]
  · intro i j v h
    unfold grain at *
    split <;> rename_i l
    · rw [if_pos l.symm] at h; exact conn_flip h
    · rw [if_neg (fun t => l t.symm)] at h; simp [(Submodule.mem_bot ℂ).mp h]
  · intro i j
    rw [grain]
    split
    · exact conn_stable _ _ _ _
    · intro _ _ h; simp [(Submodule.mem_bot ℂ).mp h]
  · intro i j h
    rw [grain]
    split
    next l =>
      rw [grain,if_pos (by omega)]
      have t := conn_inc p (n:=n) (a:=n-(i+1)) (b:=n-(j-1))
        (by omega) (by omega) (by omega)
      rwa [show n-(i+1)+1=n-i by omega,show n-(j-1)-1=n-j by omega] at t
    exact trivial_inc _
end
end OMA.S_arxiv_2602_21578.Words

namespace OMA.S_arxiv_2602_21578.Words
open _root_.OMA.S_arxiv_2602_21578.Flag
open Equiv Equiv.Perm _root_.OMA.S_arxiv_2602_21578.Count Finset
open scoped Classical
noncomputable section
variable {n m : ℕ} {a b c x y : Pair n} {i : Fin n}

theorem absent : i ∉ labels a ↔ a.1 i=i ∧ a.2 i=i := by simp [labels]
@[simp] theorem labels_one : labels (1 : Pair n) = ∅ := by simp [labels]
@[simp] theorem labels_eq_empty : labels a = ∅ ↔ a = 1 := by
  simp [labels,Prod.ext_iff]
theorem Sep.symm (h : Sep a b) : Sep b a := Disjoint.symm h
theorem Sep.comm (h : Sep a b) : a*b=b*a := Prod.ext h.left.commute.eq h.right.commute.eq
theorem Sep.union (h : Sep a b) : labels (a*b) = labels a ∪ labels b := by
  simp only [labels,Prod.fst_mul,Prod.snd_mul,h.left.support_mul,h.right.support_mul]
  ext; simp; tauto
theorem Sep.mul (h : Sep a b) (l : Sep a c) (k : Sep b c) : Sep a (b*c) := by
  rw [Sep,k.union,Finset.disjoint_union_right]
  exact ⟨h,l⟩
theorem Sep.out (h : Sep a b) (l : i ∈ labels a) :
    b.1 i=i ∧ b.2 i=i := absent.mp (Finset.disjoint_left.mp h l)

theorem stable_labels (a : Pair n) (i : Fin n) :
    (a.1 i ∈ labels a ↔ i ∈ labels a) ∧ (a.2 i ∈ labels a ↔ i ∈ labels a) := by
  constructor <;> apply not_iff_not.mp <;> rw [absent,absent]
  · constructor
    · rintro ⟨l,r⟩; have h := a.1.injective l
      exact ⟨h,by rwa [h] at r⟩
    · rintro ⟨l,r⟩; rw [l]; exact ⟨l,r⟩
  · constructor
    · rintro ⟨l,r⟩; have h := a.2.injective r
      exact ⟨by rwa [h] at l,h⟩
    · rintro ⟨l,r⟩; rw [r]; exact ⟨l,r⟩

def Factor (a b : Pair n) := ∃ c, Sep a c ∧ b=a*c
theorem Factor.self (a : Pair n) : Factor a a := ⟨1,by simp [Sep],by simp⟩
theorem Factor.le (h : Factor a b) : labels a ⊆ labels b := by
  obtain ⟨c,d,rfl⟩ := h
  rw [d.union]; exact Finset.subset_union_left
theorem Factor.at_label (h : Factor a b) (l : i ∈ labels a) :
    b.1 i=a.1 i ∧ b.2 i=a.2 i := by
  obtain ⟨c,d,rfl⟩ := h
  simp only [Prod.fst_mul,Prod.snd_mul,Perm.mul_apply,(d.out l).1,(d.out l).2,and_self]
theorem factor_iff : Factor a b ↔ ∀ i ∈ labels a, b.1 i=a.1 i ∧ b.2 i=a.2 i := by
  refine ⟨fun h _ => h.at_label,fun h => ⟨a⁻¹*b,?_,(mul_inv_cancel_left a b).symm⟩⟩
  apply Finset.disjoint_left.mpr
  intro i hi
  apply absent.mpr
  simp [(h i hi).1,(h i hi).2]

theorem Factor.trans (l : Factor a b) (h : Factor b c) : Factor a c := by
  apply factor_iff.mpr
  intro i hi
  obtain ⟨u,v⟩ := h.at_label (l.le hi)
  rw [u,v]
  exact l.at_label hi

theorem Factor.inherit (h : Factor a b) (f : Fin n → Bool)
    (l : Invar b.1 f) (r : Invar b.2 f) : Invar a.1 f ∧ Invar a.2 f := by
  constructor <;> intro i <;> by_cases t : i ∈ labels a
  · rw [← (h.at_label t).1,l]
  · rw [(absent.mp t).1]
  · rw [← (h.at_label t).2,r]
  · rw [(absent.mp t).2]

theorem Sep.color (h : Sep a b) :
    Invar (a*b).1 (fun i => decide (i ∈ labels a)) ∧
    Invar (a*b).2 (fun i => decide (i ∈ labels a)) := by
  constructor <;> intro i <;> apply decide_eq_decide.mpr
  · rw [Prod.fst_mul,Perm.mul_apply,(stable_labels a _).1]
    by_cases t : i ∈ labels b
    · exact iff_of_false (Finset.disjoint_right.mp h ((stable_labels b _).1.mpr t))
        (Finset.disjoint_right.mp h t)
    rw [(absent.mp t).1]
  · rw [Prod.snd_mul,Perm.mul_apply,(stable_labels a _).2]
    by_cases t : i ∈ labels b
    · exact iff_of_false (Finset.disjoint_right.mp h ((stable_labels b _).2.mpr t))
        (Finset.disjoint_right.mp h t)
    rw [(absent.mp t).2]
end
end OMA.S_arxiv_2602_21578.Words

namespace OMA.S_arxiv_2602_21578.Words
open _root_.OMA.S_arxiv_2602_21578.Flag
open Equiv Equiv.Perm _root_.OMA.S_arxiv_2602_21578.Count Finset
open scoped Classical
noncomputable section
variable {n m : ℕ} {a b c x y : Pair n} {i : Fin n}

def Block (a : Pair n) := ∃ m, 2 ≤ m ∧ ∃ (e : Fin m ↪ Fin n) (q : Pair m), Joint q ∧ a=via e q

theorem labels_joint {q : Pair m} (hm : 2 ≤ m) (hq : Joint q) : labels q = univ := by
  apply eq_univ_of_forall
  intro i
  by_contra h
  obtain ⟨u,v⟩ := absent.mp h
  let j : Fin m := if i.val=0 then ⟨1,hm⟩ else ⟨0,by omega⟩
  have ne : j ≠ i := by
    intro e
    have := congrArg Fin.val e
    unfold j at this; split at this <;> simp at this <;> omega
  have l := hq (fun k => decide (k=i))
    (by intro k; apply decide_eq_decide.mpr; simpa only [u] using (show q.1 k=q.1 i ↔ k=i from q.1.injective.eq_iff))
    (by intro k; apply decide_eq_decide.mpr; simpa only [v] using (show q.2 k=q.2 i ↔ k=i from q.2.injective.eq_iff)) j i
  simp [ne] at l

theorem labels_via (e : Fin m ↪ Fin n) (q : Pair m) :
    labels (via e q) = (labels q).map e := by
  rw [labels,via,labels]
  simp only [via_support,Finset.map_union]

theorem labels_range (e : Fin m ↪ Fin n) {q : Pair m} (hm : 2 ≤ m) (hq : Joint q) :
    (labels (via e q) : Set (Fin n)) = Set.range e := by
  rw [labels_via,labels_joint hm hq]; ext; simp

theorem labels_card (e : Fin m ↪ Fin n) {q : Pair m} (hm : 2 ≤ m) (hq : Joint q) :
    (labels (via e q)).card=m := by rw [labels_via,labels_joint hm hq,card_map,card_univ,Fintype.card_fin]

theorem Block.size (h : Block a) : 2 ≤ (labels a).card := by
  obtain ⟨m,hm,e,q,hq,rfl⟩ := h
  rwa [labels_card e hm hq]

theorem Block.nonempty (h : Block a) : (labels a).Nonempty := card_pos.mp (by have := h.size; omega)
theorem Block.single (h : Block a) (f : Fin n → Bool) (l : Invar a.1 f) (r : Invar a.2 f)
    (i j : Fin n) (hi : i ∈ labels a) (hj : j ∈ labels a) : f i=f j := by
  obtain ⟨m,hm,e,q,hq,rfl⟩ := h
  obtain ⟨i,rfl⟩ : i ∈ Set.range e := by rw [←labels_range e hm hq]; exact hi
  obtain ⟨j,rfl⟩ : j ∈ Set.range e := by rw [←labels_range e hm hq]; exact hj
  exact hq (fun k => f (e k))
    (fun k => by simpa only [via,viaEmbedding_apply] using l (e k))
    (fun k => by simpa only [via,viaEmbedding_apply] using r (e k)) i j
end
end OMA.S_arxiv_2602_21578.Words

namespace OMA.S_arxiv_2602_21578.Words
open _root_.OMA.S_arxiv_2602_21578.Flag
open Equiv Equiv.Perm _root_.OMA.S_arxiv_2602_21578.Count Finset
open scoped Classical
noncomputable section
variable {n m : ℕ} {a b c x y : Pair n}

theorem Factor.color (h : Factor a b) :
    Invar b.1 (fun i => decide (i ∈ labels a)) ∧ Invar b.2 (fun i => decide (i ∈ labels a)) := by
  obtain ⟨c,d,rfl⟩ := h; exact d.color

theorem Block.eq (l : Block a) (r : Block b) (h : Factor a b) : a=b := by
  obtain ⟨i,hi⟩ := l.nonempty
  have t (j : Fin n) : b.1 j=a.1 j ∧ b.2 j=a.2 j := by
    by_cases k : j ∈ labels b
    · apply h.at_label
      have := r.single _ h.color.1 h.color.2 j i k (h.le hi)
      simpa [hi] using this
    obtain ⟨u,v⟩ := absent.mp k
    obtain ⟨w,z⟩ := absent.mp ((fun t : j ∈ labels a => k (h.le t)))
    rw [u,v,w,z]; exact ⟨rfl,rfl⟩
  exact Prod.ext (Perm.ext fun j => (t j).1.symm) (Perm.ext fun j => (t j).2.symm)

theorem Block.divide (l : Block a) (d : Sep x y) (h : Factor a (x*y)) :
    Factor a x ∨ Factor a y := by
  obtain ⟨u,v⟩ := h.inherit _ d.color.1 d.color.2
  obtain ⟨i,hi⟩ := l.nonempty
  have t (j : Fin n) (hj : j ∈ labels a) : j ∈ labels x ↔ i ∈ labels x :=
    decide_eq_decide.mp (l.single _ u v j i hj hi)
  have L : Factor x (x*y) := ⟨_,d,rfl⟩
  have R : Factor y (x*y) := ⟨_,d.symm,d.comm⟩
  by_cases k : i ∈ labels x
  · left; apply factor_iff.mpr
    intro j hj
    obtain ⟨e,f⟩ := L.at_label ((t j hj).mpr k)
    rw [←e,←f]
    exact h.at_label hj
  right; apply factor_iff.mpr
  intro j hj
  have k' := h.le hj
  rw [d.union,Finset.mem_union] at k'
  obtain ⟨e,f⟩ := R.at_label (k'.resolve_left (mt (t j hj).mp k))
  rw [←e,←f]
  exact h.at_label hj

theorem Block.exclusive (l : Block a) (d : Sep x y) (hx : Factor a x) (hy : Factor a y) : False := by
  obtain ⟨i,hi⟩ := l.nonempty
  exact Finset.disjoint_left.mp d (hx.le hi) (hy.le hi)
end
end OMA.S_arxiv_2602_21578.Words

namespace OMA.S_arxiv_2602_21578.Words
open _root_.OMA.S_arxiv_2602_21578.Flag
open Equiv Equiv.Perm _root_.OMA.S_arxiv_2602_21578.Count Finset
open scoped Classical
noncomputable section
variable {n m : ℕ} {a b c x y : Pair n}

theorem block_exists (h : x ≠ 1) : ∃ a, Block a ∧ Factor a x := by
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr (mt labels_eq_empty.mp h)
  let s := piece i x
  have l : i ∈ s := self_piece _ _
  have u : x.1 i ∈ s := mem_piece.mpr (fun _ l _ => l i)
  have v : x.2 i ∈ s := mem_piece.mpr (fun _ _ r => r i)
  have hm : 2 ≤ s.card := by
    by_contra! lt
    have he := Finset.card_eq_one.mp (by have := Finset.card_pos.mpr ⟨i,l⟩; omega : s.card=1)
    obtain ⟨j,hj⟩ := he
    rw [hj,mem_singleton] at u v l
    exact (absent.mpr ⟨u.trans l.symm,v.trans l.symm⟩) hi
  obtain ⟨⟨⟨q,hq⟩,r⟩,e⟩ := (joinEquiv l).surjective ⟨x,rfl⟩
  have he : Count.join s q r=x := congrArg Subtype.val e
  let t := Fintype.equivFinOfCardEq (Fintype.card_coe s)
  let f := t.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ s))
  let y := relabel t q
  have hy : Joint y := (joint_map t q).mpr hq
  refine ⟨via f y,⟨_,hm,f,y,hy,rfl⟩,factor_iff.mpr ?_⟩
  intro j hj
  obtain ⟨k,rfl⟩ : j ∈ Set.range f := by rw [←labels_range f hm hy]; exact hj
  rw [←he]
  change glue s q.1 r.1 (t.symm k) = y.1.viaEmbedding f (f k) ∧
    glue s q.2 r.2 (t.symm k) = y.2.viaEmbedding f (f k)
  rw [glue_in,glue_in,viaEmbedding_apply,viaEmbedding_apply]
  simp [f,y,relabel]

theorem by_blocks (P : Pair n → Prop) (unit : P 1)
    (step : ∀ a b, Block a → Sep a b → P b → P (a*b)) (x : Pair n) : P x := by
  by_cases h : x=1
  · exact h.symm ▸ unit
  obtain ⟨a,ha,b,d,rfl⟩ := block_exists h
  exact step a b ha d (by_blocks P unit step b)
termination_by (labels x).card
decreasing_by
  subst x
  rw [d.union,card_union_of_disjoint d]
  have := ha.size
  omega
end
end OMA.S_arxiv_2602_21578.Words

namespace OMA.S_arxiv_2602_21578.Words
open _root_.OMA.S_arxiv_2602_21578.Flag
open Equiv Equiv.Perm _root_.OMA.S_arxiv_2602_21578.Count
open scoped Classical
noncomputable section
variable {n m : ℕ} {p : Bool}

theorem via_inj (e : Fin m ↪ Fin n) : Function.Injective (via e) := by
  intro a b h
  exact Prod.ext (viaEmbeddingHom_injective e (congrArg Prod.fst h))
    (viaEmbeddingHom_injective e (congrArg Prod.snd h))

theorem move_inj (p : Bool) (e : Fin m ↪ Fin n) : Function.Injective (move p e) := by
  apply LinearMap.injective_of_linearIndependent (basis p m).span_eq
  choose u hu eq using (show ∀ a, ∃ u : ℂ, u ≠ 0 ∧
    move p e (pair p a) = u • pair p (via e a) from move_pair p e)
  have h := ((pair_indep p n).comp (via e) (via_inj e)).units_smul (fun a => Units.mk0 _ (hu a))
  simp only [Function.comp_def,basis_apply,eq]
  exact h

def pull (p : Bool) (e : Fin m ↪ Fin n) : V p n →ₗ[ℂ] V p m :=
  Classical.choose ((move p e).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (move_inj p e)))

theorem pull_move (p : Bool) (e : Fin m ↪ Fin n) (x : V p m) : pull p e (move p e x)=x :=
  DFunLike.congr_fun (Classical.choose_spec ((move p e).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (move_inj p e)))) x

def enum (s : Finset (Fin n)) := (enumerate s rfl).choose

theorem same_range {e f : Fin m ↪ Fin n} (h : Set.range e = Set.range f) :
    ∃ g : Lab m, e=g.toEmbedding.trans f := by
  let g := ((Equiv.ofInjective e e.injective).trans (Equiv.setCongr h)).trans
    (Equiv.ofInjective f f.injective).symm
  refine ⟨g,Function.Embedding.ext (fun i => ?_)⟩
  let x := Equiv.setCongr h (Equiv.ofInjective e e.injective i)
  exact congrArg Subtype.val ((Equiv.ofInjective f f.injective).apply_symm_apply x).symm

abbrev Family (p : Bool) := ∀ n : ℕ, ℕ → ℕ → Op (V p n)
def Equivariant (W : Family p) := ∀ n i j, Central (action p n) (W n i j)
def subop (W : Family p) (s : Finset (Fin n)) (i j : ℕ) : Op (V p n) :=
  (move p (enum s)).comp ((W s.card i j).comp (pull p (enum s)))

theorem subop_move {W : Family p} (h : Equivariant W) (s : Finset (Fin n))
    (e : Fin m ↪ Fin n) (he : Set.range e=(s:Set (Fin n))) (i j : ℕ) (x : V p m) :
    subop W s i j (move p e x) = move p e (W m i j x) := by
  have hm : m=s.card := by
    have t : Finset.univ.map e=s := by apply Finset.coe_injective; rw [Finset.coe_map,Finset.coe_univ,Set.image_univ,he]
    rw [←t,Finset.card_map,Finset.card_univ,Fintype.card_fin]
  subst m
  have hge : Set.range e = Set.range (enum s) := he.trans (enumerate s rfl).choose_spec.symm
  obtain ⟨g,rfl⟩ := same_range hge
  rw [←move_comp,←move_comp,subop,LinearMap.comp_apply,LinearMap.comp_apply,pull_move]
  exact congrArg (move p (enum s)) (h _ _ _ g x)
end
end OMA.S_arxiv_2602_21578.Words

namespace OMA.S_arxiv_2602_21578.Words
open _root_.OMA.S_arxiv_2602_21578.Flag
open Equiv Equiv.Perm _root_.OMA.S_arxiv_2602_21578.Count
open scoped Classical
noncomputable section
variable {m n i j k l : ℕ} {p : Bool} {a b : Pair n} {s t : Finset (Fin n)}

def grade (p : Bool) (s : Finset (Fin n)) (i j : ℕ) :=
  Submodule.span ℂ {x | ∃ a : Pair n, labels a=s ∧ deg a.1=i ∧ deg a.2=j ∧ x=pair p a}
theorem grade_pair (p : Bool) (a : Pair n) : pair p a ∈ grade p (labels a) (deg a.1) (deg a.2) :=
  Submodule.subset_span ⟨a,rfl,rfl,rfl,rfl⟩

theorem grade_mul {x y : V p n} (d : _root_.Disjoint s t)
    (h : x ∈ grade p s i j) (g : y ∈ grade p t k l) :
    x*y ∈ grade p (s ∪ t) (i+k) (j+l) := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,rfl,rfl,rfl,rfl⟩ := hx
    induction g using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b,rfl,rfl,rfl,rfl⟩ := hy
      have hd : Sep a b := d
      rw [←hd.union,←deg_mul hd.left,←deg_mul hd.right]
      exact (pair_mul p hd).symm.mem (grade_pair p _)
    | zero => simp
    | add _ _ _ _ u v => rw [mul_add]; exact Submodule.add_mem _ u v
    | smul c _ _ u => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ u
  | zero => simp
  | add _ _ _ _ u v => rw [add_mul]; exact Submodule.add_mem _ u v
  | smul c _ _ u => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ u

theorem grade_comm {x : V p n} (a : Pair n) (h : x ∈ grade p s i j) :
    x*pair p a=eps p^(i*deg a.1+j*deg a.2) • (pair p a*x) := by
  induction h using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨b,rfl,rfl,rfl,rfl⟩ := hx
    exact pair_comm p _ _
  | zero => simp
  | add _ _ _ _ u v => rw [add_mul,mul_add,u,v,smul_add]
  | smul c _ _ u => rw [smul_mul_assoc,mul_smul_comm,u,smul_comm]

theorem deg_lt (hm : 0 < m) (x : Lab m) : deg x < m := by
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have := cyc_pos x
  rw [deg,Fintype.card_fin]
  omega
theorem diff (x : Lab m) : m-deg x=cyc x := by
  have h := cyc_le x
  rw [Nat.card_eq_fintype_card,Fintype.card_fin] at h
  rw [deg,Fintype.card_fin]; omega

theorem grain_mem (p : Bool) (hm : 0 < m) {q : Pair m} (hq : Joint q) :
    pair p q ∈ grain p m (deg q.1) (deg q.2) := by
  rw [grain,if_pos ⟨deg_lt hm _,deg_lt hm _⟩,diff,diff]
  exact atom_mem p (a:=cyc q.1) (b:=cyc q.2) ⟨⟨q,hq⟩,rfl,rfl⟩

theorem grain_ind {T : V p m → Prop} {x : V p m} (h : x ∈ grain p m i j)
    (gen : ∀ q : Pair m, Joint q → deg q.1=i → deg q.2=j → T (pair p q))
    (z : T 0) (add : ∀ y u, T y → T u → T (y+u))
    (smul : ∀ (c : ℂ) y, T y → T (c • y)) : T x := by
  rw [grain] at h
  split at h
  next l =>
    induction h using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨q,rfl⟩ := hy
      apply gen q.val.val q.val.property
      · rw [deg,Fintype.card_fin,q.property.1]; omega
      · rw [deg,Fintype.card_fin,q.property.2]; omega
    | zero => exact z
    | add _ _ _ _ a b => exact add _ _ a b
    | smul c _ _ a => exact smul c _ a
  rw [(Submodule.mem_bot ℂ).mp h]; exact z

theorem move_grade (hm : 2 ≤ m) (e : Fin m ↪ Fin n) (he : Set.range e=(s:Set _))
    {x : V p m} (h : x ∈ grain p m i j) : move p e x ∈ grade p s i j := by
  refine grain_ind (T:=fun y => move p e y ∈ grade p s i j) h ?_ ?_ ?_ ?_
  · intro q hq l r
    have t : labels (via e q)=s := Finset.coe_injective ((labels_range e hm hq).trans he)
    apply (move_pair p e q).mem
    have k := grade_pair p (via e q)
    rw [t,show deg (via e q).1=i from (via_deg e q.1).trans l,
      show deg (via e q).2=j from (via_deg e q.2).trans r] at k
    exact k
  · simp
  · intro _ _ u v; rw [map_add]; exact Submodule.add_mem _ u v
  · intro c _ u; rw [map_smul]; exact Submodule.smul_mem _ _ u
end
end OMA.S_arxiv_2602_21578.Words

namespace OMA.S_arxiv_2602_21578.Words
open _root_.OMA.S_arxiv_2602_21578.Flag
open Equiv Equiv.Perm _root_.OMA.S_arxiv_2602_21578.Count
open scoped Classical
noncomputable section
variable {m n i j k l : ℕ} {p d : Bool} {a b : Pair n} {s : Finset (Fin n)}

def Next (d : Bool) (i j k l : ℕ) := if d then k=i+1 ∧ j=l+1 else i=k+1 ∧ l=j+1
def Shift (d : Bool) (s : Finset (Fin n)) (i j : ℕ) (x : V p n) :=
  x ≠ 0 → ∃ k l, Next d i j k l ∧ x ∈ grade p s k l

theorem Next.unique {k' l' : ℕ} (h : Next d i j k l) (t : Next d i j k' l') :
    k=k' ∧ l=l' := by cases d <;> simp [Next] at * <;> omega

theorem Shift.add {x y : V p n} (h : Shift d s i j x) (t : Shift d s i j y) :
    Shift d s i j (x+y) := by
  by_cases hx : x=0
  · simpa [hx] using t
  by_cases hy : y=0
  · simpa [hy] using h
  obtain ⟨k,l,e,u⟩ := h hx
  obtain ⟨r,z,f,v⟩ := t hy
  obtain ⟨rfl,rfl⟩ := e.unique f
  exact fun _ => ⟨k,l,e,Submodule.add_mem _ u v⟩

theorem Shift.smul {x : V p n} (h : Shift d s i j x) (u : ℂ) :
    Shift d s i j (u • x) := by
  intro t
  obtain ⟨k,l,e,v⟩ := h (fun z => t (by rw [z,smul_zero]))
  exact ⟨k,l,e,Submodule.smul_mem _ _ v⟩

theorem Shift.zero (p d : Bool) (s : Finset (Fin n)) (i j : ℕ) :
    Shift (p:=p) d s i j 0 := fun h => (h rfl).elim

def track (p : Bool) (n : ℕ) := Classical.choice (exists_rail p n)
def route (p d : Bool) : Family p := fun n =>
  if d then (track p n).F else (track p n).E

theorem route_eqv (p d : Bool) : Equivariant (route p d) := by
  intro n i j
  cases d
  · exact (track p n).ec _ _
  · exact (track p n).fc _ _

theorem route_shift (d : Bool) (hm : 2 ≤ m) (e : Fin m ↪ Fin n) (he : Set.range e=(s:Set _))
    {x : V p m} (h : x ∈ grain p m i j) : Shift d s i j (move p e (route p d m i j x)) := by
  intro t
  cases d
  · cases i with
    | zero =>
      change move p e ((track p m).E 0 j x) ≠ 0 at t
      rw [Rail.e0,map_zero] at t; exact (t rfl).elim
    | succ i =>
      exact ⟨i,j+1,by simp [Next],move_grade hm e he ((track p m).em h)⟩
  · cases j with
    | zero =>
      change move p e ((track p m).F i 0 x) ≠ 0 at t
      rw [Rail.f0,map_zero] at t; exact (t rfl).elim
    | succ j =>
      exact ⟨i+1,j,by simp [Next],move_grade hm e he ((track p m).fm h)⟩

def seed (p d : Bool) (a : Pair n) :=
  subop (route p d) (labels a) (deg a.1) (deg a.2) (pair p a)

theorem seed_shift (p d : Bool) (ha : Block a) :
    Shift d (labels a) (deg a.1) (deg a.2) (seed p d a) := by
  obtain ⟨m,hm,e,q,hq,rfl⟩ := ha
  have t := (labels_range e hm hq).symm
  obtain ⟨u,_,hu⟩ := (move_pair p e q).symm
  rw [seed,hu,map_smul,subop_move (route_eqv _ _) _ _ t,
    show deg (via e q).1=deg q.1 from via_deg _ _,show deg (via e q).2=deg q.2 from via_deg _ _]
  exact (route_shift d hm e t (grain_mem p (by omega) hq)).smul u
end
end OMA.S_arxiv_2602_21578.Words

namespace OMA.S_arxiv_2602_21578.Words
open _root_.OMA.S_arxiv_2602_21578.Flag
open Equiv Equiv.Perm _root_.OMA.S_arxiv_2602_21578.Count
open scoped Classical
noncomputable section
variable {n m i j : ℕ} {p d : Bool} {a b x y : Pair n}

theorem exists_term (p d : Bool) (a x : Pair n) : ∃ v : V p n, (¬ Factor a x → v=0) ∧
    ∀ b, Sep a b → x=a*b → ∀ u : ℂ, pair p x = u • (pair p a * pair p b) →
      v=u • eps p^(deg b.1) • (seed p d a*pair p b) := by
  by_cases h : Factor a x
  · obtain ⟨b,l,rfl⟩ := h
    obtain ⟨u,_,hu⟩ := pair_mul p l
    refine ⟨u • eps p^(deg b.1) • (seed p d a*pair p b),fun t => (t ⟨_,l,rfl⟩).elim,?_⟩
    intro c _ e v hv
    have ec : b=c := mul_left_cancel e
    subst c
    have hn : pair p a * pair p b ≠ 0 := by
      intro e
      rw [e,smul_zero] at hu
      exact (pair_indep p n).ne_zero _ hu
    rw [smul_left_injective ℂ hn (hu.symm.trans hv)]
  exact ⟨0,fun _ => rfl,fun b l e => (h ⟨_,l,e⟩).elim⟩

def term (p d : Bool) (a : Pair n) : Op (V p n) :=
  (basis p n).constr ℂ (fun x => (exists_term p d a x).choose)

theorem term_pair (p d : Bool) (a x : Pair n) :
    term p d a (pair p x) = (exists_term p d a x).choose := by
  conv_lhs => rw [term,←basis_apply p x,Module.Basis.constr_basis]

theorem term_none (p d : Bool) (h : ¬Factor a x) : term p d a (pair p x)=0 := by
  rw [term_pair]; exact (exists_term p d a x).choose_spec.1 h

theorem term_product (p d : Bool) (h : Sep a b) :
    term p d a (pair p a * pair p b) = eps p^(deg b.1) • (seed p d a * pair p b) := by
  obtain ⟨u,hu,e⟩ := pair_mul p h
  apply smul_right_injective _ hu
  dsimp only
  rw [←map_smul,←e,term_pair]
  exact (exists_term p d a (a*b)).choose_spec.2 b h rfl u e

theorem term_self (p d : Bool) (a : Pair n) : term p d a (pair p a)=seed p d a := by
  have l : pair p (1 : Pair n) = 1 := by simp only [pair,Prod.fst_one,Prod.snd_one,vec_one]; rfl
  simpa only [l,mul_one,Prod.fst_one,deg_one,pow_zero,one_smul] using
    term_product p d (a:=a) (b:=1) (by simp [Sep])

theorem term_left (p d : Bool) (h : Sep x y) (t : Factor a x) :
    term p d a (pair p x * pair p y) =
      eps p^(deg y.1) • (term p d a (pair p x) * pair p y) := by
  obtain ⟨b,l,rfl⟩ := t
  rw [Sep,l.union,Finset.disjoint_union_left] at h
  have k : Sep b y := h.2
  obtain ⟨u,_,e⟩ := pair_mul p l
  obtain ⟨v,_,f⟩ := (pair_mul p k).symm
  rw [e,smul_mul_assoc,map_smul,map_smul,term_product p d l,mul_assoc,f,mul_smul_comm,
    map_smul,term_product p d (l.mul h.1 k),Prod.fst_mul,deg_mul k.left,
    smul_mul_assoc,smul_mul_assoc,mul_assoc,f,mul_smul_comm]
  simp only [smul_smul,pow_add]
  ring_nf

theorem term_shift (p d : Bool) (ha : Block a) (x : Pair n) :
    Shift d (labels x) (deg x.1) (deg x.2) (term p d a (pair p x)) := by
  by_cases t : Factor a x
  · obtain ⟨b,l,rfl⟩ := t
    obtain ⟨u,_,e⟩ := pair_mul p l
    rw [e,map_smul,term_product p d l,l.union,Prod.fst_mul,Prod.snd_mul,deg_mul l.left,deg_mul l.right]
    apply Shift.smul
    apply Shift.smul
    intro hn
    obtain ⟨k,r,h,m⟩ := seed_shift p d ha (left_ne_zero_of_mul hn)
    exact ⟨k+deg b.1,r+deg b.2,by cases d <;> simp [Next] at h ⊢ <;> omega,
      grade_mul l m (grade_pair p _)⟩
  rw [term_none p d t]
  exact Shift.zero _ _ _ _ _
end
end OMA.S_arxiv_2602_21578.Words

namespace OMA.S_arxiv_2602_21578.Words
open _root_.OMA.S_arxiv_2602_21578.Flag
open Equiv Equiv.Perm _root_.OMA.S_arxiv_2602_21578.Count
open scoped Classical
noncomputable section
variable {n m i j k l : ℕ} {p d : Bool} {a b x y : Pair n}

theorem eps_even (p : Bool) (n m : ℕ) : eps p^(2*n+m)=eps p^m := by
  have h : (eps p)^2=1 := by cases p <;> simp [eps]
  rw [pow_add,pow_mul,h,one_pow,one_mul]

theorem Next.sign (p : Bool) (h : Next d i j k l) (r s : ℕ) :
    eps p^(r*i+s*j) * eps p^r * eps p^(k*r+l*s)=eps p^s := by
  rw [←pow_add,←pow_add]
  cases d <;> simp [Next] at h
  · obtain ⟨rfl,rfl⟩ := h
    rw [show r*(k+1)+s*j+r+(k*r+(j+1)*s) = 2*(r*(k+1)+s*j)+s by ring,eps_even]
  · obtain ⟨rfl,rfl⟩ := h
    rw [show r*i+s*(l+1)+r+((i+1)*r+l*s) = 2*(r*(i+1)+s*l)+s by ring,eps_even]

theorem term_right (p d : Bool) (ha : Block a) (h : Sep x y) (t : Factor a y) :
    term p d a (pair p x * pair p y) =
      eps p^(deg x.2) • (pair p x * term p d a (pair p y)) := by
  rw [pair_comm,map_smul,term_left p d h.symm t]
  by_cases z : term p d a (pair p y)=0
  · simp [z]
  obtain ⟨k,l,e,f⟩ := term_shift p d ha y z
  rw [grade_comm x f,smul_smul,smul_smul,e.sign]

theorem term_rule (p d : Bool) (ha : Block a) (h : Sep x y) :
    term p d a (pair p x * pair p y) =
      eps p^(deg y.1) • (term p d a (pair p x) * pair p y) +
      eps p^(deg x.2) • (pair p x * term p d a (pair p y)) := by
  by_cases t : Factor a x
  · rw [term_left p d h t,term_none p d (ha.exclusive h t),mul_zero,smul_zero,add_zero]
  rw [term_none p d t,zero_mul,smul_zero,zero_add]
  by_cases u : Factor a y
  · exact term_right p d ha h u
  obtain ⟨c,_,e⟩ := (pair_mul p h).symm
  rw [e,map_smul,term_none p d (fun g => (ha.divide h g).elim t u),
    term_none p d u,mul_zero,smul_zero,smul_zero]
end
end OMA.S_arxiv_2602_21578.Words

namespace OMA.S_arxiv_2602_21578.Words
open _root_.OMA.S_arxiv_2602_21578.Flag
open Equiv Equiv.Perm _root_.OMA.S_arxiv_2602_21578.Count
open scoped Classical
noncomputable section
variable {n i j k l : ℕ} {p d : Bool} {a b x y : Pair n} {s t : Finset (Fin n)}

def D (p d : Bool) (n : ℕ) : Op (V p n) :=
  ∑ a : {a : Pair n // Block a}, term p d a.val

theorem D_pair (p d : Bool) (ha : Block a) :
    D p d n (pair p a) = seed p d a := by
  rw [D,LinearMap.sum_apply,Finset.sum_eq_single (⟨a,ha⟩ : {a : Pair n // Block a})]
  · exact term_self _ _ _
  · intro b _ h
    exact term_none _ _ (fun g => h (Subtype.ext (b.property.eq ha g)))
  · simp

theorem D_unit (p d : Bool) (n : ℕ) : D p d n (pair p (1 : Pair n))=0 := by
  rw [D,LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro a _
  apply term_none
  intro h
  obtain ⟨i,hi⟩ := a.property.nonempty
  have := h.le hi
  simp at this

theorem D_pair_rule (p d : Bool) (h : Sep x y) :
    D p d n (pair p x * pair p y) =
      eps p^(deg y.1) • (D p d n (pair p x) * pair p y) +
      eps p^(deg x.2) • (pair p x * D p d n (pair p y)) := by
  simp only [D,LinearMap.sum_apply,Finset.sum_mul,Finset.mul_sum,Finset.smul_sum,
    ←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => term_rule p d a.property h

theorem D_shift (d : Bool) {u : V p n} (hu : u ∈ grade p s i j) :
    Shift d s i j (D p d n u) := by
  induction hu using Submodule.span_induction with
  | mem _ hu =>
    obtain ⟨a,rfl,rfl,rfl,rfl⟩ := hu
    rw [D,LinearMap.sum_apply]
    generalize (Finset.univ : Finset {a : Pair n // Block a}) = U
    induction U using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact Shift.zero _ _ _ _ _
    | insert b U hb ih =>
      rw [Finset.sum_insert hb]
      exact (term_shift p d b.property a).add ih
  | zero => rw [map_zero]; exact Shift.zero _ _ _ _ _
  | add _ _ _ _ h g => rw [map_add]; exact h.add g
  | smul c _ _ h => rw [map_smul]; exact h.smul c

theorem D_rule (d : Bool) {u v : V p n} (h : _root_.Disjoint s t)
    (hu : u ∈ grade p s i j) (hv : v ∈ grade p t k l) :
    D p d n (u*v) = eps p^k • (D p d n u*v) + eps p^j • (u*D p d n v) := by
  induction hu using Submodule.span_induction with
  | mem _ hu =>
    obtain ⟨a,rfl,rfl,rfl,rfl⟩ := hu
    induction hv using Submodule.span_induction with
    | mem _ hv =>
      obtain ⟨b,rfl,rfl,rfl,rfl⟩ := hv
      exact D_pair_rule p d h
    | zero => simp
    | add _ _ _ _ e f => rw [mul_add,map_add,e,f,map_add,mul_add,mul_add,smul_add,smul_add]; abel
    | smul c _ _ e =>
      rw [mul_smul_comm,map_smul,e,smul_add,map_smul,mul_smul_comm,mul_smul_comm,
        smul_comm c,smul_comm c]
  | zero => simp
  | add _ _ _ _ e f => rw [add_mul,map_add,e,f,map_add,add_mul,add_mul,smul_add,smul_add]; abel
  | smul c _ _ e =>
    rw [smul_mul_assoc,map_smul,e,smul_add,map_smul,smul_mul_assoc,smul_mul_assoc,
      smul_comm c,smul_comm c]
end
end OMA.S_arxiv_2602_21578.Words

namespace OMA.S_arxiv_2602_21578.Words
open _root_.OMA.S_arxiv_2602_21578.Flag
open Equiv Equiv.Perm _root_.OMA.S_arxiv_2602_21578.Count
open scoped Classical
noncomputable section
variable {n m i j : ℕ} {p d : Bool} {a b x y : Pair n} {q : Pair m}

theorem D_move (d : Bool) (hm : 2 ≤ m) (e : Fin m ↪ Fin n)
    {u : V p m} (hu : u ∈ grain p m i j) :
    D p d n (move p e u) = move p e (route p d m i j u) := by
  refine grain_ind (T:=fun v => D p d n (move p e v)=move p e (route p d m i j v))
    hu ?_ ?_ ?_ ?_
  · intro q hq h t
    have l : Block (via e q) := ⟨m,hm,e,q,hq,rfl⟩
    obtain ⟨z,_,hz⟩ := move_pair p e q
    rw [hz,map_smul,D_pair _ _ l,seed,←map_smul,←hz,
      subop_move (route_eqv p d) _ e (labels_range e hm hq).symm,
      show deg (via e q).1=i from (via_deg e q.1).trans h,
      show deg (via e q).2=j from (via_deg e q.2).trans t]
  · simp
  · intro x y l r; rw [map_add,map_add,l,r,map_add,map_add]
  · intro c y l; rw [map_smul,map_smul,l,map_smul,map_smul]

def com (p : Bool) (n : ℕ) : Op (V p n) :=
  D p false n * D p true n - D p true n * D p false n

theorem com_apply (x : V p n) : com p n x =
    D p false n (D p true n x) - D p true n (D p false n x) := rfl

theorem com_block (p : Bool) (ha : Block a) :
    com p n (pair p a)= ((deg a.2:ℂ)-deg a.1) • pair p a := by
  obtain ⟨m,hm,e,q,hq,rfl⟩ := ha
  obtain ⟨z,_,hz⟩ := (move_pair p e q).symm
  have h := grain_mem p (show 0 < m by omega) hq
  rw [hz,map_smul,com_apply,D_move _ hm e h,D_move _ hm e h,
    show deg (via e q).1=deg q.1 from via_deg _ _,show deg (via e q).2=deg q.2 from via_deg _ _]
  change z • (D p false n (move p e ((track p m).F _ _ (pair p q))) -
    D p true n (move p e ((track p m).E _ _ (pair p q)))) = _
  rw [D_move _ hm e ((track p m).fm h),D_move _ hm e ((track p m).em h),←map_sub]
  have t := (track p m).bracket h
  simp only [route,Bool.false_eq_true,↓reduceIte,t,map_smul]
  rw [smul_comm]
end
end OMA.S_arxiv_2602_21578.Words

namespace OMA.S_arxiv_2602_21578.Words
open _root_.OMA.S_arxiv_2602_21578.Flag
open Equiv Equiv.Perm _root_.OMA.S_arxiv_2602_21578.Count
open scoped Classical
noncomputable section
variable {n i j k l : ℕ} {p d : Bool} {a b x y : Pair n} {s t : Finset (Fin n)}

theorem eps_twice (p : Bool) (i : ℕ) (u : V p n) : eps p^i • eps p^i • u=u := by
  rw [smul_smul,←pow_add,show i+i=2*i+0 by omega,eps_even,pow_zero,one_smul]

theorem Next.powers (p : Bool) (h : Next d i j k l) :
    eps p^k=eps p^(i+1) ∧ eps p^l=eps p^(j+1) := by
  have r (m : ℕ) : eps p^(m+1+1) = eps p^m := by
    rw [show m+1+1=2*1+m by omega,eps_even]
  cases d <;> simp [Next] at h <;> obtain ⟨rfl,rfl⟩ := h <;> simp [r]

theorem D_double (c d : Bool) {u v : V p n} (h : _root_.Disjoint s t)
    (hu : u ∈ grade p s i j) (hv : v ∈ grade p t k l) :
    D p c n (D p d n (u*v)) = D p c n (D p d n u)*v + u*D p c n (D p d n v) +
      eps p^(k+j+1) • (D p d n u*D p c n v + D p c n u*D p d n v) := by
  have a : D p c n (D p d n u*v) = eps p^k • (D p c n (D p d n u)*v) +
      eps p^(j+1) • (D p d n u*D p c n v) := by
    by_cases z : D p d n u = 0
    · simp [z]
    obtain ⟨_,_,e,f⟩ := D_shift d hu z
    rw [D_rule c h f hv,(e.powers p).2]
  have b : D p c n (u*D p d n v) = eps p^(k+1) • (D p c n u*D p d n v) +
      eps p^j • (u*D p c n (D p d n v)) := by
    by_cases z : D p d n v = 0
    · simp [z]
    obtain ⟨_,_,e,f⟩ := D_shift d hv z
    rw [D_rule c h hu f,(e.powers p).1]
  rw [D_rule d h hu hv,map_add,map_smul,map_smul,a,b,smul_add,smul_add,smul_add,
    eps_twice,eps_twice,smul_smul,smul_smul,←pow_add,←pow_add,
    show k+(j+1)=k+j+1 by omega,show j+(k+1)=k+j+1 by omega]
  abel

theorem com_rule {u v : V p n} (h : _root_.Disjoint s t)
    (hu : u ∈ grade p s i j) (hv : v ∈ grade p t k l) :
    com p n (u*v)=com p n u*v+u*com p n v := by
  rw [com_apply,D_double _ _ h hu hv,D_double _ _ h hu hv,
    add_comm (D p false n u*D p true n v),com_apply,com_apply,sub_mul,mul_sub]
  abel
end
end OMA.S_arxiv_2602_21578.Words

namespace OMA.S_arxiv_2602_21578.Words
open _root_.OMA.S_arxiv_2602_21578.Flag
open Equiv Equiv.Perm _root_.OMA.S_arxiv_2602_21578.Count
open scoped Classical
noncomputable section
variable {n i j k l : ℕ} {p d : Bool} {s : Finset (Fin n)}

theorem com_pair (p : Bool) (a : Pair n) :
    com p n (pair p a)=((deg a.2:ℂ)-deg a.1) • pair p a := by
  induction a using by_blocks with
  | unit => rw [com_apply,D_unit,D_unit]; simp
  | step a b ha h ih =>
    obtain ⟨u,_,e⟩ := pair_mul p h
    rw [e,map_smul,com_rule h (grade_pair p a) (grade_pair p b),com_block p ha,ih,
      smul_mul_assoc,mul_smul_comm,←add_smul,Prod.fst_mul,Prod.snd_mul,deg_mul h.left,
      deg_mul h.right,Nat.cast_add,Nat.cast_add,smul_comm u]
    congr 2
    ring

theorem com_grade {x : V p n} (h : x ∈ grade p s i j) :
    com p n x=((j:ℂ)-i) • x := by
  induction h using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨a,rfl,rfl,rfl,rfl⟩ := hx
    exact com_pair p _
  | zero => simp
  | add _ _ _ _ a b => rw [map_add,a,b,smul_add]
  | smul c _ _ a => rw [map_smul,a,smul_comm]

theorem D_lower {x : V p n} (h : x ∈ grade p s i j) :
    D p true n x ∈ grade p s (i+1) (j-1) := by
  by_cases z : D p true n x=0
  · rw [z]; exact Submodule.zero_mem _
  obtain ⟨k,l,e,f⟩ := D_shift true h z
  simp [Next] at e
  rwa [←e.1,e.2,Nat.add_sub_cancel]

theorem kill {i j : ℕ} {x : V p n} (h : x ∈ grade p s i j) (w : i<j) (c : ℕ)
    (e : D p false n (D p true n x) = -(c:ℂ) • x) : x=0 := by
  have z : D p true n (D p false n x) = -((c+(j-i):ℕ):ℂ) • x := by
    have a := com_grade h
    rw [com_apply,e] at a
    rw [Nat.cast_add,Nat.cast_sub w.le,neg_add,add_smul,neg_smul ((j:ℂ)-i),
      ←sub_eq_add_neg]
    rw [←a]; abel
  have hz : D p false n x = 0 := by
    by_contra t
    obtain ⟨k,l,r,u⟩ := D_shift false h t
    simp [Next] at r
    exact t (kill u (by omega) (c+(j-i)) (by rw [z,map_smul]))
  rw [hz,map_zero] at z
  exact (smul_eq_zero.mp z.symm).resolve_left (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega)))
termination_by i
decreasing_by simp [Next] at *; omega

theorem D_injective (h : i<j) {x y : V p n} (hx : x ∈ grade p s i j)
    (hy : y ∈ grade p s i j) (e : D p true n x=D p true n y) : x=y := by
  apply sub_eq_zero.mp
  apply kill (Submodule.sub_mem _ hx hy) h 0
  rw [map_sub,e,sub_self,map_zero]
  simp
end
end OMA.S_arxiv_2602_21578.Words

namespace OMA.S_arxiv_2602_21578.Words
open _root_.OMA.S_arxiv_2602_21578.Flag
open Equiv Equiv.Perm _root_.OMA.S_arxiv_2602_21578.Count
open scoped Classical TensorProduct
noncomputable section
variable {n m i j : ℕ} {p d : Bool} {a b : Pair n}

theorem move_mul (p : Bool) (e : Fin n ↪ Fin m) (u v : V p n) :
    move p e (u*v)=move p e u*move p e v := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul z w => simp only [move,Algebra.TensorProduct.tmul_mul_tmul,TensorProduct.map_tmul,along_mul]
    | add _ _ h k => rw [mul_add,map_add,h,k,map_add,mul_add]
  | add _ _ h k => rw [add_mul,map_add,h,k,map_add,add_mul]

theorem move_mem (p : Bool) (e : Fin n ↪ Fin m) (a : Pair n) :
    move p e (pair p a) ∈ grade p ((labels a).map e) (deg a.1) (deg a.2) := by
  apply (move_pair p e _).mem
  have t := grade_pair p (via e a)
  rw [labels_via,show deg (via e a).1=deg a.1 from via_deg _ _,
    show deg (via e a).2=deg a.2 from via_deg _ _] at t
  exact t

theorem natural_block (p d : Bool) (e : Fin n ↪ Fin m) (ha : Block a) :
    D p d m (move p e (pair p a)) = move p e (D p d n (pair p a)) := by
  obtain ⟨k,hk,f,q,hq,rfl⟩ := ha
  obtain ⟨u,_,hu⟩ := (move_pair p f q).symm
  have h := grain_mem p (show 0 < k by omega) hq
  rw [hu,map_smul,map_smul,map_smul,map_smul,move_comp,D_move _ hk _ h,D_move _ hk _ h,move_comp]

theorem natural_pair (p d : Bool) (e : Fin n ↪ Fin m) (a : Pair n) :
    D p d m (move p e (pair p a)) = move p e (D p d n (pair p a)) := by
  induction a using by_blocks with
  | unit =>
    obtain ⟨u,_,h⟩ := move_pair p e (1 : Pair n)
    have t : via e 1 = 1 := Prod.ext (map_one (viaEmbeddingHom e)) (map_one (viaEmbeddingHom e))
    rw [h,t,map_smul,D_unit,D_unit,smul_zero,map_zero]
  | step a b ha h ih =>
    obtain ⟨u,_,hu⟩ := pair_mul p h
    have l := D_rule d ((Finset.disjoint_map e).mpr h) (move_mem p e a) (move_mem p e b)
    rw [hu,map_smul,map_smul,map_smul,map_smul,move_mul,l,D_pair_rule p d h,map_add,
      map_smul,map_smul,move_mul,move_mul,ih,natural_block p d e ha]

theorem D_central (p d : Bool) (n : ℕ) : Central (action p n) (D p d n) := by
  intro g
  have h : (D p d n).comp (action p n g) = (action p n g).comp (D p d n) := by
    apply (basis p n).ext
    intro a
    rw [basis_apply]
    exact natural_pair p d g.toEmbedding a
  exact fun x => DFunLike.congr_fun h x
end
end OMA.S_arxiv_2602_21578.Words

namespace OMA.S_arxiv_2602_21578.Words
open _root_.OMA.S_arxiv_2602_21578.Flag
open Equiv Equiv.Perm _root_.OMA.S_arxiv_2602_21578.Count
open scoped Classical TensorProduct
noncomputable section
variable {n i j k l : ℕ} {p : Bool} {a : Pair n} {s t : Set (Fin n)}

def want (i j k l : ℕ) (s t : Set (Fin n)) : Prop := k=i ∧ l=j ∧ s ∪ t=Set.univ

def selected (p : Bool) (n i j : ℕ) : Module.End ℂ (V p n) :=
  (basis p n).constr ℂ (fun a =>
    if want (n:=n) i j (deg a.1) (deg a.2) a.1.support a.2.support then pair p a else 0)

theorem selected_pair (p : Bool) (i j : ℕ) (a : Pair n) : selected p n i j (pair p a) =
    if want (n:=n) i j (deg a.1) (deg a.2) a.1.support a.2.support then pair p a else 0 := by
  conv_lhs => rw [selected,←basis_apply p a,Module.Basis.constr_basis]

theorem selected_mem (p : Bool) (i j : ℕ) (x : V p n) :
    selected p n i j x ∈ grade p Finset.univ i j := by
  have h : ⊤ ≤ (grade p Finset.univ i j).comap (selected p n i j) := by
    rw [← (basis p n).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    rw [SetLike.mem_coe,Submodule.mem_comap,basis_apply,selected_pair]
    split
    next h =>
      obtain ⟨rfl,rfl,t⟩ := h
      have q : labels a=Finset.univ := Finset.coe_injective (by rw [labels,Finset.coe_union,t,Finset.coe_univ])
      rw [←q]; exact grade_pair p _
    exact Submodule.zero_mem _
  exact h (Submodule.mem_top (x:=x))

theorem selected_id {x : V p n} (h : x ∈ grade p Finset.univ i j) : selected p n i j x=x := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,ha,rfl,rfl,rfl⟩ := h
    rw [selected_pair,if_pos]
    exact ⟨rfl,rfl,by rw [←Finset.coe_union,←Finset.coe_univ]; exact congrArg (fun a : Finset (Fin n) => (a : Set (Fin n))) ha⟩
  | zero => exact map_zero _
  | add _ _ _ _ e f => rw [map_add,e,f]
  | smul c _ _ e => rw [map_smul,e]

def exactCut (p : Bool) (s : Set (Fin n)) (i : ℕ) :=
  cut p (fun k u => k=i ∧ u=s)

theorem exactCut_cell {x : Alg p n} (h : x ∈ cell p s i) (t : Set (Fin n)) (k : ℕ) :
    exactCut p t k x = if i=k ∧ s=t then x else 0 := by
  rw [exactCut,cut_cell _ h]; split <;> rfl

def box (p : Bool) (s t : Set (Fin n)) (k l : ℕ) :=
  TensorProduct.map (exactCut p s k) (exactCut p t l)

theorem select_box (p : Bool) (s t : Set (Fin n)) (i j k l : ℕ) :
    (selected p n i j).comp (box p s t k l) =
      if want i j k l s t then box p s t k l else 0 := by
  apply (basis p n).ext
  intro a
  rw [basis_apply,LinearMap.comp_apply]
  have u : box p s t k l (pair p a)=
      if (deg a.1=k ∧ (a.1.support:Set _)=s) ∧ (deg a.2=l ∧ (a.2.support:Set _)=t)
      then pair p a else 0 := by
    rw [box,pair,TensorProduct.map_tmul,exactCut_cell (vec_cell p a.1),exactCut_cell (vec_cell p a.2)]
    split_ifs <;> simp_all only [TensorProduct.zero_tmul,TensorProduct.tmul_zero] <;> tauto
  rw [u]
  split
  next h =>
    obtain ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩ := h
    rw [selected_pair]; split <;> simp_all
  next h => split <;> simp [u,h]

def purePair (p : Bool) (w z : Word n) := wv p w ⊗ₜ[ℂ] wv p z

theorem selected_words (p : Bool) (i j : ℕ) (w z : Word n) :
    selected p n i j (purePair p w z) =
      if want i j w.length z.length (supp w) (supp z) then purePair p w z else 0 := by
  have h := DFunLike.congr_fun (select_box p (supp w) (supp z) i j w.length z.length) (purePair p w z)
  have e : box p (supp w) (supp z) w.length z.length (purePair p w z)=purePair p w z := by
    rw [box,purePair,TensorProduct.map_tmul,exactCut_cell (enters p w),exactCut_cell (enters p z),
      if_pos ⟨rfl,rfl⟩,if_pos ⟨rfl,rfl⟩]
  rw [LinearMap.comp_apply,e] at h
  split_ifs at h ⊢ <;> simpa only [e,LinearMap.zero_apply] using h
end
end OMA.S_arxiv_2602_21578.Words

namespace OMA.S_arxiv_2602_21578.Words
open _root_.OMA.S_arxiv_2602_21578.Flag
open Equiv Equiv.Perm _root_.OMA.S_arxiv_2602_21578.Count
open scoped Classical TensorProduct
noncomputable section
variable {n i j k l : ℕ} {p : Bool}

def introduce (p : Bool) (n i j : ℕ) : FreeSpace n i j →ₗ[ℚ] V p n :=
  Finsupp.linearCombination ℚ (fun t : WordPair n i j => selected p n i j (purePair p t.val.1 t.val.2))

theorem introduce_raw (p : Bool) (i j : ℕ) (w z : Word n) :
    introduce p n i j (wordPairVector n i j w z) = selected p n i j (purePair p w z) := by
  by_cases h : w.length=i ∧ z.length=j
  · rw [wordPairVector,dif_pos h]; simp [introduce]
  rw [wordPairVector,dif_neg h,map_zero,selected_words,if_neg (fun t => h ⟨t.1,t.2.1⟩)]

theorem app_linear {U : Type} [AddCommGroup U] [Module ℂ U] [Module ℚ U]
    (L : Alg p n →ₗ[ℂ] U) : Respects p (fun w => L (wv p w)) := by
  intro A B t ht
  have e := congrArg L (wv_ok p n A B t ht)
  simpa only [map_zero,map_list_sum,List.map_map,Function.comp_def,map_rat_smul] using e

theorem introduce_ok (p : Bool) (n i j : ℕ) :
    relationSpace p n i j ≤ LinearMap.ker (introduce p n i j) := by
  apply Submodule.span_le.mpr
  intro x hx
  rw [SetLike.mem_coe,LinearMap.mem_ker]
  rcases hx with ⟨w,z,⟨a,ha⟩,rfl⟩ | ⟨A,B,z,t,ht,rfl⟩ | ⟨w,A,B,t,ht,rfl⟩
  · rw [introduce_raw,selected_words,if_neg]
    intro h
    have e : supp (w++z) = Set.univ := (supp_append w z).trans h.2.2
    exact ha (show a ∈ supp (w++z) by rw [e]; trivial)
  · simp only [map_list_sum,List.map_map,Function.comp_def,map_smul,introduce_raw]
    exact app_linear ((selected p n i j).comp
      ((TensorProduct.mk ℂ (Alg p n) (Alg p n)).flip (wv p z))) A B t ht
  · simp only [map_list_sum,List.map_map,Function.comp_def,map_smul,introduce_raw]
    exact app_linear ((selected p n i j).comp (TensorProduct.mk ℂ _ _ (wv p w))) A B t ht

def frontQ (p : Bool) (n i j : ℕ) : FIHomology p n i j →ₗ[ℚ] V p n :=
  (relationSpace p n i j).liftQ (introduce p n i j) (introduce_ok p n i j)

def front (p : Bool) (n i j : ℕ) : Graded p n i j →ₗ[ℂ] V p n :=
  TensorProduct.AlgebraTensorModule.lift (LinearMap.toSpanSingleton ℂ _ (frontQ p n i j))

def cls (p : Bool) (i j : ℕ) (w z : Word n) : Graded p n i j :=
  (1:ℂ) ⊗ₜ[ℚ] gen p i j w z

theorem front_cls (p : Bool) (i j : ℕ) (w z : Word n) :
    front p n i j (cls p i j w z) = selected p n i j (purePair p w z) := by
  rw [front,cls,TensorProduct.AlgebraTensorModule.lift_tmul,LinearMap.toSpanSingleton_apply_one]
  exact introduce_raw p i j w z

theorem cls_zero (p : Bool) (i j : ℕ) (w z : Word n) (h : ¬want i j w.length z.length (supp w) (supp z)) :
    cls p i j w z=0 := by
  by_cases l : w.length=i ∧ z.length=j
  · have t : ∃ a, ¬ UsesLabel a (w++z) := by
      by_contra! e
      apply h
      exact ⟨l.1,l.2,by rw [←supp_append]; exact Set.eq_univ_of_forall e⟩
    have m : wordPairVector n i j w z ∈ relationSpace p n i j :=
      Submodule.subset_span (.inl ⟨w,z,t,rfl⟩)
    have e : gen p i j w z=0 := (Submodule.Quotient.mk_eq_zero _).mpr m
    rw [cls,e,TensorProduct.tmul_zero]
  simp [cls,gen,wordPairVector,l]
end
end OMA.S_arxiv_2602_21578.Words

namespace OMA.S_arxiv_2602_21578.Words
open _root_.OMA.S_arxiv_2602_21578.Flag
open Equiv Equiv.Perm _root_.OMA.S_arxiv_2602_21578.Count
open scoped Classical TensorProduct
noncomputable section
variable {n i j k l : ℕ} {p : Bool}
variable {U : Type} [AddCommGroup U] [Module ℂ U]

theorem ext_alg {f g : Alg p n →ₗ[ℂ] U} (h : ∀ w, f (wv p w)=g (wv p w)) : f=g := by
  apply LinearMap.ext
  intro x
  induction x using inductionAlg with
  | b w => exact h w
  | z => simp
  | a _ _ l r => rw [map_add,map_add,l,r]
  | s _ _ l => rw [map_smul,map_smul,l]

theorem cls_left (p : Bool) (i j : ℕ) (z : Word n) :
    Respects p (fun w => cls p i j w z) := by
  let L : FIHomology p n i j →ₗ[ℚ] Graded p n i j := TensorProduct.mk ℚ ℂ _ 1
  change Respects p (fun w : Word n => L (gen p i j w z))
  intro A B t h
  have e := congrArg L (gen_left p i j z A B t h)
  simpa only [map_list_sum,List.map_map,Function.comp_def,map_smul,map_zero] using e

theorem cls_right (p : Bool) (i j : ℕ) (w : Word n) : Respects p (cls p i j w) := by
  let L : FIHomology p n i j →ₗ[ℚ] Graded p n i j := TensorProduct.mk ℚ ℂ _ 1
  change Respects p (fun z : Word n => L (gen p i j w z))
  intro A B t h
  have e := congrArg L (gen_right p i j w A B t h)
  simpa only [map_list_sum,List.map_map,Function.comp_def,map_smul,map_zero] using e

def row (p : Bool) (i j : ℕ) (w : Word n) := draw (cls_right p i j w)
theorem row_ok (p : Bool) (n i j : ℕ) : Respects p (@row n p i j) := by
  intro A B t h
  apply ext_alg
  intro z
  let L := LinearMap.applyₗ (R:=ℂ) (M₂:=Graded p n i j) (wv p z)
  change L _ = 0
  rw [map_list_sum,List.map_map]
  have e (w : Word n) : L (row p i j w)=cls p i j w z := draw_apply (cls_right p i j w) _
  simpa only [Function.comp_def,map_rat_smul,e] using cls_left p i j z A B t h

def back (p : Bool) (n i j : ℕ) : V p n →ₗ[ℂ] Graded p n i j :=
  TensorProduct.lift (draw (row_ok p n i j))

theorem back_pure (p : Bool) (i j : ℕ) (w z : Word n) :
    back p n i j (purePair p w z) = cls p i j w z := by
  rw [back,purePair,TensorProduct.lift.tmul,draw_apply,row,draw_apply]

theorem ext_pair {f g : V p n →ₗ[ℂ] U} (h : ∀ w z, f (purePair p w z)=g (purePair p w z)) :
    f=g := by
  apply TensorProduct.ext'
  intro x y
  induction x using inductionAlg with
  | b w =>
    induction y using inductionAlg with
    | b z => exact h w z
    | z => simp
    | a _ _ l r => rw [TensorProduct.tmul_add,map_add,map_add,l,r]
    | s _ _ l => rw [TensorProduct.tmul_smul,map_smul,map_smul,l]
  | z => simp
  | a _ _ l r => rw [TensorProduct.add_tmul,map_add,map_add,l,r]
  | s _ _ l => rw [←TensorProduct.smul_tmul',map_smul,map_smul,l]

theorem front_back (p : Bool) (n i j : ℕ) :
    (front p n i j).comp (back p n i j) = selected p n i j := by
  apply ext_pair
  intro w z
  rw [LinearMap.comp_apply,back_pure,front_cls]
end
end OMA.S_arxiv_2602_21578.Words

namespace OMA.S_arxiv_2602_21578.Words
open _root_.OMA.S_arxiv_2602_21578.Flag
open Equiv Equiv.Perm _root_.OMA.S_arxiv_2602_21578.Count
open scoped Classical TensorProduct
noncomputable section
variable {n i j k l : ℕ} {p : Bool}
variable {U : Type} [AddCommGroup U] [Module ℂ U] [Module ℚ U] [IsScalarTower ℚ ℂ U]

theorem ext_cls {f g : Graded p n i j →ₗ[ℂ] U}
    (h : ∀ w z, f (cls p i j w z)=g (cls p i j w z)) : f=g := by
  let L : FIHomology p n i j →ₗ[ℚ] Graded p n i j := TensorProduct.mk ℚ ℂ _ 1
  let S := (LinearMap.ker (f-g)).restrictScalars ℚ
  have t : S.comap L=⊤ := by
    apply gen_spans
    intro w z
    change (f-g) (cls p i j w z)=0
    rw [LinearMap.sub_apply,h,sub_self]
  apply TensorProduct.AlgebraTensorModule.ext
  intro c x
  have e : x ∈ S.comap L := by rw [t]; trivial
  change (f-g) ((1:ℂ) ⊗ₜ[ℚ] x)=0 at e
  rw [LinearMap.sub_apply,sub_eq_zero] at e
  have l : c ⊗ₜ[ℚ] x = c • ((1:ℂ) ⊗ₜ[ℚ] x) := by rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  rw [l,map_smul,map_smul,e]

theorem back_front (p : Bool) (n i j : ℕ) :
    (back p n i j).comp (front p n i j) = LinearMap.id := by
  apply ext_cls
  intro w z
  rw [LinearMap.comp_apply,front_cls,selected_words,LinearMap.id_apply]
  split
  · exact back_pure _ _ _ _ _
  next t => rw [map_zero,cls_zero _ _ _ _ _ t]

theorem front_mem {x : Graded p n i j} : front p n i j x ∈ grade p Finset.univ i j := by
  have h := selected_mem p i j (front p n i j x)
  rw [←front_back,LinearMap.comp_apply,←LinearMap.comp_apply (back p n i j),back_front] at h
  exact h

theorem front_inj (p : Bool) (n i j : ℕ) : Function.Injective (front p n i j) := by
  apply Function.LeftInverse.injective (g:=back p n i j)
  exact fun x => DFunLike.congr_fun (back_front p n i j) x

theorem back_eqv (p : Bool) (i j : ℕ) (g : Lab n) (x : V p n) :
    back p n i j (action p n g x) = actC p n i j g (back p n i j x) := by
  have t : (back p n i j).comp (action p n g) =
      (actC p n i j g).comp (back p n i j) := by
    apply ext_pair
    intro w z
    have m : action p n g (purePair p w z) = purePair p (rename g w) (rename g z) := by
      change move p g.toEmbedding (purePair p w z) = _
      rw [move,purePair,TensorProduct.map_tmul,along_wv,along_wv]
      rfl
    rw [LinearMap.comp_apply,m,back_pure,LinearMap.comp_apply,back_pure]
    exact (actC_class p i j g w z).symm
  exact DFunLike.congr_fun t x
end
end OMA.S_arxiv_2602_21578.Words

namespace OMA.S_arxiv_2602_21578.Words
open _root_.OMA.S_arxiv_2602_21578.Flag
open Equiv Equiv.Perm _root_.OMA.S_arxiv_2602_21578.Count
open scoped Classical TensorProduct
noncomputable section
variable {n i j k l : ℕ} {p : Bool}

theorem acted {x : V p n} (g : Lab n) (hx : x ∈ grade p Finset.univ i j) :
    action p n g x ∈ grade p Finset.univ i j := by
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,ha,rfl,rfl,rfl⟩ := h
    have e : (labels a).map g.toEmbedding=Finset.univ := by
      rw [ha]
      ext y; simp
    have t := move_mem p g.toEmbedding a
    rw [e] at t; exact t
  | zero => simp
  | add _ _ _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
  | smul c _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

theorem front_eqv (g : Lab n) (x : Graded p n i j) :
    front p n i j (actC p n i j g x)=action p n g (front p n i j x) := by
  have h := selected_id (acted g (front_mem (x:=x)))
  rw [←front_back,LinearMap.comp_apply,back_eqv,←LinearMap.comp_apply (back p n i j),back_front] at h
  exact h

theorem reach (r : ℕ) {x : V p n} (h : x ∈ grade p Finset.univ i (k+r))
    (w : i+r ≤ k) :
    (D p true n ^ r) x ∈ grade p Finset.univ (i+r) k ∧ ((D p true n ^ r) x=0 → x=0) := by
  induction r generalizing x i with
  | zero => exact ⟨h,id⟩
  | succ r ih =>
    have q := D_lower h
    rw [show k+r.succ-1=k+r by omega] at q
    have t := ih q (by omega)
    rw [pow_succ,Module.End.mul_apply,show i+r.succ=i+1+r by omega]
    refine ⟨t.1,fun e => ?_⟩
    exact D_injective (by omega) h (Submodule.zero_mem _) ((t.2 e).trans (map_zero _).symm)

theorem achieve (p : Bool) (n i k r : ℕ) (w : i+r ≤ k) :
    HasEquivariantInjection p n i (i+r) k (k+r) := by
  let f := (back p n (i+r) k).comp ((D p true n ^ r).comp (front p n i (k+r)))
  apply of_complex f
  · apply (injective_iff_map_eq_zero _).mpr
    intro x h
    obtain ⟨hx,t⟩ := reach r (front_mem (x:=x)) w
    have u := congrArg (front p n (i+r) k) h
    dsimp only [f,LinearMap.comp_apply] at u
    rw [←LinearMap.comp_apply (front p n (i+r) k),front_back,selected_id hx,map_zero] at u
    exact front_inj p n i (k+r) ((t u).trans (map_zero _).symm)
  · intro g x
    have e (s : ℕ) (v : V p n) : (D p true n ^ s) (action p n g v) = action p n g ((D p true n ^ s) v) := by
      induction s with
      | zero => rfl
      | succ s ih => rw [pow_succ',Module.End.mul_apply,ih,Module.End.mul_apply,D_central p true n g]
    dsimp only [f,LinearMap.comp_apply]
    rw [front_eqv,e,back_eqv]

theorem answer (p : Bool) (n : ℕ) (h : i<j) (w : j≤k) (e : i+l=j+k) :
    HasEquivariantInjection p n i j k l := by
  have t := achieve p n i k (j-i) (by omega)
  rwa [show i+(j-i)=j by omega,show k+(j-i)=l by omega] at t
end
end OMA.S_arxiv_2602_21578.Words

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_21578.main := by
  intro i j k l _ h w _ e n
  exact ⟨OMA.S_arxiv_2602_21578.Words.answer true n h w e,
    OMA.S_arxiv_2602_21578.Words.answer false n h w e⟩
