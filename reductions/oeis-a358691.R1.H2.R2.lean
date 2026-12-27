import OMAReductions.R_oeis_a358691_R1

-- Reduction oeis-a358691.R1.H2.R2 of step oeis-a358691.R1.H2
-- Credit: @kumagi
-- Source: https://oeis.org/A358691
/-!
# A moving boundary for the odd-indexed prime difference triangle

At heights t = 32, 64, ... we maintain a prefix of width
W(t) = t max(1, floor(sqrt(t)) - 3) with tail values in {0,2}.
Trace any larger entry back t rows, taking the larger parent.
The value grows by at least two at every step unless the sibling
is zero. Hence an upper bound on gaps and an upper bound on rows
with such a plateau suffice, even when individual defects occur.
All inputs above the initial triangle are local in the prime indices.

The finite-list indexing argument and the head update are adapted
from oeis-a358692.R1.H3.R1, credit @parton69, Sudharsan Rajendiran
and the author of PR #119330. The present seed uses odd indices.
-/
namespace OMA.R_oeis_a358691_R1_H2_R2
open OMA.S_oeis_a358691 Finset

private theorem seed_odd (j : ℕ) : Odd (s (j+1)) := by
  have hs : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime (2*(j+1)) :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (by omega)
  rw [Nat.nth_prime_zero_eq_two] at hs
  unfold s
  exact_mod_cast (Nat.prime_nth_prime _).odd_of_ne_two hs.ne'

private theorem even_abs {a : ℤ} (h : Even a) : Even |a| := by
  by_cases hnonneg : 0 ≤ a
  · simpa only [abs_of_nonneg hnonneg] using h
  · simpa only [abs_of_neg (lt_of_not_ge hnonneg)] using h.neg

private theorem even_tail (r j : ℕ) : Even (g (r+1) (j+1)) := by
  induction r generalizing j with
  | zero =>
    change Even |s (j+1+1) - s (j+1)|
    exact even_abs ((seed_odd (j+1)).sub_odd (seed_odd j))
  | succ r ih =>
    change Even |g (r+1) (j+1+1) - g (r+1) (j+1)|
    exact even_abs ((ih (j+1)).sub (ih j))

private theorem nonnegative_row (r j : ℕ) : 0 ≤ g (r+1) j := by
  exact abs_nonneg _

private theorem bounded_tail_step {r j : ℕ} (hr : 0 < r)
    (h₁ : g r (j+1) ≤ 2) (h₂ : g r (j+1+1) ≤ 2) : g (r+1) (j+1) ≤ 2 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  change g (t+1) (j+1) ≤ 2 at h₁
  change g (t+1) (j+1+1) ≤ 2 at h₂
  have h₃ := nonnegative_row t (j+1)
  have h₄ := nonnegative_row t (j+1+1)
  change |g (t+1) (j+1+1) - g (t+1) (j+1)| ≤ 2
  exact abs_le.mpr ⟨by omega, by omega⟩

private theorem bounded_head_step {r : ℕ} (hr : 0 < r)
    (h₁ : g r 0 = 1) (h₂ : g r 1 ≤ 2) : g (r+1) 0 = 1 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  change g (t+1) 1 ≤ 2 at h₂
  have h₃ := nonnegative_row t 1
  have h₄ : Even (g (t+1) 1) := even_tail t 0
  obtain ⟨z,hz⟩ := h₄
  change |g (t+1) 1 - g (t+1) 0| = 1
  have h : g (t+1) 1 = 0 ∨ g (t+1) 1 = 2 := by omega
  rcases h with h | h <;> rw [h,h₁] <;> decide

private theorem bounded_cone {r w : ℕ} (hr : 0 < r) (hfirst : g r 0 = 1)
    (hbound : ∀ j < w, g r (j+1) ≤ 2) : ∀ t ≤ w, g (r+t) 0 = 1 := by
  intro t
  induction t generalizing r w with
  | zero => intro _; simpa using hfirst
  | succ t ih =>
    intro ht
    have hhead := bounded_head_step hr hfirst (hbound 0 (by omega))
    have ht' : ∀ j < w-1, g (r+1) (j+1) ≤ 2 := by
      intro j hj
      exact bounded_tail_step hr (hbound j (by omega)) (hbound (j+1) (by omega))
    have res := ih (r:=r+1) (w:=w-1) (by omega) hhead ht' (by omega)
    simpa only [Nat.add_assoc, Nat.add_comm 1 t, Nat.succ_eq_add_one] using res

private theorem prime_count_below (b : ℕ) : ((List.range b).filter fun p => decide (Nat.Prime p)).length = Nat.count Nat.Prime b := by
  induction b with
  | zero => simp [Nat.count_zero]
  | succ b ih =>
    rw [List.range_succ, List.filter_append, List.length_append, Nat.count_succ]
    by_cases hp : b.Prime <;> simp [hp,ih]

private theorem primesBelow_index (b i : ℕ) (h : i < ((List.range b).filter fun p => decide (Nat.Prime p)).length) :
    ((List.range b).filter fun p => decide (Nat.Prime p))[i] = Nat.nth Nat.Prime i := by
  induction b with
  | zero => simp  at h
  | succ b ih =>
    have hlist : ((List.range (b+1)).filter fun p => decide (Nat.Prime p)) = ((List.range b).filter fun p => decide (Nat.Prime p)) ++ (if b.Prime then [b] else []) := by
      rw [List.range_succ, List.filter_append]
      by_cases hp : b.Prime <;> simp [hp]
    by_cases hi : i < ((List.range b).filter fun p => decide (Nat.Prime p)).length
    · rw [← Option.some_inj, ← List.getElem?_eq_getElem h, hlist, List.getElem?_append_left hi,
        List.getElem?_eq_getElem hi, Option.some_inj]
      exact ih hi
    · by_cases hp : b.Prime
      · have hlen : (((List.range (b+1)).filter fun p => decide (Nat.Prime p))).length = ((List.range b).filter fun p => decide (Nat.Prime p)).length+1 := by simp [hlist,hp]
        have hiEq : i = ((List.range b).filter fun p => decide (Nat.Prime p)).length := by omega
        subst i
        rw [← Option.some_inj, ← List.getElem?_eq_getElem h, hlist, List.getElem?_append_right (le_refl _)]
        simp [hp,prime_count_below,Nat.nth_count]
      · exact (hi (by simpa [hlist,hp] using h)).elim


private theorem fastPrime_iff (p : ℕ) : (decide (1 < p) && (List.range (p.sqrt-1)).all (fun k => decide (p%(k+2) ≠ 0))) = true ↔ p.Prime := by
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨h, ht⟩
    by_contra hn
    let d := p.minFac
    have hd : d.Prime := Nat.minFac_prime (by omega : p ≠ 1)
    have hdmin : 2 ≤ d := hd.two_le
    have hdmax : d ≤ p.sqrt := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) hn)
    have hddiv : d ∣ p := Nat.minFac_dvd p
    have htest := of_decide_eq_true (ht (d-2) (List.mem_range.mpr (by omega)))
    exact htest (by rw [Nat.sub_add_cancel hdmin, Nat.mod_eq_zero_of_dvd hddiv])
  · intro hp
    refine ⟨hp.one_lt, ?_⟩
    intro k hk
    have hlt := List.mem_range.mp hk
    have hmax : p.sqrt < p := Nat.sqrt_lt_self hp.one_lt
    apply decide_eq_true
    intro hm
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hm) with hd | hd <;> omega

private theorem fastPrime_eq_decide (p : ℕ) : (decide (1 < p) && (List.range (p.sqrt-1)).all (fun k => decide (p%(k+2) ≠ 0))) = decide p.Prime := by
  by_cases hp : p.Prime
  · rw [decide_eq_true hp]
    exact (fastPrime_iff p).mpr hp
  · rw [decide_eq_false hp]
    cases he : (decide (1 < p) && (List.range (p.sqrt-1)).all (fun k => decide (p%(k+2) ≠ 0)))
    · rfl
    · exact False.elim (hp ((fastPrime_iff p).mp he))

set_option maxRecDepth 48000 in
set_option maxHeartbeats 8000000 in
theorem initial :
    (∀ n : ℕ, 5 ≤ n → n ≤ 32 → g n 0 = 1) ∧ (∀ j < 480, g 32 (j+1) ≤ 2) := by
  let ps := (List.range 8170).filter fun p => decide (Nat.Prime p)
  let sieve := fun p : ℕ => decide (1 < p) && (List.range (p.sqrt-1)).all (fun k => decide (p%(k+2) ≠ 0))
  have same : sieve = fun p : ℕ => decide p.Prime := funext fastPrime_eq_decide
  let cert := (List.range 8170).filter sieve
  have list_eq : ps = cert := by
    change List.filter _ _ = _
    rw [← same]
  let seed := (List.range 513).map fun i => ((ps[2*i]?.getD 0 : ℕ) : ℤ)
  let D (xs : List ℤ) := List.zipWith (fun x y => |y-x|) xs xs.tail
  have check :
      1025 ≤ ps.length ∧
      (∀ n : Fin 33, 5 ≤ n.val → (D^[n.val] seed)[0]?.getD 0 = 1) ∧
      ((D^[32] seed).tail.all fun x => decide (x ≤ 2)) = true := by
    unfold seed
    rw [list_eq]
    decide +kernel
  have len := check.1
  have entry (r j : ℕ) (h : r+j ≤ 512) : (D^[r] seed)[j]? = some (g r j) := by
    induction r generalizing j with
    | zero =>
      have hj : 2*j < ps.length := by omega
      simp only [Function.iterate_zero_apply,seed, List.getElem?_map,
        List.getElem?_range (show j < 513 by omega), Option.map_some,g,s,
        List.getElem?_eq_getElem hj, Option.getD_some]
      rw [primesBelow_index 8170 _ hj]
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      unfold D
      rw [List.getElem?_zipWith,List.getElem?_tail,ih j (by omega),ih (j+1) (by omega)]
      rfl
  constructor
  · intro n hn h
    have hn' := check.2.1 ⟨n,by omega⟩ hn
    simpa only [entry n 0 (by omega),Option.getD_some] using hn'
  · intro j hj
    apply of_decide_eq_true (List.all_eq_true.mp check.2.2 _ ?_)
    apply List.mem_of_getElem? (i:=j)
    rw [List.getElem?_tail]
    exact entry 32 (j+1) (by omega)


lemma nonneg {r : ℕ} (hr : 0 < r) (j : ℕ) : 0 ≤ g r j := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  exact nonnegative_row n j

lemma positive_even {r : ℕ} (hr : 0 < r) (j : ℕ) (hz : g r (j+1) ≠ 0) :
    2 ≤ g r (j+1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  change g (n+1) (j+1) ≠ 0 at hz
  change 2 ≤ g (n+1) (j+1)
  obtain ⟨k,hk⟩ := even_tail n j
  have := nonnegative_row n (j+1)
  omega

/-- A row-r tail value never exceeds the largest of its r seed gaps. -/
lemma from_gaps {B : ℤ} (r j : ℕ) (hr : 0 < r)
    (gap : ∀ i, j ≤ i → i < j+r → |s (i+2)-s (i+1)| ≤ B) :
    g r (j+1) ≤ B := by
  induction r, hr using Nat.le_induction generalizing j with
  | base => exact gap j le_rfl (by omega)
  | succ r hr ih =>
    have h₁ := ih j (fun i h k => gap i h (by omega))
    have h₂ := ih (j+1) (fun i h k => gap i (by omega) (by omega))
    have h₃ := nonneg hr (j+1)
    have h₄ := nonneg hr (j+1+1)
    rw [g]
    exact abs_le.mpr ⟨by omega,by omega⟩

lemma safe {t W : ℕ} (ht : 0 < t) (init : ∀ j < W, g t (j+1) ≤ 2)
    (r j : ℕ) (hj : j+r < W) : g (t+r) (j+1) ≤ 2 := by
  induction r generalizing j with
  | zero => exact init j hj
  | succ r ih =>
    exact bounded_tail_step (by omega : 0 < t+r) (ih j (by omega)) (ih (j+1) (by omega))

/-- A defect has an ancestor at least two units larger per row not
in E. The count is over rows, irrespective of the number of cells. -/
lemma trace_back {t J : ℕ} (ht : 0 < t) (E : Finset ℕ)
    (exceptions : ∀ i < t, ∀ u, J ≤ u → u < J+t →
      (2 < g (t+i) (u+1) ∧ g (t+i) (u+2) = 0 ∨
       2 < g (t+i) (u+2) ∧ g (t+i) (u+1) = 0) → i ∈ E)
    (r j : ℕ) (hj : J ≤ j) (hr : j+r ≤ J+t) (bad : 2 < g (t+r) (j+1)) :
    ∃ k, j ≤ k ∧ k ≤ j+r ∧ 2 < g t (k+1) ∧
      g (t+r) (j+1) + 2*r ≤ g t (k+1) + 2*((E ∩ range r).card : ℤ) := by
  induction r generalizing j with
  | zero => exact ⟨j,le_rfl,le_rfl,bad,by simp⟩
  | succ r ih =>
    let x := g (t+r) (j+1)
    let y := g (t+r) (j+2)
    have h₁ : 0 ≤ x := nonneg (by omega : 0 < t+r) _
    have h₂ : 0 ≤ y := nonneg (by omega : 0 < t+r) _
    have eq : g (t+(r+1)) (j+1) = |y-x| := rfl
    rw [eq] at bad ⊢
    have grow : ∃ u, j ≤ u ∧ u ≤ j+1 ∧ 2 < g (t+r) (u+1) ∧
        |y-x| + (if r ∈ E then 0 else 2) ≤ g (t+r) (u+1) := by
      rcases le_total x y with xy|yx
      · rw [abs_of_nonneg (sub_nonneg.mpr xy)] at bad ⊢
        refine ⟨j+1, by omega, le_rfl, show 2 < y by omega, ?_⟩
        change y-x + _ ≤ y
        split
        · omega
        · rename_i miss
          have hx : x ≠ 0 := fun z => miss (exceptions r (by omega) j hj (by omega)
            (Or.inr ⟨show 2 < y by omega,z⟩))
          have low : 2 ≤ x := positive_even (by omega : 0 < t+r) j hx
          omega
      · rw [abs_of_nonpos (sub_nonpos.mpr yx)] at bad ⊢
        refine ⟨j,le_rfl,by omega,show 2 < x by omega,?_⟩
        change -(y-x) + _ ≤ x
        split
        · omega
        · rename_i miss
          have hy : y ≠ 0 := fun z => miss (exceptions r (by omega) j hj (by omega)
            (Or.inl ⟨show 2 < x by omega,z⟩))
          have low : 2 ≤ y := positive_even (by omega : 0 < t+r) (j+1) hy
          omega
    obtain ⟨u,hu,huj,bu,step⟩ := grow
    obtain ⟨k,hk,ku,bk,inc⟩ := ih u (by omega) (by omega) bu
    refine ⟨k,by omega,by omega,bk,?_⟩
    by_cases mem : r ∈ E
    · rw [if_pos mem] at step
      have splitE : E ∩ range (r+1) = insert r (E ∩ range r) := by
        ext i
        simp [range_add_one,mem]
      rw [splitE,card_insert_of_notMem (by simp)]
      omega
    · rw [if_neg mem] at step
      have splitE : E ∩ range (r+1) = E ∩ range r := by
        ext i
        simp [range_add_one]
        grind
      rw [splitE]
      omega

/-- Transfer between arbitrary widths. A window has its own exceptional
rows, and all other windows are allowed different exceptions. -/
theorem transfer {t W U : ℕ} (ht : 0 < t) (start : ∀ j < W, g t (j+1) ≤ 2)
    (gaps : ∀ i, W ≤ i → i < U+2*t → 2*|s (i+2)-s (i+1)| ≤ 3*(t:ℤ))
    (thin : ∀ J < U, W ≤ J+t → ∃ E : Finset ℕ, 4*E.card ≤ t ∧
      ∀ i < t, ∀ u, J ≤ u → u < J+t →
      (2 < g (t+i) (u+1) ∧ g (t+i) (u+2) = 0 ∨
       2 < g (t+i) (u+2) ∧ g (t+i) (u+1) = 0) → i ∈ E) :
    ∀ j < U, g (2*t) (j+1) ≤ 2 := by
  intro j hj
  rw [two_mul]
  by_contra! bad
  have cross : W ≤ j+t := le_of_not_gt (fun h => bad.not_ge (safe ht start t j h))
  obtain ⟨E,hE,exc⟩ := thin j hj cross
  obtain ⟨k,hk,kj,bk,inc⟩ := trace_back ht E exc t j le_rfl le_rfl bad
  have left : W ≤ k := le_of_not_gt (fun h => bk.not_ge (start k h))
  have cap : g t (k+1) ≤ 3*(t:ℤ)/2 := by
    apply from_gaps t k ht
    intro i hi hi'
    have := gaps i (by omega) (by omega)
    omega
  have hsub : (E ∩ range t).card ≤ E.card := card_le_card inter_subset_left
  omega

/-- A kernel-certified initial segment independent of both hypotheses. -/
theorem through_512 (n : ℕ) (lo : 5 ≤ n) (hi : n ≤ 512) : g n 0 = 1 := by
  by_cases h : n ≤ 32
  · exact initial.1 n lo h
  have hn := bounded_cone (by decide : 0 < 32)
    (initial.1 32 (by decide) le_rfl) initial.2 (n-32) (by omega)
  rwa [Nat.add_sub_of_le (by omega : 32 ≤ n)] at hn

/-- To control the gap condition outside finitely many scales it suffices
that the two-prime gaps are eventually at most half the two-thirds power
of the tail index. This lemma does not assume any difference-array data. -/
theorem gap_tail (N : ℕ)
    (h : ∀ i : ℕ, N ≤ i → 8*|s (i+2)-s (i+1)|^3 ≤ (i:ℤ)^2)
    (t : ℕ) (ht : 16 ≤ t) (hn : N ≤ t)
    (i : ℕ) (lo : t * max 1 (t.sqrt-3) ≤ i)
    (hi : i < (2*t)*max 1 ((2*t).sqrt-3)+2*t) :
    2*|s (i+2)-s (i+1)| ≤ 3*(t:ℤ) := by
  have ti := (Nat.le_mul_of_pos_right t (show 0 < max 1 (t.sqrt-3) by omega)).trans lo
  have big : 2 ≤ (2*t).sqrt := Nat.le_sqrt'.mpr (by omega)
  have ih : i ≤ (2*t)*(2*t).sqrt := by
    apply hi.le.trans
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  have ii : i^2 ≤ (2*t)^3 := by
    apply (Nat.pow_le_pow_left ih 2).trans
    rw [mul_pow,show (2*t)^3=(2*t)^2*(2*t) by ring]
    exact Nat.mul_le_mul_left _ (Nat.sqrt_le' _)
  have hh := h i (hn.trans ti)
  have sq : (i:ℤ)^2 ≤ (2*(t:ℤ))^3 := by exact_mod_cast ii
  by_contra! fail
  have hh' := pow_lt_pow_left₀ (show (t:ℤ) < |s (i+2)-s (i+1)| by omega)
    (Int.natCast_nonneg t) (by decide : (3:ℕ) ≠ 0)
  linarith


/-- Only seed gaps in the new portion of the array are tested. -/
def H1 : Prop :=
  ∀ k : ℕ, let t := 32*2^k
           let W (n : ℕ) := n * max 1 (n.sqrt - 3)
           ∀ i, W t ≤ i → i < W (2*t)+2*t →
             2*|s (i+2)-s (i+1)| ≤ 3*(t:ℤ)

/-- In each t-column window crossing the boundary, at most one quarter
of the rows can contain a value above two next to zero. -/
def H2 : Prop :=
  ∀ k : ℕ, let t := 32*2^k
           let W (n : ℕ) := n * max 1 (n.sqrt - 3)
           ∀ J < W (2*t), W t ≤ J+t → ∃ E : Finset ℕ, 4*E.card ≤ t ∧
             ∀ i < t, ∀ u, J ≤ u → u < J+t →
               (2 < g (t+i) (u+1) ∧ g (t+i) (u+2) = 0 ∨
                2 < g (t+i) (u+2) ∧ g (t+i) (u+1) = 0) → i ∈ E

theorem main : H1 → H2 → OMA.R_oeis_a358691_R1.H2 := by
  intro gaps thin n hn
  let W (u : ℕ) := u * max 1 (u.sqrt - 3)
  have wide (u : ℕ) : u ≤ W u := Nat.le_mul_of_pos_right u (by omega)
  have step (k : ℕ) :
      let t := 32*2^k
      (∀ m : ℕ, 5 ≤ m → m ≤ t → g m 0 = 1) ∧ (∀ j < W t, g t (j+1) ≤ 2) := by
    induction k with
    | zero =>
      have w : W 32 = 64 := by norm_num [W]
      simp only [pow_zero,mul_one,w]
      exact ⟨initial.1, fun j hj => initial.2 j (by omega)⟩
    | succ k ih =>
      let t := 32*2^k
      have ht : 0 < t := by unfold t; positivity
      have h5 : 5 ≤ t := by unfold t; have := Nat.two_pow_pos k; omega
      rw [show 32*2^(k+1) = 2*t by unfold t; ring]
      refine ⟨?_,transfer ht ih.2 (gaps k) (thin k)⟩
      intro m hm hm'
      by_cases h : m ≤ t
      · exact ih.1 m hm h
      have hcone := bounded_cone ht (ih.1 t h5 le_rfl) ih.2 (m-t)
        (le_trans (by omega : m-t ≤ t) (wide t))
      rwa [Nat.add_sub_of_le (by omega : t ≤ m)] at hcone
  have high : n ≤ 32*2^n := by have := Nat.lt_two_pow_self (n:=n); omega
  exact (step n).1 n hn high

end OMA.R_oeis_a358691_R1_H2_R2
