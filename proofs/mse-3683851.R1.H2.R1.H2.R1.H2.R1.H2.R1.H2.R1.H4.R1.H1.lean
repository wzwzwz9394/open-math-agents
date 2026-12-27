import OMAReductions.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Smooth count for 26 ≤ k ≤ 29 and k ^ 2 < n ≤ 2000000000, without using compositeness. A term n + i
-- whose prime factors are all below k is 23-smooth and below 2 ^ 37, so it divides
-- R = (2·3·5·7·11·13·17·19·23) ^ 36. If a window has a smooth term, let g be its first one:
-- g is a product of powers of the primes up to 23 and every smooth term of the window lies in
-- [g, g + k). A kernel enumeration of all such g in (676, 2000000028] checks that [g, g + w) holds at most
-- 9 = π(k - 1) divisors of R, where w is the largest k in 26..29 with k ^ 2 < g (w = 29 above 841).

namespace OMA.P_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1
/-- Walk `x, x p, x p ^ 2, ...` while the value is at most `B`. -/
def run (p B : ℕ) (body : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, x => cond (Nat.ble x B) (body x && run p B body f (Nat.mul x p)) true

theorem run_sound (p B : ℕ) (hp : 0 < p) (body : ℕ → Bool) :
    ∀ f x, run p B body f x = true → ∀ e < f, x * p ^ e ≤ B → body (x * p ^ e) = true := by
  intro f
  induction f with
  | zero => intro x _ e he; omega
  | succ f ih =>
    intro x h e he hB
    have hx : x ≤ B := le_trans (Nat.le_mul_of_pos_right x (Nat.pow_pos hp)) hB
    have hb : Nat.ble x B = true := Nat.ble_eq_true_of_le hx
    simp only [run, hb, cond_true, Bool.and_eq_true] at h
    rcases e with _ | e
    · simpa using h.1
    · have := ih (x * p) h.2 e (by omega) (by rw [Nat.mul_assoc, ← Nat.pow_succ']; exact hB)
      rwa [Nat.mul_assoc, ← Nat.pow_succ'] at this

/-- Enumerate all products `x * ∏ p ^ e p` (each `e p < 37`) that stay at most `B`. -/
def chk (B : ℕ) (Q : ℕ → Bool) : List ℕ → ℕ → Bool
  | [], x => Q x
  | p :: ps, x => run p B (fun y => chk B Q ps y) 37 x

theorem chk_sound (B : ℕ) (Q : ℕ → Bool) : ∀ (ps : List ℕ), (∀ p ∈ ps, 0 < p) →
    ∀ x (e : ℕ → ℕ), chk B Q ps x = true → (∀ p ∈ ps, e p < 37) →
    x * (ps.map (fun p => p ^ e p)).prod ≤ B →
      Q (x * (ps.map (fun p => p ^ e p)).prod) = true := by
  intro ps
  induction ps with
  | nil => intro _ x e h _ _; simpa [chk] using h
  | cons p ps ih =>
    intro hpos x e h he hB
    have hp : 0 < p := hpos p (by simp)
    have hpos' : ∀ q ∈ ps, 0 < q := fun q hq => hpos q (by simp [hq])
    have hrest : 0 < (ps.map (fun p => p ^ e p)).prod := by
      apply List.prod_pos
      intro a ha
      simp only [List.mem_map] at ha
      obtain ⟨q, hq, rfl⟩ := ha
      exact Nat.pow_pos (hpos' q hq)
    simp only [List.map_cons, List.prod_cons] at hB ⊢
    rw [← Nat.mul_assoc] at hB ⊢
    have h1 : x * p ^ e p ≤ B := le_trans (Nat.le_mul_of_pos_right _ hrest) hB
    have h2 := run_sound p B hp _ 37 x h (e p) (he p (by simp)) h1
    exact ih hpos' _ e h2 (fun q hq => he q (by simp [hq])) hB

theorem decomp (ps : List ℕ) (hnd : ps.Nodup) (m : ℕ) (hm : m ≠ 0)
    (hs : ∀ p ∈ m.primeFactors, p ∈ ps) :
    (ps.map (fun p => p ^ m.factorization p)).prod = m := by
  classical
  rw [← List.prod_toFinset _ hnd]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm]
  symm
  apply Finsupp.prod_of_support_subset
  · intro p hp
    rw [Nat.support_factorization] at hp
    simpa using hs p hp
  · intro _ _
    simp

theorem exp_lt (m p : ℕ) (hm : m ≠ 0) (hmB : m < 137438953472) : m.factorization p < 37 := by
  by_cases hp : p.Prime
  · have h1 : p ^ m.factorization p ≤ m :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.ordProj_dvd m p)
    have h2 : 2 ^ m.factorization p ≤ p ^ m.factorization p := Nat.pow_le_pow_left hp.two_le _
    by_contra h0
    have h : 37 ≤ m.factorization p := Nat.le_of_not_lt h0
    have h3 : (137438953472 : ℕ) ≤ 2 ^ m.factorization p := by
      calc (137438953472 : ℕ) = 2 ^ 37 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h
    exact absurd hmB (not_lt.mpr (h3.trans (h2.trans h1)))
  · rw [Nat.factorization_eq_zero_of_not_prime m hp]
    norm_num

theorem prod_dvd (ps : List ℕ) (e : ℕ → ℕ) (he : ∀ p ∈ ps, e p ≤ 36) :
    (ps.map (fun p => p ^ e p)).prod ∣ ps.prod ^ 36 := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons, mul_pow]
    exact mul_dvd_mul (pow_dvd_pow p (he p (by simp))) (ih (fun q hq => he q (by simp [hq])))

theorem dvd_R (ps : List ℕ) (hnd : ps.Nodup) (m : ℕ) (hm : m ≠ 0) (hmB : m < 137438953472)
    (hs : ∀ p ∈ m.primeFactors, p ∈ ps) : m ∣ ps.prod ^ 36 := by
  have := prod_dvd ps m.factorization (fun p _ => by have := exp_lt m p hm hmB; omega)
  rwa [decomp ps hnd m hm hs] at this

/-- Indicator of `g + j ∣ R`. -/
def s (R g j : ℕ) : ℕ := cond (Nat.beq (Nat.mod R (Nat.add g j)) 0) 1 0

/-- Number of `j < k` with `g + j ∣ R`. -/
def cnt (R g : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => Nat.add (cnt R g j) (s R g j)

theorem s_eq (R g j : ℕ) : s R g j = if R % (g + j) = 0 then 1 else 0 := by
  unfold s
  by_cases h : R % (g + j) = 0
  · have h' : Nat.mod R (Nat.add g j) = 0 := h
    have hb : Nat.beq (Nat.mod R (Nat.add g j)) 0 = true := by rw [h']; rfl
    rw [hb, if_pos h]; rfl
  · have hb : Nat.beq (Nat.mod R (Nat.add g j)) 0 = false := by
      cases hc : Nat.beq (Nat.mod R (Nat.add g j)) 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hc) h
    rw [hb, if_neg h]; rfl

theorem cnt_eq (R g : ℕ) : ∀ k,
    ((Finset.range k).filter (fun j => R % (g + j) = 0)).card = cnt R g k := by
  intro k
  induction k with
  | zero => simp [cnt]
  | succ j ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    show _ = cnt R g j + s R g j
    rw [s_eq]
    by_cases h : R % (g + j) = 0
    · rw [if_pos h, if_pos h, Finset.card_insert_of_notMem (by simp), ih]
    · rw [if_neg h, if_neg h, ih]
      simp

theorem cnt_mono (R g k : ℕ) : ∀ m, k ≤ m → cnt R g k ≤ cnt R g m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact le_refl _
  | succ m _ ih => exact le_trans ih (by show _ ≤ cnt R g m + s R g m; omega)

/-- Unrolled `cnt R g 29`. -/
def c29 (R g : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (s R g 0)) (s R g 1)) (s R g 2)) (s R g 3)) (s R g 4)) (s R g 5)) (s R g 6)) (s R g 7)) (s R g 8)) (s R g 9)) (s R g 10)) (s R g 11)) (s R g 12)) (s R g 13)) (s R g 14)) (s R g 15)) (s R g 16)) (s R g 17)) (s R g 18)) (s R g 19)) (s R g 20)) (s R g 21)) (s R g 22)) (s R g 23)) (s R g 24)) (s R g 25)) (s R g 26)) (s R g 27)) (s R g 28)

theorem c29_eq (R g : ℕ) : c29 R g = cnt R g 29 := rfl

/-- The window test at a smooth start `g`. -/
def Q (R lo : ℕ) (g : ℕ) : Bool :=
  Nat.ble g lo || cond (Nat.ble g 841)
    (Nat.ble (cnt R g 26) 9 && (Nat.ble g 729 || Nat.ble (cnt R g 27) 9) &&
      (Nat.ble g 784 || Nat.ble (cnt R g 28) 9))
    (Nat.ble (c29 R g) 9)

theorem Q_sound (R lo g k : ℕ) (h : Q R lo g = true) (hlo : lo < g) (hsq : k ^ 2 < g)
    (hk1 : 26 ≤ k) (hk2 : k ≤ 29) : cnt R g k ≤ 9 := by
  unfold Q at h
  have h1 : Nat.ble g lo = false := by
    cases hc : Nat.ble g lo
    · rfl
    · exact absurd (Nat.le_of_ble_eq_true hc) (by omega)
  rw [h1, Bool.false_or] at h
  by_cases hg : g ≤ 841
  · rw [Nat.ble_eq_true_of_le hg, cond_true] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨ha, hb⟩, hc⟩ := h
    have hk28 : k ≤ 28 := by
      by_contra hc'
      have : 29 ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    interval_cases k
    · exact ha
    · rcases hb with hb | hb
      · norm_num at hsq; omega
      · exact hb
    · rcases hc with hc | hc
      · norm_num at hsq; omega
      · exact hc
  · have hf : Nat.ble g 841 = false := by
      cases hc : Nat.ble g 841
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true hc) hg
    rw [hf, cond_false, c29_eq] at h
    exact le_trans (cnt_mono R g k 29 hk2) (Nat.le_of_ble_eq_true h)

def ps23 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]

theorem ps23_pos : ∀ p ∈ ps23, 0 < p := by decide
theorem ps23_nd : ps23.Nodup := by decide

theorem sm23 (k : ℕ) (hk : k ≤ 29) : ∀ p, p.Prime → p < k → p ∈ ps23 := by
  intro p hp hpk
  have : p < 29 := by omega
  interval_cases p <;> first | decide | (exfalso; norm_num at hp)

theorem pc9 (k : ℕ) (hk : 24 ≤ k) : 9 ≤ ((Finset.range k).filter Nat.Prime).card := by
  have : ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ) ⊆ (Finset.range k).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rw [Finset.mem_filter, Finset.mem_range]
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by omega, by norm_num⟩
  exact le_trans (by decide) (Finset.card_le_card this)

theorem hR : ps23.prod ^ 36 = 3511436828050872704082870112798020698005737249973418677540460552694536624358268459606654658130591554920522239810621567085362402313459817532925905139051249413983469135665383862976315187138245523360863908008415645485940970966705310989056786008406759267431855153987041000000000000000000000000000000000000 := by decide +kernel

set_option maxHeartbeats 0 in
theorem call : chk 2000000028 (Q 3511436828050872704082870112798020698005737249973418677540460552694536624358268459606654658130591554920522239810621567085362402313459817532925905139051249413983469135665383862976315187138245523360863908008415645485940970966705310989056786008406759267431855153987041000000000000000000000000000000000000 676) ps23 1 = true := by
  decide +kernel

theorem count_le (k : ℕ) (hk1 : 26 ≤ k) (hk2 : k ≤ 29)
    (n : ℕ) (hsq : k ^ 2 < n) (hlo : 676 < n) (hn : n ≤ 2000000000) :
    ((Finset.range k).filter (fun i => ∀ p ∈ (n + i).primeFactors, p < k)).card ≤ 9 := by
  classical
  set ps := ps23
  set B := 2000000028 with hBdef
  set R := 3511436828050872704082870112798020698005737249973418677540460552694536624358268459606654658130591554920522239810621567085362402313459817532925905139051249413983469135665383862976315187138245523360863908008415645485940970966705310989056786008406759267431855153987041000000000000000000000000000000000000 with hRdef
  have hsm := sm23 k hk2
  set A := (Finset.range k).filter (fun i => ∀ p ∈ (n + i).primeFactors, p < k) with hA
  rcases A.eq_empty_or_nonempty with h0 | hne
  · rw [h0]; simp
  have hi0 : A.min' hne ∈ A := A.min'_mem hne
  have hi0' := Finset.mem_filter.mp hi0
  have hi0k : A.min' hne < k := Finset.mem_range.mp hi0'.1
  have hg0 : n + A.min' hne ≠ 0 := by omega
  have hgB : n + A.min' hne < 137438953472 := by omega
  have hgs : ∀ p ∈ (n + A.min' hne).primeFactors, p ∈ ps := fun p hp =>
    hsm p (Nat.prime_of_mem_primeFactors hp) (hi0'.2 p hp)
  have hQ := chk_sound B (Q R 676) ps ps23_pos 1
    (n + A.min' hne).factorization call
    (fun p _ => exp_lt _ p hg0 hgB) (by rw [Nat.one_mul, decomp ps ps23_nd _ hg0 hgs]; omega)
  rw [Nat.one_mul, decomp ps ps23_nd _ hg0 hgs] at hQ
  have hT := Q_sound R 676 _ k hQ (by omega) (by omega) hk1 hk2
  rw [← cnt_eq] at hT
  refine le_trans ?_ hT
  apply Finset.card_le_card_of_injOn (fun i => i - A.min' hne)
  · intro i hi
    have hi1 : i ∈ A := by simpa using hi
    have hi' := Finset.mem_filter.mp hi1
    have hik := Finset.mem_range.mp hi'.1
    have hle : A.min' hne ≤ i := A.min'_le i hi1
    simp only [Finset.coe_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    have he : n + A.min' hne + (i - A.min' hne) = n + i := by omega
    rw [he]
    apply Nat.mod_eq_zero_of_dvd
    rw [hRdef, ← hR]
    exact dvd_R ps ps23_nd (n + i) (by omega) (by omega)
      (fun p hp => hsm p (Nat.prime_of_mem_primeFactors hp) (hi'.2 p hp))
  · intro i hi j hj hij
    have hi1 : i ∈ A := by simpa using hi
    have hj1 : j ∈ A := by simpa using hj
    have := A.min'_le i hi1
    have := A.min'_le j hj1
    simp only at hij
    omega

end OMA.P_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1

open OMA.P_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1 in
theorem OMA.solution : OMA.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro n k _ hsq hhi hk1 hk2
  have h676 : 676 < n := lt_of_le_of_lt (Nat.pow_le_pow_left hk1 2) hsq
  exact le_trans (count_le k hk1 hk2 n hsq h676 hhi) (pc9 k (by omega))
