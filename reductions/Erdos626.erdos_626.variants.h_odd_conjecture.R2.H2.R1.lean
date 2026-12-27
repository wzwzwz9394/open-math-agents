import OMAReductions.R_Erdos626_erdos_626_variants_h_odd_conjecture_R2

/-! Sample only at orders t^k. One power of t is allowed as loss in each
graph estimate. Passing to the next sample costs at most two further powers,
which fit in the available m+1 powers when m ≥ 3. -/

namespace OMA.R_Erdos626_erdos_626_variants_h_odd_conjecture_R2_H2_R1

open Erdos626

/-- Construction at perfect powers. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → 3 ≤ m → ∀ k : ℕ, 0 < k → ∃ T : ℕ, ∀ t ≥ T,
    ∃ (G : SimpleGraph (Fin (t ^ k))) (c : ℕ),
      (m : ℕ∞) < G.egirth ∧ G.chromaticNumber = c ∧ t ^ (2*k) ≤ c ^ (m+1) * t

/-- Coloring bound at perfect powers. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → 3 ≤ m → ∀ k : ℕ, 0 < k → ∃ T : ℕ, ∀ t ≥ T,
    ∀ G : SimpleGraph (Fin (t ^ k)), (m : ℕ∞) < G.egirth →
      ∃ c : ℕ, G.Colorable c ∧ c ^ (m+1) ≤ t ^ (2*k+1)

/-- Padding by isolated vertices preserves the extremal lower bound. -/
def H3 : Prop := ∀ m : ℕ, Monotone (h m)

theorem main : H1 → H2 → H3 → OMA.R_Erdos626_erdos_626_variants_h_odd_conjecture_R2.H2 := by
  intro low high pad m hm k hk
  by_cases small : m ≤ 2
  · have he : m = 1 := by obtain ⟨a, ha⟩ := hm; omega
    subst m
    refine ⟨1, fun n hn => ?_⟩
    rw [h_of_le_two 1 n (by decide), show k * (1+1) = 2*k by omega, pow_add n (2*k)]
    constructor <;> exact Nat.le_mul_of_pos_right _ (by positivity)
  obtain ⟨A, ha⟩ := low m hm (by omega) k hk
  obtain ⟨B, hb⟩ := high m hm (by omega) k hk
  let D := max (max A B) (2^(2*k+1))
  refine ⟨D^k, fun n hn => ?_⟩
  have ex : ∃ s : ℕ, n < s^k :=
    ⟨n+1, Nat.lt_succ_self n |>.trans_le (Nat.le_self_pow hk.ne' _)⟩
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find ex ≠ 0 by
    intro e
    have := Nat.find_spec ex
    simp [e, zero_pow hk.ne'] at this)
  have up := Nat.find_spec ex
  rw [ht] at up
  have dn : t^k ≤ n := le_of_not_gt (Nat.find_min ex (by omega : t < Nat.find ex))
  have dt : D ≤ t := by
    by_contra! e
    exact (hn.trans_lt up).not_ge (Nat.pow_le_pow_left e k)
  have big : 2^(2*k+1) ≤ t := (le_max_right _ _).trans dt
  have tp : 0 < t := lt_of_lt_of_le (by positivity) big
  have step (r : ℕ) (hr : r ≤ 2*k+1) : (t+1)^r ≤ t^(r+1) := by
    calc
      _ ≤ (t*2)^r := Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := by rw [mul_pow, pow_succ t r]; exact Nat.mul_le_mul_left _
                    ((Nat.pow_le_pow_right (by decide : 0 < 2) hr).trans big)
  obtain ⟨G,c,hg,hc,hl⟩ := ha t (by unfold D at dt; omega)
  have cl : c ≤ h m (t^k) := by
    unfold h
    refine le_csSup ?_ ⟨G,hg,hc⟩
    refine ⟨t^k, ?_⟩
    rintro b ⟨F, -, hf⟩
    have hh := F.chromaticNumber_le_card
    rw [hf, Fintype.card_fin] at hh
    exact_mod_cast hh
  have cu : h m ((t+1)^k) ^ (m+1) ≤ (t+1)^(2*k+1) := by
    let S := {b : ℕ | ∃ F : SimpleGraph (Fin ((t+1)^k)), (m : ℕ∞) < F.egirth ∧ F.chromaticNumber = b}
    change sSup S ^ _ ≤ _
    rcases S.eq_empty_or_nonempty with e | ne
    · simp [e]
    have bd : BddAbove S := by
      refine ⟨(t+1)^k, ?_⟩
      rintro b ⟨F, -, hf⟩
      have hh := F.chromaticNumber_le_card
      rw [hf, Fintype.card_fin] at hh
      exact_mod_cast hh
    obtain ⟨F,hf,he⟩ := Nat.sSup_mem ne bd
    obtain ⟨b,hb',hp⟩ := hb (t+1) (by unfold D at dt; omega) F hf
    have hh := SimpleGraph.chromaticNumber_le_iff_colorable.mpr hb'
    rw [he] at hh
    exact (Nat.pow_le_pow_left (show sSup S ≤ b by exact_mod_cast hh) _).trans hp
  have swap (x a b : ℕ) : (x^a)^b = (x^b)^a := by rw [← pow_mul, mul_comm, pow_mul]
  rw [pow_add n (2*k)]
  constructor
  · calc
      _ ≤ ((t+1)^(2*k))^k := by rw [swap]; exact Nat.pow_le_pow_left up.le _
      _ ≤ (c^(m+1) * t^(m+1))^k := by
        apply Nat.pow_le_pow_left
        refine (step _ (by omega)).trans ?_
        rw [pow_succ]
        exact (Nat.mul_le_mul_right t hl).trans (by
          rw [mul_assoc, ← sq]; gcongr; omega)
      _ ≤ _ := by
        rw [mul_pow, ← pow_mul c, mul_comm (m+1), swap t]
        have := cl.trans (pad m dn)
        gcongr
  · calc
      _ ≤ (t^(2*k+2))^k := by
        rw [mul_comm k (m+1), pow_mul (h m n)]
        exact Nat.pow_le_pow_left ((Nat.pow_le_pow_left (pad m up.le) _).trans
          (cu.trans (step _ le_rfl))) _
      _ ≤ _ := by
        rw [swap t, pow_add (t^k) (2*k)]
        exact Nat.mul_le_mul (Nat.pow_le_pow_left dn _)
          ((Nat.pow_le_pow_left dn _).trans (Nat.pow_le_pow_right (lt_of_lt_of_le (by positivity : 0 < t^k) dn) (by omega)))

end OMA.R_Erdos626_erdos_626_variants_h_odd_conjecture_R2_H2_R1
