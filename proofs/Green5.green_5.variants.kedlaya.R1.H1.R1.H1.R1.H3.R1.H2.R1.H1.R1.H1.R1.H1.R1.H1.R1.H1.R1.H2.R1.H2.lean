import OMAReductions.R_Green5_green_5_variants_kedlaya_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Proof of `R1.H2`: Rank-2 `q`-group automorphism quotient in odd-order solvable groups

Proves that in a finite solvable group `G` of odd order, if a normal `q`-subgroup `Q` has no
elementary abelian subgroup of order `q^3` and a `p`-subgroup `P` (`q ≠ p`) does not centralize
`Q`, then `G` has a normal subgroup of index `p`.
-/

open Subgroup
open scoped Pointwise commutatorElement

namespace OMA.P_Green5_green_5_variants_kedlaya_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2

/-- In a group of nilpotency class at most two, commutators are multiplicative in the first
argument. -/
private theorem comm_pow_left {C : Type*} [Group C]
    (hcl : ∀ a b c : C, ⁅a, b⁆ * c = c * ⁅a, b⁆) (a b : C) (n : ℕ) :
    ⁅a ^ n, b⁆ = ⁅a, b⁆ ^ n := by
  induction n with
  | zero => simp [commutatorElement_def]
  | succ n ih =>
    have hmul : ⁅a ^ n * a, b⁆ = ⁅a ^ n, b⁆ * ⁅a, b⁆ := by
      have hc : ⁅a, b⁆ * a ^ n = a ^ n * ⁅a, b⁆ := hcl a b (a ^ n)
      have hc2 : a ^ n * ⁅a, b⁆ * (a ^ n)⁻¹ = ⁅a, b⁆ := by
        rw [← hc]; group
      calc ⁅a ^ n * a, b⁆ = a ^ n * (a * b * a⁻¹ * b⁻¹) * b * (a ^ n)⁻¹ * b⁻¹ := by
            simp only [commutatorElement_def]; group
        _ = a ^ n * ⁅a, b⁆ * b * (a ^ n)⁻¹ * b⁻¹ := rfl
        _ = (a ^ n * ⁅a, b⁆ * (a ^ n)⁻¹) * (a ^ n * b * (a ^ n)⁻¹ * b⁻¹) := by group
        _ = ⁅a, b⁆ * ⁅a ^ n, b⁆ := by rw [hc2]; rfl
        _ = ⁅a ^ n, b⁆ * ⁅a, b⁆ := hcl a b ⁅a ^ n, b⁆
    rw [pow_succ, pow_succ, hmul, ih]

/-- In a group of nilpotency class at most two, `(a * b) ^ n = a ^ n * b ^ n * ⁅b, a⁆ ^ (n*(n-1)/2)`. -/
private theorem mul_pow_class_two {C : Type*} [Group C]
    (hcl : ∀ a b c : C, ⁅a, b⁆ * c = c * ⁅a, b⁆) (a b : C) (n : ℕ) :
    (a * b) ^ n = a ^ n * b ^ n * ⁅b, a⁆ ^ (n * (n - 1) / 2) := by
  have hpow_comm : ∀ (x y z : C) (k : ℕ), ⁅x, y⁆ ^ k * z = z * ⁅x, y⁆ ^ k := by
    intro x y z k
    exact (Commute.pow_left (show Commute ⁅x, y⁆ z from hcl x y z) k).eq
  induction n with
  | zero => simp
  | succ n ih =>
    have hba : b ^ n * a = a * b ^ n * ⁅b, a⁆ ^ n := by
      have h1 : b ^ n * a = ⁅b ^ n, a⁆ * (a * b ^ n) := by
        simp only [commutatorElement_def]; group
      rw [h1, comm_pow_left hcl b a n, hpow_comm b a (a * b ^ n) n]
    have harith : n * (n - 1) / 2 + n = (n + 1) * n / 2 := by
      rcases n with _ | k
      · simp
      · simp only [Nat.add_sub_cancel]
        have h1 : (k + 1) * k = 2 * ((k + 1) * k / 2) :=
          (Nat.mul_div_cancel' (Nat.even_mul_pred_self (k + 1)).two_dvd).symm
        have h2 : (k + 1 + 1) * (k + 1) = 2 * ((k + 1) * k / 2 + (k + 1)) := by
          calc (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
            _ = 2 * ((k + 1) * k / 2) + 2 * (k + 1) := by conv_lhs => rw [h1]
            _ = 2 * ((k + 1) * k / 2 + (k + 1)) := by ring
        rw [h2, Nat.mul_div_right _ (by norm_num)]
    rw [pow_succ, ih, Nat.add_sub_cancel, ← harith, pow_add ⁅b, a⁆]
    calc a ^ n * b ^ n * ⁅b, a⁆ ^ (n * (n - 1) / 2) * (a * b)
        = a ^ n * b ^ n * (a * b * ⁅b, a⁆ ^ (n * (n - 1) / 2)) := by
            rw [mul_assoc, hpow_comm b a (a * b)]
      _ = a ^ n * (b ^ n * a) * b * ⁅b, a⁆ ^ (n * (n - 1) / 2) := by group
      _ = a ^ n * (a * b ^ n * ⁅b, a⁆ ^ n) * b * ⁅b, a⁆ ^ (n * (n - 1) / 2) := by rw [hba]
      _ = a ^ n * a * b ^ n * (⁅b, a⁆ ^ n * b) * ⁅b, a⁆ ^ (n * (n - 1) / 2) := by group
      _ = a ^ n * a * b ^ n * (b * ⁅b, a⁆ ^ n) * ⁅b, a⁆ ^ (n * (n - 1) / 2) := by
            rw [hpow_comm b a b n]
      _ = a ^ (n + 1) * b ^ (n + 1) * (⁅b, a⁆ ^ n * ⁅b, a⁆ ^ (n * (n - 1) / 2)) := by
            rw [pow_succ, pow_succ]; group
      _ = a ^ (n + 1) * b ^ (n + 1) * (⁅b, a⁆ ^ (n * (n - 1) / 2) * ⁅b, a⁆ ^ n) := by
            rw [← pow_add, ← pow_add, add_comm n (n * (n - 1) / 2)]

/-- For an odd prime `q`, `q ∣ q * (q - 1) / 2`. -/
private theorem dvd_choose_two_of_odd_prime {q : ℕ} (_hq : q.Prime) (hodd : Odd q) :
    q ∣ q * (q - 1) / 2 := by
  obtain ⟨k, hk⟩ := hodd
  have h1 : q - 1 = 2 * k := by omega
  rw [h1, show q * (2 * k) = 2 * (q * k) by ring, Nat.mul_div_right _ (by norm_num)]
  exact dvd_mul_right q k

/-- **Thompson's critical subgroup** for a finite `q`-group `Q`: a characteristic subgroup `C`
satisfying `[Q, C] ≤ Z(C)` and `C_Q(C) ≤ C`. -/
private theorem thompson_critical {Q : Type*} [Group Q] [Finite Q] {q : ℕ} (hq : q.Prime)
    (hQ : IsPGroup q Q) :
    ∃ C : Subgroup Q, C.Characteristic ∧
      (∀ x : Q, ∀ c ∈ C, ⁅x, c⁆ ∈ C ∧ ∀ d ∈ C, ⁅x, c⁆ * d = d * ⁅x, c⁆) ∧
      (∀ x : Q, (∀ c ∈ C, x * c = c * x) → x ∈ C) := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  let Good : Set (Subgroup Q) := {C | C.Characteristic ∧
    ∀ x : Q, ∀ c ∈ C, ⁅x, c⁆ ∈ C ∧ ∀ d ∈ C, ⁅x, c⁆ * d = d * ⁅x, c⁆}
  have hbot : (⊥ : Subgroup Q) ∈ Good := ⟨inferInstance, fun x c hc => by
    rw [mem_bot.mp hc]; simp [commutatorElement_def]⟩
  obtain ⟨C, ⟨hCch, hCcomm⟩, hCmax⟩ := Set.exists_max_image Good (fun C => Nat.card C)
    (Set.toFinite _) ⟨⊥, hbot⟩
  refine ⟨C, hCch, hCcomm, ?_⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨x0, hx0C, hx0nC⟩ := hnot
  have hCn : C.Normal := inferInstance
  let ZQ : Subgroup Q := centralizer (C : Set Q)
  have hZQch : ZQ.Characteristic := by
    rw [Subgroup.characteristic_iff_le_comap]
    intro φ x hx
    rw [mem_comap, mem_centralizer_iff]
    intro c hc
    have hcm : φ.symm c ∈ C := by
      have hmap := characteristic_iff_map_eq.mp hCch φ.symm
      rw [← hmap]; exact mem_map_of_mem _ hc
    have h1 := mem_centralizer_iff.mp hx (φ.symm c) hcm
    have h2 := congrArg φ h1
    simpa [map_mul] using h2
  let π : Q →* Q ⧸ C := QuotientGroup.mk' C
  have hπsurj : Function.Surjective π := QuotientGroup.mk'_surjective C
  let D : Subgroup (Q ⧸ C) := ZQ.map π
  have hDne : D ≠ ⊥ := by
    intro hbotD
    have hmem : π x0 ∈ D := ⟨x0, mem_centralizer_iff.mpr fun c hc => (hx0C c hc).symm, rfl⟩
    rw [hbotD, mem_bot] at hmem
    exact hx0nC ((QuotientGroup.eq_one_iff (N := C) x0).mp hmem)
  have hZQn : ZQ.Normal := @Subgroup.normal_centralizer Q _ C hCn
  have hDn : D.Normal := hZQn.map π hπsurj
  have hDcent_ne : D ⊓ center (Q ⧸ C) ≠ ⊥ := by
    have hQp : IsPGroup q (Q ⧸ C) := hQ.to_quotient C
    let _ : MulAction (Q ⧸ C) D :=
      { smul := fun g d => ⟨g * d.1 * g⁻¹, hDn.conj_mem d.1 d.2 g⟩
        one_smul := fun d => Subtype.ext (by change 1 * d.1 * 1⁻¹ = d.1; simp)
        mul_smul := fun g h d => Subtype.ext (by
          change g * h * d.1 * (g * h)⁻¹ = g * (h * d.1 * h⁻¹) * g⁻¹; group) }
    have hmod := hQp.card_modEq_card_fixedPoints D
    have hqD : q ∣ Nat.card D := by
      have hDp : IsPGroup q D := fun ⟨x, _⟩ => by obtain ⟨k, hk⟩ := hQp x; exact ⟨k, Subtype.ext hk⟩
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hDp
      rcases k with _ | k
      · rw [pow_zero] at hk
        exact absurd (eq_bot_of_card_eq _ hk) hDne
      · exact hk ▸ dvd_pow_self q k.succ_ne_zero
    have hfix0 : q ∣ Nat.card (MulAction.fixedPoints (Q ⧸ C) D) :=
      Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hqD))
    have h1fix : (⟨1, D.one_mem⟩ : D) ∈ MulAction.fixedPoints (Q ⧸ C) D := fun g =>
      Subtype.ext (by change g * (1 : Q ⧸ C) * g⁻¹ = 1; simp)
    have hcardgt : 1 < Nat.card (MulAction.fixedPoints (Q ⧸ C) D) := by
      have hpos : 0 < Nat.card (MulAction.fixedPoints (Q ⧸ C) D) := by
        have : Nonempty (MulAction.fixedPoints (Q ⧸ C) D) := ⟨⟨⟨1, D.one_mem⟩, h1fix⟩⟩
        exact Nat.card_pos
      exact lt_of_lt_of_le hq.one_lt (Nat.le_of_dvd hpos hfix0)
    have : Nontrivial (MulAction.fixedPoints (Q ⧸ C) D) :=
      Finite.one_lt_card_iff_nontrivial.mp hcardgt
    obtain ⟨⟨d, hd⟩, hne⟩ := exists_ne (⟨⟨1, D.one_mem⟩, h1fix⟩ : MulAction.fixedPoints (Q ⧸ C) D)
    intro hbotDC
    have hdmem : d.1 ∈ D ⊓ center (Q ⧸ C) := by
      refine ⟨d.2, mem_center_iff.mpr fun g => ?_⟩
      have h1 : g * d.1 * g⁻¹ = d.1 := congrArg Subtype.val (hd g)
      calc g * d.1 = (g * d.1 * g⁻¹) * g := by group
        _ = d.1 * g := by rw [h1]
    rw [hbotDC, mem_bot] at hdmem
    exact hne (Subtype.ext (Subtype.ext hdmem))
  let M : Subgroup Q := (D ⊓ center (Q ⧸ C)).comap π
  let A : Subgroup Q := M ⊓ ZQ
  have hAch : A.Characteristic := by
    rw [Subgroup.characteristic_iff_le_comap]
    intro φ a ha
    rw [mem_comap]
    have hφC : C.map φ.toMonoidHom = C := characteristic_iff_map_eq.mp hCch φ
    have hφZ : ZQ.map φ.toMonoidHom = ZQ := characteristic_iff_map_eq.mp hZQch φ
    have haZ : φ a ∈ ZQ := hφZ ▸ mem_map_of_mem _ ha.2
    refine ⟨?_, haZ⟩
    change π (φ a) ∈ D ⊓ center (Q ⧸ C)
    refine ⟨⟨φ a, haZ, rfl⟩, mem_center_iff.mpr fun g => ?_⟩
    obtain ⟨x, rfl⟩ := hπsurj g
    have h1 : π (φ.symm x) * π a = π a * π (φ.symm x) :=
      mem_center_iff.mp ha.1.2 (π (φ.symm x))
    have h2 : φ.symm x * a * (φ.symm x)⁻¹ * a⁻¹ ∈ C := by
      rw [← QuotientGroup.eq_one_iff (N := C)]
      change π (φ.symm x * a * (φ.symm x)⁻¹ * a⁻¹) = 1
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, h1]; group
    have h3 : φ (φ.symm x * a * (φ.symm x)⁻¹ * a⁻¹) ∈ C :=
      hφC ▸ mem_map_of_mem _ h2
    have h4 : x * φ a * x⁻¹ * (φ a)⁻¹ ∈ C := by simpa [map_mul, map_inv] using h3
    have h5 : π (x * φ a * x⁻¹ * (φ a)⁻¹) = 1 := (QuotientGroup.eq_one_iff (N := C) _).mpr h4
    rw [map_mul, map_mul, map_mul, map_inv, map_inv] at h5
    calc π x * π (φ a) = (π x * π (φ a) * (π x)⁻¹ * (π (φ a))⁻¹) * (π (φ a) * π x) := by group
      _ = 1 * (π (φ a) * π x) := by rw [h5]
      _ = π (φ a) * π x := one_mul _
  have hAnleC : ¬ A ≤ C := by
    intro hle
    apply hDcent_ne
    rw [eq_bot_iff]
    rintro y ⟨⟨z, hzZ, rfl⟩, hyZ⟩
    have hzA : z ∈ A := ⟨⟨⟨z, hzZ, rfl⟩, hyZ⟩, hzZ⟩
    exact mem_bot.mpr ((QuotientGroup.eq_one_iff (N := C) z).mpr (hle hzA))
  let C' : Subgroup Q := C ⊔ A
  have hC'ch : C'.Characteristic := by
    rw [Subgroup.characteristic_iff_le_comap]
    intro φ
    refine sup_le ?_ ?_
    · exact (Subgroup.characteristic_iff_le_comap.mp hCch φ).trans (comap_mono le_sup_left)
    · exact (Subgroup.characteristic_iff_le_comap.mp hAch φ).trans (comap_mono le_sup_right)
  have hC'comm : ∀ x : Q, ∀ u ∈ C', ⁅x, u⁆ ∈ C' ∧ ∀ d ∈ C', ⁅x, u⁆ * d = d * ⁅x, u⁆ := by
    have hZle : ∀ z ∈ C, (∀ d ∈ C, z * d = d * z) → z ∈ C' ∧ ∀ d ∈ C', z * d = d * z := by
      intro z hzC hzcent
      refine ⟨mem_sup_left hzC, fun d hd => ?_⟩
      have hdCA : d ∈ (C : Set Q) * (A : Set Q) := by
        rw [← coe_mul_of_right_le_normalizer_left C A (fun g _ => by
          rw [mem_normalizer_iff]
          intro t
          exact ⟨fun ht => hCn.conj_mem t ht g, fun ht => by
            have := hCn.conj_mem' (g * t * g⁻¹) ht g; simpa [mul_assoc] using this⟩)]
        exact hd
      obtain ⟨c, hc, a, ha, rfl⟩ := hdCA
      have hzc : z * c = c * z := hzcent c hc
      have hza : z * a = a * z := mem_centralizer_iff.mp ha.2 z hzC
      calc z * (c * a) = (z * c) * a := by group
        _ = c * (z * a) := by rw [hzc]; group
        _ = c * (a * z) := by rw [hza]
        _ = (c * a) * z := by group
    intro x u hu
    have huCA : u ∈ (C : Set Q) * (A : Set Q) := by
      rw [← coe_mul_of_right_le_normalizer_left C A (fun g _ => by
        rw [mem_normalizer_iff]
        intro t
        exact ⟨fun ht => hCn.conj_mem t ht g, fun ht => by
          have := hCn.conj_mem' (g * t * g⁻¹) ht g; simpa [mul_assoc] using this⟩)]
      exact hu
    obtain ⟨c, hc, a, ha, rfl⟩ := huCA
    have hxaC : ⁅x, a⁆ ∈ C := by
      rw [← QuotientGroup.eq_one_iff (N := C)]
      change π (x * a * x⁻¹ * a⁻¹) = 1
      rw [map_mul, map_mul, map_mul, map_inv, map_inv]
      have h1 : π x * π a = π a * π x := mem_center_iff.mp ha.1.2 (π x)
      rw [h1]; group
    have hxaZ : ∀ d ∈ C, ⁅x, a⁆ * d = d * ⁅x, a⁆ := by
      intro d hd
      have h1 : ⁅x, a⁆ ∈ ZQ := by
        have hxa : x * a * x⁻¹ ∈ ZQ := hZQn.conj_mem a ha.2 x
        exact mul_mem hxa (inv_mem ha.2)
      exact (mem_centralizer_iff.mp h1 d hd).symm
    have hxcC : ⁅x, c⁆ ∈ C := (hCcomm x c hc).1
    have hxcZ : ∀ d ∈ C, ⁅x, c⁆ * d = d * ⁅x, c⁆ := (hCcomm x c hc).2
    have hcomm_eq : ⁅x, c * a⁆ = ⁅x, c⁆ * ⁅x, a⁆ := by
      have h1 : ⁅x, a⁆ * c = c * ⁅x, a⁆ := hxaZ c hc
      have h2 : c * ⁅x, a⁆ * c⁻¹ = ⁅x, a⁆ := by rw [← h1]; group
      have h3 : x * c * a * x⁻¹ * (c * a)⁻¹ =
          (x * c * x⁻¹ * c⁻¹) * (c * (x * a * x⁻¹ * a⁻¹) * c⁻¹) := by group
      change x * (c * a) * x⁻¹ * (c * a)⁻¹ = (x * c * x⁻¹ * c⁻¹) * (x * a * x⁻¹ * a⁻¹)
      calc x * (c * a) * x⁻¹ * (c * a)⁻¹ = x * c * a * x⁻¹ * (c * a)⁻¹ := by group
        _ = (x * c * x⁻¹ * c⁻¹) * (c * ⁅x, a⁆ * c⁻¹) := h3
        _ = (x * c * x⁻¹ * c⁻¹) * ⁅x, a⁆ := by rw [h2]
    rw [hcomm_eq]
    refine hZle (⁅x, c⁆ * ⁅x, a⁆) (mul_mem hxcC hxaC) fun d hd => ?_
    calc (⁅x, c⁆ * ⁅x, a⁆) * d = ⁅x, c⁆ * (⁅x, a⁆ * d) := by group
      _ = ⁅x, c⁆ * (d * ⁅x, a⁆) := by rw [hxaZ d hd]
      _ = (⁅x, c⁆ * d) * ⁅x, a⁆ := by group
      _ = (d * ⁅x, c⁆) * ⁅x, a⁆ := by rw [hxcZ d hd]
      _ = d * (⁅x, c⁆ * ⁅x, a⁆) := by group
  have hcard : Nat.card C' ≤ Nat.card C := hCmax C' ⟨hC'ch, hC'comm⟩
  have hCeq : C = C' := eq_of_le_of_card_ge le_sup_left hcard
  exact hAnleC (le_sup_right.trans hCeq.symm.le)

/-- For an odd prime `q`, any `q'`-automorphism of a finite `q`-group `Q` that fixes `Ω₁(C)`
pointwise (where `C` is a critical subgroup) is trivial. -/
private theorem aut_eq_one_of_fixes_omega1 {Q : Type*} [Group Q] [Finite Q] {q : ℕ}
    (hq : q.Prime) (hodd : Odd q) (hQ : IsPGroup q Q)
    (C : Subgroup Q) (hCcomm : ∀ x : Q, ∀ c ∈ C, ⁅x, c⁆ ∈ C ∧ ∀ d ∈ C, ⁅x, c⁆ * d = d * ⁅x, c⁆)
    (hCcent : ∀ x : Q, (∀ c ∈ C, x * c = c * x) → x ∈ C)
    (φ : MulAut Q) (hφC : ∀ c ∈ C, φ c ∈ C) (hcop : (orderOf φ).Coprime q)
    (hfix : ∀ c ∈ C, c ^ q = 1 → φ c = c) : φ = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hclC : ∀ a b c : C, ⁅a, b⁆ * c = c * ⁅a, b⁆ := fun a b c =>
    Subtype.ext ((hCcomm a.1 b.1 b.2).2 c.1 c.2)
  have hqdiv : q ∣ q * (q - 1) / 2 := dvd_choose_two_of_odd_prime hq hodd
  have hfixC : ∀ n : ℕ, ∀ c ∈ C, orderOf c ≤ n → φ c = c := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro c hc hord
      by_cases hcq : c ^ q = 1
      · exact hfix c hc hcq
      · have hcpos : 0 < orderOf c := orderOf_pos c
        have hqord : q ∣ orderOf c := by
          obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp hQ) c
          rcases k with _ | k
          · rw [pow_zero] at hk
            exact absurd (by rw [orderOf_eq_one_iff.mp hk, one_pow]) hcq
          · exact hk ▸ dvd_pow_self q k.succ_ne_zero
        have hord_lt : orderOf (c ^ q) < n := by
          rw [orderOf_pow_of_dvd hq.ne_zero hqord]
          have h1 : orderOf c / q < orderOf c := Nat.div_lt_self hcpos hq.one_lt
          omega
        have hφcq : φ (c ^ q) = c ^ q := ih _ hord_lt (c ^ q) (pow_mem hc q) le_rfl
        let z : C := ⟨c⁻¹, inv_mem hc⟩ * ⟨φ c, hφC c hc⟩
        have hzq : z ^ q = 1 := by
          rw [mul_pow_class_two hclC]
          have h1 : (⟨c⁻¹, inv_mem hc⟩ : C) ^ q * (⟨φ c, hφC c hc⟩ : C) ^ q = 1 := by
            apply Subtype.ext
            simp only [Subgroup.coe_mul, Subgroup.coe_pow, OneMemClass.coe_one, inv_pow,
              ← map_pow, hφcq, inv_mul_cancel]
          have h2 : ⁅(⟨φ c, hφC c hc⟩ : C), (⟨c⁻¹, inv_mem hc⟩ : C)⁆ ^ q = 1 := by
            rw [← comm_pow_left hclC]
            apply Subtype.ext
            have h3 : ((⟨φ c, hφC c hc⟩ : C) ^ q : Q) = c ^ q := by
              simp [← map_pow, hφcq]
            change ((⟨φ c, hφC c hc⟩ : C) ^ q : Q) * c⁻¹ * (((⟨φ c, hφC c hc⟩ : C) ^ q : Q))⁻¹ *
              (c⁻¹)⁻¹ = 1
            rw [h3]
            have hccomm : c ^ q * c⁻¹ = c⁻¹ * c ^ q := (Commute.pow_left (Commute.inv_right rfl) q).eq
            calc c ^ q * c⁻¹ * (c ^ q)⁻¹ * (c⁻¹)⁻¹ = (c⁻¹ * c ^ q) * (c ^ q)⁻¹ * c := by
                  rw [hccomm, inv_inv]
              _ = 1 := by group
          obtain ⟨t, ht⟩ := hqdiv
          rw [h1, one_mul, ht, pow_mul, h2, one_pow]
        have hφz : φ z.1 = z.1 := hfix z.1 z.2 (congrArg Subtype.val hzq)
        have hpowφ : ∀ k : ℕ, (φ ^ k) c = c * z.1 ^ k := by
          intro k
          induction k with
          | zero => simp
          | succ k ihk =>
            rw [pow_succ', MulAut.mul_apply, ihk, map_mul, map_pow, hφz, pow_succ]
            have hcz : φ c = c * z.1 := by
              change φ c = c * (c⁻¹ * φ c); group
            rw [hcz]; group
        have hm := hpowφ (orderOf φ)
        rw [pow_orderOf_eq_one, MulAut.one_apply] at hm
        have hzm : z.1 ^ orderOf φ = 1 := by
          have := congrArg (c⁻¹ * ·) hm
          simpa [mul_assoc] using this.symm
        have hz1 : z.1 = 1 := by
          have hd1 : orderOf z.1 ∣ orderOf φ := orderOf_dvd_of_pow_eq_one hzm
          have hd2 : orderOf z.1 ∣ q := orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hzq)
          exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hd1 hd2))
        change c⁻¹ * φ c = 1 at hz1
        calc φ c = c * (c⁻¹ * φ c) := by group
          _ = c := by rw [hz1, mul_one]
  ext x
  have hxz : x⁻¹ * φ x ∈ C := by
    refine hCcent (x⁻¹ * φ x) fun c hc => ?_
    have h1 : ⁅φ x, c⁆ = ⁅x, c⁆ := by
      have hcommC := (hCcomm x c hc).1
      calc ⁅φ x, c⁆ = ⁅φ x, φ c⁆ := by rw [hfixC _ c hc le_rfl]
        _ = φ ⁅x, c⁆ := (map_commutatorElement φ x c).symm
        _ = ⁅x, c⁆ := hfixC _ ⁅x, c⁆ hcommC le_rfl
    change φ x * c * (φ x)⁻¹ * c⁻¹ = x * c * x⁻¹ * c⁻¹ at h1
    have h2 : φ x * c * (φ x)⁻¹ = x * c * x⁻¹ := mul_right_cancel h1
    calc x⁻¹ * φ x * c = x⁻¹ * (φ x * c * (φ x)⁻¹) * φ x := by group
      _ = x⁻¹ * (x * c * x⁻¹) * φ x := by rw [h2]
      _ = c * (x⁻¹ * φ x) := by group
  have hφz : φ (x⁻¹ * φ x) = x⁻¹ * φ x := hfixC _ _ hxz le_rfl
  have hpowφ : ∀ k : ℕ, (φ ^ k) x = x * (x⁻¹ * φ x) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [pow_succ', MulAut.mul_apply, ihk, map_mul, map_pow, hφz, pow_succ']
      have hx1 : φ x = x * (x⁻¹ * φ x) := by group
      calc φ x * (x⁻¹ * φ x) ^ k = (x * (x⁻¹ * φ x)) * (x⁻¹ * φ x) ^ k :=
            congrArg (· * (x⁻¹ * φ x) ^ k) hx1
        _ = x * ((x⁻¹ * φ x) * (x⁻¹ * φ x) ^ k) := mul_assoc _ _ _
  have hm := hpowφ (orderOf φ)
  rw [pow_orderOf_eq_one, MulAut.one_apply] at hm
  have hzm : (x⁻¹ * φ x) ^ orderOf φ = 1 := by
    have := congrArg (x⁻¹ * ·) hm
    simpa [mul_assoc] using this.symm
  have hz1 : x⁻¹ * φ x = 1 := by
    obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp hQ) (x⁻¹ * φ x)
    have hd1 : q ^ k ∣ orderOf φ := hk ▸ orderOf_dvd_of_pow_eq_one hzm
    rcases k with _ | k
    · rw [pow_zero] at hk; exact orderOf_eq_one_iff.mp hk
    · exact absurd (Nat.dvd_one.mp (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd ((dvd_pow_self q k.succ_ne_zero).trans hd1) dvd_rfl)) hq.one_lt.ne'
  calc φ x = x * (x⁻¹ * φ x) := by group
    _ = x := by rw [hz1, mul_one]

/-- Every finite abelian group of order divisible by a prime `p` has a subgroup of index `p`. -/
private theorem exists_subgroup_index_eq_prime_of_comm {A : Type u} [Group A] [Finite A]
    (hcomm : ∀ a b : A, a * b = b * a) {p : ℕ} (hp : p.Prime) (hd : p ∣ Nat.card A) :
    ∃ N : Subgroup A, N.Normal ∧ N.index = p := by
  have : Fact p.Prime := ⟨hp⟩
  suffices h : ∀ n : ℕ, ∀ (B : Type u) [Group B] [Finite B],
      Nat.card B = n → (∀ a b : B, a * b = b * a) → p ∣ n →
      ∃ N : Subgroup B, N.Normal ∧ N.index = p from h _ A rfl hcomm hd
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B _ _ hB hBc hpn
    by_cases heq : n = p
    · refine ⟨⊥, inferInstance, ?_⟩
      rw [Subgroup.index_bot, hB, heq]
    · have hgt : p < n := lt_of_le_of_ne (Nat.le_of_dvd (hB ▸ Nat.card_pos) hpn) (Ne.symm heq)
      by_cases hother : ∃ r, r.Prime ∧ r ≠ p ∧ r ∣ n
      · obtain ⟨r, hr, hrp, hrn⟩ := hother
        have : Fact r.Prime := ⟨hr⟩
        obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := B) r (hB.symm ▸ hrn)
        let K : Subgroup B := zpowers a
        have hKn : K.Normal := ⟨fun x hx g => by rw [hBc g x]; simpa using hx⟩
        have hKcard : Nat.card K = r := by rw [Nat.card_zpowers, ha]
        have hQmul : Nat.card (B ⧸ K) * r = n := by
          have := K.index_mul_card
          rw [Subgroup.index_eq_card, hKcard, hB] at this
          exact this
        have hQlt : Nat.card (B ⧸ K) < n := by
          have hpos : 0 < Nat.card (B ⧸ K) := Nat.card_pos
          have := hr.one_lt
          nlinarith
        have hQp : p ∣ Nat.card (B ⧸ K) := by
          have h1 : p ∣ Nat.card (B ⧸ K) * r := hQmul ▸ hpn
          exact (hp.dvd_mul.mp h1).resolve_right fun h =>
            hrp ((Nat.prime_dvd_prime_iff_eq hp hr).mp h).symm
        have hQc : ∀ x y : B ⧸ K, x * y = y * x := by
          intro x y
          obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective K x
          obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective K y
          rw [← map_mul, ← map_mul, hBc u v]
        obtain ⟨N, hNn, hNi⟩ := ih _ hQlt (B ⧸ K) rfl hQc hQp
        exact ⟨N.comap (QuotientGroup.mk' K), hNn.comap _,
          by rw [Subgroup.index_comap_of_surjective N (QuotientGroup.mk'_surjective K), hNi]⟩
      · push Not at hother
        obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := B) p (hB.symm ▸ hpn)
        let K : Subgroup B := zpowers a
        have hKn : K.Normal := ⟨fun x hx g => by rw [hBc g x]; simpa using hx⟩
        have hKcard : Nat.card K = p := by rw [Nat.card_zpowers, ha]
        have hQmul : Nat.card (B ⧸ K) * p = n := by
          have := K.index_mul_card
          rw [Subgroup.index_eq_card, hKcard, hB] at this
          exact this
        have hQlt : Nat.card (B ⧸ K) < n := by
          have hpos : 0 < Nat.card (B ⧸ K) := Nat.card_pos
          have := hp.one_lt
          nlinarith
        have hQgt1 : 1 < Nat.card (B ⧸ K) := by nlinarith
        have hQp : p ∣ Nat.card (B ⧸ K) := by
          obtain ⟨r, hr, hrQ⟩ := Nat.exists_prime_and_dvd hQgt1.ne'
          have hrn : r ∣ n := hrQ.trans ⟨p, hQmul.symm⟩
          have hrp : r = p := by_contra fun h => hother r hr h hrn
          rwa [← hrp]
        have hQc : ∀ x y : B ⧸ K, x * y = y * x := by
          intro x y
          obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective K x
          obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective K y
          rw [← map_mul, ← map_mul, hBc u v]
        obtain ⟨N, hNn, hNi⟩ := ih _ hQlt (B ⧸ K) rfl hQc hQp
        exact ⟨N.comap (QuotientGroup.mk' K), hNn.comap _,
          by rw [Subgroup.index_comap_of_surjective N (QuotientGroup.mk'_surjective K), hNi]⟩

/-- If `F < A ≤ F ⊔ centralizer F` with `F` normal and nilpotent and `⁅A, A⁆ ≤ F`, then `A` is
nilpotent. -/
private theorem nilpotent_of_commutator_le_sup_centralizer {G : Type*} [Group G]
    {F A : Subgroup G} (hFn : F.Normal) (hFnil : Group.IsNilpotent F)
    (hAFC : A ≤ F ⊔ centralizer (F : Set G)) (hcommF : ⁅A, A⁆ ≤ F) :
    Group.IsNilpotent A := by
  have hlc : ∀ k, A.lowerCentralSeries (k + 1) ≤ F.lowerCentralSeries k := by
    intro k
    induction k with
    | zero => simpa using hcommF
    | succ k ih =>
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_succ, commutator_le]
      intro x hx a ha
      have hxFk : x ∈ F.lowerCentralSeries k := ih hx
      have hxF : x ∈ F := Subgroup.lowerCentralSeries_le_self F k hxFk
      obtain ⟨f, hf, c, hc, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp (hAFC ha)
      have h1 : x * c = c * x := mem_centralizer_iff.mp hc x hxF
      have h2 : c * x⁻¹ = x⁻¹ * c := by
        calc c * x⁻¹ = x⁻¹ * (x * c) * x⁻¹ := by group
          _ = x⁻¹ * (c * x) * x⁻¹ := by rw [h1]
          _ = x⁻¹ * c := by group
      have hcomm_eq : ⁅x, f * c⁆ = ⁅x, f⁆ := by
        change x * (f * c) * x⁻¹ * (f * c)⁻¹ = x * f * x⁻¹ * f⁻¹
        calc x * (f * c) * x⁻¹ * (f * c)⁻¹ = x * f * (c * x⁻¹) * c⁻¹ * f⁻¹ := by group
          _ = x * f * (x⁻¹ * c) * c⁻¹ * f⁻¹ := by rw [h2]
          _ = x * f * x⁻¹ * f⁻¹ := by group
      rw [hcomm_eq]
      exact commutator_mem_commutator hxFk hf
  refine Subgroup.isNilpotent_of_lowerCentralSeries_eq_bot (n := Group.nilpotencyClass F + 1) ?_
  rw [eq_bot_iff]
  exact (hlc _).trans (Subgroup.lowerCentralSeries_eq_bot_of_nilpotencyClass_le le_rfl).le

/-- In a finite solvable group, if `F < A` are normal subgroups, then `⁅A, A⁆ ⊔ F ≠ A`. -/
private theorem commutator_sup_lt_of_solvable {G : Type*} [Group G] [Finite G]
    (hsol : Group.IsSolvable G) {F A : Subgroup G} (hFn : F.Normal)
    (hFA : F < A) : ⁅A, A⁆ ⊔ F ≠ A := by
  intro hBAeq
  let FA : Subgroup A := F.subgroupOf A
  have hFAn : FA.Normal := normal_subgroupOf_of_le_normalizer (fun a _ =>
    mem_normalizer_iff.mpr fun x => ⟨fun hx => hFn.conj_mem x hx a, fun hx => by
      have h1 := hFn.conj_mem' (a * x * a⁻¹) hx a
      simpa [mul_assoc] using h1⟩)
  have hAnt : Nontrivial (A ⧸ FA) := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hFA.ne (le_antisymm hFA.le fun x hx => by
      have h1 : (QuotientGroup.mk' FA) ⟨x, hx⟩ = 1 := Subsingleton.elim _ _
      have h2 : (⟨x, hx⟩ : A) ∈ FA := (QuotientGroup.eq_one_iff (N := FA) _).mp h1
      exact mem_subgroupOf.mp h2)
  have hAsol : Group.IsSolvable A := Group.isSolvable_of_isSolvable_injective A.subtype_injective
  have hQsol : Group.IsSolvable (A ⧸ FA) := inferInstance
  have hct : commutator (A ⧸ FA) < ⊤ :=
    Group.IsSolvable.commutator_lt_top_of_nontrivial (A ⧸ FA)
  apply hct.ne
  rw [eq_top_iff]
  intro q _
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective FA q
  have haB : (a : G) ∈ (⁅A, A⁆ : Subgroup G) ⊔ F := by rw [hBAeq]; exact a.2
  have hFAle : (⁅A, A⁆ : Subgroup G) ≤ A := commutator_le.mpr fun x hx y hy => by
    change x * y * x⁻¹ * y⁻¹ ∈ A
    exact mul_mem (mul_mem (mul_mem hx hy) (inv_mem hx)) (inv_mem hy)
  obtain ⟨u, hu, f, hf, huf⟩ := Subgroup.mem_sup_of_normal_right.mp haB
  have hfa : f ∈ A := hFA.le hf
  have hua : u ∈ A := hFAle hu
  have hqeq : QuotientGroup.mk' FA a = QuotientGroup.mk' FA ⟨u, hua⟩ := by
    have haeq : a = ⟨u, hua⟩ * ⟨f, hfa⟩ := Subtype.ext huf.symm
    have hff : QuotientGroup.mk' FA ⟨f, hfa⟩ = 1 :=
      (QuotientGroup.eq_one_iff (N := FA) ⟨f, hfa⟩).mpr (mem_subgroupOf.mpr hf)
    rw [haeq, map_mul, hff, mul_one]
  rw [hqeq]
  let K : Subgroup G := ((commutator (A ⧸ FA)).comap (QuotientGroup.mk' FA)).map A.subtype
  have hleK : (⁅A, A⁆ : Subgroup G) ≤ K := by
    rw [commutator_le]
    intro x hx y hy
    refine ⟨⁅(⟨x, hx⟩ : A), (⟨y, hy⟩ : A)⁆, ?_, rfl⟩
    change QuotientGroup.mk' FA ⁅(⟨x, hx⟩ : A), (⟨y, hy⟩ : A)⁆ ∈ commutator (A ⧸ FA)
    rw [map_commutatorElement]
    exact commutator_mem_commutator (mem_top _) (mem_top _)
  obtain ⟨v, hv, hvu⟩ := hleK hu
  have hveq : v = ⟨u, hua⟩ := Subtype.ext hvu
  exact hveq ▸ hv

/-- If `H` and `K` are normal subgroups, then `H ⊔ K` is normal. -/
private theorem normal_sup_of_normal {G : Type*} [Group G] {H K : Subgroup G}
    (hHn : H.Normal) (hKn : K.Normal) : (H ⊔ K).Normal := by
  refine ⟨fun x hx g => ?_⟩
  obtain ⟨h, hh, k, hk, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hx
  have h1 : g * (h * k) * g⁻¹ = (g * h * g⁻¹) * (g * k * g⁻¹) := by group
  rw [h1]
  exact mul_mem (mem_sup_left (hHn.conj_mem h hh g)) (mem_sup_right (hKn.conj_mem k hk g))

/-- If `A` is a normal subgroup, then `⁅A, A⁆` is normal. -/
private theorem normal_commutator_of_normal {G : Type*} [Group G] {A : Subgroup G}
    (hAn : A.Normal) : (⁅A, A⁆ : Subgroup G).Normal := by
  refine ⟨fun x hx g => ?_⟩
  let L : Subgroup G := (⁅A, A⁆ : Subgroup G).comap (MulAut.conj g).toMonoidHom
  have hle : (⁅A, A⁆ : Subgroup G) ≤ L := by
    rw [commutator_le]
    intro a ha b hb
    change g * ⁅a, b⁆ * g⁻¹ ∈ (⁅A, A⁆ : Subgroup G)
    have h1 : g * ⁅a, b⁆ * g⁻¹ = ⁅g * a * g⁻¹, g * b * g⁻¹⁆ := by
      simp only [commutatorElement_def]; group
    rw [h1]
    exact commutator_mem_commutator (hAn.conj_mem a ha g) (hAn.conj_mem b hb g)
  exact hle hx

/-- In a finite solvable group, a normal nilpotent subgroup of maximal order contains its
centralizer. -/
private theorem centralizer_le_of_max_nilpotent {G : Type*} [Group G] [Finite G]
    (hsol : Group.IsSolvable G) (F : Subgroup G) (hFn : F.Normal) (hFnil : Group.IsNilpotent F)
    (hFmax : ∀ K : Subgroup G, K.Normal → Group.IsNilpotent K → Nat.card K ≤ Nat.card F) :
    centralizer (F : Set G) ≤ F := by
  let C : Subgroup G := centralizer (F : Set G)
  have hCn : C.Normal := @Subgroup.normal_centralizer G _ F hFn
  have hno : ∀ n : ℕ, ∀ A : Subgroup G, Nat.card A = n → F < A → A ≤ F ⊔ C → A.Normal → False := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A hAn_card hFA hAFC hAn
      let B : Subgroup G := ⁅A, A⁆ ⊔ F
      have hBn : B.Normal := normal_sup_of_normal (normal_commutator_of_normal hAn) hFn
      have hFB : F ≤ B := le_sup_right
      have hBA : B ≤ A := sup_le (commutator_le.mpr fun x hx y hy => by
        change x * y * x⁻¹ * y⁻¹ ∈ A
        exact mul_mem (mul_mem (mul_mem hx hy) (inv_mem hx)) (inv_mem hy)) hFA.le
      have hBne : B ≠ A := commutator_sup_lt_of_solvable hsol hFn hFA
      by_cases hBF : B = F
      · have hcommF : ⁅A, A⁆ ≤ F := le_sup_left.trans hBF.le
        have hAnil : Group.IsNilpotent A :=
          nilpotent_of_commutator_le_sup_centralizer hFn hFnil hAFC hcommF
        exact hFA.ne (eq_of_le_of_card_ge hFA.le (hFmax A hAn hAnil))
      · have hBlt : Nat.card B < n := by
          rw [← hAn_card]
          exact lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos (card_dvd_of_le hBA)) fun h =>
            hBne (eq_of_le_of_card_ge hBA h.ge)
        exact ih (Nat.card B) hBlt B rfl (lt_of_le_of_ne hFB (Ne.symm hBF)) (hBA.trans hAFC) hBn
  by_contra hnot
  have hltFC : F < F ⊔ C := lt_of_le_of_ne le_sup_left fun h => hnot (le_sup_right.trans h.symm.le)
  exact hno (Nat.card (F ⊔ C : Subgroup G)) (F ⊔ C) rfl hltFC le_rfl (normal_sup_of_normal hFn hCn)

/-- Every odd-order group normalizing a non-scalar abelian `q'`-subgroup of `GL(2, K)` (with `K`
algebraically closed) is abelian. -/
private theorem odd_normalizer_nonscalar_abelian_gl2 {X K : Type*} [Group X] [Finite X]
    [Field K] [IsAlgClosed K]
    (ρ : X →* Module.End K (Fin 2 → K)) (hρ : Function.Injective ρ)
    (N A : Subgroup X) (hNodd : Odd (Nat.card N)) (hAn : N ≤ normalizer (A : Set X))
    (hAcomm : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (hAcard : (Nat.card A : K) ≠ 0)
    (a0 : X) (ha0 : a0 ∈ A) (hns : ¬ ∃ c : K, ρ a0 = c • 1) :
    ∀ x ∈ N, ∀ y ∈ N, x * y = y * x := by
  classical
  have hss : (ρ a0).IsSemisimple := by
    refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (p := Polynomial.X ^ (Nat.card A) - Polynomial.C 1) ?_ ?_
    · exact (Polynomial.separable_X_pow_sub_C 1 hAcard one_ne_zero).squarefree
    · rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one, ← map_pow]
      have hpow : a0 ^ Nat.card A = 1 := by
        have : Fintype A := Fintype.ofFinite A
        rw [Nat.card_eq_fintype_card]
        exact congrArg Subtype.val (pow_card_eq_one (x := (⟨a0, ha0⟩ : A)))
      rw [hpow, map_one, sub_self]
  have hme : ∀ μ, (ρ a0).maxGenEigenspace μ = (ρ a0).eigenspace μ := fun μ =>
    hss.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace μ
  have htop : ⨆ μ : K, (ρ a0).eigenspace μ = ⊤ := by
    simpa only [← hme] using Module.End.iSup_maxGenEigenspace_eq_top (ρ a0)
  have hnotTop : ∀ μ : K, (ρ a0).eigenspace μ ≠ ⊤ := by
    intro μ hT
    apply hns
    refine ⟨μ, LinearMap.ext fun v => ?_⟩
    have hv : v ∈ (ρ a0).eigenspace μ := hT ▸ Submodule.mem_top
    simpa [Module.End.mem_eigenspace_iff] using hv
  have hfin2 : Module.finrank K (Fin 2 → K) = 2 := Module.finrank_fin_fun K
  have hne1 : ∃ μ₁ : K, (ρ a0).eigenspace μ₁ ≠ ⊥ := by
    by_contra hall
    push Not at hall
    have : (⊤ : Submodule K (Fin 2 → K)) = ⊥ := by
      rw [← htop]; simp [hall]
    have h0 : Module.finrank K (⊤ : Submodule K (Fin 2 → K)) = 0 := by rw [this]; simp
    rw [finrank_top] at h0
    omega
  obtain ⟨μ₁, hμ₁⟩ := hne1
  have hne2 : ∃ μ₂ : K, μ₂ ≠ μ₁ ∧ (ρ a0).eigenspace μ₂ ≠ ⊥ := by
    by_contra hall
    push Not at hall
    have hle : ⨆ μ : K, (ρ a0).eigenspace μ ≤ (ρ a0).eigenspace μ₁ := by
      refine iSup_le fun μ => ?_
      by_cases h : μ = μ₁
      · rw [h]
      · rw [hall μ h]; exact bot_le
    rw [htop, top_le_iff] at hle
    exact hnotTop μ₁ hle
  obtain ⟨μ₂, hμ21, hμ₂⟩ := hne2
  let L₁ : Submodule K (Fin 2 → K) := (ρ a0).eigenspace μ₁
  let L₂ : Submodule K (Fin 2 → K) := (ρ a0).eigenspace μ₂
  have hdim : ∀ L : Submodule K (Fin 2 → K), L ≠ ⊥ → L ≠ ⊤ → Module.finrank K L = 1 := by
    intro L hbot htopL
    have hpos : 0 < Module.finrank K L := by
      obtain ⟨v, hvL, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v, hvL⟩, fun h => hv0 (congrArg Subtype.val h)⟩
    have hlt : Module.finrank K L < 2 := by
      calc Module.finrank K L < Module.finrank K (Fin 2 → K) := Submodule.finrank_lt htopL
        _ = 2 := hfin2
    omega
  have hL1dim : Module.finrank K L₁ = 1 := hdim L₁ hμ₁ (hnotTop μ₁)
  have hL2dim : Module.finrank K L₂ = 1 := hdim L₂ hμ₂ (hnotTop μ₂)
  have hdisj : L₁ ⊓ L₂ = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨hv1, hv2⟩
    change v ∈ (ρ a0).eigenspace μ₁ at hv1
    change v ∈ (ρ a0).eigenspace μ₂ at hv2
    rw [Module.End.mem_eigenspace_iff] at hv1 hv2
    have h1 : (μ₁ - μ₂) • v = 0 := by
      rw [sub_smul, ← hv1, ← hv2, sub_self]
    exact (smul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hμ21.symm)
  have hsup : L₁ ⊔ L₂ = ⊤ := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq L₁ L₂
    rw [hL1dim, hL2dim, hdisj, finrank_bot, add_zero] at h1
    exact Submodule.eq_top_of_finrank_eq (h1.trans hfin2.symm)
  have hAinv : ∀ a ∈ A, (∀ v ∈ L₁, ρ a v ∈ L₁) ∧ (∀ v ∈ L₂, ρ a v ∈ L₂) := by
    intro a ha
    have hcomm : ρ a ∘ₗ ρ a0 = ρ a0 ∘ₗ ρ a := by
      change ρ a * ρ a0 = ρ a0 * ρ a
      rw [← map_mul, ← map_mul, hAcomm a ha a0 ha0]
    constructor
    · intro v hv
      rw [Module.End.mem_eigenspace_iff] at hv ⊢
      calc ρ a0 (ρ a v) = (ρ a0 ∘ₗ ρ a) v := rfl
        _ = (ρ a ∘ₗ ρ a0) v := by rw [hcomm]
        _ = ρ a (μ₁ • v) := by simp [hv]
        _ = μ₁ • ρ a v := map_smul _ _ _
    · intro v hv
      rw [Module.End.mem_eigenspace_iff] at hv ⊢
      calc ρ a0 (ρ a v) = (ρ a0 ∘ₗ ρ a) v := rfl
        _ = (ρ a ∘ₗ ρ a0) v := by rw [hcomm]
        _ = ρ a (μ₂ • v) := by simp [hv]
        _ = μ₂ • ρ a v := map_smul _ _ _
  have hunique : ∀ L : Submodule K (Fin 2 → K), Module.finrank K L = 1 →
      (∀ v ∈ L, ρ a0 v ∈ L) → L = L₁ ∨ L = L₂ := by
    intro L hLdim hLinv
    obtain ⟨v, hvL, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := L) (by
      intro hb; rw [hb, finrank_bot] at hLdim; omega)
    have hmem : v ∈ L₁ ⊔ L₂ := hsup ▸ Submodule.mem_top
    obtain ⟨v1, hv1, v2, hv2, rfl⟩ := Submodule.mem_sup.mp hmem
    have hspan : Submodule.span K {v1 + v2} = L := by
      refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvL)) ?_
      rw [finrank_span_singleton hv0, hLdim]
    have hav : ρ a0 (v1 + v2) ∈ Submodule.span K {v1 + v2} := hspan ▸ hLinv _ hvL
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hav
    rw [map_add, Module.End.mem_eigenspace_iff.mp hv1, Module.End.mem_eigenspace_iff.mp hv2,
      smul_add] at hc
    have hdiff : (c - μ₁) • v1 = (μ₂ - c) • v2 := by
      have h1 : (c - μ₁) • v1 + (c - μ₂) • v2 = 0 := by
        calc (c - μ₁) • v1 + (c - μ₂) • v2 = (c • v1 + c • v2) - (μ₁ • v1 + μ₂ • v2) := by
              simp only [sub_smul]; abel
          _ = 0 := by rw [hc, sub_self]
      have h2 : (c - μ₁) • v1 = -((c - μ₂) • v2) := eq_neg_of_add_eq_zero_left h1
      rw [h2, ← neg_smul, neg_sub]
    have hzero : (c - μ₁) • v1 = 0 := by
      have hm1 : (c - μ₁) • v1 ∈ L₁ := L₁.smul_mem _ hv1
      have hm2 : (c - μ₁) • v1 ∈ L₂ := hdiff.symm ▸ L₂.smul_mem _ hv2
      have hm : (c - μ₁) • v1 ∈ L₁ ⊓ L₂ := ⟨hm1, hm2⟩
      rwa [hdisj, Submodule.mem_bot] at hm
    have hzero2 : (μ₂ - c) • v2 = 0 := hdiff ▸ hzero
    rcases smul_eq_zero.mp hzero with hc1 | hv10
    · have hceq : c = μ₁ := sub_eq_zero.mp hc1
      have hv20 : v2 = 0 := (smul_eq_zero.mp hzero2).resolve_left (by rw [hceq]; exact sub_ne_zero.mpr hμ21)
      left
      rw [← hspan, hv20, add_zero]
      exact Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv1))
        (by rw [finrank_span_singleton (by simpa [hv20] using hv0), hL1dim])
    · right
      rw [← hspan, hv10, zero_add]
      exact Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv2))
        (by rw [finrank_span_singleton (by simpa [hv10] using hv0), hL2dim])
  have hρ_inj : ∀ g : X, Function.Injective (ρ g) := by
    intro g u v huv
    have h1 := congrArg (ρ g⁻¹) huv
    have hmul : ∀ w, ρ g⁻¹ (ρ g w) = w := fun w => by
      change (ρ g⁻¹ * ρ g) w = w
      rw [← map_mul, inv_mul_cancel, map_one]; rfl
    simpa [hmul] using h1
  have hNperm : ∀ g ∈ N, (L₁.map (ρ g) = L₁ ∨ L₁.map (ρ g) = L₂) ∧
      (L₂.map (ρ g) = L₁ ∨ L₂.map (ρ g) = L₂) := by
    intro g hg
    have hinv_img : ∀ L : Submodule K (Fin 2 → K), (∀ a ∈ A, ∀ v ∈ L, ρ a v ∈ L) →
        ∀ v ∈ L.map (ρ g), ρ a0 v ∈ L.map (ρ g) := by
      rintro L hLA _ ⟨w, hwL, rfl⟩
      have ha' : g⁻¹ * a0 * g ∈ A := by
        have h1 := (mem_normalizer_iff.mp (hAn (inv_mem hg)) a0).mp ha0
        simpa [mul_assoc] using h1
      refine ⟨ρ (g⁻¹ * a0 * g) w, hLA _ ha' w hwL, ?_⟩
      change (ρ g * ρ (g⁻¹ * a0 * g)) w = (ρ a0 * ρ g) w
      rw [← map_mul, ← map_mul]
      congr 1; group
    constructor
    · refine hunique (L₁.map (ρ g)) ?_ (hinv_img L₁ fun a ha => (hAinv a ha).1)
      let e := LinearEquiv.ofInjectiveOfFinrankEq (ρ g) (hρ_inj g) rfl
      have he : (e : (Fin 2 → K) →ₗ[K] (Fin 2 → K)) = ρ g := LinearEquiv.coe_ofInjectiveOfFinrankEq _ _ _
      rw [← he, LinearEquiv.finrank_map_eq, hL1dim]
    · refine hunique (L₂.map (ρ g)) ?_ (hinv_img L₂ fun a ha => (hAinv a ha).2)
      let e := LinearEquiv.ofInjectiveOfFinrankEq (ρ g) (hρ_inj g) rfl
      have he : (e : (Fin 2 → K) →ₗ[K] (Fin 2 → K)) = ρ g := LinearEquiv.coe_ofInjectiveOfFinrankEq _ _ _
      rw [← he, LinearEquiv.finrank_map_eq, hL2dim]
  have hNne : ∀ g ∈ N, L₁.map (ρ g) ≠ L₂.map (ρ g) := by
    intro g hg heq
    obtain ⟨v1, hv1, hv10⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ₁
    have hm : ρ g v1 ∈ L₂.map (ρ g) := heq ▸ Submodule.mem_map_of_mem hv1
    obtain ⟨v2, hv2, hv12⟩ := hm
    have hv : v2 = v1 := hρ_inj g hv12
    have hmem : v1 ∈ L₁ ⊓ L₂ := ⟨hv1, hv ▸ hv2⟩
    rw [hdisj, Submodule.mem_bot] at hmem
    exact hv10 hmem
  have hNsq : ∀ g ∈ N, L₁.map (ρ (g ^ 2)) = L₁ ∧ L₂.map (ρ (g ^ 2)) = L₂ := by
    intro g hg
    have hmulL : ∀ L : Submodule K (Fin 2 → K), L.map (ρ (g ^ 2)) = (L.map (ρ g)).map (ρ g) := by
      intro L
      rw [pow_two, map_mul]
      exact Submodule.map_comp (ρ g) (ρ g) L
    rw [hmulL, hmulL]
    rcases (hNperm g hg).1 with h1 | h1 <;> rcases (hNperm g hg).2 with h2 | h2
    · exact ⟨by rw [h1, h1], by exact absurd (h1.trans h2.symm) (hNne g hg)⟩
    · exact ⟨by rw [h1, h1], by rw [h2, h2]⟩
    · exact ⟨by rw [h1, h2], by rw [h2, h1]⟩
    · exact absurd (h1.trans h2.symm) (hNne g hg)
  have hNfix : ∀ g ∈ N, L₁.map (ρ g) = L₁ ∧ L₂.map (ρ g) = L₂ := by
    intro g hg
    have hord_odd : Odd (orderOf (⟨g, hg⟩ : N)) := hNodd.of_dvd_nat (_root_.orderOf_dvd_natCard (⟨g, hg⟩ : N))
    obtain ⟨k, hk⟩ := hord_odd
    have hgeq : g = (g ^ 2) ^ (k + 1) := by
      have hpow1 : g ^ (2 * k + 1) = 1 := by
        have := pow_orderOf_eq_one (⟨g, hg⟩ : N)
        rw [hk] at this
        exact congrArg Subtype.val this
      calc g = g ^ (2 * k + 1) * g := by rw [hpow1, one_mul]
        _ = g ^ (2 * (k + 1)) := by rw [← pow_succ, show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
        _ = (g ^ 2) ^ (k + 1) := pow_mul g 2 (k + 1)
    have hind : ∀ m : ℕ, L₁.map (ρ ((g ^ 2) ^ m)) = L₁ ∧ L₂.map (ρ ((g ^ 2) ^ m)) = L₂ := by
      intro m
      induction m with
      | zero =>
        rw [pow_zero, map_one]
        exact ⟨Submodule.map_id L₁, Submodule.map_id L₂⟩
      | succ m ihm =>
        rw [pow_succ, map_mul, Module.End.mul_eq_comp]
        exact ⟨by rw [Submodule.map_comp, (hNsq g hg).1, ihm.1],
          by rw [Submodule.map_comp, (hNsq g hg).2, ihm.2]⟩
    rw [hgeq]
    exact hind (k + 1)
  -- Since `N` preserves two complementary 1-dim spaces `L₁, L₂`, `ρ` is commutative on `N`
  obtain ⟨e1, he1, he10⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ₁
  obtain ⟨e2, he2, he20⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ₂
  have hspan1 : Submodule.span K {e1} = L₁ :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he1))
      (by rw [finrank_span_singleton he10, hL1dim])
  have hspan2 : Submodule.span K {e2} = L₂ :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he2))
      (by rw [finrank_span_singleton he20, hL2dim])
  have hdiag : ∀ g ∈ N, (∃ c1 : K, ρ g e1 = c1 • e1) ∧ (∃ c2 : K, ρ g e2 = c2 • e2) := by
    intro g hg
    constructor
    · have hm : ρ g e1 ∈ Submodule.span K {e1} :=
        hspan1.symm ▸ (hNfix g hg).1 ▸ Submodule.mem_map_of_mem he1
      exact (Submodule.mem_span_singleton.mp hm).imp fun c hc => hc.symm
    · have hm : ρ g e2 ∈ Submodule.span K {e2} :=
        hspan2.symm ▸ (hNfix g hg).2 ▸ Submodule.mem_map_of_mem he2
      exact (Submodule.mem_span_singleton.mp hm).imp fun c hc => hc.symm
  intro x hx y hy
  apply hρ
  obtain ⟨⟨c1, hc1⟩, ⟨c2, hc2⟩⟩ := hdiag x hx
  obtain ⟨⟨d1, hd1⟩, ⟨d2, hd2⟩⟩ := hdiag y hy
  apply LinearMap.ext
  intro v
  have hv : v ∈ L₁ ⊔ L₂ := hsup ▸ Submodule.mem_top
  obtain ⟨v1, hv1, v2, hv2, rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨a1, rfl⟩ := Submodule.mem_span_singleton.mp (hspan1.symm ▸ hv1)
  obtain ⟨a2, rfl⟩ := Submodule.mem_span_singleton.mp (hspan2.symm ▸ hv2)
  simp only [map_mul, Module.End.mul_apply, map_add, map_smul, hc1, hc2, hd1, hd2, smul_smul]
  congr 1 <;> [congr 1; congr 1] <;> ring

/-- Every finite solvable group of odd order with `O_q(X) = 1` that embeds into `GL(2, K)` (with
`K` algebraically closed of characteristic `q`) is abelian. -/
private theorem solvable_odd_gl2_comm {X K : Type*} [Group X] [Finite X] [Field K] [IsAlgClosed K]
    (hsol : Group.IsSolvable X) (hodd : Odd (Nat.card X)) {q : ℕ} (hq : q.Prime)
    (hchar : (q : K) = 0)
    (hOq : ∀ R : Subgroup X, R.Normal → IsPGroup q R → R = ⊥)
    (ρ : X →* Module.End K (Fin 2 → K)) (hρ : Function.Injective ρ) :
    ∀ x y : X, x * y = y * x := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  let Fset : Set (Subgroup X) := {R | R.Normal ∧ Group.IsNilpotent R}
  obtain ⟨F, ⟨hFn, hFnil⟩, hFmax⟩ := Set.exists_max_image Fset (fun R => Nat.card R)
    (Set.toFinite _) ⟨⊥, inferInstance, inferInstance⟩
  have hFcent : centralizer (F : Set X) ≤ F :=
    centralizer_le_of_max_nilpotent hsol F hFn hFnil fun R hRn hRnil => hFmax R ⟨hRn, hRnil⟩
  have hqF : ¬ q ∣ Nat.card F := by
    intro hd
    let Q : Sylow q F := default
    have hQn : (Q : Subgroup F).Normal := inferInstance
    have hQch : (Q : Subgroup F).Characteristic := Q.characteristic_of_normal hQn
    have hQmN : ((Q : Subgroup F).map F.subtype).Normal := by
      refine ⟨fun x hx g => ?_⟩
      obtain ⟨y, hy, rfl⟩ := hx
      let φ : MulAut F :=
        { toFun := fun z => ⟨g * z * g⁻¹, hFn.conj_mem z z.2 g⟩
          invFun := fun z => ⟨g⁻¹ * z * g, hFn.conj_mem' z z.2 g⟩
          left_inv := fun z => Subtype.ext (by group)
          right_inv := fun z => Subtype.ext (by group)
          map_mul' := fun a b => Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
      have hmap : (Q : Subgroup F).map φ.toMonoidHom = Q := characteristic_iff_map_eq.mp hQch φ
      exact ⟨φ y, hmap ▸ mem_map_of_mem _ hy, rfl⟩
    have hQbot := hOq _ hQmN (Q.isPGroup'.map _)
    have hQb : (Q : Subgroup F) = ⊥ := (map_eq_bot_iff_of_injective _ F.subtype_injective).mp hQbot
    have hqQ : q ∣ Nat.card Q := Q.dvd_card_of_dvd_card hd
    rw [hQb, card_bot] at hqQ
    exact hq.one_lt.ne' (Nat.dvd_one.mp hqQ)
  have hcharK : CharP K q := (CharP.charP_iff_prime_eq_zero hq).mpr hchar
  have hcardK : ∀ A : Subgroup X, A ≤ F → (Nat.card A : K) ≠ 0 := by
    intro A hAF hzero
    rw [CharP.cast_eq_zero_iff K q] at hzero
    exact hqF (hzero.trans (card_dvd_of_le hAF))
  -- First show `F` is abelian
  have hFcomm : ∀ a ∈ F, ∀ b ∈ F, a * b = b * a := by
    by_contra hnc
    push Not at hnc
    let ZF : Subgroup F := center F
    have hZFne : ZF ≠ ⊤ := by
      intro ht
      obtain ⟨a, ha, b, hb, hab⟩ := hnc
      have hmem : (⟨a, ha⟩ : F) ∈ ZF := ht ▸ mem_top _
      exact hab (congrArg Subtype.val (mem_center_iff.mp hmem ⟨b, hb⟩).symm)
    have hQnt : Nontrivial (F ⧸ ZF) := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      apply hZFne
      rw [eq_top_iff]
      intro x _
      exact (QuotientGroup.eq_one_iff (N := ZF) x).mp (Subsingleton.elim _ _)
    have hQnil : Group.IsNilpotent (F ⧸ ZF) := inferInstance
    have hZne : center (F ⧸ ZF) ≠ ⊥ := Group.IsNilpotent.center_ne_bot (F ⧸ ZF)
    obtain ⟨q0, hq0Z, hq01⟩ : ∃ q0 ∈ center (F ⧸ ZF), q0 ≠ 1 := by
      obtain ⟨q0, hq0, hq0b⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.mpr hZne)
      exact ⟨q0, hq0, fun h => hq0b (mem_bot.mpr h)⟩
    obtain ⟨g0, rfl⟩ := QuotientGroup.mk'_surjective ZF q0
    have hg0nZ : g0 ∉ ZF := fun h => hq01 ((QuotientGroup.eq_one_iff (N := ZF) g0).mpr h)
    let A0 : Subgroup F := ZF ⊔ zpowers g0
    have hA0n : A0.Normal := by
      refine ⟨fun x hx f => ?_⟩
      have hcomm_mod : QuotientGroup.mk' ZF f * QuotientGroup.mk' ZF g0 =
          QuotientGroup.mk' ZF g0 * QuotientGroup.mk' ZF f :=
        mem_center_iff.mp hq0Z (QuotientGroup.mk' ZF f)
      have hg0conj : f * g0 * f⁻¹ ∈ A0 := by
        have h1 : f * g0 * f⁻¹ * g0⁻¹ ∈ ZF := by
          rw [← QuotientGroup.eq_one_iff (N := ZF)]
          change QuotientGroup.mk' ZF (f * g0 * f⁻¹ * g0⁻¹) = 1
          rw [map_mul, map_mul, map_mul, map_inv, map_inv, hcomm_mod]; group
        have h2 : f * g0 * f⁻¹ = (f * g0 * f⁻¹ * g0⁻¹) * g0 := by group
        rw [h2]
        exact mul_mem (mem_sup_left h1) (mem_sup_right (mem_zpowers g0))
      change x ∈ ZF ⊔ zpowers g0 at hx
      rw [Subgroup.sup_eq_closure] at hx
      refine Subgroup.closure_induction (p := fun x _ => f * x * f⁻¹ ∈ A0) ?_ ?_ ?_ ?_ hx
      · rintro y (hy | ⟨k, rfl⟩)
        · exact mem_sup_left (by rw [mem_center_iff.mp hy f]; simpa using hy)
        · rw [← conj_zpow]
          exact zpow_mem hg0conj k
      · simp
      · intro u v _ _ ihu ihv; convert mul_mem ihu ihv using 1; group
      · intro u _ ihu; convert inv_mem ihu using 1; group
    have hA0comm : ∀ a ∈ A0, ∀ b ∈ A0, a * b = b * a := by
      have hstep : ∀ x ∈ A0, ∀ y ∈ A0, x * y = y * x := by
        intro x hx
        change x ∈ ZF ⊔ zpowers g0 at hx
        rw [Subgroup.sup_eq_closure] at hx
        refine Subgroup.closure_induction (p := fun x _ => ∀ y ∈ A0, x * y = y * x) ?_ ?_ ?_ ?_ hx
        · rintro u (hu | ⟨k, rfl⟩) y hy
          · exact (mem_center_iff.mp hu y).symm
          · change y ∈ ZF ⊔ zpowers g0 at hy
            rw [Subgroup.sup_eq_closure] at hy
            refine Subgroup.closure_induction (p := fun y _ => g0 ^ k * y = y * g0 ^ k) ?_ ?_ ?_ ?_ hy
            · rintro v (hv | ⟨m, rfl⟩)
              · exact mem_center_iff.mp hv (g0 ^ k)
              · rw [← zpow_add, ← zpow_add, add_comm]
            · simp
            · intro a b _ _ iha ihb
              calc g0 ^ k * (a * b) = (g0 ^ k * a) * b := by group
                _ = a * (g0 ^ k * b) := by rw [iha]; group
                _ = (a * b) * g0 ^ k := by rw [ihb]; group
            · intro a _ iha
              calc g0 ^ k * a⁻¹ = a⁻¹ * (a * g0 ^ k) * a⁻¹ := by group
                _ = a⁻¹ * (g0 ^ k * a) * a⁻¹ := by rw [iha]
                _ = a⁻¹ * g0 ^ k := by group
        · intro y _; simp
        · intro a b _ _ iha ihb y hy
          calc a * b * y = a * (b * y) := by group
            _ = a * (y * b) := by rw [ihb y hy]
            _ = (a * y) * b := by group
            _ = (y * a) * b := by rw [iha y hy]
            _ = y * (a * b) := by group
        · intro a _ iha y hy
          calc a⁻¹ * y = a⁻¹ * (y * a) * a⁻¹ := by group
            _ = a⁻¹ * (a * y) * a⁻¹ := by rw [iha y hy]
            _ = y * a⁻¹ := by group
      exact hstep
    let A : Subgroup X := A0.map F.subtype
    have hAF : A ≤ F := map_subtype_le A0
    have hAnF : F ≤ normalizer (A : Set X) := by
      refine (normal_subgroupOf_iff_le_normalizer hAF).mp ?_
      change (comap F.subtype (map F.subtype A0)).Normal
      rwa [comap_map_eq_self_of_injective F.subtype_injective]
    have hAcommX : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact congrArg Subtype.val (hA0comm a ha b hb)
    have hns : ¬ ∃ c : K, ρ g0.1 = c • 1 := by
      rintro ⟨c, hc⟩
      apply hg0nZ
      rw [mem_center_iff]
      intro f
      apply Subtype.ext
      apply hρ
      rw [Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul, hc]
      ext v
      simp
    have hFodd : Odd (Nat.card F) := hodd.of_dvd_nat (card_subgroup_dvd_card F)
    have hFab := odd_normalizer_nonscalar_abelian_gl2 ρ hρ F A hFodd hAnF hAcommX
      (hcardK A hAF) g0.1 ⟨g0, mem_sup_right (mem_zpowers g0), rfl⟩ hns
    obtain ⟨a, ha, b, hb, hab⟩ := hnc
    exact hab (hFab a ha b hb)
  -- Now `F` is normal and abelian in `X`
  by_cases hscal : ∀ a ∈ F, ∃ c : K, ρ a = c • 1
  · have hFZ : F ≤ center X := by
      intro a ha
      rw [mem_center_iff]
      intro g
      obtain ⟨c, hc⟩ := hscal a ha
      apply hρ
      rw [map_mul, map_mul, hc]
      ext v
      simp
    have hXleF : (⊤ : Subgroup X) ≤ F := by
      refine le_trans ?_ hFcent
      intro x _
      rw [mem_centralizer_iff]
      intro a ha
      exact (mem_center_iff.mp (hFZ ha) x).symm
    intro x y
    exact hFcomm x (hXleF (mem_top x)) y (hXleF (mem_top y))
  · push Not at hscal
    obtain ⟨a0, ha0, hns⟩ := hscal
    have htopOdd : Odd (Nat.card (⊤ : Subgroup X)) := by
      rwa [Nat.card_congr Subgroup.topEquiv.toEquiv]
    have hFnTop : (⊤ : Subgroup X) ≤ normalizer (F : Set X) := fun g _ => by
      rw [mem_normalizer_iff]
      intro x
      exact ⟨fun hx => hFn.conj_mem x hx g, fun hx => by
        have := hFn.conj_mem' (g * x * g⁻¹) hx g; simpa [mul_assoc] using this⟩
    have hcommTop := odd_normalizer_nonscalar_abelian_gl2 ρ hρ ⊤ F htopOdd hFnTop hFcomm
      (hcardK F le_rfl) a0 ha0 (fun ⟨c, hc⟩ => hns c hc)
    intro x y
    exact hcommTop x (mem_top x) y (mem_top y)

/-- Helper for `exists_zmod_rep_of_comm` with `Module (ZMod q) (Additive A)` parameterized. -/
private theorem exists_zmod_rep_of_comm_mod {G : Type*} {A : Type u} [Group G] [CommGroup A]
    [Finite A] {q : ℕ} [hqf : Fact q.Prime] [Module (ZMod q) (Additive A)]
    (hAcard : Nat.card A < q ^ 3)
    (act : G →* MulAut A) {x0 : G} (hx0 : act x0 ≠ 1) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module (ZMod q) V) (_ : Finite V),
      Module.finrank (ZMod q) V ≤ 2 ∧
      ∃ f : G →* Module.End (ZMod q) V, f x0 ≠ 1 := by
  have hq : q.Prime := hqf.out
  have hdim : Module.finrank (ZMod q) (Additive A) ≤ 2 := by
    by_contra hgt
    push Not at hgt
    have hcardA : Nat.card (Additive A) = q ^ Module.finrank (ZMod q) (Additive A) :=
      (FiniteField.pow_finrank_eq_natCard q (Additive A)).symm
    have hcardA' : Nat.card A = q ^ Module.finrank (ZMod q) (Additive A) := by
      rwa [Nat.card_congr Additive.toMul] at hcardA
    have hle : q ^ 3 ≤ q ^ Module.finrank (ZMod q) (Additive A) :=
      Nat.pow_le_pow_right hq.pos hgt
    omega
  let f : G →* Module.End (ZMod q) (Additive A) :=
    { toFun := fun g =>
        { toFun := fun v => Additive.ofMul (act g (Additive.toMul v))
          map_add' := fun u v => by
            change Additive.ofMul (act g (Additive.toMul u * Additive.toMul v)) = _
            rw [map_mul]; rfl
          map_smul' := fun c v => by
            change Additive.ofMul (act g (Additive.toMul (c • v))) =
              c • Additive.ofMul (act g (Additive.toMul v))
            have hc : ∀ (n : ℕ) (w : Additive A),
                Additive.ofMul (act g (Additive.toMul (n • w))) =
                n • Additive.ofMul (act g (Additive.toMul w)) := by
              intro n w
              induction n with
              | zero => simp
              | succ n ihn =>
                rw [succ_nsmul, succ_nsmul, toMul_add, map_mul, ofMul_mul, ihn]
            have hcast : ∀ w : Additive A, c • w = c.val • w := fun w => by
              calc c • w = (c.val : ZMod q) • w := by rw [ZMod.natCast_zmod_val]
                _ = c.val • w := Nat.cast_smul_eq_nsmul (ZMod q) c.val w
            rw [hcast, hcast, hc] }
      map_one' := by
        apply LinearMap.ext; intro v
        change Additive.ofMul (act 1 (Additive.toMul v)) = v
        simp
      map_mul' := fun g h => by
        apply LinearMap.ext; intro v
        change Additive.ofMul (act (g * h) (Additive.toMul v)) =
          Additive.ofMul (act g (act h (Additive.toMul v)))
        rw [map_mul]; rfl }
  refine ⟨Additive A, inferInstance, inferInstance, inferInstance, hdim, f, fun h1 => hx0 ?_⟩
  apply MulEquiv.ext
  intro a
  exact congrArg Additive.toMul (LinearMap.congr_fun h1 (Additive.ofMul a))

/-- Given a finite abelian group `A` of exponent `q` and order `< q ^ 3` with an action
`act : G →* MulAut A` nontrivial on `x0`, build a `ZMod q`-representation of dimension `≤ 2`
nontrivial on `x0`. -/
private theorem exists_zmod_rep_of_comm {G : Type*} {A : Type u} [Group G] [CommGroup A] [Finite A]
    {q : ℕ} (hq : q.Prime) (hAexp : ∀ a : A, a ^ q = 1)
    (hAcard : Nat.card A < q ^ 3)
    (act : G →* MulAut A) {x0 : G} (hx0 : act x0 ≠ 1) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module (ZMod q) V) (_ : Finite V),
      Module.finrank (ZMod q) V ≤ 2 ∧
      ∃ f : G →* Module.End (ZMod q) V, f x0 ≠ 1 :=
  @exists_zmod_rep_of_comm_mod G A _ _ _ q ⟨hq⟩
    (AddCommGroup.zmodModule fun v => Additive.toMul.injective (hAexp (Additive.toMul v)))
    hAcard act x0 hx0

/-- Given a finite solvable odd-order group `G` with a `ZMod q`-representation on a space `V` of
dimension `≤ 2` that is nontrivial on a `p`-element `x0` (`q ≠ p`), `G` has a normal subgroup of
index `p`. -/
private theorem exists_normal_index_of_zmod_rep {G V : Type*} [Group G] [Finite G]
    (hsol : Group.IsSolvable G) (hodd : Odd (Nat.card G))
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q ≠ p)
    [AddCommGroup V] [Finite V] [Module (ZMod q) V] (hVdim : Module.finrank (ZMod q) V ≤ 2)
    (f : G →* Module.End (ZMod q) V)
    {x0 : G} (hx0p : ∃ k : ℕ, orderOf x0 = p ^ k) (hfx0 : f x0 ≠ 1) :
    ∃ N : Subgroup G, N.Normal ∧ N.index = p := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  let H := G ⧸ f.ker
  let πH : G →* H := QuotientGroup.mk' f.ker
  have hHsol : Group.IsSolvable H := inferInstance
  have hHodd : Odd (Nat.card H) := hodd.of_dvd_nat (by
    have := f.ker.index_mul_card
    rw [Subgroup.index_eq_card] at this
    exact ⟨Nat.card f.ker, by linarith⟩)
  have hpH : p ∣ Nat.card H := by
    have hx0ne : πH x0 ≠ 1 := fun h => hfx0 ((QuotientGroup.eq_one_iff (N := f.ker) x0).mp h)
    have h1 : orderOf (πH x0) ∣ orderOf x0 := orderOf_map_dvd πH x0
    obtain ⟨k, hk⟩ := hx0p
    have h2 : orderOf (πH x0) ∣ p ^ k := hk ▸ h1
    obtain ⟨r, hr, hrord⟩ := Nat.exists_prime_and_dvd (fun h => hx0ne (orderOf_eq_one_iff.mp h))
    have hrp : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow (hrord.trans h2))
    rw [hrp] at hrord
    exact hrord.trans (_root_.orderOf_dvd_natCard (πH x0))
  let fH : H →* Module.End (ZMod q) V := QuotientGroup.lift f.ker f fun _ hx => hx
  have hfH_inj : Function.Injective fH := by
    rw [injective_iff_map_eq_one]
    intro h hh
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective f.ker h
    exact (QuotientGroup.eq_one_iff (N := f.ker) g).mpr hh
  have hHidx : ∃ NH : Subgroup H, NH.Normal ∧ NH.index = p := by
    interval_cases hdv : Module.finrank (ZMod q) V
    · exfalso
      have : Subsingleton V := Module.finrank_zero_iff.mp hdv
      exact hfx0 (LinearMap.ext fun v => Subsingleton.elim _ _)
    · have hHcomm : ∀ a b_el : H, a * b_el = b_el * a := by
        have b := Module.finBasisOfFinrankEq (ZMod q) V hdv
        intro a b_el
        apply hfH_inj
        rw [map_mul, map_mul]
        ext v
        have hlin : ∀ l : Module.End (ZMod q) V, ∃ c : ZMod q, ∀ w : V, l w = c • w := by
          intro l
          refine ⟨b.repr (l (b 0)) 0, fun w => ?_⟩
          have hw : w = b.repr w 0 • b 0 := by
            have h1 := (b.sum_repr w).symm
            simpa [Fin.sum_univ_one] using h1
          have hlw : l (b 0) = b.repr (l (b 0)) 0 • b 0 := by
            have h1 := (b.sum_repr (l (b 0))).symm
            simpa [Fin.sum_univ_one] using h1
          conv_lhs => rw [hw, map_smul, hlw, smul_smul, mul_comm]
          rw [← smul_smul, ← hw]
        obtain ⟨c1, hc1⟩ := hlin (fH a)
        obtain ⟨c2, hc2⟩ := hlin (fH b_el)
        simp only [Module.End.mul_apply, hc1, hc2, smul_smul, mul_comm]
      exact exists_subgroup_index_eq_prime_of_comm hHcomm hp hpH
    · let Qset : Set (Subgroup H) := {R | R.Normal ∧ IsPGroup q R}
      obtain ⟨Oq, ⟨hOqn, hOqp⟩, hOqmax⟩ := Set.exists_max_image Qset (fun R => Nat.card R)
        (Set.toFinite _) ⟨⊥, inferInstance, IsPGroup.of_bot⟩
      by_cases hOqbot : Oq = ⊥
      · let K := AlgebraicClosure (ZMod q)
        let b := Module.finBasisOfFinrankEq (ZMod q) V hdv
        let alg : ZMod q →+* K := algebraMap (ZMod q) K
        let ρ : H →* Module.End K (Fin 2 → K) :=
          { toFun := fun h => Matrix.toLin' ((LinearMap.toMatrix b b (fH h)).map alg)
            map_one' := by
              simp only [map_one, LinearMap.toMatrix_one, Matrix.map_one alg (map_zero alg) (map_one alg),
                Matrix.toLin'_one]; rfl
            map_mul' := fun a c => by
              simp only [map_mul, LinearMap.toMatrix_mul, Matrix.map_mul (f := alg), Matrix.toLin'_mul]; rfl }
        have hρ_inj : Function.Injective ρ := by
          intro a c hac
          apply hfH_inj
          apply (LinearMap.toMatrix b b).injective
          have h1 : (LinearMap.toMatrix b b (fH a)).map alg =
              (LinearMap.toMatrix b b (fH c)).map alg := Matrix.toLin'.injective hac
          ext i j
          exact alg.injective (congrFun (congrFun h1 i) j)
        have hOq_triv : ∀ R : Subgroup H, R.Normal → IsPGroup q R → R = ⊥ := by
          intro R hRn hRp
          have hle := hOqmax R ⟨hRn, hRp⟩
          rw [hOqbot, card_bot] at hle
          exact eq_bot_of_card_eq R (le_antisymm hle Nat.card_pos)
        have hchar : (q : K) = 0 := by
          have : (q : ZMod q) = 0 := ZMod.natCast_self q
          rw [← map_natCast alg q, this, map_zero]
        have hHcomm := solvable_odd_gl2_comm hHsol hHodd hq hchar hOq_triv ρ hρ_inj
        exact exists_subgroup_index_eq_prime_of_comm hHcomm hp hpH
      · let L : Submodule (ZMod q) V :=
          { carrier := {v : V | ∀ u ∈ Oq, fH u v = v}
            add_mem' := fun ha hb u hu => by rw [map_add, ha u hu, hb u hu]
            zero_mem' := fun u _ => map_zero _
            smul_mem' := fun c _ hv u hu => by rw [map_smul, hv u hu] }
        have hLneBot : L ≠ ⊥ := by
          let _ : MulAction Oq V :=
            { smul := fun u v => fH u.1 v
              one_smul := fun v => by change fH 1 v = v; rw [map_one]; rfl
              mul_smul := fun u1 u2 v => by change fH (u1.1 * u2.1) v = fH u1.1 (fH u2.1 v); rw [map_mul]; rfl }
          have hmod := hOqp.card_modEq_card_fixedPoints V
          have hqV : q ∣ Nat.card V := by
            have := FiniteField.pow_finrank_eq_natCard q V
            rw [hdv] at this
            rw [← this]; exact dvd_pow_self q (by norm_num)
          have hfix0 : q ∣ Nat.card (MulAction.fixedPoints Oq V) :=
            Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hqV))
          have h0fix : (0 : V) ∈ MulAction.fixedPoints Oq V := fun u => map_zero (fH u.1)
          have hcardgt : 1 < Nat.card (MulAction.fixedPoints Oq V) := by
            have : Nonempty (MulAction.fixedPoints Oq V) := ⟨⟨0, h0fix⟩⟩
            exact lt_of_lt_of_le hq.one_lt (Nat.le_of_dvd Nat.card_pos hfix0)
          have : Nontrivial (MulAction.fixedPoints Oq V) :=
            Finite.one_lt_card_iff_nontrivial.mp hcardgt
          obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (⟨0, h0fix⟩ : MulAction.fixedPoints Oq V)
          intro hbot
          have hvL : v ∈ L := fun u hu => hv ⟨u, hu⟩
          rw [hbot, Submodule.mem_bot] at hvL
          exact hv0 (Subtype.ext hvL)
        have hLneTop : L ≠ ⊤ := by
          intro htop
          obtain ⟨u, huOq, hu1⟩ : ∃ u ∈ Oq, u ≠ 1 := by
            obtain ⟨u, hu, hub⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.mpr hOqbot)
            exact ⟨u, hu, fun h => hub (mem_bot.mpr h)⟩
          apply hu1
          apply hfH_inj
          rw [map_one]
          ext v
          exact (show v ∈ L by rw [htop]; exact Submodule.mem_top) u huOq
        have hLdim : Module.finrank (ZMod q) L = 1 := by
          have hpos : 0 < Module.finrank (ZMod q) L := by
            obtain ⟨v, hvL, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hLneBot
            exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v, hvL⟩, fun h => hv0 (congrArg Subtype.val h)⟩
          have hlt : Module.finrank (ZMod q) L < 2 := by
            rw [← hdv]; exact Submodule.finrank_lt hLneTop
          omega
        have hLinv : ∀ (h : H) (v : V), v ∈ L → fH h v ∈ L := by
          intro h v hv u hu
          have hu' : h⁻¹ * u * h ∈ Oq := hOqn.conj_mem' u hu h
          calc fH u (fH h v) = (fH u * fH h) v := rfl
            _ = (fH h * fH (h⁻¹ * u * h)) v := by rw [← map_mul, ← map_mul]; congr 1; group
            _ = fH h (fH (h⁻¹ * u * h) v) := rfl
            _ = fH h v := by rw [hv _ hu']
        obtain ⟨e1, he1L, he10⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hLneBot
        have hspanL : Submodule.span (ZMod q) {e1} = L :=
          Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he1L))
            (by rw [finrank_span_singleton he10, hLdim])
        have hQdim : Module.finrank (ZMod q) (V ⧸ L) = 1 := by
          have := Submodule.finrank_quotient_add_finrank L
          omega
        obtain ⟨e2bar, he2bar0⟩ : ∃ v : V ⧸ L, v ≠ 0 := by
          have hnt : Nontrivial (V ⧸ L) := by
            rw [← Module.finrank_pos_iff (R := ZMod q)]; omega
          exact exists_ne 0
        obtain ⟨e2, rfl⟩ := Submodule.Quotient.mk_surjective L e2bar
        have hspanQ : Submodule.span (ZMod q) {Submodule.Quotient.mk (p := L) e2} = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton he2bar0, hQdim])
        have hex1 : ∀ h : H, ∃ c : ZMod q, fH h e1 = c • e1 := fun h =>
          (Submodule.mem_span_singleton.mp (hspanL.symm ▸ hLinv h e1 he1L)).imp fun c hc => hc.symm
        have hex2 : ∀ h : H, ∃ c : ZMod q, Submodule.Quotient.mk (p := L) (fH h e2) =
            c • Submodule.Quotient.mk (p := L) e2 := fun h =>
          (Submodule.mem_span_singleton.mp (by rw [hspanQ]; exact Submodule.mem_top)).imp fun c hc => hc.symm
        let c1 : H → ZMod q := fun h => (hex1 h).choose
        let c2 : H → ZMod q := fun h => (hex2 h).choose
        have hc1_spec : ∀ h : H, fH h e1 = c1 h • e1 := fun h => (hex1 h).choose_spec
        have hc2_spec : ∀ h : H, Submodule.Quotient.mk (p := L) (fH h e2) =
            c2 h • Submodule.Quotient.mk (p := L) e2 := fun h => (hex2 h).choose_spec
        have hc1_mul : ∀ a b : H, c1 (a * b) = c1 a * c1 b := by
          intro a b
          have h1 : c1 (a * b) • e1 = (c1 a * c1 b) • e1 := by
            rw [← hc1_spec, map_mul, Module.End.mul_apply, hc1_spec b, map_smul, hc1_spec a,
              smul_smul, mul_comm]
          exact smul_left_injective (ZMod q) he10 h1
        have hc2_mul : ∀ a b : H, c2 (a * b) = c2 a * c2 b := by
          intro a b
          have hsub : fH b e2 - c2 b • e2 ∈ L := by
            rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul,
              hc2_spec b, sub_self]
          have hsub2 : fH a (fH b e2 - c2 b • e2) ∈ L := hLinv a _ hsub
          have h1 : Submodule.Quotient.mk (p := L) (fH a (fH b e2)) =
              c2 b • Submodule.Quotient.mk (p := L) (fH a e2) := by
            rw [← sub_eq_zero, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub,
              Submodule.Quotient.mk_eq_zero]
            simpa [map_sub, map_smul] using hsub2
          have h2 : c2 (a * b) • Submodule.Quotient.mk (p := L) e2 =
              (c2 a * c2 b) • Submodule.Quotient.mk (p := L) e2 := by
            rw [← hc2_spec, map_mul, Module.End.mul_apply, h1, hc2_spec a, smul_smul, mul_comm]
          exact smul_left_injective (ZMod q) he2bar0 h2
        have hc1_one : c1 1 = 1 := by
          have h1 : c1 1 • e1 = (1 : ZMod q) • e1 := by rw [← hc1_spec, map_one]; simp
          exact smul_left_injective (ZMod q) he10 h1
        have hc2_one : c2 1 = 1 := by
          have h1 : c2 1 • Submodule.Quotient.mk (p := L) e2 = (1 : ZMod q) • Submodule.Quotient.mk (p := L) e2 := by
            rw [← hc2_spec, map_one]; simp
          exact smul_left_injective (ZMod q) he2bar0 h1
        have hc1_ne : ∀ h : H, c1 h ≠ 0 := fun h hz => by
          have := hc1_mul h h⁻¹
          rw [mul_inv_cancel, hc1_one, hz, zero_mul] at this
          exact one_ne_zero this
        have hc2_ne : ∀ h : H, c2 h ≠ 0 := fun h hz => by
          have := hc2_mul h h⁻¹
          rw [mul_inv_cancel, hc2_one, hz, zero_mul] at this
          exact one_ne_zero this
        let diag : H →* (ZMod q)ˣ × (ZMod q)ˣ :=
          { toFun := fun h => (Units.mk0 (c1 h) (hc1_ne h), Units.mk0 (c2 h) (hc2_ne h))
            map_one' := by ext <;> [exact hc1_one; exact hc2_one]
            map_mul' := fun a b => by ext <;> [exact hc1_mul a b; exact hc2_mul a b] }
        have hker_q : IsPGroup q diag.ker := by
          intro ⟨h, hh⟩
          refine ⟨1, ?_⟩
          apply Subtype.ext
          rw [pow_one]
          have hc1h : c1 h = 1 := congrArg (fun z : (ZMod q)ˣ × (ZMod q)ˣ => (z.1 : ZMod q)) hh
          have hc2h : c2 h = 1 := congrArg (fun z : (ZMod q)ˣ × (ZMod q)ˣ => (z.2 : ZMod q)) hh
          have he1fix : fH h e1 = e1 := by rw [hc1_spec, hc1h, one_smul]
          have he2diff : fH h e2 - e2 ∈ L := by
            rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, hc2_spec, hc2h,
              one_smul, sub_self]
          obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp (hspanL.symm ▸ he2diff)
          have hpow2 : ∀ k : ℕ, fH (h ^ k) e2 = e2 + (k : ZMod q) • (d • e1) := by
            intro k
            induction k with
            | zero => simp
            | succ k ihk =>
              rw [pow_succ', map_mul, Module.End.mul_apply, ihk, map_add, map_smul, map_smul,
                he1fix, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
              have he2eq : fH h e2 = e2 + d • e1 := by rw [hd]; abel
              rw [he2eq]; abel
          rw [Subgroup.coe_pow, OneMemClass.coe_one]
          apply hfH_inj
          rw [map_one]
          ext v
          obtain ⟨b_sc, hb_sc⟩ := Submodule.mem_span_singleton.mp
            (show Submodule.Quotient.mk (p := L) v ∈
                Submodule.span (ZMod q) {Submodule.Quotient.mk (p := L) e2} by
              rw [hspanQ]; exact Submodule.mem_top)
          have hvdiff : v - b_sc • e2 ∈ L := by
            rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub,
              Submodule.Quotient.mk_smul, hb_sc, sub_self]
          obtain ⟨a_sc, ha_sc⟩ := Submodule.mem_span_singleton.mp (hspanL.symm ▸ hvdiff)
          have hveq : v = a_sc • e1 + b_sc • e2 := by rw [ha_sc]; abel
          have hfix1 : fH (h ^ q) e1 = e1 := by
            have hind : ∀ k, fH (h ^ k) e1 = e1 := fun k => by
              induction k with
              | zero => simp
              | succ k ih => rw [pow_succ', map_mul, Module.End.mul_apply, ih, he1fix]
            exact hind q
          have hfix2 : fH (h ^ q) e2 = e2 := by
            rw [hpow2 q, ZMod.natCast_self, zero_smul, add_zero]
          rw [hveq, map_add, map_smul, map_smul, hfix1, hfix2]; simp
        have hpR : p ∣ Nat.card diag.range := by
          have h1 := diag.ker.index_mul_card
          rw [Subgroup.index_eq_card,
            Nat.card_congr (QuotientGroup.quotientKerEquivRange diag).toEquiv] at h1
          have h2 : p ∣ Nat.card diag.range * Nat.card diag.ker := by rw [h1]; exact hpH
          refine (hp.dvd_mul.mp h2).resolve_right fun hpd => ?_
          obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hker_q
          rw [hk] at hpd
          exact hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hpd)).symm
        obtain ⟨NA, hNAn, hNAi⟩ := exists_subgroup_index_eq_prime_of_comm
          (fun a b : diag.range => Subtype.ext (mul_comm a.1 b.1)) hp hpR
        exact ⟨NA.comap diag.rangeRestrict, hNAn.comap _,
          by rw [Subgroup.index_comap_of_surjective NA diag.rangeRestrict_surjective, hNAi]⟩
  obtain ⟨NH, hNHn, hNHi⟩ := hHidx
  exact ⟨NH.comap πH, hNHn.comap πH,
    by rw [Subgroup.index_comap_of_surjective NH (QuotientGroup.mk'_surjective f.ker), hNHi]⟩

/-- Nonabelian case of Step 3: if `E` is a finite nonabelian `q`-group of class `≤ 2`, exponent `q`,
and no abelian subgroup of order `≥ q^3`, and `actE : G →* MulAut E` has `actE x0 ≠ 1` with
`(orderOf (actE x0)).Coprime q`, then `G` has a `ZMod q`-representation of dimension `≤ 2`
nontrivial on `x0`. -/
private theorem exists_zmod_rep_nonabelian {G : Type*} {E : Type u} [Group G] [Group E] [Finite E]
    {q : ℕ} (hq : q.Prime) (hEp : IsPGroup q E)
    (hEcl : ∀ a b c : E, ⁅a, b⁆ * c = c * ⁅a, b⁆) (hEexp : ∀ a : E, a ^ q = 1)
    (hErank : ∀ A : Subgroup E, (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) →
      (∀ a ∈ A, a ^ q = 1) → Nat.card A < q ^ 3)
    (actE : G →* MulAut E) {x0 : G} (hE_not_triv_x0 : actE x0 ≠ 1)
    (hcop : (orderOf (actE x0)).Coprime q) (u0 v0 : E) (huv0 : u0 * v0 ≠ v0 * u0) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module (ZMod q) V) (_ : Finite V),
      Module.finrank (ZMod q) V ≤ 2 ∧
      ∃ f : G →* Module.End (ZMod q) V, f x0 ≠ 1 := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  let Z : Subgroup E := center E
  have hZn : Z.Normal := inferInstance
  have hZcard_lt : Nat.card Z < q ^ 2 := by
    by_contra hge
    push Not at hge
    have hnotZ : ∃ w : E, w ∉ Z := by
      by_contra hall
      push Not at hall
      exact huv0 (mem_center_iff.mp (hall u0) v0).symm
    obtain ⟨w, hw⟩ := hnotZ
    let A : Subgroup E := Z ⊔ zpowers w
    have hAc : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
      intro a ha
      change a ∈ Z ⊔ zpowers w at ha
      rw [Subgroup.sup_eq_closure] at ha
      refine Subgroup.closure_induction (p := fun a _ => ∀ b ∈ A, a * b = b * a) ?_ ?_ ?_ ?_ ha
      · rintro s (hs | ⟨k, rfl⟩) b hb
        · exact (mem_center_iff.mp hs b).symm
        · change b ∈ Z ⊔ zpowers w at hb
          rw [Subgroup.sup_eq_closure] at hb
          refine Subgroup.closure_induction (p := fun b _ => w ^ k * b = b * w ^ k) ?_ ?_ ?_ ?_ hb
          · rintro t (ht | ⟨m, rfl⟩)
            · exact mem_center_iff.mp ht (w ^ k)
            · rw [← zpow_add, ← zpow_add, add_comm]
          · simp
          · intro x y _ _ ihx ihy
            calc w ^ k * (x * y) = (w ^ k * x) * y := by group
              _ = x * (w ^ k * y) := by rw [ihx]; group
              _ = (x * y) * w ^ k := by rw [ihy]; group
          · intro x _ ihx
            calc w ^ k * x⁻¹ = x⁻¹ * (x * w ^ k) * x⁻¹ := by group
              _ = x⁻¹ * (w ^ k * x) * x⁻¹ := by rw [ihx]
              _ = x⁻¹ * w ^ k := by group
      · intro b _; simp
      · intro x y _ _ ihx ihy b hb
        calc x * y * b = x * (y * b) := by group
          _ = x * (b * y) := by rw [ihy b hb]
          _ = (x * b) * y := by group
          _ = (b * x) * y := by rw [ihx b hb]
          _ = b * (x * y) := by group
      · intro x _ ihx b hb
        calc x⁻¹ * b = x⁻¹ * (b * x) * x⁻¹ := by group
          _ = x⁻¹ * (x * b) * x⁻¹ := by rw [ihx b hb]
          _ = b * x⁻¹ := by group
    have hZA : Z < A := lt_of_le_of_ne le_sup_left fun h => hw (by rw [h]; exact mem_sup_right (mem_zpowers w))
    have hcardA : q * Nat.card Z ≤ Nat.card A := by
      have hd : Nat.card Z ∣ Nat.card A := card_dvd_of_le le_sup_left
      obtain ⟨m, hm⟩ := hd
      have hm1 : 1 < m := by
        by_contra hmle
        have hm0 : m ≠ 0 := by rintro rfl; simp at hm; exact Nat.card_pos.ne' hm
        have hmeq : m = 1 := by omega
        rw [hmeq, mul_one] at hm
        exact hZA.ne (eq_of_le_of_card_ge le_sup_left hm.le)
      have hAp : IsPGroup q A := fun ⟨x, _⟩ => by obtain ⟨k, hk⟩ := hEp x; exact ⟨k, Subtype.ext hk⟩
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hAp
      have hqm : q ∣ m := by
        obtain ⟨r, hr, hrm⟩ := Nat.exists_prime_and_dvd hm1.ne'
        have hrA : r ∣ q ^ k := hk ▸ hrm.trans ⟨Nat.card Z, by rw [hm, mul_comm]⟩
        have hrq : r = q := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hrA)
        rwa [← hrq]
      have hqmle : q ≤ m := Nat.le_of_dvd (by omega) hqm
      nlinarith
    have hlt := hErank A hAc (fun a _ => hEexp a)
    have hq3 : q ^ 3 ≤ Nat.card A := by
      calc q ^ 3 = q * q ^ 2 := by ring
        _ ≤ q * Nat.card Z := Nat.mul_le_mul_left q hge
        _ ≤ Nat.card A := hcardA
    omega
  have hZcard : Nat.card Z = q := by
    have hZp : IsPGroup q Z := fun ⟨x, _⟩ => by obtain ⟨k, hk⟩ := hEp x; exact ⟨k, Subtype.ext hk⟩
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hZp
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [pow_zero] at hk
      have hZb : Z = ⊥ := eq_bot_of_card_eq Z hk
      have hcZ : ⁅u0, v0⁆ ∈ Z := mem_center_iff.mpr fun c => (hEcl u0 v0 c).symm
      rw [hZb, mem_bot] at hcZ
      exact huv0 (commutatorElement_eq_one_iff_mul_comm.mp hcZ)
    have hklt : k < 2 := by
      by_contra hge
      push Not at hge
      have : q ^ 2 ≤ q ^ k := Nat.pow_le_pow_right hq.pos hge
      omega
    have hk1 : k = 1 := by omega
    rw [hk, hk1, pow_one]
  let πZ : E →* E ⧸ Z := QuotientGroup.mk' Z
  have hQZcomm : ∀ a b : E ⧸ Z, a * b = b * a := by
    intro a b
    obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective Z a
    obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective Z b
    have h1 : ⁅u, v⁆ ∈ Z := mem_center_iff.mpr fun c => (hEcl u v c).symm
    have h2 : πZ ⁅u, v⁆ = 1 := (QuotientGroup.eq_one_iff (N := Z) _).mpr h1
    change πZ (u * v * u⁻¹ * v⁻¹) = 1 at h2
    rw [map_mul, map_mul, map_mul, map_inv, map_inv] at h2
    calc πZ u * πZ v = (πZ u * πZ v * (πZ u)⁻¹ * (πZ v)⁻¹) * (πZ v * πZ u) := by group
      _ = 1 * (πZ v * πZ u) := by rw [h2]
      _ = πZ v * πZ u := one_mul _
  have hQZexp : ∀ a : E ⧸ Z, a ^ q = 1 := by
    intro a
    obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective Z a
    rw [← map_pow, hEexp u, map_one]
  have hQZcard : Nat.card (E ⧸ Z) < q ^ 3 := by
    by_contra h5
    push Not at h5
    have hu0nZ : u0 ∉ Z := fun h => huv0 (mem_center_iff.mp h v0).symm
    let ψu : E ⧸ Z →* Z :=
      QuotientGroup.lift Z
        { toFun := fun b => ⟨⁅u0, b⁆, mem_center_iff.mpr fun c => (hEcl u0 b c).symm⟩
          map_one' := Subtype.ext (by simp [commutatorElement_def])
          map_mul' := fun b1 b2 => Subtype.ext (by
            have hc : ⁅u0, b2⁆ * b1 = b1 * ⁅u0, b2⁆ := hEcl u0 b2 b1
            have hc2 : b1 * ⁅u0, b2⁆ * b1⁻¹ = ⁅u0, b2⁆ := by rw [← hc]; group
            change u0 * (b1 * b2) * u0⁻¹ * (b1 * b2)⁻¹ =
              (u0 * b1 * u0⁻¹ * b1⁻¹) * (u0 * b2 * u0⁻¹ * b2⁻¹)
            have h3 : u0 * (b1 * b2) * u0⁻¹ * (b1 * b2)⁻¹ =
                (u0 * b1 * u0⁻¹ * b1⁻¹) * (b1 * (u0 * b2 * u0⁻¹ * b2⁻¹) * b1⁻¹) := by group
            rw [h3]; exact congrArg ((u0 * b1 * u0⁻¹ * b1⁻¹) * ·) hc2) }
        (fun z hz => Subtype.ext (by
          change ⁅u0, z⁆ = 1
          exact commutatorElement_eq_one_iff_mul_comm.mpr (mem_center_iff.mp hz u0)))
    have hker_card : q ^ 2 ≤ Nat.card ψu.ker := by
      have h1 := ψu.ker.index_mul_card
      have h2 : ψu.ker.index = Nat.card ψu.range := by
        rw [Subgroup.index_eq_card]
        exact Nat.card_congr (QuotientGroup.quotientKerEquivRange ψu).toEquiv
      have h3 : Nat.card ψu.range ≤ q := by
        rw [← hZcard]
        exact Nat.le_of_dvd Nat.card_pos (card_subgroup_dvd_card ψu.range)
      rw [h2] at h1
      have h6 : q ^ 3 ≤ q * Nat.card ψu.ker := by
        calc q ^ 3 ≤ Nat.card (E ⧸ Z) := h5
          _ = Nat.card ψu.range * Nat.card ψu.ker := h1.symm
          _ ≤ q * Nat.card ψu.ker := Nat.mul_le_mul_right _ h3
      nlinarith [hq.pos]
    have hu0ker : πZ u0 ∈ ψu.ker := by
      rw [MonoidHom.mem_ker]
      apply Subtype.ext
      change ⁅u0, u0⁆ = 1
      simp
    have hexw : ∃ w ∈ ψu.ker, w ∉ zpowers (πZ u0) := by
      by_contra hall
      push Not at hall
      have hle : ψu.ker ≤ zpowers (πZ u0) := fun w hw => hall w hw
      have hzp : Nat.card (zpowers (πZ u0)) = q := by
        rw [Nat.card_zpowers]
        have h1 : orderOf (πZ u0) ∣ q := orderOf_dvd_of_pow_eq_one (hQZexp (πZ u0))
        have h2 : orderOf (πZ u0) ≠ 1 := fun h => hu0nZ
          ((QuotientGroup.eq_one_iff (N := Z) u0).mp (orderOf_eq_one_iff.mp h))
        exact (hq.eq_one_or_self_of_dvd _ h1).resolve_left h2
      have hle2 : Nat.card ψu.ker ≤ q := hzp ▸ Nat.le_of_dvd Nat.card_pos (card_dvd_of_le hle)
      have hq1 := hq.one_lt
      nlinarith
    obtain ⟨wbar, hwbar, hwbar_not⟩ := hexw
    obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective Z wbar
    have huw : u0 * w = w * u0 := by
      have h1 : ψu (πZ w) = 1 := hwbar
      have h2 : ⁅u0, w⁆ = 1 := congrArg Subtype.val h1
      exact commutatorElement_eq_one_iff_mul_comm.mp h2
    let A : Subgroup E := Z ⊔ zpowers u0 ⊔ zpowers w
    have hAc : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
      have hgen : ∀ a ∈ (Z ⊔ zpowers u0 : Subgroup E), ∀ b ∈ (Z ⊔ zpowers u0 : Subgroup E),
          a * b = b * a := by
        intro a ha
        rw [Subgroup.sup_eq_closure] at ha
        refine Subgroup.closure_induction (p := fun a _ => ∀ b ∈ (Z ⊔ zpowers u0 : Subgroup E), a * b = b * a) ?_ ?_ ?_ ?_ ha
        · rintro s (hs | ⟨k, rfl⟩) b hb
          · exact (mem_center_iff.mp hs b).symm
          · rw [Subgroup.sup_eq_closure] at hb
            refine Subgroup.closure_induction (p := fun b _ => u0 ^ k * b = b * u0 ^ k) ?_ ?_ ?_ ?_ hb
            · rintro t (ht | ⟨m, rfl⟩)
              · exact mem_center_iff.mp ht _
              · rw [← zpow_add, ← zpow_add, add_comm]
            · simp
            · intro x y _ _ ihx ihy; calc u0 ^ k * (x * y) = (u0 ^ k * x) * y := by group
                _ = x * (u0 ^ k * y) := by rw [ihx]; group
                _ = (x * y) * u0 ^ k := by rw [ihy]; group
            · intro x _ ihx; calc u0 ^ k * x⁻¹ = x⁻¹ * (x * u0 ^ k) * x⁻¹ := by group
                _ = x⁻¹ * (u0 ^ k * x) * x⁻¹ := by rw [ihx]
                _ = x⁻¹ * u0 ^ k := by group
        · intro b _; simp
        · intro x y _ _ ihx ihy b hb
          calc x * y * b = x * (y * b) := by group
            _ = x * (b * y) := by rw [ihy b hb]
            _ = (x * b) * y := by group
            _ = (b * x) * y := by rw [ihx b hb]
            _ = b * (x * y) := by group
        · intro x _ ihx b hb
          calc x⁻¹ * b = x⁻¹ * (b * x) * x⁻¹ := by group
            _ = x⁻¹ * (x * b) * x⁻¹ := by rw [ihx b hb]
            _ = b * x⁻¹ := by group
      have hcomm_w : ∀ a ∈ (Z ⊔ zpowers u0 : Subgroup E), ∀ m : ℤ, a * w ^ m = w ^ m * a := by
        intro a ha m
        rw [Subgroup.sup_eq_closure] at ha
        refine Subgroup.closure_induction (p := fun a _ => a * w ^ m = w ^ m * a) ?_ ?_ ?_ ?_ ha
        · rintro s (hs | ⟨k, rfl⟩)
          · exact (mem_center_iff.mp hs _).symm
          · exact (Commute.zpow_zpow (show Commute u0 w from huw) k m).eq
        · simp
        · intro x y _ _ ihx ihy
          calc x * y * w ^ m = x * (y * w ^ m) := by group
            _ = x * (w ^ m * y) := by rw [ihy]
            _ = (x * w ^ m) * y := by group
            _ = (w ^ m * x) * y := by rw [ihx]
            _ = w ^ m * (x * y) := by group
        · intro x _ ihx
          calc x⁻¹ * w ^ m = x⁻¹ * (w ^ m * x) * x⁻¹ := by group
            _ = x⁻¹ * (x * w ^ m) * x⁻¹ := by rw [ihx]
            _ = w ^ m * x⁻¹ := by group
      intro a ha
      change a ∈ (Z ⊔ zpowers u0) ⊔ zpowers w at ha
      rw [Subgroup.sup_eq_closure] at ha
      refine Subgroup.closure_induction (p := fun a _ => ∀ b ∈ A, a * b = b * a) ?_ ?_ ?_ ?_ ha
      · rintro s (hs | ⟨k, rfl⟩) b hb
        · change b ∈ (Z ⊔ zpowers u0) ⊔ zpowers w at hb
          rw [Subgroup.sup_eq_closure] at hb
          refine Subgroup.closure_induction (p := fun b _ => s * b = b * s) ?_ ?_ ?_ ?_ hb
          · rintro t (ht | ⟨m, rfl⟩)
            · exact hgen s hs t ht
            · exact hcomm_w s hs m
          · simp
          · intro x y _ _ ihx ihy; calc s * (x * y) = (s * x) * y := by group
              _ = x * (s * y) := by rw [ihx]; group
              _ = (x * y) * s := by rw [ihy]; group
          · intro x _ ihx; calc s * x⁻¹ = x⁻¹ * (x * s) * x⁻¹ := by group
              _ = x⁻¹ * (s * x) * x⁻¹ := by rw [ihx]
              _ = x⁻¹ * s := by group
        · change b ∈ (Z ⊔ zpowers u0) ⊔ zpowers w at hb
          rw [Subgroup.sup_eq_closure] at hb
          refine Subgroup.closure_induction (p := fun b _ => w ^ k * b = b * w ^ k) ?_ ?_ ?_ ?_ hb
          · rintro t (ht | ⟨m, rfl⟩)
            · exact (hcomm_w t ht k).symm
            · rw [← zpow_add, ← zpow_add, add_comm]
          · simp
          · intro x y _ _ ihx ihy; calc w ^ k * (x * y) = (w ^ k * x) * y := by group
              _ = x * (w ^ k * y) := by rw [ihx]; group
              _ = (x * y) * w ^ k := by rw [ihy]; group
          · intro x _ ihx; calc w ^ k * x⁻¹ = x⁻¹ * (x * w ^ k) * x⁻¹ := by group
              _ = x⁻¹ * (w ^ k * x) * x⁻¹ := by rw [ihx]
              _ = x⁻¹ * w ^ k := by group
      · intro b _; simp
      · intro x y _ _ ihx ihy b hb
        calc x * y * b = x * (y * b) := by group
          _ = x * (b * y) := by rw [ihy b hb]
          _ = (x * b) * y := by group
          _ = (b * x) * y := by rw [ihx b hb]
          _ = b * (x * y) := by group
      · intro x _ ihx b hb
        calc x⁻¹ * b = x⁻¹ * (b * x) * x⁻¹ := by group
          _ = x⁻¹ * (x * b) * x⁻¹ := by rw [ihx b hb]
          _ = b * x⁻¹ := by group
    have hAcard : q ^ 3 ≤ Nat.card A := by
      have hZA : Z ≤ A := le_sup_left.trans le_sup_left
      have hZAmul : (Z.subgroupOf A).index * Nat.card (Z.subgroupOf A) = Nat.card A :=
        (Z.subgroupOf A).index_mul_card
      have hZAcard : Nat.card (Z.subgroupOf A) = q := by
        rw [Nat.card_congr (subgroupOfEquivOfLe hZA).toEquiv, hZcard]
      have hAbar_card : q ^ 2 ≤ (Z.subgroupOf A).index := by
        rw [Subgroup.index_eq_card]
        have hker : (πZ.comp A.subtype).ker = Z.subgroupOf A := by
          ext a; simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, coe_subtype, mem_subgroupOf]
          exact QuotientGroup.eq_one_iff (N := Z) (a : E)
        have heq := (QuotientGroup.quotientKerEquivRange (πZ.comp A.subtype)).toEquiv
        rw [hker] at heq
        rw [Nat.card_congr heq]
        let R : Subgroup (E ⧸ Z) := (πZ.comp A.subtype).range
        have hzuR : zpowers (πZ u0) < R := by
          refine lt_of_le_of_ne ?_ ?_
          · rw [zpowers_le]
            exact ⟨⟨u0, mem_sup_left (mem_sup_right (mem_zpowers u0))⟩, rfl⟩
          · intro heqR
            exact hwbar_not (by rw [heqR]; exact ⟨⟨w, mem_sup_right (mem_zpowers w)⟩, rfl⟩)
        have hzp : Nat.card (zpowers (πZ u0)) = q := by
          rw [Nat.card_zpowers]
          have h1 : orderOf (πZ u0) ∣ q := orderOf_dvd_of_pow_eq_one (hQZexp (πZ u0))
          have h2 : orderOf (πZ u0) ≠ 1 := fun h => hu0nZ
            ((QuotientGroup.eq_one_iff (N := Z) u0).mp (orderOf_eq_one_iff.mp h))
          exact (hq.eq_one_or_self_of_dvd _ h1).resolve_left h2
        have hRp : IsPGroup q R := fun ⟨x, _⟩ => by
          obtain ⟨k, hk⟩ := (hEp.to_quotient Z) x; exact ⟨k, Subtype.ext hk⟩
        obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hRp
        have hltq : q < q ^ k := by
          rw [← hk, ← hzp]
          exact lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos (card_dvd_of_le hzuR.le))
            fun h => hzuR.ne (eq_of_le_of_card_ge hzuR.le h.ge)
        have hk2 : 2 ≤ k := by
          have := hq.one_lt
          rcases k with _ | _ | k
          · simp at hltq; omega
          · simp at hltq
          · omega
        rw [hk]
        exact Nat.pow_le_pow_right hq.pos hk2
      rw [← hZAmul, hZAcard]
      calc q ^ 3 = q ^ 2 * q := by ring
        _ ≤ (Z.subgroupOf A).index * q := Nat.mul_le_mul_right q hAbar_card
    have hlt := hErank A hAc (fun a _ => hEexp a)
    omega
  have hZinv : ∀ (g : G) (z : E), z ∈ Z → actE g z ∈ Z := fun g z hz => by
    rw [mem_center_iff]
    intro e
    have h1 := mem_center_iff.mp hz ((actE g).symm e)
    have h2 := congrArg (actE g) h1
    simpa [map_mul] using h2
  let actEZ : G →* MulAut (E ⧸ Z) :=
    { toFun := fun g =>
        { toFun := QuotientGroup.map Z Z (actE g).toMonoidHom (fun z hz => hZinv g z hz)
          invFun := QuotientGroup.map Z Z (actE g⁻¹).toMonoidHom (fun z hz => hZinv g⁻¹ z hz)
          left_inv := fun qz => by
            obtain ⟨e, rfl⟩ := QuotientGroup.mk'_surjective Z qz
            change πZ (actE g⁻¹ (actE g e)) = πZ e
            rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
          right_inv := fun qz => by
            obtain ⟨e, rfl⟩ := QuotientGroup.mk'_surjective Z qz
            change πZ (actE g (actE g⁻¹ e)) = πZ e
            rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
          map_mul' := fun a b => map_mul _ a b }
      map_one' := by
        ext qz; obtain ⟨e, rfl⟩ := QuotientGroup.mk'_surjective Z qz; simp
      map_mul' := fun g h => by
        ext qz; obtain ⟨e, rfl⟩ := QuotientGroup.mk'_surjective Z qz
        change πZ (actE (g * h) e) = πZ (actE g (actE h e))
        rw [map_mul]; rfl }
  have hEZ_ne_one : actEZ x0 ≠ 1 := by
    intro h1
    apply hE_not_triv_x0
    have hEZ1 : ∀ e : E, πZ (actE x0 e) = πZ e := fun e =>
      congrArg (fun φ : MulAut (E ⧸ Z) => φ (πZ e)) h1
    have hfixComm : actE x0 ⁅u0, v0⁆ = ⁅u0, v0⁆ := by
      have hu1 : u0⁻¹ * actE x0 u0 ∈ Z := by
        rw [← QuotientGroup.eq_one_iff (N := Z)]
        change πZ (u0⁻¹ * actE x0 u0) = 1
        rw [map_mul, map_inv, hEZ1 u0, inv_mul_cancel]
      have hv1 : v0⁻¹ * actE x0 v0 ∈ Z := by
        rw [← QuotientGroup.eq_one_iff (N := Z)]
        change πZ (v0⁻¹ * actE x0 v0) = 1
        rw [map_mul, map_inv, hEZ1 v0, inv_mul_cancel]
      have hueq : actE x0 u0 = u0 * (u0⁻¹ * actE x0 u0) := by group
      have hveq : actE x0 v0 = v0 * (v0⁻¹ * actE x0 v0) := by group
      rw [map_commutatorElement, hueq, hveq]
      set z1 := u0⁻¹ * actE x0 u0
      set z2 := v0⁻¹ * actE x0 v0
      change (u0 * z1) * (v0 * z2) * (u0 * z1)⁻¹ * (v0 * z2)⁻¹ = u0 * v0 * u0⁻¹ * v0⁻¹
      have h1z1 : ∀ t : E, z1 * t = t * z1 := fun t => (mem_center_iff.mp hu1 t).symm
      have h1z2 : ∀ t : E, z2 * t = t * z2 := fun t => (mem_center_iff.mp hv1 t).symm
      calc (u0 * z1) * (v0 * z2) * (u0 * z1)⁻¹ * (v0 * z2)⁻¹
          = u0 * (z1 * v0) * z2 * z1⁻¹ * u0⁻¹ * z2⁻¹ * v0⁻¹ := by group
        _ = u0 * (v0 * z1) * z2 * z1⁻¹ * u0⁻¹ * z2⁻¹ * v0⁻¹ := by rw [h1z1 v0]
        _ = u0 * v0 * (z1 * z2) * z1⁻¹ * u0⁻¹ * z2⁻¹ * v0⁻¹ := by group
        _ = u0 * v0 * (z2 * z1) * z1⁻¹ * u0⁻¹ * z2⁻¹ * v0⁻¹ := by rw [h1z1 z2]
        _ = u0 * v0 * (z2 * u0⁻¹) * z2⁻¹ * v0⁻¹ := by group
        _ = u0 * v0 * (u0⁻¹ * z2) * z2⁻¹ * v0⁻¹ := by rw [h1z2 u0⁻¹]
        _ = u0 * v0 * u0⁻¹ * v0⁻¹ := by group
    have hfixZ : ∀ z ∈ Z, actE x0 z = z := by
      have hcne : ⁅u0, v0⁆ ≠ 1 := fun h => huv0 (commutatorElement_eq_one_iff_mul_comm.mp h)
      have hcmem : ⁅u0, v0⁆ ∈ Z := mem_center_iff.mpr fun c => (hEcl u0 v0 c).symm
      have hzpZ : zpowers ⁅u0, v0⁆ = Z := by
        refine eq_of_le_of_card_ge (zpowers_le.mpr hcmem) ?_
        rw [Nat.card_zpowers, hZcard]
        have h1 : orderOf ⁅u0, v0⁆ ∣ q := orderOf_dvd_of_pow_eq_one (hEexp ⁅u0, v0⁆)
        have h2 : orderOf ⁅u0, v0⁆ ≠ 1 := fun h => hcne (orderOf_eq_one_iff.mp h)
        exact ((hq.eq_one_or_self_of_dvd _ h1).resolve_left h2).ge
      intro z hz
      rw [← hzpZ] at hz
      obtain ⟨k, rfl⟩ := hz
      rw [map_zpow, hfixComm]
    ext e
    have hzZ : e⁻¹ * actE x0 e ∈ Z := by
      rw [← QuotientGroup.eq_one_iff (N := Z)]
      change πZ (e⁻¹ * actE x0 e) = 1
      rw [map_mul, map_inv, hEZ1 e, inv_mul_cancel]
    have hpow : ∀ k : ℕ, (actE x0 ^ k) e = e * (e⁻¹ * actE x0 e) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [pow_succ', MulAut.mul_apply, ihk, map_mul, map_pow, hfixZ _ hzZ, pow_succ']
        have h1 : actE x0 e = e * (e⁻¹ * actE x0 e) := by group
        calc actE x0 e * (e⁻¹ * actE x0 e) ^ k = (e * (e⁻¹ * actE x0 e)) * (e⁻¹ * actE x0 e) ^ k :=
              congrArg (· * (e⁻¹ * actE x0 e) ^ k) h1
          _ = e * ((e⁻¹ * actE x0 e) * (e⁻¹ * actE x0 e) ^ k) := mul_assoc _ _ _
    have hm := hpow (orderOf (actE x0))
    rw [pow_orderOf_eq_one, MulAut.one_apply] at hm
    have hzm : (e⁻¹ * actE x0 e) ^ orderOf (actE x0) = 1 := by
      have := congrArg (e⁻¹ * ·) hm
      simpa [mul_assoc] using this.symm
    have hz1 : e⁻¹ * actE x0 e = 1 := by
      have hd1 : orderOf (e⁻¹ * actE x0 e) ∣ orderOf (actE x0) := orderOf_dvd_of_pow_eq_one hzm
      have hd2 : orderOf (e⁻¹ * actE x0 e) ∣ q := orderOf_dvd_of_pow_eq_one (hEexp _)
      exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hd1 hd2))
    calc actE x0 e = e * (e⁻¹ * actE x0 e) := by group
      _ = e := by rw [hz1, mul_one]
  exact @exists_zmod_rep_of_comm G (E ⧸ Z) _
    { (inferInstance : Group (E ⧸ Z)) with mul_comm := hQZcomm } _ q hq hQZexp hQZcard actEZ x0 hEZ_ne_one

/-- Main theorem `R1.H2`. -/
theorem main_H2 :
    OMA.R_Green5_green_5_variants_kedlaya_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  classical
  intro G _ _ hsol hodd p q P Q hp hq hqp hQn hQp hPp hrank ⟨x0, hx0P, y0, hy0Q, hxy0⟩
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hqodd : Odd q := by
    have hqQ : q ∣ Nat.card Q := by
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hQp
      rcases k with _ | k
      · rw [pow_zero] at hk
        have hbot : Q = ⊥ := eq_bot_of_card_eq Q hk
        rw [hbot, mem_bot] at hy0Q
        exact absurd (by rw [hy0Q, mul_one, one_mul]) hxy0
      · exact hk ▸ dvd_pow_self q k.succ_ne_zero
    exact hodd.of_dvd_nat (hqQ.trans (card_subgroup_dvd_card Q))
  obtain ⟨C, hCch, hCcomm, hCcent⟩ := thompson_critical hq hQp
  have hclC : ∀ a b c : C, ⁅a, b⁆ * c = c * ⁅a, b⁆ := fun a b c =>
    Subtype.ext ((hCcomm a.1 b.1 b.2).2 c.1 c.2)
  have hqdiv : q ∣ q * (q - 1) / 2 := dvd_choose_two_of_odd_prime hq hqodd
  let E : Subgroup Q :=
    { carrier := {x : Q | x ∈ C ∧ x ^ q = 1}
      one_mem' := ⟨C.one_mem, one_pow q⟩
      mul_mem' := by
        rintro a b ⟨haC, haq⟩ ⟨hbC, hbq⟩
        refine ⟨C.mul_mem haC hbC, ?_⟩
        have h1 : (⟨a, haC⟩ * ⟨b, hbC⟩ : C) ^ q = 1 := by
          rw [mul_pow_class_two hclC]
          have ha1 : (⟨a, haC⟩ : C) ^ q = 1 := Subtype.ext haq
          have hb1 : (⟨b, hbC⟩ : C) ^ q = 1 := Subtype.ext hbq
          have hba : ⁅(⟨b, hbC⟩ : C), (⟨a, haC⟩ : C)⁆ ^ q = 1 := by
            rw [← comm_pow_left hclC, hb1]; simp [commutatorElement_def]
          obtain ⟨t, ht⟩ := hqdiv
          rw [ha1, hb1, ht, pow_mul, hba, one_pow, one_mul, one_mul]
        exact congrArg Subtype.val h1
      inv_mem' := by
        rintro a ⟨haC, haq⟩
        exact ⟨C.inv_mem haC, by rw [inv_pow, haq, inv_one]⟩ }
  have hEch : E.Characteristic := by
    rw [Subgroup.characteristic_iff_le_comap]
    intro φ a ⟨haC, haq⟩
    have hmap : C.map φ.toMonoidHom = C := characteristic_iff_map_eq.mp hCch φ
    exact ⟨hmap ▸ mem_map_of_mem _ haC, by rw [← map_pow, haq, map_one]⟩
  have hEcl : ∀ a b c : E, ⁅a, b⁆ * c = c * ⁅a, b⁆ := fun a b c =>
    Subtype.ext ((hCcomm a.1 b.1 b.2.1).2 c.1 c.2.1)
  have hEexp : ∀ a : E, a ^ q = 1 := fun a => Subtype.ext a.2.2
  have hErank : ∀ A : Subgroup E, (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) →
      (∀ a ∈ A, a ^ q = 1) → Nat.card A < q ^ 3 := by
    intro A hAc hAe
    let AQ : Subgroup G := (A.map E.subtype).map Q.subtype
    have hcard : Nat.card AQ = Nat.card A := by
      rw [card_map_of_injective Q.subtype_injective, card_map_of_injective E.subtype_injective]
    rw [← hcard]
    refine hrank AQ (map_subtype_le _) ?_ ?_
    · rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩ _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      exact congrArg (fun z : E => ((z.1 : Q) : G)) (hAc a ha b hb)
    · rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact congrArg (fun z : E => ((z.1 : Q) : G)) (hAe a ha)
  let act : G →* MulAut Q :=
    { toFun := fun g =>
        { toFun := fun y => ⟨g * y.1 * g⁻¹, hQn.conj_mem y.1 y.2 g⟩
          invFun := fun y => ⟨g⁻¹ * y.1 * g, hQn.conj_mem' y.1 y.2 g⟩
          left_inv := fun y => Subtype.ext (by group)
          right_inv := fun y => Subtype.ext (by group)
          map_mul' := fun a b => Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
      map_one' := by ext y; simp
      map_mul' := fun g h => by ext y; change g * h * y.1 * (g * h)⁻¹ = g * (h * y.1 * h⁻¹) * g⁻¹; group }
  have hEinv : ∀ (g : G) (e : E), act g e.1 ∈ E := fun g e => by
    have hmap := characteristic_iff_map_eq.mp hEch (act g)
    let x : Q := e.1
    have hx : x ∈ E := e.2
    have h1 : act g x ∈ E.map (act g).toMonoidHom := mem_map_of_mem _ hx
    rw [hmap] at h1
    exact h1
  let actE : G →* MulAut E :=
    { toFun := fun g =>
        { toFun := fun e => ⟨act g e.1, hEinv g e⟩
          invFun := fun e => ⟨act g⁻¹ e.1, hEinv g⁻¹ e⟩
          left_inv := fun e => Subtype.ext (by change act g⁻¹ (act g e.1) = e.1; rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl)
          right_inv := fun e => Subtype.ext (by change act g (act g⁻¹ e.1) = e.1; rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl)
          map_mul' := fun a b => Subtype.ext (map_mul (act g) a.1 b.1) }
      map_one' := by ext e; simp
      map_mul' := fun g h => by ext e; change ((act (g * h) e.1 : Q) : G) = ((act g (act h e.1) : Q) : G); rw [map_mul]; rfl }
  have hx0p : ∃ k : ℕ, orderOf x0 = p ^ k := by
    obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp hPp) ⟨x0, hx0P⟩
    rw [← Subgroup.orderOf_coe] at hk
    exact ⟨k, hk⟩
  have hE_not_triv_x0 : actE x0 ≠ 1 := by
    intro hx0E
    have hcop : (orderOf (act x0)).Coprime q := by
      have h1 : orderOf (act x0) ∣ orderOf x0 := orderOf_map_dvd act x0
      obtain ⟨k, hk⟩ := hx0p
      have h2 : orderOf (act x0) ∣ p ^ k := hk ▸ h1
      have hcop_pk : (p ^ k).Coprime q :=
        Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).mpr fun h =>
          hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp h).symm)
      exact hcop_pk.coprime_dvd_left h2
    have hact1 : act x0 = 1 := aut_eq_one_of_fixes_omega1 hq hqodd hQp C hCcomm hCcent (act x0)
      (fun c hc => by have hm := characteristic_iff_map_eq.mp hCch (act x0); rw [← hm]; exact mem_map_of_mem _ hc)
      hcop (fun c hc hcq => by
        have := congrArg (fun f : MulAut E => (f ⟨c, hc, hcq⟩).1) hx0E
        exact this)
    have hy1 := congrArg (fun f : MulAut Q => (f ⟨y0, hy0Q⟩).1) hact1
    change x0 * y0 * x0⁻¹ = y0 at hy1
    apply hxy0
    calc x0 * y0 = (x0 * y0 * x0⁻¹) * x0 := by group
      _ = y0 * x0 := by rw [hy1]
  have hVex : ∃ (V : Type _) (_ : AddCommGroup V) (_ : Module (ZMod q) V) (_ : Finite V),
      Module.finrank (ZMod q) V ≤ 2 ∧
      ∃ f : G →* Module.End (ZMod q) V, f x0 ≠ 1 := by
    by_cases hEcomm : ∀ a b : E, a * b = b * a
    · have hEcard : Nat.card E < q ^ 3 := by
        have hlt := hErank ⊤ (fun a _ b _ => hEcomm a b) (fun a _ => hEexp a)
        rwa [Nat.card_congr Subgroup.topEquiv.toEquiv] at hlt
      exact @exists_zmod_rep_of_comm G E _
        { (inferInstance : Group E) with mul_comm := hEcomm } _ q hq hEexp hEcard actE x0 hE_not_triv_x0
    · push Not at hEcomm
      obtain ⟨u0, v0, huv0⟩ := hEcomm
      have hEp : IsPGroup q E := fun ⟨x, _⟩ => by obtain ⟨k, hk⟩ := hQp x; exact ⟨k, Subtype.ext hk⟩
      have hcop : (orderOf (actE x0)).Coprime q := by
        have h1 : orderOf (actE x0) ∣ orderOf x0 := orderOf_map_dvd actE x0
        obtain ⟨k, hk⟩ := hx0p
        have h2 : orderOf (actE x0) ∣ p ^ k := hk ▸ h1
        have hcop_pk : (p ^ k).Coprime q :=
          Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).mpr fun h =>
            hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp h).symm)
        exact hcop_pk.coprime_dvd_left h2
      exact exists_zmod_rep_nonabelian hq hEp hEcl hEexp hErank actE hE_not_triv_x0 hcop u0 v0 huv0
  obtain ⟨V, _, _, _, hVdim, f, hfx0⟩ := hVex
  exact exists_normal_index_of_zmod_rep hsol hodd hp hq hqp hVdim f hx0p hfx0

end OMA.P_Green5_green_5_variants_kedlaya_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2

theorem OMA.solution :
    OMA.R_Green5_green_5_variants_kedlaya_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 :=
  OMA.P_Green5_green_5_variants_kedlaya_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2.main_H2
