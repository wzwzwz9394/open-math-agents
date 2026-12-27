import OMAReductions.R_opg_growth_of_finitely_presented_groups_R2

open OMA.S_opg_growth_of_finitely_presented_groups
open OMA.R_opg_growth_of_finitely_presented_groups_R2
open scoped Pointwise

/-!
A single ball with small fourth power suffices. Its radius must exceed
the coset bound from the structure hypothesis, so we start the search
above that bound. The upper cutoff then bounds the entire finite kernel.
The second hypothesis concerns only one lower central factor at a time.
-/

namespace OMA.R_opg_growth_of_finitely_presented_groups_R2_H2_R1

/-- Structure of symmetric sets of small growth. The covering number counts
left cosets, and only the kernel is required to lie in a bounded power. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ b : ℕ, ∀ (Q : Type) [Group Q] [Finite Q] (A : Set Q),
    1 ∈ A → A⁻¹ = A → (A ^ 4).ncard ≤ K * A.ncard →
    ∃ (H : Subgroup Q) (N : Subgroup H) (_ : N.Normal),
      ((QuotientGroup.mk : Q → Q ⧸ H) '' A).ncard ≤ b ∧
      H.subtype '' (N : Set H) ⊆ A ^ b ∧
      (∃ S : Set (H ⧸ N), S.ncard ≤ b ∧ Subgroup.closure S = ⊤) ∧
      (⊤ : Subgroup (H ⧸ N)).lowerCentralSeries b = ⊥

/-- Collect commutators of weight i+1 modulo the next term, with one
abelianized argument for each length-i tuple of generators. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G) (b : ℕ),
    S.ncard ≤ b → Subgroup.closure S = ⊤ → ∀ i : ℕ, 0 < i →
    ∃ F : (Fin (b ^ i) → Abelianization G) → G,
      ∀ x ∈ (⊤ : Subgroup G).lowerCentralSeries i,
        ∃ a, (F a)⁻¹ * x ∈ (⊤ : Subgroup G).lowerCentralSeries (i+1)

private lemma scale (C e R : ℕ) :
    ∃ L : ℕ, ∀ g : ℕ → ℕ, 0 < g R → (∀ n, g n ≤ C * (n+1)^e) →
      ∃ r, R ≤ r ∧ r ≤ L ∧ g (r*4) ≤ (2 * 4^e) * g r := by
  let t := C * (R+1)^e + 1
  refine ⟨R * 4^t, ?_⟩
  intro g hg hp
  by_contra bad
  have lower (i : ℕ) (hi : i ≤ t) : (2 * 4^e)^i ≤ g (R * 4^i) := by
    induction i with
    | zero => simpa using (show 1 ≤ g R from hg)
    | succ i ih =>
      have hi' := Nat.le_of_succ_le hi
      have hu : R * 4^i ≤ R * 4^t :=
        Nat.mul_le_mul_left R (Nat.pow_le_pow_right (by decide) hi')
      have hl : R ≤ R * 4^i := Nat.le_mul_of_pos_right _ (by positivity)
      rw [pow_succ', pow_succ 4, ← mul_assoc R]
      exact (Nat.mul_le_mul_left _ (ih hi')).trans
        (le_of_not_ge fun h => bad ⟨_, hl, hu, h⟩)
  have hs : C * (R+1)^e < 2^t := lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self
  have hlt : R * 4^t + 1 ≤ (R+1) * 4^t := by
    rw [add_mul, one_mul]
    have : 0 < 4^t := by positivity
    omega
  apply (not_lt_of_ge ((lower t le_rfl).trans (hp _)))
  calc
    _ ≤ C * ((R+1) * 4^t)^e := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hlt _)
    _ = (C * (R+1)^e) * (4^e)^t := by rw [mul_pow, ← pow_mul, mul_comm t e, pow_mul, mul_assoc]
    _ < 2^t * (4^e)^t := Nat.mul_lt_mul_of_pos_right hs (by positivity)
    _ = _ := (mul_pow _ _ _).symm

variable {Q : Type} [Group Q] [Finite Q]

private lemma index_bound (S : Set Q) (hg : Subgroup.closure S = ⊤)
    (H : Subgroup Q) (b : ℕ)
    (hb : ((QuotientGroup.mk : Q → Q ⧸ H) '' ball S b).ncard ≤ b) :
    H.index ≤ b := by
  let π : Q → Q ⧸ H := QuotientGroup.mk
  let B := fun n => π '' ball S n
  have monoB : Monotone B := fun _ _ h => Set.image_mono (ball_inclusion h)
  have stable : ∃ i, i < b ∧ B (i+1) ⊆ B i := by
    by_contra no
    have grow (i : ℕ) (hi : i ≤ b) : i < (B i).ncard := by
      induction i with
      | zero =>
        apply (Set.ncard_pos).mpr
        exact ⟨π 1, 1, by rw [ball_zero]; exact Set.mem_one.mpr rfl, rfl⟩
      | succ i ih =>
        exact lt_of_le_of_lt (ih (Nat.le_of_succ_le hi))
          (Set.ncard_lt_ncard ⟨monoB (Nat.le_succ i), fun h => no ⟨i, hi, h⟩⟩)
    exact (not_lt_of_ge hb) (grow b le_rfl)
  obtain ⟨i, hi, hs⟩ := stable
  have allB (n : ℕ) : B n ⊆ B i := by
    induction n with
    | zero => exact monoB (Nat.zero_le _)
    | succ n ih =>
      rintro _ ⟨x, hx, rfl⟩
      rw [ball_step] at hx
      obtain ⟨a, ha, y, hy, rfl⟩ := Set.mem_mul.mp hx
      obtain ⟨z, hz, he⟩ := ih ⟨y, hy, rfl⟩
      apply hs
      refine ⟨a*z, by rw [ball_step]; exact Set.mul_mem_mul ha hz, ?_⟩
      apply QuotientGroup.eq.mpr
      simpa [mul_assoc] using (QuotientGroup.eq.mp he)
  have full : Set.univ ⊆ B b := by
    intro q _
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨n, hn⟩ := reaches hg x
    exact monoB hi.le (allB n ⟨x, hn, rfl⟩)
  change Nat.card (Q ⧸ H) ≤ b
  rw [← Set.ncard_univ]
  exact (Set.ncard_le_ncard full).trans hb

private lemma ab_bound (H : Subgroup Q) (N : Subgroup H) [N.Normal] :
    Nat.card (Abelianization (H ⧸ N)) ≤ Nat.card (Abelianization H) := by
  let f : H →* Abelianization (H ⧸ N) := Abelianization.of.comp (QuotientGroup.mk' N)
  apply Nat.card_le_card_of_surjective (Abelianization.lift f)
  intro a
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective (s := commutator (H ⧸ N)) a
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
  exact ⟨Abelianization.of x, Abelianization.lift_apply_of f x⟩

private lemma layer_bound (h : H2) (S : Set Q) (b : ℕ) (hs : S.ncard ≤ b)
    (hg : Subgroup.closure S = ⊤) (i : ℕ) :
    Nat.card ((⊤ : Subgroup Q).lowerCentralSeries i) ≤
      Nat.card (Abelianization Q) ^ (b ^ i) *
        Nat.card ((⊤ : Subgroup Q).lowerCentralSeries (i+1)) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [pow_zero, pow_one, Subgroup.lowerCentralSeries_zero, Subgroup.card_top,
      zero_add, Subgroup.top_lowerCentralSeries_one]
    exact (Subgroup.card_eq_card_quotient_mul_card_subgroup (commutator Q)).le
  obtain ⟨F, hf⟩ := h Q S b hs hg i hi
  let U := (⊤ : Subgroup Q).lowerCentralSeries i
  let V := (⊤ : Subgroup Q).lowerCentralSeries (i+1)
  let T := Fin (b^i) → Abelianization Q
  let f : T × V → Q := fun a => F a.1 * a.2.val
  have sub : (U : Set Q) ⊆ Set.range f := by
    intro x hx
    obtain ⟨a, ha⟩ := hf x hx
    exact ⟨(a, ⟨_, ha⟩), mul_inv_cancel_left _ _⟩
  calc
    Nat.card U = (U : Set Q).ncard := Nat.card_coe_set_eq _
    _ ≤ (Set.range f).ncard := Set.ncard_le_ncard sub
    _ ≤ Nat.card (T × V) := by
      rw [← Set.image_univ, ← Set.ncard_univ]
      exact Set.ncard_image_le
    _ = _ := by rw [Nat.card_prod, Nat.card_fun, Nat.card_fin]

private lemma section_bound (h : H2) (S : Set Q) (b : ℕ) (hs : S.ncard ≤ b)
    (hg : Subgroup.closure S = ⊤)
    (hn : (⊤ : Subgroup Q).lowerCentralSeries b = ⊥) :
    Nat.card Q ≤ Nat.card (Abelianization Q) ^ (∑ i ∈ Finset.range b, b^i) := by
  have aux (n : ℕ) : Nat.card Q ≤
      Nat.card (Abelianization Q) ^ (∑ i ∈ Finset.range n, b^i) *
        Nat.card ((⊤ : Subgroup Q).lowerCentralSeries n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_add, mul_assoc]
      exact ih.trans (Nat.mul_le_mul_left _ (layer_bound h S b hs hg n))
  simpa only [hn, Subgroup.card_bot, mul_one] using aux b

theorem main : H1 → H2 → OMA.R_opg_growth_of_finitely_presented_groups_R2.H2 := by
  intro hstruct hcollect d C e
  obtain ⟨b, hb⟩ := hstruct (2 * 4^e)
  obtain ⟨L, hL⟩ := scale C e (b+1)
  let M := C * (L*b+1)^e
  let E := ∑ i ∈ Finset.range b, b^i
  let B := b + b*M + E
  refine ⟨B, ?_⟩
  intro G _ _ f hg hp
  let S := Set.range f
  have one (n : ℕ) : (1 : G) ∈ ball S n := ⟨[], Nat.zero_le _, by simp, rfl⟩
  have pos : 0 < growth S (b+1) := (Set.ncard_pos).mpr ⟨1, one _⟩
  obtain ⟨r, hr, hl, hd⟩ := hL (growth S) pos hp
  let A := ball S r
  have symmA : A⁻¹ = A := by
    ext x
    rw [Set.mem_inv]
    exact ⟨fun hx => inv_inv x ▸ inverse_word hx, fun hx => inverse_word hx⟩
  have power (m : ℕ) : A ^ m = ball S (r*m) := by
    unfold A
    rw [ball_power, ball_power, pow_mul]
  have small : (A ^ 4).ncard ≤ (2 * 4^e) * A.ncard := by
    rw [power]
    exact hd
  obtain ⟨H, N, hN, hcos, hker, ⟨T, ht, hgen⟩, hnil⟩ := hb G A (one r) symmA small
  have hidx : H.index ≤ b := index_bound S hg H b
    ((Set.ncard_le_ncard (Set.image_mono (ball_inclusion (by omega : b ≤ r)))).trans hcos)
  have hsize : Nat.card N ≤ M := by
    calc
      Nat.card N = (N : Set H).ncard := Nat.card_coe_set_eq _
      _ = (H.subtype '' (N : Set H)).ncard :=
        (Set.ncard_image_of_injective _ H.subtype_injective).symm
      _ ≤ (A^b).ncard := Set.ncard_le_ncard hker
      _ = growth S (r*b) := by rw [power]; rfl
      _ ≤ C * (r*b+1)^e := hp _
      _ ≤ M := Nat.mul_le_mul_left C
        (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_right b hl) 1) e)
  have hquot : Nat.card (H ⧸ N) ≤ Nat.card (Abelianization H) ^ B :=
    (section_bound hcollect T b ht hgen hnil).trans
      ((Nat.pow_le_pow_left (ab_bound H N) E).trans
        (Nat.pow_le_pow_right Nat.card_pos (by unfold B; omega)))
  refine ⟨H, by unfold B; omega, ?_⟩
  calc
    Nat.card G = H.index * Nat.card H := H.index_mul_card.symm
    _ = (H.index * Nat.card N) * Nat.card (H ⧸ N) := by
      rw [N.card_eq_card_quotient_mul_card_subgroup]
      ac_rfl
    _ ≤ B * Nat.card (Abelianization H) ^ B :=
      Nat.mul_le_mul ((Nat.mul_le_mul hidx hsize).trans (by unfold B; omega)) hquot

end OMA.R_opg_growth_of_finitely_presented_groups_R2_H2_R1
