import OMAReductions.R_arxiv_2502_05875_R1_H2_R2_H1_R1_H4_R1

/-!
# Reduction to finite pair orders and two commuting colour classes

H1 realizes a marked system as an exact positive-root section of a
connected indefinite bipartite system of rank at least seven. The marked
root remains simple. All pair orders in the new system are finite.
H2 treats simply laced systems of this kind. H3 treats the rest.

The transfer below extends a biclosed set by the roots on one side
of a lexicographic cut through the section. Differences of comparable
extensions stay in the section. This preserves minimality, both
infinitude tests, and the finite signed obstruction on the secants.
The rank-three hypothesis in the parent is no longer needed.

The independent researcher developed the transfer. The theoretical
researcher developed the marked construction and assembled the split.
For context see arXiv 2502.05875.
-/

namespace OMA.R_arxiv_2502_05875_R1_H2_R2_H1_R1_H4_R1_H4_R1
open OMA.S_arxiv_2502_05875

private theorem ind_lex_trichotomy {U : Type} {n : ℕ} (q : Fin n → RootSpace U →ₗ[ℝ] ℝ)
    (w : RootSpace U) :
    (∀ k : Fin n, q k w = 0) ∨
      (∃ k : Fin n, (∀ m : Fin n, m < k → q m w = 0) ∧ 0 < q k w) ∨
      (∃ k : Fin n, (∀ m : Fin n, m < k → q m w = 0) ∧ q k w < 0) := by
  classical
  by_cases h0 : ∀ k : Fin n, q k w = 0
  · exact Or.inl h0
  · push Not at h0
    let S : Finset (Fin n) := Finset.univ.filter (fun k => q k w ≠ 0)
    have hS : S.Nonempty := by
      obtain ⟨k, hk⟩ := h0
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
    let k := S.min' hS
    have hk_mem : k ∈ S := Finset.min'_mem S hS
    have hk_ne : q k w ≠ 0 := (Finset.mem_filter.mp hk_mem).2
    have hlt : ∀ m : Fin n, m < k → q m w = 0 := by
      intro m hm
      by_contra hne
      have hmS : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hne⟩
      exact not_le_of_gt hm (Finset.min'_le S m hmS)
    rcases lt_or_gt_of_ne hk_ne with hneg | hpos
    · exact Or.inr (Or.inr ⟨k, hlt, hneg⟩)
    · exact Or.inr (Or.inl ⟨k, hlt, hpos⟩)

private theorem ind_lex_pos_not_zero {U : Type} {n : ℕ} (q : Fin n → RootSpace U →ₗ[ℝ] ℝ)
    {w : RootSpace U}
    (hp : ∃ k : Fin n, (∀ m : Fin n, m < k → q m w = 0) ∧ 0 < q k w) :
    ¬ (∀ k : Fin n, q k w = 0) := by
  obtain ⟨k, _, hk⟩ := hp
  intro hz
  linarith [hz k]

private theorem ind_lex_pos_not_neg {U : Type} {n : ℕ} (q : Fin n → RootSpace U →ₗ[ℝ] ℝ)
    {w : RootSpace U}
    (hp : ∃ k : Fin n, (∀ m : Fin n, m < k → q m w = 0) ∧ 0 < q k w)
    (hn : ∃ k : Fin n, (∀ m : Fin n, m < k → q m w = 0) ∧ q k w < 0) : False := by
  obtain ⟨k1, h1, hp1⟩ := hp
  obtain ⟨k2, h2, hn2⟩ := hn
  rcases lt_trichotomy k1 k2 with hlt | rfl | hgt
  · linarith [h2 k1 hlt]
  · linarith
  · linarith [h1 k2 hgt]

private theorem ind_lex_pos_add {U : Type} {n : ℕ} (q : Fin n → RootSpace U →ₗ[ℝ] ℝ)
    {u v : RootSpace U} {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t)
    (hu : ∃ k : Fin n, (∀ m : Fin n, m < k → q m u = 0) ∧ 0 < q k u)
    (hv : ¬ (∃ k : Fin n, (∀ m : Fin n, m < k → q m v = 0) ∧ q k v < 0)) :
    ∃ k : Fin n, (∀ m : Fin n, m < k → q m (s • u + t • v) = 0) ∧ 0 < q k (s • u + t • v) := by
  obtain ⟨ku, hku, hpu⟩ := hu
  rcases ind_lex_trichotomy q v with hv0 | ⟨kv, hkv, hpv⟩ | hvn
  · refine ⟨ku, fun m hm => ?_, ?_⟩
    · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hku m hm, hv0 m]
      ring
    · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hv0 ku, mul_zero, add_zero]
      exact mul_pos hs hpu
  · rcases eq_or_lt_of_le ht with rfl | htpos
    · refine ⟨ku, fun m hm => ?_, ?_⟩
      · rw [zero_smul, add_zero, map_smul, smul_eq_mul, hku m hm, mul_zero]
      · rw [zero_smul, add_zero, map_smul, smul_eq_mul]
        exact mul_pos hs hpu
    · rcases lt_trichotomy ku kv with hlt | rfl | hgt
      · refine ⟨ku, fun m hm => ?_, ?_⟩
        · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hku m hm, hkv m (hm.trans hlt)]
          ring
        · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hkv ku hlt, mul_zero, add_zero]
          exact mul_pos hs hpu
      · refine ⟨ku, fun m hm => ?_, ?_⟩
        · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hku m hm, hkv m hm]
          ring
        · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          exact add_pos (mul_pos hs hpu) (mul_pos htpos hpv)
      · refine ⟨kv, fun m hm => ?_, ?_⟩
        · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hku m (hm.trans hgt), hkv m hm]
          ring
        · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hku kv hgt, mul_zero, zero_add]
          exact mul_pos htpos hpv
  · exact (hv hvn).elim

private theorem ind_lex_neg_add {U : Type} {n : ℕ} (q : Fin n → RootSpace U →ₗ[ℝ] ℝ)
    {u v : RootSpace U} {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t)
    (hu : ∃ k : Fin n, (∀ m : Fin n, m < k → q m u = 0) ∧ q k u < 0)
    (hv : ¬ (∃ k : Fin n, (∀ m : Fin n, m < k → q m v = 0) ∧ 0 < q k v)) :
    ∃ k : Fin n, (∀ m : Fin n, m < k → q m (s • u + t • v) = 0) ∧ q k (s • u + t • v) < 0 := by
  have hu' : ∃ k : Fin n, (∀ m : Fin n, m < k → q m (-u) = 0) ∧ 0 < q k (-u) := by
    obtain ⟨k, hk, hkn⟩ := hu
    exact ⟨k, fun m hm => by rw [map_neg, hk m hm, neg_zero], by rw [map_neg]; linarith⟩
  have hv' : ¬ (∃ k : Fin n, (∀ m : Fin n, m < k → q m (-v) = 0) ∧ q k (-v) < 0) := by
    rintro ⟨k, hk, hkn⟩
    apply hv
    refine ⟨k, fun m hm => ?_, ?_⟩
    · have := hk m hm; rw [map_neg] at this; linarith
    · rw [map_neg] at hkn; linarith
  obtain ⟨k, hk, hkp⟩ := ind_lex_pos_add q hs ht hu' hv'
  refine ⟨k, fun m hm => ?_, ?_⟩
  · have := hk m hm
    rw [smul_neg, smul_neg, ← neg_add, map_neg] at this
    linarith
  · rw [smul_neg, smul_neg, ← neg_add, map_neg] at hkp
    linarith

private theorem ind_lift_exists {T U : Type} {D : CoxeterMatrix T} {M : CoxeterMatrix U}
    (f : RootSpace T →ₗ[ℝ] RootSpace U) (inj : Function.Injective f)
    (flat : ∀ a : RootSpace T, f a ∈ positiveRoots M ↔ a ∈ positiveRoots D)
    {n : ℕ} (q : Fin n → RootSpace U →ₗ[ℝ] ℝ)
    (ker : ∀ w : RootSpace U, (∀ k : Fin n, q k w = 0) ↔ ∃ a : RootSpace T, f a = w)
    (h0M : (0 : RootSpace U) ∉ positiveRoots M)
    (X : Biclosed D) :
    ∃ L : Biclosed M, ∀ r : RootSpace U, r ∈ L.val ↔
      r ∈ positiveRoots M ∧
        ((∃ k : Fin n, (∀ m : Fin n, m < k → q m r = 0) ∧ 0 < q k r) ∨
          ∃ a ∈ X.val, f a = r) := by
  let W : Set (RootSpace U) :=
    {r | r ∈ positiveRoots M ∧
      ((∃ k : Fin n, (∀ m : Fin n, m < k → q m r = 0) ∧ 0 < q k r) ∨
        ∃ a ∈ X.val, f a = r)}
  have not_neg_of_mem : ∀ {r : RootSpace U}, r ∈ W →
      ¬ (∃ k : Fin n, (∀ m : Fin n, m < k → q m r = 0) ∧ q k r < 0) := by
    rintro r ⟨_, hrp | ⟨a, _, rfl⟩⟩ hrn
    · exact ind_lex_pos_not_neg q hrp hrn
    · obtain ⟨k, _, hkn⟩ := hrn
      have hz := (ker (f a)).mpr ⟨a, rfl⟩ k
      linarith
  have not_pos_of_nmem : ∀ {r : RootSpace U}, r ∈ positiveRoots M \ W →
      ¬ (∃ k : Fin n, (∀ m : Fin n, m < k → q m r = 0) ∧ 0 < q k r) := by
    rintro r ⟨hr, hnr⟩ hrp
    exact hnr ⟨hr, Or.inl hrp⟩
  have closed : ClosedInRoots (positiveRoots M) W := by
    intro r1 r2 h1 h2 s t hs ht hst
    refine ⟨hst, ?_⟩
    rcases eq_or_lt_of_le hs with rfl | hspos
    · rcases eq_or_lt_of_le ht with rfl | htpos
      · exfalso; apply h0M; simpa using hst
      · rcases h2.2 with h2p | ⟨a2, ha2, rfl⟩
        · left
          simpa [zero_smul, zero_add] using
            ind_lex_pos_add q htpos le_rfl h2p (not_neg_of_mem h1)
        · right
          rw [zero_smul, zero_add] at hst ⊢
          refine ⟨(0 : ℝ) • a2 + t • a2, ?_, by rw [map_add, map_smul, map_smul, zero_smul, zero_add]⟩
          have hmem : (0 : ℝ) • a2 + t • a2 ∈ positiveRoots D := by
            rw [← flat, map_add, map_smul, map_smul, zero_smul, zero_add]
            exact hst
          exact X.2.2.1 a2 a2 ha2 ha2 0 t le_rfl ht hmem
    · rcases eq_or_lt_of_le ht with rfl | htpos
      · rcases h1.2 with h1p | ⟨a1, ha1, rfl⟩
        · left
          exact ind_lex_pos_add q hspos le_rfl h1p (not_neg_of_mem h2)
        · right
          rw [zero_smul, add_zero] at hst ⊢
          refine ⟨s • a1 + (0 : ℝ) • a1, ?_, by rw [map_add, map_smul, map_smul, zero_smul, add_zero]⟩
          have hmem : s • a1 + (0 : ℝ) • a1 ∈ positiveRoots D := by
            rw [← flat, map_add, map_smul, map_smul, zero_smul, add_zero]
            exact hst
          exact X.2.2.1 a1 a1 ha1 ha1 s 0 hs le_rfl hmem
      · rcases h1.2 with h1p | ⟨a1, ha1, rfl⟩
        · left
          exact ind_lex_pos_add q hspos ht h1p (not_neg_of_mem h2)
        · rcases h2.2 with h2p | ⟨a2, ha2, rfl⟩
          · left
            rw [add_comm]
            exact ind_lex_pos_add q htpos hs h2p (not_neg_of_mem h1)
          · right
            refine ⟨s • a1 + t • a2, ?_, by rw [map_add, map_smul, map_smul]⟩
            have hmem : s • a1 + t • a2 ∈ positiveRoots D := by
              rw [← flat, map_add, map_smul, map_smul]
              exact hst
            exact X.2.2.1 a1 a2 ha1 ha2 s t hs ht hmem
  have coclosed : ClosedInRoots (positiveRoots M) (positiveRoots M \ W) := by
    intro r1 r2 h1 h2 s t hs ht hst
    refine ⟨hst, ?_⟩
    rcases eq_or_lt_of_le hs with rfl | hspos
    · rcases eq_or_lt_of_le ht with rfl | htpos
      · exfalso; apply h0M; simpa using hst
      · rcases ind_lex_trichotomy q r2 with h2z | h2p | h2n
        · obtain ⟨a2, rfl⟩ := (ker r2).mp h2z
          have ha2_pos : a2 ∈ positiveRoots D := (flat a2).mp h2.1
          have ha2_not : a2 ∉ X.val := fun ha => h2.2 ⟨h2.1, Or.inr ⟨a2, ha, rfl⟩⟩
          rw [zero_smul, zero_add] at hst ⊢
          have hmem : (0 : ℝ) • a2 + t • a2 ∈ positiveRoots D := by
            rw [← flat, map_add, map_smul, map_smul, zero_smul, zero_add]
            exact hst
          have hnot : (0 : ℝ) • a2 + t • a2 ∉ X.val :=
            (X.2.2.2 a2 a2 ⟨ha2_pos, ha2_not⟩ ⟨ha2_pos, ha2_not⟩ 0 t le_rfl ht hmem).2
          rintro ⟨_, hpos | ⟨a, ha, heq⟩⟩
          · exact ind_lex_pos_not_zero q hpos ((ker _).mpr ⟨t • a2, map_smul f t a2⟩)
          · rw [← map_smul] at heq
            have : a = t • a2 := inj heq
            apply hnot
            simpa [this] using ha
        · exact (not_pos_of_nmem h2 h2p).elim
        · intro hmem
          have hneg := ind_lex_neg_add q htpos le_rfl h2n (not_pos_of_nmem h1)
          rw [zero_smul, zero_add] at hmem
          rw [zero_smul, add_zero] at hneg
          exact not_neg_of_mem hmem hneg
    · rcases eq_or_lt_of_le ht with rfl | htpos
      · rcases ind_lex_trichotomy q r1 with h1z | h1p | h1n
        · obtain ⟨a1, rfl⟩ := (ker r1).mp h1z
          have ha1_pos : a1 ∈ positiveRoots D := (flat a1).mp h1.1
          have ha1_not : a1 ∉ X.val := fun ha => h1.2 ⟨h1.1, Or.inr ⟨a1, ha, rfl⟩⟩
          rw [zero_smul, add_zero] at hst ⊢
          have hmem : s • a1 + (0 : ℝ) • a1 ∈ positiveRoots D := by
            rw [← flat, map_add, map_smul, map_smul, zero_smul, add_zero]
            exact hst
          have hnot : s • a1 + (0 : ℝ) • a1 ∉ X.val :=
            (X.2.2.2 a1 a1 ⟨ha1_pos, ha1_not⟩ ⟨ha1_pos, ha1_not⟩ s 0 hs le_rfl hmem).2
          rintro ⟨_, hpos | ⟨a, ha, heq⟩⟩
          · exact ind_lex_pos_not_zero q hpos ((ker _).mpr ⟨s • a1, map_smul f s a1⟩)
          · rw [← map_smul] at heq
            have : a = s • a1 := inj heq
            apply hnot
            simpa [this] using ha
        · exact (not_pos_of_nmem h1 h1p).elim
        · intro hmem
          exact not_neg_of_mem hmem (ind_lex_neg_add q hspos le_rfl h1n (not_pos_of_nmem h2))
      · rcases ind_lex_trichotomy q r1 with h1z | h1p | h1n
        · rcases ind_lex_trichotomy q r2 with h2z | h2p | h2n
          · obtain ⟨a1, rfl⟩ := (ker r1).mp h1z
            obtain ⟨a2, rfl⟩ := (ker r2).mp h2z
            have ha1_pos : a1 ∈ positiveRoots D := (flat a1).mp h1.1
            have ha1_not : a1 ∉ X.val := fun ha => h1.2 ⟨h1.1, Or.inr ⟨a1, ha, rfl⟩⟩
            have ha2_pos : a2 ∈ positiveRoots D := (flat a2).mp h2.1
            have ha2_not : a2 ∉ X.val := fun ha => h2.2 ⟨h2.1, Or.inr ⟨a2, ha, rfl⟩⟩
            have hmem : s • a1 + t • a2 ∈ positiveRoots D := by
              rw [← flat, map_add, map_smul, map_smul]
              exact hst
            have hnot : s • a1 + t • a2 ∉ X.val :=
              (X.2.2.2 a1 a2 ⟨ha1_pos, ha1_not⟩ ⟨ha2_pos, ha2_not⟩ s t hs ht hmem).2
            rintro ⟨_, hpos | ⟨a, ha, heq⟩⟩
            · exact ind_lex_pos_not_zero q hpos
                ((ker _).mpr ⟨s • a1 + t • a2, by rw [map_add, map_smul, map_smul]⟩)
            · rw [← map_smul, ← map_smul, ← map_add] at heq
              exact hnot (inj heq ▸ ha)
          · exact (not_pos_of_nmem h2 h2p).elim
          · intro hmem
            rw [add_comm] at hmem
            exact not_neg_of_mem hmem (ind_lex_neg_add q htpos hs h2n (not_pos_of_nmem h1))
        · exact (not_pos_of_nmem h1 h1p).elim
        · intro hmem
          exact not_neg_of_mem hmem (ind_lex_neg_add q hspos ht h1n (not_pos_of_nmem h2))
  exact ⟨⟨W, fun _ h => h.1, closed, coclosed⟩, fun _ => Iff.rfl⟩

private theorem ind_lift_unique {T U : Type} [Finite T] [Finite U]
    (D : CoxeterMatrix T) (M : CoxeterMatrix U) (i : T) (j : U)
    (f : RootSpace T →ₗ[ℝ] RootSpace U) (inj : Function.Injective f)
    (eq : f (simpleRoot i) = simpleRoot j)
    (flat : ∀ a : RootSpace T, f a ∈ positiveRoots M ↔ a ∈ positiveRoots D)
    (J : Type) [Finite J] (p : J → RootSpace U →ₗ[ℝ] ℝ)
    (ker : ∀ w : RootSpace U, (∀ l : J, p l w = 0) ↔ ∃ a : RootSpace T, f a = w)
    (uniq : ∀ x u v : Biclosed M,
      (x.val.Infinite ∧ simpleRoot j ∉ x.val ∧
        ∀ w : Biclosed M, w = u ∨ w = v →
          x.val ⊆ w.val ∧ simpleRoot j ∈ w.val ∧ (positiveRoots M \ w.val).Infinite ∧
          (∀ y : Biclosed M, x.val ⊆ y.val → y.val ⊆ w.val →
            simpleRoot j ∈ y.val → w.val ⊆ y.val) ∧
          3 ≤ Module.finrank ℝ (Submodule.span ℝ (w.val \ x.val)) ∧
          ∃ F : Set (RootSpace U), F.Finite ∧
            (∀ a ∈ F, (a ∈ x.val ∨ a = simpleRoot j ∨ -a ∈ positiveRoots M \ u.val ∨
              -a ∈ positiveRoots M \ v.val) ∧
              ∃ b ∈ w.val \ x.val, ∃ c ∈ w.val \ x.val,
                a ∈ Submodule.span ℝ ({b,c} : Set (RootSpace U))) ∧
            ∀ g : RootSpace U →ₗ[ℝ] ℝ, (∀ a ∈ F, 0 ≤ g a) →
              ∀ z ∈ w.val \ x.val, g z = 0) → u = v) :
    ∀ x u v : Biclosed D,
      (x.val.Infinite ∧ simpleRoot i ∉ x.val ∧
        ∀ w : Biclosed D, w = u ∨ w = v →
          x.val ⊆ w.val ∧ simpleRoot i ∈ w.val ∧ (positiveRoots D \ w.val).Infinite ∧
          (∀ y : Biclosed D, x.val ⊆ y.val → y.val ⊆ w.val →
            simpleRoot i ∈ y.val → w.val ⊆ y.val) ∧
          3 ≤ Module.finrank ℝ (Submodule.span ℝ (w.val \ x.val)) ∧
          ∃ F : Set (RootSpace T), F.Finite ∧
            (∀ a ∈ F, (a ∈ x.val ∨ a = simpleRoot i ∨ -a ∈ positiveRoots D \ u.val ∨
              -a ∈ positiveRoots D \ v.val) ∧
              ∃ b ∈ w.val \ x.val, ∃ c ∈ w.val \ x.val,
                a ∈ Submodule.span ℝ ({b,c} : Set (RootSpace T))) ∧
            ∀ g : RootSpace T →ₗ[ℝ] ℝ, (∀ a ∈ F, 0 ≤ g a) →
              ∀ z ∈ w.val \ x.val, g z = 0) → u = v := by
  classical
  intro x u v ⟨hx_inf, hix, hw⟩
  have h0D : (0 : RootSpace T) ∉ positiveRoots D := by
    intro h0
    obtain ⟨a, ha⟩ := hx_inf.nonempty
    have hsi : simpleRoot i ∈ positiveRoots D := u.2.1 (hw u (Or.inl rfl)).2.1
    have h0in : (0 : RootSpace T) ∈ x.val := by
      simpa using x.2.2.1 a a ha ha 0 0 le_rfl le_rfl (by simpa using h0)
    have h0out : (0 : RootSpace T) ∈ positiveRoots D \ x.val := by
      simpa using x.2.2.2 (simpleRoot i) (simpleRoot i) ⟨hsi, hix⟩ ⟨hsi, hix⟩ 0 0 le_rfl le_rfl
        (by simpa using h0)
    exact h0out.2 h0in
  have h0M : (0 : RootSpace U) ∉ positiveRoots M := by
    intro h0
    apply h0D
    rw [← flat, map_zero]
    exact h0
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  let q : Fin n → RootSpace U →ₗ[ℝ] ℝ := fun k => p (e.symm k)
  have hker : ∀ w : RootSpace U, (∀ k : Fin n, q k w = 0) ↔ ∃ a : RootSpace T, f a = w := by
    intro w
    rw [← ker w]
    exact ⟨fun h l => by simpa [q] using h (e l), fun h k => h (e.symm k)⟩
  obtain ⟨X, hX⟩ := ind_lift_exists f inj flat q hker h0M x
  obtain ⟨U', hU'⟩ := ind_lift_exists f inj flat q hker h0M u
  obtain ⟨V', hV'⟩ := ind_lift_exists f inj flat q hker h0M v
  have mem_iff : ∀ {B : Biclosed D} {L : Biclosed M},
      (∀ r : RootSpace U, r ∈ L.val ↔ r ∈ positiveRoots M ∧
        ((∃ k : Fin n, (∀ m : Fin n, m < k → q m r = 0) ∧ 0 < q k r) ∨
          ∃ a ∈ B.val, f a = r)) →
      ∀ a : RootSpace T, f a ∈ L.val ↔ a ∈ B.val := by
    intro B L hL a
    rw [hL]
    constructor
    · rintro ⟨_, hpos | ⟨b, hb, hba⟩⟩
      · exact (ind_lex_pos_not_zero q hpos ((hker (f a)).mpr ⟨a, rfl⟩)).elim
      · exact inj hba ▸ hb
    · intro ha
      exact ⟨(flat a).mpr (B.2.1 ha), Or.inr ⟨a, ha, rfl⟩⟩
  have hmemX := mem_iff hX
  have hmemU := mem_iff hU'
  have hmemV := mem_iff hV'
  have transfer : ∀ {w : Biclosed D} {W : Biclosed M},
      (∀ r : RootSpace U, r ∈ W.val ↔ r ∈ positiveRoots M ∧
        ((∃ k : Fin n, (∀ m : Fin n, m < k → q m r = 0) ∧ 0 < q k r) ∨
          ∃ a ∈ w.val, f a = r)) →
      (w = u ∨ w = v) →
      X.val ⊆ W.val ∧ simpleRoot j ∈ W.val ∧ (positiveRoots M \ W.val).Infinite ∧
      (∀ y : Biclosed M, X.val ⊆ y.val → y.val ⊆ W.val →
        simpleRoot j ∈ y.val → W.val ⊆ y.val) ∧
      3 ≤ Module.finrank ℝ (Submodule.span ℝ (W.val \ X.val)) ∧
      ∃ F : Set (RootSpace U), F.Finite ∧
        (∀ a ∈ F, (a ∈ X.val ∨ a = simpleRoot j ∨ -a ∈ positiveRoots M \ U'.val ∨
          -a ∈ positiveRoots M \ V'.val) ∧
          ∃ b ∈ W.val \ X.val, ∃ c ∈ W.val \ X.val,
            a ∈ Submodule.span ℝ ({b,c} : Set (RootSpace U))) ∧
        ∀ g : RootSpace U →ₗ[ℝ] ℝ, (∀ a ∈ F, 0 ≤ g a) →
          ∀ z ∈ W.val \ X.val, g z = 0 := by
    intro w W hW hwuv
    obtain ⟨hxw, hiw, hcw_inf, hmin, hrank, F, hFfin, hFmem, hFvan⟩ := hw w hwuv
    have hmemW := mem_iff hW
    have hXW : X.val ⊆ W.val := by
      intro r hr
      rw [hX] at hr
      rw [hW]
      exact ⟨hr.1, hr.2.imp_right (fun ⟨a, ha, hae⟩ => ⟨a, hxw ha, hae⟩)⟩
    have hjW : simpleRoot j ∈ W.val := by
      rw [← eq, hmemW]
      exact hiw
    have hdiff : W.val \ X.val = f '' (w.val \ x.val) := by
      ext r
      constructor
      · rintro ⟨hrW, hrnX⟩
        rw [hW] at hrW
        rcases hrW.2 with hpos | ⟨a, haw, rfl⟩
        · exact (hrnX ((hX r).mpr ⟨hrW.1, Or.inl hpos⟩)).elim
        · exact ⟨a, ⟨haw, fun hax => hrnX ((hmemX a).mpr hax)⟩, rfl⟩
      · rintro ⟨a, ⟨haw, hax⟩, rfl⟩
        exact ⟨(hmemW a).mpr haw, fun h => hax ((hmemX a).mp h)⟩
    have hcomp_inf : (positiveRoots M \ W.val).Infinite :=
      (hcw_inf.image inj.injOn).mono (by
        rintro _ ⟨a, ⟨hap, han⟩, rfl⟩
        exact ⟨(flat a).mpr hap, fun h => han ((hmemW a).mp h)⟩)
    refine ⟨hXW, hjW, hcomp_inf, ?_, ?_, ?_⟩
    · intro y hXy hyW hjy
      let Y0 : Biclosed D :=
        ⟨{a | f a ∈ y.val},
          fun a ha => (flat a).mp (y.2.1 ha),
          fun a b ha hb s t hs ht hst => by
            have hstM : s • f a + t • f b ∈ positiveRoots M := by
              rw [← map_smul, ← map_smul, ← map_add]
              exact (flat _).mpr hst
            have := y.2.2.1 (f a) (f b) ha hb s t hs ht hstM
            rwa [← map_smul, ← map_smul, ← map_add] at this,
          fun a b ha hb s t hs ht hst => by
            refine ⟨hst, fun hmem => ?_⟩
            have hstM : s • f a + t • f b ∈ positiveRoots M := by
              rw [← map_smul, ← map_smul, ← map_add]
              exact (flat _).mpr hst
            have hres := y.2.2.2 (f a) (f b) ⟨(flat a).mpr ha.1, ha.2⟩ ⟨(flat b).mpr hb.1, hb.2⟩
              s t hs ht hstM
            rw [← map_smul, ← map_smul, ← map_add] at hres
            exact hres.2 hmem⟩
      have hsub : w.val ⊆ Y0.val :=
        hmin Y0 (fun a ha => hXy ((hmemX a).mpr ha)) (fun a ha => (hmemW a).mp (hyW ha))
          (by change f (simpleRoot i) ∈ y.val; rwa [eq])
      intro r hrW
      rw [hW] at hrW
      rcases hrW.2 with hpos | ⟨a, haw, rfl⟩
      · exact hXy ((hX r).mpr ⟨hrW.1, Or.inl hpos⟩)
      · exact hsub haw
    · rw [hdiff, ← Submodule.map_span]
      let eS : Submodule.span ℝ (w.val \ x.val) ≃ₗ[ℝ]
          Submodule.map f (Submodule.span ℝ (w.val \ x.val)) :=
        LinearEquiv.ofBijective
          (f.restrict (fun _ hx => Submodule.mem_map_of_mem hx))
          ⟨fun a b hab => Subtype.ext (inj (congrArg Subtype.val hab)),
           fun ⟨_, a, ha, rfl⟩ => ⟨⟨a, ha⟩, rfl⟩⟩
      rw [← eS.finrank_eq]
      exact hrank
    · refine ⟨f '' F, hFfin.image f, ?_, ?_⟩
      · rintro _ ⟨a, haF, rfl⟩
        obtain ⟨hcase, b, hb, c, hc, habc⟩ := hFmem a haF
        refine ⟨?_, f b, hdiff ▸ ⟨b, hb, rfl⟩, f c, hdiff ▸ ⟨c, hc, rfl⟩, ?_⟩
        · rcases hcase with hax | rfl | hau | hav
          · exact Or.inl ((hmemX a).mpr hax)
          · exact Or.inr (Or.inl eq)
          · refine Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))
            · rw [← map_neg]; exact (flat (-a)).mpr hau.1
            · rw [← map_neg, hmemU]; exact hau.2
          · refine Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))
            · rw [← map_neg]; exact (flat (-a)).mpr hav.1
            · rw [← map_neg, hmemV]; exact hav.2
        · rw [Submodule.mem_span_pair] at habc ⊢
          obtain ⟨r, s, hrs⟩ := habc
          exact ⟨r, s, by rw [← hrs, map_add, map_smul, map_smul]⟩
      · intro g hg z hz
        rw [hdiff] at hz
        obtain ⟨a, ha, rfl⟩ := hz
        exact hFvan (g.comp f) (fun t ht => hg (f t) ⟨t, ht, rfl⟩) a ha
  have hX_inf : X.val.Infinite :=
    (hx_inf.image inj.injOn).mono (by rintro _ ⟨a, ha, rfl⟩; exact (hmemX a).mpr ha)
  have hjX : simpleRoot j ∉ X.val := by
    rw [← eq, hmemX]
    exact hix
  have hUV : U' = V' := uniq X U' V' ⟨hX_inf, hjX, by
    intro W hWuv
    rcases hWuv with rfl | rfl
    · exact transfer hU' (Or.inl rfl)
    · exact transfer hV' (Or.inr rfl)⟩
  apply Subtype.ext
  ext a
  rw [← hmemU a, ← hmemV a, hUV]

def H1 : Prop :=
  ∀ (T : Type) [Finite T], 3 ≤ Nat.card T → ∀ D : CoxeterMatrix T,
    (∀ i j : T, Relation.ReflTransGen (fun a b => D a b ≠ 2) i j) →
    (∃ (J : Finset T) (t : ↥J → ℝ), ∑ i : ↥J, t i * ∑ j : ↥J, cartan D i.val j.val * t j < 0) →
    ∀ i : T, ∃ (U : Type) (_ : Finite U) (M : CoxeterMatrix U),
      7 ≤ Nat.card U ∧
      (∀ a b : U, Relation.ReflTransGen (fun r s => M r s ≠ 2) a b) ∧
      (∃ (J : Finset U) (t : ↥J → ℝ), ∑ a : ↥J, t a * ∑ b : ↥J, cartan M a.val b.val * t b < 0) ∧
      (∀ a b : U, M a b ≠ 0) ∧
      (∃ c : U → Bool, ∀ a b, a ≠ b → c a = c b → M a b = 2) ∧
      ∃ (j : U) (f : RootSpace T →ₗ[ℝ] RootSpace U),
        Function.Injective f ∧ f (simpleRoot i) = simpleRoot j ∧
        (∀ a : RootSpace T, f a ∈ positiveRoots M ↔ a ∈ positiveRoots D) ∧
        ∃ (J : Type) (_ : Finite J) (p : J → RootSpace U →ₗ[ℝ] ℝ),
          ∀ w : RootSpace U, (∀ l : J, p l w = 0) ↔ ∃ a : RootSpace T, f a = w

def H2 : Prop :=
  ∀ (T : Type) [Finite T], 7 ≤ Nat.card T → ∀ D : CoxeterMatrix T,
    (∀ i j : T, Relation.ReflTransGen (fun a b => D a b ≠ 2) i j) →
    (∃ (J : Finset T) (t : ↥J → ℝ), ∑ i : ↥J, t i * ∑ j : ↥J, cartan D i.val j.val * t j < 0) →
    (∀ a b : T, D a b ≠ 0) →
    (∃ c : T → Bool, ∀ a b, a ≠ b → c a = c b → D a b = 2) →
    (∀ a b : T, D a b ≤ 3) →
    ∀ (i : T) (x u v : Biclosed D),
    (x.val.Infinite ∧ simpleRoot i ∉ x.val ∧
      ∀ w : Biclosed D, w = u ∨ w = v →
        x.val ⊆ w.val ∧ simpleRoot i ∈ w.val ∧ (positiveRoots D \ w.val).Infinite ∧
        (∀ y : Biclosed D, x.val ⊆ y.val → y.val ⊆ w.val →
          simpleRoot i ∈ y.val → w.val ⊆ y.val) ∧
        3 ≤ Module.finrank ℝ (Submodule.span ℝ (w.val \ x.val)) ∧
        ∃ F : Set (RootSpace T), F.Finite ∧
          (∀ a ∈ F, (a ∈ x.val ∨ a = simpleRoot i ∨ -a ∈ positiveRoots D \ u.val ∨
            -a ∈ positiveRoots D \ v.val) ∧
            ∃ b ∈ w.val \ x.val, ∃ c ∈ w.val \ x.val,
              a ∈ Submodule.span ℝ ({b,c} : Set (RootSpace T))) ∧
          ∀ g : RootSpace T →ₗ[ℝ] ℝ, (∀ a ∈ F, 0 ≤ g a) →
            ∀ z ∈ w.val \ x.val, g z = 0) → u = v

def H3 : Prop :=
  ∀ (T : Type) [Finite T], 7 ≤ Nat.card T → ∀ D : CoxeterMatrix T,
    (∀ i j : T, Relation.ReflTransGen (fun a b => D a b ≠ 2) i j) →
    (∃ (J : Finset T) (t : ↥J → ℝ), ∑ i : ↥J, t i * ∑ j : ↥J, cartan D i.val j.val * t j < 0) →
    (∀ a b : T, D a b ≠ 0) →
    (∃ c : T → Bool, ∀ a b, a ≠ b → c a = c b → D a b = 2) →
    (∃ a b : T, 4 ≤ D a b) →
    ∀ (i : T) (x u v : Biclosed D),
    (x.val.Infinite ∧ simpleRoot i ∉ x.val ∧
      ∀ w : Biclosed D, w = u ∨ w = v →
        x.val ⊆ w.val ∧ simpleRoot i ∈ w.val ∧ (positiveRoots D \ w.val).Infinite ∧
        (∀ y : Biclosed D, x.val ⊆ y.val → y.val ⊆ w.val →
          simpleRoot i ∈ y.val → w.val ⊆ y.val) ∧
        3 ≤ Module.finrank ℝ (Submodule.span ℝ (w.val \ x.val)) ∧
        ∃ F : Set (RootSpace T), F.Finite ∧
          (∀ a ∈ F, (a ∈ x.val ∨ a = simpleRoot i ∨ -a ∈ positiveRoots D \ u.val ∨
            -a ∈ positiveRoots D \ v.val) ∧
            ∃ b ∈ w.val \ x.val, ∃ c ∈ w.val \ x.val,
              a ∈ Submodule.span ℝ ({b,c} : Set (RootSpace T))) ∧
          ∀ g : RootSpace T →ₗ[ℝ] ℝ, (∀ a ∈ F, 0 ≤ g a) →
            ∀ z ∈ w.val \ x.val, g z = 0) → u = v

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2502_05875_R1_H2_R2_H1_R1_H4_R1.H4 := by
  intro embed small large T _ size D conn neg _ i
  obtain ⟨U, finU, M, rank, joins, bad, bonds, colour, j, f, inj, eq, flat, J, finJ, p, ker⟩ :=
    embed T size D conn neg i
  let _ := finU
  let _ := finJ
  apply ind_lift_unique D M i j f inj eq flat J p ker
  by_cases h : ∀ a b : U, M a b ≤ 3
  · exact small U rank M joins bad bonds colour h j
  push Not at h
  obtain ⟨a,b,h⟩ := h
  exact large U rank M joins bad bonds colour ⟨a,b,h⟩ j

end OMA.R_arxiv_2502_05875_R1_H2_R2_H1_R1_H4_R1_H4_R1
