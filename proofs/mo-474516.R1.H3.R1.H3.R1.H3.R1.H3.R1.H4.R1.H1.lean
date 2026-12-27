import OMAReductions.R_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1

variable {G : Type} [Group G]

private noncomputable def D {M : Type} [AddCommGroup M] [Module (MonoidAlgebra ℤ G) M]
    (N : Submodule (MonoidAlgebra ℤ G) M) : Submodule (MonoidAlgebra ℤ G) M :=
  Submodule.span _ {y | ∃ g : G, ∃ n ∈ N, y = MonoidAlgebra.single g (1 : ℤ) • n - n}

private def Q (G : Type) [Group G] (M : Type) [AddCommGroup M] [Module (MonoidAlgebra ℤ G) M] :
    Prop :=
  ∀ N : Submodule (MonoidAlgebra ℤ G) M, ∃ s : Finset M, (∀ x ∈ s, x ∈ N) ∧
    ∀ x ∈ N, ∃ y ∈ Submodule.span ℤ (s : Set M), x - y ∈ D N

private lemma span_le_int' {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
    (N : Submodule R M) (s : Finset M)
    (hs : ∀ x ∈ s, x ∈ N) {y : M} (hy : y ∈ Submodule.span ℤ (s : Set M)) : y ∈ N := by
  induction hy using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => exact N.zero_mem
  | add a b _ _ ha hb => exact N.add_mem ha hb
  | smul c a _ ha => exact N.toAddSubgroup.zsmul_mem ha c

private lemma abs_core {R M : Type} [Ring R] [AddCommGroup M] [Module R M] (e : R →+* ℤ)
    (u : ℕ → M) (hli : LinearIndependent R u) (s : Finset M)
    (hs : ∀ x ∈ s, x ∈ Submodule.span R (Set.range u)) :
    ∃ K : ℕ, ∀ y ∈ Submodule.span ℤ (s : Set M),
      u K - y ∉ Submodule.span R {y | ∃ z : R, e z = 1 ∧
        ∃ n ∈ Submodule.span R (Set.range u), y = z • n - n} := by
  classical
  let B : Finset ℕ := s.attach.biUnion fun x => (hli.repr ⟨x.1, hs x.1 x.2⟩).support
  obtain ⟨K, hK⟩ := Infinite.exists_notMem_finset B
  refine ⟨K, fun y hy hxy => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k : Submodule.span R (Set.range u) →ₗ[R] R, ∀ x, k x = hli.repr x K :=
    ⟨(Finsupp.lapply K).comp hli.repr, fun _ => rfl⟩
  have hE1 : ∀ hy : y ∈ Submodule.span R (Set.range u), k ⟨y, hy⟩ = 0 := by
    clear hxy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      intro hxN
      have h1 : K ∉ (hli.repr ⟨x, hs x hx⟩).support := fun h =>
        hK (Finset.mem_biUnion.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, h⟩)
      rw [hk]
      exact Finsupp.notMem_support_iff.mp h1
    | zero => intro h0; exact map_zero k
    | add a b ha hb iha ihb =>
      intro h
      have ha' := span_le_int' _ s hs ha
      have hb' := span_le_int' _ s hs hb
      have := map_add k ⟨a, ha'⟩ ⟨b, hb'⟩
      rw [iha ha', ihb hb', add_zero] at this
      exact this
    | smul c a ha iha =>
      intro h
      have ha' := span_le_int' _ s hs ha
      have := map_zsmul k c ⟨a, ha'⟩
      rw [iha ha', smul_zero] at this
      exact this
  have hDle : Submodule.span R {y | ∃ z : R, e z = 1 ∧
        ∃ n ∈ Submodule.span R (Set.range u), y = z • n - n} ≤ Submodule.span R (Set.range u) := by
    apply Submodule.span_le.mpr
    rintro y ⟨z, _, n, hn, rfl⟩
    exact Submodule.sub_mem _ (Submodule.smul_mem _ z hn) hn
  have hE2 : ∀ w, w ∈ Submodule.span R {y | ∃ z : R, e z = 1 ∧
        ∃ n ∈ Submodule.span R (Set.range u), y = z • n - n} →
      ∀ hw : w ∈ Submodule.span R (Set.range u), e (k ⟨w, hw⟩) = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      intro hxN
      rcases hx with ⟨z, hz, n, hn, rfl⟩
      have h1 : (⟨z • n - n, hxN⟩ : Submodule.span R (Set.range u)) =
          z • (⟨n, hn⟩ : Submodule.span R (Set.range u)) - ⟨n, hn⟩ := rfl
      rw [h1, map_sub, map_smul, smul_eq_mul, map_sub, map_mul, hz, one_mul, sub_self]
    | zero => intro h0; rw [show (⟨0, h0⟩ : Submodule.span R (Set.range u)) = 0 from rfl, map_zero, map_zero]
    | add a b ha hb iha ihb =>
      intro h
      have h1 : (⟨a + b, h⟩ : Submodule.span R (Set.range u)) = ⟨a, hDle ha⟩ + ⟨b, hDle hb⟩ := rfl
      rw [h1, map_add, map_add, iha, ihb, add_zero]
    | smul c a ha iha =>
      intro h
      have h1 : (⟨c • a, h⟩ : Submodule.span R (Set.range u)) = c • ⟨a, hDle ha⟩ := rfl
      rw [h1, map_smul, smul_eq_mul, map_mul, iha, mul_zero]
  have huK : u K ∈ Submodule.span R (Set.range u) := Submodule.subset_span ⟨K, rfl⟩
  have hyN := span_le_int' _ s hs hy
  have h1 := hE2 _ hxy (Submodule.sub_mem _ huK hyN)
  have h2 : (⟨u K - y, Submodule.sub_mem _ huK hyN⟩ : Submodule.span R (Set.range u)) =
      ⟨u K, huK⟩ - ⟨y, hyN⟩ := rfl
  have h3 : hli.repr ⟨u K, huK⟩ = Finsupp.single K 1 := hli.repr_eq_single K _ rfl
  rw [h2, map_sub, hE1 hyN, sub_zero, hk, h3, Finsupp.single_eq_same, map_one] at h1
  exact one_ne_zero h1

section
variable {M M' : Type} [AddCommGroup M] [Module (MonoidAlgebra ℤ G) M]
  [AddCommGroup M'] [Module (MonoidAlgebra ℤ G) M']

private lemma D_le (N : Submodule (MonoidAlgebra ℤ G) M) : D N ≤ N := by
  apply Submodule.span_le.mpr
  rintro y ⟨g, n, hn, rfl⟩
  exact N.sub_mem (N.smul_mem _ hn) hn

private lemma D_map (f : M →ₗ[MonoidAlgebra ℤ G] M') (N : Submodule (MonoidAlgebra ℤ G) M) :
    D (N.map f) ≤ (D N).map f := by
  apply Submodule.span_le.mpr
  rintro y ⟨g, n, hn, rfl⟩
  rcases hn with ⟨m, hm, rfl⟩
  exact ⟨MonoidAlgebra.single g (1 : ℤ) • m - m, Submodule.subset_span ⟨g, m, hm, rfl⟩, by simp⟩

private lemma D_map' (f : M →ₗ[MonoidAlgebra ℤ G] M') (N : Submodule (MonoidAlgebra ℤ G) M)
    (N' : Submodule (MonoidAlgebra ℤ G) M') (h : N ≤ N'.comap f) :
    D N ≤ (D N').comap f := by
  apply Submodule.span_le.mpr
  rintro y ⟨g, n, hn, rfl⟩
  exact Submodule.subset_span ⟨g, f n, h hn, by simp⟩

private lemma span_lift (f : M →ₗ[MonoidAlgebra ℤ G] M') (s : Finset M) [DecidableEq M'] {y : M'}
    (hy : y ∈ Submodule.span ℤ ((s.image f : Finset M') : Set M')) :
    ∃ x ∈ Submodule.span ℤ (s : Set M), f x = y := by
  rw [Finset.coe_image] at hy
  have h := Submodule.map_span (f.toAddMonoidHom.toIntLinearMap) (s : Set M)
  have hy' : y ∈ Submodule.map (f.toAddMonoidHom.toIntLinearMap) (Submodule.span ℤ (s : Set M)) := by
    rw [h]; exact hy
  rcases hy' with ⟨x, hx, hxy⟩
  exact ⟨x, hx, hxy⟩

private lemma lift_fin (f : M →ₗ[MonoidAlgebra ℤ G] M') [DecidableEq M']
    (N : Submodule (MonoidAlgebra ℤ G) M) (s : Finset M') (hs : ∀ x ∈ s, x ∈ N.map f) :
    ∃ t : Finset M, (∀ x ∈ t, x ∈ N) ∧ t.image f = s := by
  have h : (s : Set M') ⊆ f '' (N : Set M) := by
    intro x hx
    rcases hs x hx with ⟨m, hm, hmx⟩
    exact ⟨m, hm, hmx⟩
  classical
  rcases Finset.subset_set_image_iff.mp h with ⟨t, ht, hts⟩
  exact ⟨t, fun x hx => ht hx, by rw [← hts]⟩

private lemma Q_of_inj (f : M →ₗ[MonoidAlgebra ℤ G] M') (hf : Function.Injective f)
    (h : Q G M') : Q G M := by
  classical
  intro N
  rcases h (N.map f) with ⟨s, hs, hN⟩
  rcases lift_fin f N s hs with ⟨t, ht, rfl⟩
  refine ⟨t, ht, fun x hx => ?_⟩
  rcases hN (f x) ⟨x, hx, rfl⟩ with ⟨y, hy, hxy⟩
  rcases span_lift f t hy with ⟨w, hw, rfl⟩
  refine ⟨w, hw, ?_⟩
  rcases D_map f N hxy with ⟨v, hv, hfv⟩
  have : v = x - w := hf (by rw [hfv, map_sub])
  rwa [← this]

private lemma span_le_int (N : Submodule (MonoidAlgebra ℤ G) M) (s : Finset M)
    (hs : ∀ x ∈ s, x ∈ N) {y : M} (hy : y ∈ Submodule.span ℤ (s : Set M)) : y ∈ N := by
  induction hy using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => exact N.zero_mem
  | add a b _ _ ha hb => exact N.add_mem ha hb
  | smul c a _ ha => exact N.toAddSubgroup.zsmul_mem ha c

private lemma Q_prod (h : Q G M) (h' : Q G M') : Q G (M × M') := by
  classical
  intro N
  let p : (M × M') →ₗ[MonoidAlgebra ℤ G] M' := LinearMap.snd _ _ _
  let i : M →ₗ[MonoidAlgebra ℤ G] (M × M') := LinearMap.inl _ _ _
  rcases h' (N.map p) with ⟨s, hs, hN⟩
  rcases lift_fin p N s hs with ⟨t, ht, rfl⟩
  rcases h (N.comap i) with ⟨u, hu, hU⟩
  refine ⟨t ∪ u.image i, ?_, fun x hx => ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact ht x hx
    · rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
      exact hu w hw
  · rcases hN (p x) ⟨x, hx, rfl⟩ with ⟨y, hy, hxy⟩
    rcases span_lift p t hy with ⟨w, hw, rfl⟩
    rcases D_map p N hxy with ⟨v, hv, hpv⟩
    have hz : x - w - v ∈ N :=
      N.sub_mem (N.sub_mem hx (span_le_int N t ht hw)) (D_le N hv)
    have hz2 : i (x - w - v).1 = x - w - v := by
      refine Prod.ext rfl ?_
      change (0 : M') = p (x - w - v)
      rw [map_sub, hpv, map_sub, sub_self]
    rcases hU (x - w - v).1 (by change i _ ∈ N; rw [hz2]; exact hz) with ⟨q, hq, hxq⟩
    refine ⟨w + i q, ?_, ?_⟩
    · apply Submodule.add_mem
      · exact Submodule.span_mono (by simp) hw
      · have h1 : i q ∈ Submodule.map (i.toAddMonoidHom.toIntLinearMap)
            (Submodule.span ℤ (u : Set M)) := ⟨q, hq, rfl⟩
        rw [Submodule.map_span] at h1
        refine Submodule.span_mono ?_ h1
        rw [Finset.coe_union, Finset.coe_image]
        exact Set.subset_union_right
    · have h2 : i ((x - w - v).1 - q) ∈ D N := D_map' i (N.comap i) N le_rfl hxq
      rw [map_sub, hz2] at h2
      have h3 := (D N).add_mem h2 hv
      convert h3 using 1
      abel

private lemma Q_fin (h : Q G (MonoidAlgebra ℤ G)) : ∀ d : ℕ, Q G (Fin d → MonoidAlgebra ℤ G) := by
  intro d
  induction d with
  | zero =>
    intro N
    refine ⟨∅, by simp, fun x _ => ⟨0, Submodule.zero_mem _, ?_⟩⟩
    rw [Subsingleton.elim (x - 0) 0]
    exact Submodule.zero_mem _
  | succ d ih =>
    refine Q_of_inj (M' := (Fin d → MonoidAlgebra ℤ G) × MonoidAlgebra ℤ G)
      (LinearMap.prod (LinearMap.funLeft _ _ Fin.succ) (LinearMap.proj 0)) ?_ (Q_prod ih h)
    intro a b hab
    have h1 := congrArg Prod.fst hab
    have h2 := congrArg Prod.snd hab
    funext k
    refine Fin.cases ?_ (fun k => ?_) k
    · exact h2
    · exact congrFun h1 k

private noncomputable def eps (G : Type) [Group G] : MonoidAlgebra ℤ G →ₐ[ℤ] ℤ :=
  MonoidAlgebra.lift ℤ ℤ G (1 : G →* ℤ)

private lemma eps_single (g : G) : eps G (MonoidAlgebra.single g (1 : ℤ)) = 1 := by
  simp [eps]

private lemma exists_li (T : (M × MonoidAlgebra ℤ G) →ₗ[MonoidAlgebra ℤ G] M)
    (hT : Function.Injective T) : 
    ∃ u : ℕ → M, LinearIndependent (MonoidAlgebra ℤ G) u := by
  classical
  let u : ℕ → M := fun n => Nat.rec (T (0, 1)) (fun _ m => T (m, 0)) n
  have hu0 : u 0 = T (0, 1) := rfl
  have hus : ∀ n, u (n + 1) = T (u n, 0) := fun n => rfl
  have key : ∀ (N : ℕ) (c : ℕ → MonoidAlgebra ℤ G),
      ∑ i ∈ Finset.range N, c i • u i = 0 → ∀ i < N, c i = 0 := by
    intro N
    induction N with
    | zero => intro c _ i hi; omega
    | succ N ih =>
      intro c hc i hi
      rw [Finset.sum_range_succ'] at hc
      have h1 : T (∑ i ∈ Finset.range N, c (i + 1) • u i, c 0) = 0 := by
        have h2 : ((∑ i ∈ Finset.range N, c (i + 1) • u i, c 0) : M × MonoidAlgebra ℤ G) =
            (∑ i ∈ Finset.range N, c (i + 1) • ((u i, 0) : M × MonoidAlgebra ℤ G)) +
              c 0 • ((0, 1) : M × MonoidAlgebra ℤ G) := by
          refine Prod.ext ?_ ?_
          · simp [Prod.fst_sum]
          · simp [Prod.snd_sum]
        rw [h2, map_add, map_sum, map_smul, ← hu0]
        simp only [map_smul, ← hus]
        exact hc
      have h3 := hT (h1.trans (map_zero T).symm)
      have h4 := congrArg Prod.fst h3
      have h5 := congrArg Prod.snd h3
      rcases i with _ | i
      · exact h5
      · exact ih (fun i => c (i + 1)) h4 i (by omega)
  refine ⟨u, ?_⟩
  · rw [linearIndependent_iff']
    intro s c hc i hi
    let N := s.sup id + 1
    have hsN : s ⊆ Finset.range N := fun j hj =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
    have h1 := key N (fun j => if j ∈ s then c j else 0) (by
      rw [← hc, ← Finset.sum_subset hsN]
      · exact Finset.sum_congr rfl fun j hj => by simp [hj]
      · intro j _ hj; simp [hj]) i (Finset.mem_range.mp (hsN hi))
    simpa [hi] using h1

private lemma not_Q (T : (M × MonoidAlgebra ℤ G) →ₗ[MonoidAlgebra ℤ G] M)
    (hT : Function.Injective T) : ¬ Q G M := by
  intro hQ
  obtain ⟨u, hli⟩ := exists_li T hT
  rcases hQ (Submodule.span _ (Set.range u)) with ⟨s, hs, hN⟩
  obtain ⟨K, hK⟩ := abs_core (eps G).toRingHom u hli s hs
  rcases hN (u K) (Submodule.subset_span ⟨K, rfl⟩) with ⟨y, hy, hxy⟩
  refine hK y hy (Submodule.span_mono ?_ hxy)
  rintro w ⟨g, n, hn, rfl⟩
  exact ⟨MonoidAlgebra.single g (1 : ℤ), eps_single g, n, hn, rfl⟩
end

private lemma Q_ring (h : ∀ L : Ideal (MonoidAlgebra ℤ G),
      ∃ s : Finset (MonoidAlgebra ℤ G),
        (∀ x ∈ s, x ∈ L) ∧
        ∀ x ∈ L, ∃ y ∈ Submodule.span ℤ (s : Set (MonoidAlgebra ℤ G)),
          x - y ∈ Ideal.span {z : MonoidAlgebra ℤ G | ∃ g : G,
            z = MonoidAlgebra.single g (1 : ℤ) - 1} * L) : Q G (MonoidAlgebra ℤ G) := by
  intro L
  rcases h L with ⟨s, hs, hL⟩
  refine ⟨s, hs, fun x hx => ?_⟩
  rcases hL x hx with ⟨y, hy, hxy⟩
  refine ⟨y, hy, ?_⟩
  refine (show _ ≤ D L from ?_) hxy
  apply Ideal.mul_le.mpr
  intro r hr l hl
  induction hr using Submodule.span_induction with
  | mem z hz =>
    rcases hz with ⟨g, rfl⟩
    exact Submodule.subset_span ⟨g, l, hl, by rw [sub_mul, one_mul, smul_eq_mul]⟩
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [smul_eq_mul, mul_assoc]; exact Submodule.smul_mem _ c ha

private lemma vand1 (T : Finset G) (nu : G → ℕ) (hnu : Set.InjOn nu T) (c : G → ℤ) (t : ℕ)
    (ht : T.card ≤ t) (h : ∀ b < t, ∑ s ∈ T, c s * (nu s : ℤ) ^ b = 0) : ∀ s ∈ T, c s = 0 := by
  classical
  let e := T.equivFin
  have h1 : (fun k : Fin T.card => c (e.symm k)) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
      (f := fun k : Fin T.card => (nu (e.symm k) : ℤ))
    · intro a b hab
      have : nu (e.symm a) = nu (e.symm b) := Nat.cast_injective (R := ℤ) hab
      exact e.symm.injective (Subtype.ext (hnu (e.symm a).2 (e.symm b).2 this))
    · intro i
      rw [← h i (lt_of_lt_of_le i.2 ht), ← Finset.sum_coe_sort T]
      exact Equiv.sum_comp e.symm (fun s : T => c s * (nu s : ℤ) ^ (i : ℕ))
  intro s hs
  have := congrFun h1 (e ⟨s, hs⟩)
  simpa using this

private lemma vand2 (d : ℕ) (w : Fin (d + 1) → ℤ) (Z : Finset ℤ) (hZ : d < Z.card)
    (h : ∀ z ∈ Z, ∑ i, w i * z ^ (i : ℕ) = 0) : w = 0 := by
  apply Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero (f := Z.orderEmbOfCardLe hZ)
  · exact (Z.orderEmbOfCardLe hZ).injective
  · intro j
    exact h _ (Finset.orderEmbOfCardLe_mem Z hZ j)

private def P (J e : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (J + 1) ×ˢ Finset.range (2 ^ J)).filter
    fun q => q.2 < 2 ^ (J - q.1) ∧ e ≤ 2 ^ q.1

private lemma P_card (J e : ℕ) (h1 : 1 ≤ e) (h2 : e ≤ 2 ^ J) : 2 ^ J ≤ 2 * (e * (P J e).card) := by
  have hj : Nat.clog 2 e ≤ J := Nat.clog_le_of_le_pow h2
  have he : e ≤ 2 ^ Nat.clog 2 e := Nat.le_pow_clog (by norm_num) e
  have hlow : 2 ^ Nat.clog 2 e ≤ 2 * e := by
    rcases Nat.lt_or_ge 1 e with h | h
    · have h3 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h
      have h4 : 0 < Nat.clog 2 e := Nat.clog_pos (by norm_num) h
      obtain ⟨k, hk⟩ : ∃ k, Nat.clog 2 e = k + 1 := ⟨Nat.clog 2 e - 1, by omega⟩
      rw [hk] at h3 ⊢
      simp only [Nat.pred_eq_sub_one, Nat.add_sub_cancel] at h3
      rw [pow_succ]
      omega
    · have : e = 1 := by omega
      subst this
      simp
  have hc : 2 ^ (J - Nat.clog 2 e) ≤ (P J e).card := by
    calc 2 ^ (J - Nat.clog 2 e)
        = ((Finset.range (2 ^ (J - Nat.clog 2 e))).image fun a => (Nat.clog 2 e, a)).card := by
          rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2), Finset.card_range]
      _ ≤ _ := by
          apply Finset.card_le_card
          intro q hq
          rcases Finset.mem_image.mp hq with ⟨a, ha, rfl⟩
          have ha' := Finset.mem_range.mp ha
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by
            change Nat.clog 2 e < J + 1; omega), Finset.mem_range.mpr ?_⟩, ha', he⟩
          exact lt_of_lt_of_le ha' (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
  calc 2 ^ J = 2 ^ Nat.clog 2 e * 2 ^ (J - Nat.clog 2 e) := by
        rw [← pow_add]; congr 1; omega
    _ ≤ (2 * e) * (P J e).card := Nat.mul_le_mul hlow hc
    _ = _ := by ring

private abbrev Tau (J : ℕ) : Type := Σ j : Fin (J + 1), Fin (2 ^ (J - j)) × Fin (2 ^ (j : ℕ))

private lemma Tau_card (J : ℕ) : Fintype.card (Tau J) = (J + 1) * 2 ^ J := by
  rw [Fintype.card_sigma]
  have : ∀ j : Fin (J + 1), Fintype.card (Fin (2 ^ (J - (j : ℕ))) × Fin (2 ^ (j : ℕ))) = 2 ^ J := by
    intro j
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← pow_add]
    congr 1
    have := j.2
    omega
  simp [this]

open scoped Pointwise in
private lemma exists_inj [DecidableEq G] (S : Finset G) (J : ℕ) (hS : S.card ≤ 2 ^ J)
    (hexp : ∀ F : Finset G, F.Nonempty → 2 * (J + 1) * F.card < (F * S).card) :
    ∃ T : (Fin ((J + 1) * 2 ^ J + 1) → MonoidAlgebra ℤ G) →ₗ[MonoidAlgebra ℤ G]
      (Tau J → MonoidAlgebra ℤ G), Function.Injective T := by
  obtain ⟨nu, hnu⟩ := Set.countable_iff_exists_injOn.mp S.countable_toSet
  let z : G → ℕ → ℕ → ℤ := fun s j a => ((Nat.pair (nu s) (Nat.pair j a) : ℕ) : ℤ)
  let c : Fin ((J + 1) * 2 ^ J + 1) → Tau J → MonoidAlgebra ℤ G := fun i t =>
    ∑ s ∈ S, MonoidAlgebra.single s ((z s t.1 t.2.1) ^ (i : ℕ) * (nu s : ℤ) ^ (t.2.2 : ℕ))
  let T : (Fin ((J + 1) * 2 ^ J + 1) → MonoidAlgebra ℤ G) →ₗ[MonoidAlgebra ℤ G]
      (Tau J → MonoidAlgebra ℤ G) :=
    LinearMap.pi fun t => ∑ i, (LinearMap.toSpanSingleton _ _ (c i t)).comp (LinearMap.proj i)
  have hTv : ∀ v t, T v t = ∑ i, v i * c i t := by
    intro v t
    simp [T]
  refine ⟨T, (injective_iff_map_eq_zero T).mpr fun v hv => ?_⟩
  by_contra hne
  let F : Finset G := Finset.univ.biUnion fun i => (v i).coeff.support
  have hF : ∀ x, x ∉ F → ∀ i, (v i).coeff x = 0 := by
    intro x hx i
    by_contra h
    exact hx (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finsupp.mem_support_iff.mpr h⟩)
  have hF' : ∀ x ∈ F, ∃ i, (v i).coeff x ≠ 0 := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨i, _, hi⟩
    exact ⟨i, Finsupp.mem_support_iff.mp hi⟩
  have hFne : F.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hne
    funext i
    apply MonoidAlgebra.coeff_injective
    ext x
    exact hF x (by rw [h]; exact Finset.notMem_empty x) i
  let lam : G → ℕ → ℕ → G → ℤ := fun s j a x => ∑ i, (v i).coeff x * (z s j a) ^ (i : ℕ)
  let nb : G → Finset G := fun y => S.filter fun s => y * s⁻¹ ∈ F
  -- the equation at an output point
  have heq : ∀ (y : G) (t : Tau J),
      ∑ s ∈ nb y, lam s t.1 t.2.1 (y * s⁻¹) * (nu s : ℤ) ^ (t.2.2 : ℕ) = 0 := by
    intro y t
    have h1 : (T v t).coeff y = 0 := by rw [hv]; rfl
    rw [hTv] at h1
    have h2 : (∑ i, v i * c i t).coeff y =
        ∑ i, ∑ s ∈ S, (v i).coeff (y * s⁻¹) *
          ((z s t.1 t.2.1) ^ (i : ℕ) * (nu s : ℤ) ^ (t.2.2 : ℕ)) := by
      simp only [c, Finset.mul_sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
        MonoidAlgebra.coeff_mul_single_apply]
    rw [h2, Finset.sum_comm] at h1
    rw [← h1, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro s _
    split_ifs with hs
    · simp only [lam, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    · symm
      apply Finset.sum_eq_zero
      intro i _
      rw [hF _ hs i, zero_mul]
  have hlam : ∀ x ∈ F, ∀ s ∈ S, ∀ q ∈ P J (nb (x * s)).card, lam s q.1 q.2 x = 0 := by
    rintro x hx s hs ⟨j, a⟩ hq
    rcases Finset.mem_filter.mp hq with ⟨hq1, hq2, hq3⟩
    have hj := Finset.mem_range.mp (Finset.mem_product.mp hq1).1
    have h1 := vand1 (nb (x * s)) nu (hnu.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
      (fun r => lam r j a (x * s * r⁻¹)) (2 ^ j) hq3
      (fun b hb => heq (x * s) ⟨⟨j, hj⟩, ⟨a, hq2⟩, ⟨b, hb⟩⟩) s
      (Finset.mem_filter.mpr ⟨hs, by simpa using hx⟩)
    simpa using h1
  have hB : ∀ x ∈ F, ∑ s ∈ S, (P J (nb (x * s)).card).card ≤ (J + 1) * 2 ^ J := by
    intro x hx
    by_contra hlt
    push Not at hlt
    let B : Finset (Σ _ : G, ℕ × ℕ) := S.sigma fun s => P J (nb (x * s)).card
    let Z : Finset ℤ := B.image fun q => z q.1 q.2.1 q.2.2
    have hZ : Z.card = ∑ s ∈ S, (P J (nb (x * s)).card).card := by
      rw [Finset.card_image_of_injOn, Finset.card_sigma]
      rintro ⟨s, j, a⟩ h1 ⟨s', j', a'⟩ h2 h
      have h1' := (Finset.mem_sigma.mp h1).1
      have h2' := (Finset.mem_sigma.mp h2).1
      have h3 : Nat.pair (nu s) (Nat.pair j a) = Nat.pair (nu s') (Nat.pair j' a') :=
        Nat.cast_injective (R := ℤ) h
      rcases Nat.pair_eq_pair.mp h3 with ⟨h4, h5⟩
      rcases Nat.pair_eq_pair.mp h5 with ⟨h6, h7⟩
      have h8 : s = s' := hnu h1' h2' h4
      subst h8 h6 h7
      rfl
    have h0 := vand2 ((J + 1) * 2 ^ J) (fun i => (v i).coeff x) Z (by rw [hZ]; exact hlt) (by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨⟨s, q⟩, hq, rfl⟩
      rcases Finset.mem_sigma.mp hq with ⟨hs, hq'⟩
      exact hlam x hx s hs q hq')
    rcases hF' x hx with ⟨i, hi⟩
    exact hi (congrFun h0 i)
  have hcount : ∑ x ∈ F, ∑ s ∈ S, (P J (nb (x * s)).card).card =
      ∑ y ∈ F * S, (nb y).card * (P J (nb y).card).card := by
    have h1 : ∀ y ∈ F * S, (nb y).card * (P J (nb y).card).card =
        ∑ s ∈ S with y * s⁻¹ ∈ F, (P J (nb y).card).card := by
      intro y _
      rw [Finset.sum_const, smul_eq_mul]
    rw [Finset.sum_congr rfl h1, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij' (fun q _ => ⟨q.1 * q.2, q.2⟩) (fun q _ => ⟨q.1 * q.2⁻¹, q.2⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨x, s⟩ h
      rcases Finset.mem_sigma.mp h with ⟨hx, hs⟩
      exact Finset.mem_sigma.mpr ⟨Finset.mul_mem_mul hx hs,
        Finset.mem_filter.mpr ⟨hs, by simpa using hx⟩⟩
    · rintro ⟨y, s⟩ h
      rcases Finset.mem_sigma.mp h with ⟨_, hs⟩
      rcases Finset.mem_filter.mp hs with ⟨hs1, hs2⟩
      exact Finset.mem_sigma.mpr ⟨hs2, hs1⟩
    · rintro ⟨x, s⟩ _; simp
    · rintro ⟨y, s⟩ _; simp
    · rintro ⟨x, s⟩ _; rfl
  have hup : ∑ x ∈ F, ∑ s ∈ S, (P J (nb (x * s)).card).card ≤ F.card * ((J + 1) * 2 ^ J) := by
    calc _ ≤ ∑ _x ∈ F, (J + 1) * 2 ^ J := Finset.sum_le_sum hB
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]
  have hlo : (F * S).card * 2 ^ J ≤ 2 * ∑ y ∈ F * S, (nb y).card * (P J (nb y).card).card := by
    rw [Finset.mul_sum]
    calc (F * S).card * 2 ^ J = ∑ _y ∈ F * S, 2 ^ J := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro y hy
        apply P_card
        · rcases Finset.mem_mul.mp hy with ⟨x, hx, s, hs, rfl⟩
          exact Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, by simpa using hx⟩⟩
        · exact (Finset.card_le_card (Finset.filter_subset _ _)).trans hS
  have h1 := hexp F hFne
  rw [← hcount] at hlo
  have h2 : (F * S).card * 2 ^ J ≤ (2 * (J + 1) * F.card) * 2 ^ J := by
    calc _ ≤ _ := hlo
      _ ≤ 2 * (F.card * ((J + 1) * 2 ^ J)) := Nat.mul_le_mul_left 2 hup
      _ = _ := by ring
  have h3 := Nat.le_of_mul_le_mul_right h2 (by positivity)
  omega

private lemma growth (n a : ℕ) (hn : 1 ≤ n) :
    ∃ k : ℕ, 2 * (a * k + 1) * n ^ k < (n + 1) ^ k := by
  have hr : (1 : ℝ) < ((n : ℝ) + 1) / n := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    rw [lt_div_iff₀ this]; linarith
  have h := tendsto_pow_const_div_const_pow_of_one_lt 1 hr
  have h2 := (h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * (a + 1)) by positivity))).and
    (Filter.eventually_ge_atTop 1)
  rcases h2.exists with ⟨k, hk, hk1⟩
  refine ⟨k, ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [pow_one, div_pow, div_div_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity),
    one_mul] at hk
  have h3 : (2 * ((a : ℝ) * k + 1)) * n ^ k ≤ k * n ^ k * (2 * (a + 1)) := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have h4 : (2 * ((a : ℝ) * k + 1)) ≤ k * (2 * (a + 1)) := by nlinarith
    calc _ ≤ (k * (2 * ((a : ℝ) + 1))) * n ^ k := by gcongr
      _ = _ := by ring
  exact_mod_cast lt_of_le_of_lt h3 hk

open scoped Pointwise in
private lemma folner (h : Q G (MonoidAlgebra ℤ G)) [DecidableEq G] (S : Finset G) (n : ℕ) :
    ∃ F : Finset G, F.Nonempty ∧ n * (F * S).card ≤ (n + 1) * F.card := by
  by_contra hcon
  push Not at hcon
  have hn : 1 ≤ n := by
    by_contra h0
    have h1 := hcon {1} (Finset.singleton_nonempty 1)
    have : n = 0 := by omega
    subst this
    simp at h1
  have hSne : S.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    have h1 := hcon {1} (Finset.singleton_nonempty 1)
    rw [h0] at h1
    simp at h1
  have hpow : ∀ (k : ℕ) (F : Finset G), F.Nonempty →
      (n + 1) ^ k * F.card ≤ n ^ k * (F * S ^ k).card := by
    intro k
    induction k with
    | zero => intro F _; simp
    | succ k ih =>
      intro F hF
      have h1 := ih (F * S) (hF.mul hSne)
      have h2 := (hcon F hF).le
      calc (n + 1) ^ (k + 1) * F.card = (n + 1) ^ k * ((n + 1) * F.card) := by ring
        _ ≤ (n + 1) ^ k * (n * (F * S).card) := Nat.mul_le_mul_left _ h2
        _ = n * ((n + 1) ^ k * (F * S).card) := by ring
        _ ≤ n * (n ^ k * (F * S * S ^ k).card) := Nat.mul_le_mul_left _ h1
        _ = n ^ (k + 1) * (F * S ^ (k + 1)).card := by
          rw [mul_assoc F, ← pow_succ']; ring
  obtain ⟨k, hk⟩ := growth n S.card hn
  have hcard : (S ^ k).card ≤ 2 ^ (S.card * k) := by
    calc (S ^ k).card ≤ S.card ^ k := Finset.card_pow_le
      _ ≤ (2 ^ S.card) ^ k := Nat.pow_le_pow_left Nat.lt_two_pow_self.le k
      _ = _ := by rw [← pow_mul]
  obtain ⟨T, hT⟩ := exists_inj (S ^ k) (S.card * k) hcard (by
    intro F hF
    have h1 := hpow k F hF
    have h2 : 0 < n ^ k := by positivity
    have h3 : n ^ k * (2 * (S.card * k + 1) * F.card) < n ^ k * (F * S ^ k).card := by
      refine lt_of_lt_of_le ?_ h1
      calc _ = (2 * (S.card * k + 1) * n ^ k) * F.card := by ring
        _ < _ := Nat.mul_lt_mul_of_pos_right hk hF.card_pos
    exact Nat.lt_of_mul_lt_mul_left h3)
  let d := (S.card * k + 1) * 2 ^ (S.card * k)
  let e : Fin d ≃ Tau (S.card * k) := (Fintype.equivFinOfCardEq (Tau_card _)).symm
  let A : (Tau (S.card * k) → MonoidAlgebra ℤ G) →ₗ[MonoidAlgebra ℤ G]
      (Fin d → MonoidAlgebra ℤ G) := LinearMap.funLeft _ _ e
  have hA : Function.Injective A := LinearMap.funLeft_injective_of_surjective _ _ _ e.surjective
  let C : ((Fin d → MonoidAlgebra ℤ G) × MonoidAlgebra ℤ G) →ₗ[MonoidAlgebra ℤ G]
      (Fin (d + 1) → MonoidAlgebra ℤ G) :=
    LinearMap.pi (Fin.cases (LinearMap.snd _ _ _)
      (fun i => (LinearMap.proj i).comp (LinearMap.fst _ _ _)))
  have hC : Function.Injective C := by
    intro p q hpq
    refine Prod.ext ?_ ?_
    · funext i; exact congrFun hpq i.succ
    · exact congrFun hpq 0
  exact not_Q (A.comp (T.comp C)) (hA.comp (hT.comp hC)) (Q_fin h d)

end OMA.P_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1

open scoped Pointwise in
theorem OMA.solution : OMA.R_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro G _ h S n
  classical
  obtain ⟨F, hF, hc⟩ := OMA.P_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1.folner (OMA.P_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1.Q_ring h) S n
  refine ⟨F, hF, fun E hE => le_trans (Nat.mul_le_mul_left n (Finset.card_le_card ?_)) hc⟩
  intro e he
  rcases hE e he with ⟨x, hx, s, hs, rfl⟩
  exact Finset.mul_mem_mul hx hs
