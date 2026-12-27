import OMAStatements.S_how_many_ordered_quadruples_are_needed_to_cover_every_rankin_p_0034

namespace OMA.QuadrupleCover

open Equiv

variable {n : ℕ}

private abbrev Quad (n : ℕ) := Fin 4 ↪ Fin n
private abbrev Rank (n : ℕ) := Perm (Fin n)

/-- 打乱已排好序的四个顶点后，仍能从新排名唯一恢复原排名和打乱所用的排列。 -/
private lemma recover (e : Quad n) {r s : Rank n} {σ τ : Perm (Fin 4)}
    (hr : StrictMono (r ∘ e)) (hs : StrictMono (s ∘ e))
    (h : r * σ.viaFintypeEmbedding e = s * τ.viaFintypeEmbedding e) :
    r = s ∧ σ = τ := by
  have heq : (r ∘ e) ∘ σ = (s ∘ e) ∘ τ := by
    funext i
    have hi := DFunLike.congr_fun h (e i)
    simpa only [Perm.mul_apply, Perm.viaFintypeEmbedding_apply_image,
      Function.comp_apply] using hi
  have hsorted : r ∘ e = s ∘ e := by
    apply (hr.range_inj hs).mp
    rw [← σ.surjective.range_comp (r ∘ e), heq, τ.surjective.range_comp]
  have he : σ = τ := by
    rw [hsorted] at heq
    exact Equiv.ext fun i => hs.injective (congrFun heq i)
  subst τ
  exact ⟨mul_right_cancel h, rfl⟩

/-- 统计「排名和一个递增四元组」的配对。每个配对给出 4! 个不同编码。 -/
private lemma counting (E : Finset (Quad n))
    (cover : ∀ r : Rank n, ∃ e ∈ E, StrictMono (r ∘ e))
    (small : E.card ≤ 24) :
    ∀ (r : Rank n) (e f : Quad n), e ∈ E → f ∈ E →
      StrictMono (r ∘ e) → StrictMono (r ∘ f) → e = f := by
  classical
  let A := {p : (↥E × Rank n) // StrictMono (p.2 ∘ p.1.val)}
  let forget : A → Rank n := fun p => p.val.2
  have onto : Function.Surjective forget := by
    intro r
    obtain ⟨e, he, hr⟩ := cover r
    exact ⟨⟨(⟨e, he⟩, r), hr⟩, rfl⟩
  let encode : A × Perm (Fin 4) → ↥E × Rank n := fun p =>
    (p.1.val.1, p.1.val.2 * p.2.viaFintypeEmbedding p.1.val.1.val)
  have hinj : Function.Injective encode := by
    rintro ⟨⟨⟨e, r⟩, hr⟩, σ⟩ ⟨⟨⟨f, s⟩, hs⟩, τ⟩ h
    change (e, r * σ.viaFintypeEmbedding e.val) = (f, s * τ.viaFintypeEmbedding f.val) at h
    obtain ⟨rfl, he⟩ := Prod.mk.inj h
    obtain ⟨rfl, rfl⟩ := recover _ hr hs he
    rfl
  have bound := Fintype.card_le_of_injective encode hinj
  have four : Fintype.card (Perm (Fin 4)) = 24 := by
    rw [Fintype.card_perm, Fintype.card_fin]
    rfl
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, four] at bound
  have unique : Function.Injective forget := by
    by_contra h
    have hlt := Fintype.card_lt_of_surjective_not_injective forget onto h
    have hle := Nat.mul_le_mul_right (Fintype.card (Rank n)) small
    rw [Nat.mul_comm 24] at hle
    omega
  intro r e f he hf hr hs
  have heq : (⟨(⟨e, he⟩, r), hr⟩ : A) = ⟨(⟨f, hf⟩, r), hs⟩ := unique rfl
  exact congrArg (fun t : A => t.val.1.val) heq

/-- 相邻名次互换后，只有同时含有这两个顶点的四元组才会改变递增性。 -/
private lemma affected (r : Rank n) (x y : Fin n) (e : Quad n)
    (hxy : (r x).val + 1 = (r y).val)
    (h : ¬ (StrictMono (r ∘ e) ↔ StrictMono ((r * swap x y) ∘ e))) :
    x ∈ Set.range e ∧ y ∈ Set.range e := by
  by_contra hmiss
  apply h
  have cmp (i j : Fin 4) :
      (r ∘ e) i < (r ∘ e) j ↔ ((r * swap x y) ∘ e) i < ((r * swap x y) ∘ e) j := by
    have h₁ : ¬ (r (e i) = r x ∧ r (e j) = r y) :=
      fun he => hmiss ⟨⟨i, r.injective he.1⟩, ⟨j, r.injective he.2⟩⟩
    have h₂ : ¬ (r (e i) = r y ∧ r (e j) = r x) :=
      fun he => hmiss ⟨⟨j, r.injective he.2⟩, ⟨i, r.injective he.1⟩⟩
    simp only [Function.comp_apply, Equiv.mul_swap_eq_swap_mul, Perm.mul_apply,
      Equiv.swap_apply_def]
    split_ifs <;> omega
  exact ⟨fun hm _ _ hij => (cmp _ _).mp (hm hij),
    fun hm _ _ hij => (cmp _ _).mpr (hm hij)⟩

/-- 一个四元组的四个顶点悉数出现在另一个四元组中，则二者的底集相同。 -/
private lemma same_range (q e : Quad n)
    (h₀₁ : q 0 ∈ Set.range e ∧ q 1 ∈ Set.range e)
    (h₂₃ : q 2 ∈ Set.range e ∧ q 3 ∈ Set.range e) :
    Set.range q = Set.range e := by
  refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.finite_range e)
  · rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact h₀₁.1
    · exact h₀₁.2
    · exact h₂₃.1
    · exact h₂₃.2
  · rw [Set.ncard_range_of_injective e.injective, Set.ncard_range_of_injective q.injective]

/-- 取一个四元组排在最前面，分别交换前两位和后两位。
若每个排名只被覆盖一次，两次单独交换产生的见证都必须覆盖同时交换后的排名。 -/
private lemma no_unique_cover (E : Finset (Quad n))
    (simple : Set.InjOn (fun e : Quad n => Set.range e) (↑E))
    (cover : ∀ r : Rank n, ∃ e ∈ E, StrictMono (r ∘ e))
    (unique : ∀ (r : Rank n) (e f : Quad n), e ∈ E → f ∈ E →
      StrictMono (r ∘ e) → StrictMono (r ∘ f) → e = f) : False := by
  choose W hW hs using cover
  have change (r : Rank n) (x y : Fin n) (hxy : (r x).val + 1 = (r y).val)
      (hd : W r ≠ W (r * swap x y)) :
      (x ∈ Set.range (W r) ∧ y ∈ Set.range (W r)) ∧
      (x ∈ Set.range (W (r * swap x y)) ∧ y ∈ Set.range (W (r * swap x y))) := by
    constructor
    · apply affected r x y _ hxy
      intro he
      exact hd (unique _ _ _ (hW _) (hW _) (he.mp (hs r)) (hs _))
    · apply affected r x y _ hxy
      intro he
      exact hd (unique _ _ _ (hW _) (hW _) (hs _) (he.mpr (hs _)))
  let q := W 1
  have hn : 4 ≤ n := by
    simpa using Fintype.card_le_of_embedding q
  obtain ⟨r, hr⟩ := Perm.exists_extending_pair q (Fin.castLE hn) q.injective
    (Fin.strictMono_castLE hn).injective
  have hq : StrictMono (r ∘ q) := by
    have he : r ∘ q = Fin.castLE hn := funext hr
    rw [he]
    exact Fin.strictMono_castLE hn
  have hbase : W r = q := unique r _ _ (hW _) (hW 1) (hs _) hq
  let a := swap (q 0) (q 1)
  let b := swap (q 2) (q 3)
  have hab : a * b = b * a := by
    apply (Perm.disjoint_swap_swap _).commute.eq
    simp [q.injective.eq_iff]
  have adjA : (r (q 0)).val + 1 = (r (q 1)).val := by rw [hr, hr]; rfl
  have adjB : (r (q 2)).val + 1 = (r (q 3)).val := by rw [hr, hr]; rfl
  have diffA : q ≠ W (r * a) := by
    intro he
    have hh := hs (r * a)
    rw [← he] at hh
    have hlt := hh (show (0 : Fin 4) < 1 by decide)
    simp only [Function.comp_apply, a, Perm.mul_apply, swap_apply_left, swap_apply_right] at hlt
    omega
  have diffB : q ≠ W (r * b) := by
    intro he
    have hh := hs (r * b)
    rw [← he] at hh
    have hlt := hh (show (2 : Fin 4) < 3 by decide)
    simp only [Function.comp_apply, b, Perm.mul_apply, swap_apply_left, swap_apply_right] at hlt
    omega
  have pairA := (change r _ _ adjA (by rw [hbase]; exact diffA)).2
  have pairB := (change r _ _ adjB (by rw [hbase]; exact diffB)).2
  have keepA : W (r * a) = W (r * a * b) := by
    by_contra hd
    have adj : ((r * a) (q 2)).val + 1 = ((r * a) (q 3)).val := by
      simpa [a, swap_apply_def, q.injective.eq_iff] using adjB
    have both := (change (r * a) _ _ adj hd).1
    exact diffA (simple (hW 1) (hW _) (same_range q _ pairA both))
  have keepB : W (r * b) = W (r * b * a) := by
    by_contra hd
    have adj : ((r * b) (q 0)).val + 1 = ((r * b) (q 1)).val := by
      simpa [b, swap_apply_def, q.injective.eq_iff] using adjA
    have both := (change (r * b) _ _ adj hd).1
    exact diffB (simple (hW 1) (hW _) (same_range q _ both pairB))
  have same : W (r * a) = W (r * b) := by
    rw [keepA, keepB, mul_assoc, hab, ← mul_assoc]
  apply diffA
  apply simple (hW 1) (hW (r * a))
  apply same_range q _ pairA
  rw [same]
  exact pairB

end OMA.QuadrupleCover

open OMA.QuadrupleCover in
theorem OMA.solution : type_of% @OMA.S_how_many_ordered_quadruples_are_needed_to_cover_every_rankin_p_0034.main := by
  intro n E simple cover
  by_contra! h
  exact no_unique_cover E simple cover (counting E cover (by omega))
