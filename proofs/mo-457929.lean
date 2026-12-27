import OMAStatements.S_mo_457929

open Finset DihedralGroup RegularWreathProduct Multiplicative Filter Subgroup
open scoped Pointwise Classical
namespace TorsionBalls

private abbrev D := DihedralGroup 0
private abbrev L := ZMod 5
private abbrev W := RegularWreathProduct (Multiplicative L) D
private def lamp (i : L) : W := ⟨fun x => if x = 1 then ofAdd i else 1, r 1⟩
private def rho : W := inl (sr 0)

private noncomputable def gens : Finset W := insert rho (univ.image lamp)
private abbrev H := closure (gens : Set W)
private noncomputable def u (i : L) : H := ⟨lamp i, subset_closure (by simp [gens])⟩
private noncomputable def R : H := ⟨rho, subset_closure (by simp [gens])⟩
private lemma RR : R * R = 1 := Subtype.ext (by change rho * rho = 1; simp [rho, ← map_mul])

private lemma reflTorsion {x : H} {j : ZMod 0} (h : x.val.right = sr j) : IsOfFinOrder x := by
  have hr : (x.val ^ 2).right = 1 := by simp [pow_two, h]
  have hp (n : ℕ) : (x.val ^ 2) ^ n = ⟨(x.val ^ 2).left ^ n, 1⟩ := by
    induction n with
    | zero => ext <;> simp
    | succ n ih =>
      rw [pow_succ, ih]
      exact RegularWreathProduct.ext (funext fun y => by simp [pow_succ]) (by simp [hr])
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨10, by decide, Subtype.ext ?_⟩
  change x.val ^ 10 = 1
  rw [show 10 = 2 * 5 by rfl, pow_mul, hp]
  exact RegularWreathProduct.ext (funext fun y => by simpa [L] using pow_card_eq_one (x := (x.val ^ 2).left y)) rfl

private noncomputable def K : Finset H := {1, R}
private noncomputable def U : Finset H := insert 1 (univ.image u ∪ (univ.image u)⁻¹)
private noncomputable def A : Finset H := K * U * K

private lemma memA {x : H} (hx : x ∈ U) : x ∈ A := by
  have h1 : (1 : H) ∈ K := by simp [K]
  simpa [A] using mul_mem_mul (mul_mem_mul h1 hx) h1
private lemma oneA : (1 : H) ∈ A := memA (by simp [U])
private lemma uA (i : L) : u i ∈ A := memA (by simp [U])

private lemma stableR {x : H} (hx : x ∈ A) : x * R ∈ A := by
  obtain ⟨b, hb, k, hk, rfl⟩ := Finset.mem_mul.mp hx
  refine mul_assoc b k R ▸ mul_mem_mul hb ?_
  simp only [K, mem_insert, mem_singleton] at hk ⊢
  rcases hk with rfl | rfl <;> simp [RR]

private lemma symmetricA : A⁻¹ = A := by
  have hk : K⁻¹ = K := by ext; simp [K, inv_eq_of_mul_eq_one_right RR]
  have hu : U⁻¹ = U := by ext; simp [U, or_comm]
  simp [A, mul_inv_rev, hk, hu, mul_assoc]

private lemma closureA : closure (A : Set H) = ⊤ :=
  top_unique fun ⟨x, hx⟩ _ => by
    have hle : H ≤ (closure (A : Set H)).map H.subtype :=
      (closure_le _).mpr fun _ hy => by
        rcases mem_insert.mp hy with rfl | hy
        · exact ⟨R, subset_closure (by simpa using stableR oneA), rfl⟩
        · obtain ⟨i, _, rfl⟩ := mem_image.mp hy
          exact ⟨u i, subset_closure (uA i), rfl⟩
    obtain ⟨y, hy, he⟩ := hle hx
    exact (Subtype.ext he : y = ⟨x, hx⟩) ▸ hy

private noncomputable def word : (n : ℕ) → (Fin n → L) → H
  | 0, _ => 1
  | n + 1, f => word n (fun i => f i.castSucc) * u (f (Fin.last n))

private lemma word_spec (n : ℕ) (f : Fin n → L) :
    (word n f).val.right = r (n : ZMod 0) ∧
    ∀ j : ℕ, (word n f).val.left (r (j : ZMod 0)) = if h : j < n then ofAdd (f ⟨j, h⟩) else 1 := by
  induction n with
  | zero => exact ⟨rfl, fun _ => by simp [word]⟩
  | succ n ih =>
    obtain ⟨hr, hl⟩ := ih (fun i => f i.castSucc)
    refine ⟨(congrArg (· * r 1) hr).trans (r_mul_r _ _), fun j => ?_⟩
    change (word n _).val.left _ * (if (word n _).val.right⁻¹ * r _ = 1 then _ else 1) = _
    simp only [hr, hl, inv_r, r_mul_r, one_def, r.injEq]
    by_cases he : j = n
    · subst he; simp [Fin.last]
    · simp [show -(n : ZMod 0) + j ≠ 0 by change -(n : ℤ) + j ≠ 0; omega, show j < n + 1 ↔ j < n by omega]

private lemma growth (n : ℕ) : 5 ^ n ≤ (A ^ n).card := by
  have hm : ∀ k (f : Fin k → L), word k f ∈ A ^ k := fun k => by
    induction k with
    | zero => intro _; simp [word]
    | succ k ih => intro _; exact pow_succ A k ▸ mul_mem_mul (ih _) (uA _)
  simpa [L] using card_le_card_of_injOn (s := (univ : Finset (Fin n → L))) (t := A ^ n) (word n)
    (fun f _ => hm n f) fun f _ g _ h => funext fun i =>
      ofAdd.injective (by simpa [(word_spec n f).2, (word_spec n g).2, i.isLt] using congrArg (fun w : H => w.val.left (r (i.val : ZMod 0))) h)

private lemma half (n : ℕ) : (A ^ (n + 1)).card ≤ 2 * ((A ^ (n + 1)).filter IsOfFinOrder).card := by
  let F := (A ^ (n + 1)).filter IsOfFinOrder
  have hsub : A ^ (n + 1) ⊆ F ∪ F.image (· * R) := fun x hx => by
    cases he : x.val.right with
    | sr j => exact mem_union_left _ (mem_filter.mpr ⟨hx, reflTorsion he⟩)
    | r j =>
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp (pow_succ A n ▸ hx)
      exact mem_union_right _ (mem_image.mpr ⟨a * b * R,
        mem_filter.mpr ⟨pow_succ A n ▸ mul_assoc a b R ▸ mul_mem_mul ha (stableR hb),
          reflTorsion (show (a * b * R).val.right = sr (-j) by rw [show (a * b * R).val.right = (a * b).val.right * sr 0 from rfl, he]; simp)⟩,
        by rw [mul_assoc, RR, mul_one]⟩)
  exact ((card_le_card hsub).trans (card_union_le _ _)).trans
    (two_mul F.card ▸ Nat.add_le_add_left card_image_le _)

private abbrev Z := Multiplicative ℤ
private abbrev G := H × Z
private def step : Z := ofAdd 1
private noncomputable def E : Finset Z := {1, step, step⁻¹}
private noncomputable def vert : Finset G := {(1, step), (1, step⁻¹)}
private noncomputable def hor (a : Finset H) : Finset G := a ×ˢ {1}
private noncomputable def S : Finset G := hor A ∪ vert
private noncomputable def T : Finset G := A ×ˢ E

private lemma oneE : (1 : Z) ∈ E := by simp [E]
private lemma oneS : (1 : G) ∈ S := mem_union_left _ (mem_product.mpr ⟨oneA, mem_singleton_self _⟩)

private lemma symS : S⁻¹ = S := by
  have h1 : (hor A)⁻¹ = hor A := by simp only [hor, inv_product, symmetricA, inv_singleton, inv_one]
  have h2 : vert⁻¹ = vert := by ext ⟨_, _⟩; simp [vert, or_comm]
  ext; simp only [S, Finset.mem_inv', mem_union]; simp only [← Finset.mem_inv', h1, h2]

private lemma subST : S ⊆ T := by
  rintro ⟨_, _⟩ hx
  simp only [S, hor, vert, T, E, mem_union, mem_product, mem_insert, mem_singleton, Prod.mk.injEq] at hx ⊢
  rcases hx with ⟨_, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> simp [*, oneA]

private lemma closureS : closure (S : Set G) = ⊤ := by
  let C := closure (S : Set G)
  have hhor : closure (A : Set H) ≤ C.comap (MonoidHom.inl H Z) :=
    (closure_le _).mpr fun _ hx =>
      subset_closure (mem_union_left _ (mem_product.mpr ⟨hx, mem_singleton_self _⟩))
  refine top_unique fun ⟨h, z⟩ _ => ?_
  have hh : (h, (1 : Z)) ∈ C := hhor (closureA.symm ▸ Subgroup.mem_top h)
  have hz : ((1 : H), z) ∈ C := by
    simpa [show ((1 : H), step) ^ z.toAdd = (1, z) by ext <;> simp [step, ← ofAdd_zsmul]] using
      C.zpow_mem (subset_closure (show ((1 : H), step) ∈ S from mem_union_right _ (by simp [vert]))) z.toAdd
  simpa using C.mul_mem hh hz

private lemma hor_pow (n : ℕ) : hor (A ^ n) ⊆ S ^ n := by
  simpa only [hor, product_pow, singleton_pow, one_pow] using
    pow_subset_pow_left (n := n) (show hor A ⊆ S from subset_union_left)

private lemma Scover (n : ℕ) : S ^ (n + 1) ⊆ hor (A ^ (n + 1)) ∪ S ^ n * vert := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    intro _ hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_mul.mp (pow_succ S (n + 1) ▸ hx)
    rcases mem_union.mp hz with hzh | hzv
    · rcases mem_union.mp (ih hy) with hyh | hyv
      · obtain ⟨hyA, hy1⟩ := mem_product.mp hyh
        obtain ⟨hzA, hz1⟩ := mem_product.mp hzh
        exact mem_union_left _ (mem_product.mpr ⟨pow_succ A (n + 1) ▸ mul_mem_mul hyA hzA, by simp_all⟩)
      · obtain ⟨t, ht, v, hv, rfl⟩ := Finset.mem_mul.mp hyv
        have hc : v * z = z * v := by
          ext <;> simp [(by rcases mem_insert.mp hv with rfl | hv <;> simp_all [vert] : v.1 = 1), mul_comm]
        exact mem_union_right _ (mul_assoc t v z ▸ hc ▸ mul_assoc t z v ▸ mul_mem_mul (pow_succ S n ▸ mul_mem_mul ht hz) hv)
    · exact mem_union_right _ (mul_mem_mul hy hzv)

private lemma jumps (p : ℕ → ℕ) (hg : ∀ n, 5 ^ n ≤ p n) : ∃ᶠ n in atTop, 4 * p n ≤ p (n + 1) := by
  by_contra h
  obtain ⟨N, hN⟩ := eventually_atTop.mp (not_frequently.mp h)
  have hp (m : ℕ) : p (N + m) ≤ 4 ^ m * p N := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_assoc]
      exact (Nat.le_of_lt (lt_of_not_ge (hN (N + m) (by omega)))).trans (Nat.mul_le_mul_left 4 ih)
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (p N : ℝ) (by norm_num : (1 : ℝ) < 5 / 4)
  rw [div_pow, lt_div_iff₀ (by positivity)] at hm
  linarith [show (5 : ℝ) ^ m ≤ 4 ^ m * p N by
    exact_mod_cast (Nat.pow_le_pow_right (by decide) (Nat.le_add_left m N)).trans ((hg _).trans (hp m))]

private lemma ballPow {X : Type*} [Group X] [inst : DecidableEq X] (B : Finset X) (hi : B⁻¹ = B) (hb : 1 ∈ B) (n : ℕ) :
    OMA.S_mo_457929.wordBall B n = B ^ n := by
  unfold OMA.S_mo_457929.wordBall
  rw [Subsingleton.elim (fun a b : X => Classical.propDecidable (a = b)) inst]
  simp only [hi, union_self, insert_eq_of_mem hb]

private lemma cmpS : (1 / 4 : ℝ) ≤ OMA.S_mo_457929.upperTorsionDensity S := by
  unfold OMA.S_mo_457929.upperTorsionDensity
  simp_rw [ballPow S symS oneS]
  rw [← limsup_nat_add _ 1]
  refine le_limsup_of_frequently_le ?_ ⟨1, eventually_map.mpr (Eventually.of_forall fun n =>
    div_le_one_of_le₀ (Nat.cast_le.mpr (card_filter_le _ _)) (Nat.cast_nonneg _))⟩
  refine (jumps (fun n => (S ^ n).card) fun n => (growth n).trans (by simpa [hor] using card_le_card (hor_pow n))).mono fun n hj => ?_
  have hf : ((A ^ (n + 1)).filter IsOfFinOrder).card ≤ ((S ^ (n + 1)).filter IsOfFinOrder).card :=
    card_le_card_of_injOn (·, 1)
      (fun _ hx => let ⟨hm, ht⟩ := mem_filter.mp hx; mem_filter.mpr ⟨hor_pow _ (mem_product.mpr ⟨hm, mem_singleton_self _⟩), ht.prod_mk IsOfFinOrder.one⟩)
      (fun _ _ _ _ h => (Prod.mk.inj h).1)
  have h1 := (card_le_card (Scover n)).trans (card_union_le _ _)
  have h2 := (card_mul_le (s := S ^ n) (t := vert)).trans (Nat.mul_le_mul_left _ (card_le_two : vert.card ≤ 2))
  simp only [hor, card_product, card_singleton, mul_one] at h1
  have hfin : (S ^ (n + 1)).card ≤ 4 * ((S ^ (n + 1)).filter IsOfFinOrder).card := by
    have := half n; omega
  rw [le_div_iff₀ (Nat.cast_pos.mpr (card_pos.mpr ⟨1, one_mem_pow oneS⟩))]
  linarith [show ((S ^ (n + 1)).card : ℝ) ≤ 4 * ((S ^ (n + 1)).filter IsOfFinOrder).card by exact_mod_cast hfin]

private lemma cmpT : OMA.S_mo_457929.upperTorsionDensity T = 0 := by
  have symT : T⁻¹ = T := by
    have : E⁻¹ = E := by ext; simp [E, or_comm, or_assoc]
    simp [T, inv_product, symmetricA, this]
  unfold OMA.S_mo_457929.upperTorsionDensity
  simp_rw [ballPow T symT (mem_product.mpr ⟨oneA, oneE⟩), T, product_pow]
  refine Tendsto.limsup_eq (squeeze_zero (fun _ => by positivity) (fun n => ?_) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  have hf := card_le_card_of_injOn Prod.fst
    (s := ((A ^ n) ×ˢ (E ^ n)).filter IsOfFinOrder) (t := A ^ n)
    (fun _ h => (mem_product.mp (mem_filter.mp h).1).1)
    fun _ hx _ hy h => Prod.ext h ((IsOfFinOrder.prod_iff.mp (mem_filter.mp hx).2).2.eq_one'.trans
      (IsOfFinOrder.prod_iff.mp (mem_filter.mp hy).2).2.eq_one'.symm)
  have hv : n + 1 ≤ (E ^ n).card := by
    simpa using card_le_card_of_injOn (s := range (n + 1)) (t := E ^ n) (step ^ ·)
      (fun _ hi => pow_subset_pow_right oneE (Nat.lt_succ_iff.mp (mem_range.mp hi)) (pow_mem_pow (by simp [E])))
      fun a _ b _ h => Nat.cast_inj.mp (ofAdd.injective (by simpa [step, ← ofAdd_nsmul] using h) : (a : ℤ) = b)
  rw [card_product, Nat.cast_mul, div_le_div_iff₀ (by exact_mod_cast Nat.mul_pos (card_pos.mpr ⟨1, one_mem_pow oneA⟩) (by omega)) (by positivity), one_mul]
  exact_mod_cast Nat.mul_le_mul hf hv

end TorsionBalls

open TorsionBalls in
theorem OMA.solution : type_of% @OMA.S_mo_457929.main := by
  intro h
  have hpos := cmpS
  rw [h G S T closureS (top_unique (closureS ▸ closure_mono subST)), cmpT] at hpos
  norm_num at hpos