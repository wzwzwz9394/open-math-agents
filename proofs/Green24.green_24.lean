import FormalConjectures.GreensOpenProblems.«24»

/-!
用整数矩阵给出有限公式。以单位矩阵的行作为 n 个标号，每次选一个三元组，
沿它的关系向量作一次无除法消元。每个有效步骤至少消去一个非零列，
故只需 n 轮。只保留行互异的矩阵。每个矩阵贡献从 0 到其零关系数减 1
的下标，答案是这些下标的并集大小。每轮每个矩阵至多产生 n³ 个新矩阵。

给定任一整数配置，沿其满足的关系消元，相应的整数赋值仅相差非零倍数。
反过来，避开有限个行差所定义的超平面，就可以将各行映到互异整数，
同时保留全部零关系。
-/

namespace AffineRows

open Finset

variable {n : ℕ}

abbrev Row (n : ℕ) := Fin n → ℤ
abbrev Triple (n : ℕ) := Fin n × Fin n × Fin n

def start (n : ℕ) (i : Fin n) : Row n := fun j => if i = j then 1 else 0

def rel {G : Type} [AddCommGroup G] (v : Fin n → G) (t : Triple n) : G :=
  v t.1 + (3 : ℤ) • (v t.2.1 - v t.1) - v t.2.2

def zeros {G : Type} [AddCommGroup G] [DecidableEq G] (v : Fin n → G) : Finset (Triple n) :=
  univ.filter fun t => t.1 ≠ t.2.1 ∧ rel v t = 0

def cols (d : Row n) := univ.filter fun p => d p ≠ 0

def cut (v : Fin n → Row n) (t : Triple n) : Fin n → Row n :=
  let d := rel v t
  if h : (cols d).Nonempty then
    let p := (cols d).min' h
    fun i => d p • v i - v i p • d
  else v

def distinct (v : Fin n → Row n) : Bool :=
  decide (∀ i j, v i = v j → i = j)

def matrices (n : ℕ) : ℕ → Finset (Fin n → Row n)
  | 0 => {start n}
  | k + 1 =>
    let S := matrices n k
    S ∪ S.biUnion fun v => ((univ : Finset (Triple n)).image (cut v)).filter fun u => distinct u = true

def levels (n : ℕ) : Finset ℕ :=
  (matrices n n).biUnion fun v => range (zeros v).card

lemma mem_zeros {G : Type} [AddCommGroup G] [DecidableEq G] {v : Fin n → G} {t : Triple n} :
    t ∈ zeros v ↔ t.1 ≠ t.2.1 ∧ rel v t = 0 := by
  simp [zeros]

lemma map_rel {G H : Type} [AddCommGroup G] [AddCommGroup H] (w : G →+ H)
    (v : Fin n → G) (t : Triple n) : w (rel v t) = rel (w ∘ v) t := by
  simp only [rel, Function.comp_apply, map_add, map_sub, map_zsmul]

lemma start_inj : Function.Injective (start n) := by
  intro i j h
  by_contra hij
  have he := congrFun h j
  simp [start, hij] at he

lemma all_inj {k : ℕ} {v : Fin n → Row n} (hv : v ∈ matrices n k) :
    Function.Injective v := by
  induction k with
  | zero =>
    rw [matrices, mem_singleton] at hv
    exact hv.symm ▸ start_inj
  | succ k ih =>
    rw [matrices, mem_union] at hv
    rcases hv with h | h
    · exact ih h
    obtain ⟨u, _, hu⟩ := mem_biUnion.mp h
    have hd := (mem_filter.mp hu).2
    simpa [distinct, Function.Injective] using hd

lemma matrices_mono (n : ℕ) : Monotone (matrices n) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [matrices]
  exact subset_union_left

def active (v : Fin n → Row n) := univ.filter fun p => ∃ i, v i p ≠ 0

lemma col_active {v : Fin n → Row n} {t : Triple n} {p : Fin n} (hp : rel v t p ≠ 0) :
    p ∈ active v := by
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  by_contra! h
  exact hp (by simp [rel, h])

lemma pivot_exists {d : Row n} (hd : d ≠ 0) : (cols d).Nonempty := by
  obtain ⟨p, hp⟩ := Function.ne_iff.mp hd
  exact ⟨p, mem_filter.mpr ⟨mem_univ _, hp⟩⟩

lemma drops {v : Fin n → Row n} {t : Triple n} (ht : rel v t ≠ 0) :
    (active (cut v t)).card < (active v).card := by
  have he := pivot_exists ht
  let p := (cols (rel v t)).min' he
  have hp : rel v t p ≠ 0 := (mem_filter.mp (min'_mem _ he)).2
  apply card_lt_card
  constructor
  · intro q hq
    obtain ⟨i, hi⟩ := (mem_filter.mp hq).2
    by_contra h
    have hq' : rel v t q = 0 := by_contra fun hn => h (col_active hn)
    have hi' : v i q = 0 := by_contra fun hn => h (mem_filter.mpr ⟨mem_univ _, i, hn⟩)
    exact hi (by simp [cut, he, hq', hi'])
  · intro h
    obtain ⟨i, hi⟩ := (mem_filter.mp (h (col_active hp))).2
    apply hi
    simp only [cut, dif_pos he, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact sub_eq_zero.mpr (mul_comm _ _)

lemma scaled {v : Fin n → Row n} {t : Triple n} (ht : rel v t ≠ 0)
    (w : Row n →+ ℤ) (hw : rel (w ∘ v) t = 0) :
    ∃ a : ℤ, a ≠ 0 ∧ ∀ i, w (cut v t i) = a * w (v i) := by
  have he := pivot_exists ht
  let p := (cols (rel v t)).min' he
  refine ⟨rel v t p, (mem_filter.mp (min'_mem _ he)).2, fun i => ?_⟩
  simp only [cut, dif_pos he, map_sub, map_zsmul, map_rel, hw, smul_zero, sub_zero]
  rfl

lemma add_matrix {k : ℕ} {v : Fin n → Row n} (hv : v ∈ matrices n k)
    (t : Triple n) (hi : Function.Injective (cut v t)) :
    cut v t ∈ matrices n (k+1) := by
  rw [matrices, mem_union]
  refine Or.inr (mem_biUnion.mpr ⟨v, hv, mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ t), ?_⟩⟩)
  exact decide_eq_true fun _ _ h => hi h

/-- 缺失的关系可用作下一次消元。整数赋值只会乘以一个公用非零因子。 -/
lemma extend (k : ℕ) {s : ℕ} {v : Fin n → Row n} (hv : v ∈ matrices n s)
    (hk : (active v).card ≤ k) (w : Row n →+ ℤ) (hi : Function.Injective (w ∘ v)) :
    ∃ u ∈ matrices n (s+k), zeros (w ∘ v) ⊆ zeros u := by
  induction k generalizing s v with
  | zero =>
    refine ⟨v, hv, ?_⟩
    intro t ht
    refine mem_zeros.mpr ⟨(mem_zeros.mp ht).1, ?_⟩
    by_contra h
    have := drops h
    omega
  | succ k ih =>
    by_cases h : zeros (w ∘ v) ⊆ zeros v
    · exact ⟨v, matrices_mono n (Nat.le_add_right _ _) hv, h⟩
    obtain ⟨t, ht, hmiss⟩ := Finset.not_subset.mp h
    obtain ⟨hne, heq⟩ := mem_zeros.mp ht
    have hd : rel v t ≠ 0 := fun h0 => hmiss (mem_zeros.mpr ⟨hne, h0⟩)
    obtain ⟨a, ha, hw⟩ := scaled hd w heq
    have hi' : Function.Injective (w ∘ cut v t) := by
      intro i j hij
      simp only [Function.comp_apply, hw] at hij
      exact hi (mul_left_cancel₀ ha hij)
    have hv' := add_matrix hv t (Function.Injective.of_comp hi')
    have hlt := drops hd
    obtain ⟨u, hu, hsub⟩ := ih hv' (by omega) hi'
    rw [show s + k.succ = s + 1 + k by omega]
    refine ⟨u, hu, fun b hb => hsub (mem_zeros.mpr ⟨(mem_zeros.mp hb).1, ?_⟩)⟩
    have h0 := (mem_zeros.mp hb).2
    simp only [rel, Function.comp_apply, hw, smul_eq_mul] at h0 ⊢
    linear_combination a * h0

def weigh (f : Fin n → ℤ) : Row n →+ ℤ where
  toFun x := ∑ j, x j * f j
  map_zero' := by simp
  map_add' := by simp [add_mul, sum_add_distrib]

lemma realize (f : Fin n → ℤ) (hi : Function.Injective f) :
    ∃ u ∈ matrices n n, zeros f ⊆ zeros u := by
  have he : weigh f ∘ start n = f := by
    ext i
    simp [weigh, start]
  have hmem : start n ∈ matrices n 0 := by simp [matrices]
  have hc : (active (start n)).card ≤ n := by simpa using card_le_univ (active (start n))
  simpa only [he, zero_add] using extend n hmem hc (weigh f) (by rwa [he])

/-- 在有限多个非零向量上同时非零的整数线性形式。 -/
lemma separate (S : Finset (Row n)) (hs : ∀ x ∈ S, x ≠ 0) :
    ∃ w : Row n →+ ℤ, ∀ x ∈ S, w x ≠ 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert x S hx ih =>
    obtain ⟨w, hw⟩ := ih fun y hy => hs y (mem_insert_of_mem hy)
    obtain ⟨p, hp⟩ := Function.ne_iff.mp (hs x (mem_insert_self _ _))
    change x p ≠ 0 at hp
    obtain ⟨c, hc⟩ := ((insert x S).image fun y => -w y / y p).exists_notMem
    let g : Row n →+ ℤ :=
      { toFun := fun y => w y + c * y p
        map_zero' := by simp
        map_add' := by intros; simp [mul_add]; ring }
    refine ⟨g, fun y hy hzero => ?_⟩
    change w y + c * y p = 0 at hzero
    by_cases h : y p = 0
    · rcases mem_insert.mp hy with rfl | hy
      · exact hp h
      · exact hw y hy (by simpa [h] using hzero)
    · apply hc
      refine mem_image.mpr ⟨y, hy, ?_⟩
      rw [show -w y = c * y p by omega, Int.mul_ediv_cancel _ h]

lemma to_int (v : Fin n → Row n) (hi : Function.Injective v) :
    ∃ f : Fin n → ℤ, Function.Injective f ∧ zeros v ⊆ zeros f := by
  let D := (univ : Finset (Fin n × Fin n)).image fun p => v p.1 - v p.2
  obtain ⟨w, hw⟩ := separate (D.erase 0) fun _ hx => (mem_erase.mp hx).1
  refine ⟨w ∘ v, ?_, ?_⟩
  · intro i j hij
    by_contra h
    have hd : v i - v j ∈ D.erase 0 :=
      mem_erase.mpr ⟨sub_ne_zero.mpr (hi.ne h), mem_image.mpr ⟨(i,j), mem_univ _, rfl⟩⟩
    exact hw _ hd (by rw [map_sub]; exact sub_eq_zero.mpr hij)
  · intro t ht
    obtain ⟨hne, hz⟩ := mem_zeros.mp ht
    exact mem_zeros.mpr ⟨hne, by rw [← map_rel, hz, map_zero]⟩

def pairs (A : Finset ℤ) :=
  (A ×ˢ A).filter (fun (x, y) => x ≠ y ∧ x + 3 * (y - x) ∈ A)

lemma mem_pairs {A : Finset ℤ} {x y : ℤ} :
    (x,y) ∈ pairs A ↔ (x ∈ A ∧ y ∈ A) ∧ x ≠ y ∧ x + 3 * (y - x) ∈ A := by
  simp [pairs]

lemma mem_int {f : Fin n → ℤ} {i j k : Fin n} :
    (i,j,k) ∈ zeros f ↔ i ≠ j ∧ f i + 3 * (f j - f i) = f k := by
  rw [mem_zeros]
  simp [rel, sub_eq_zero]

/-- 第三个下标由前两个唯一确定。这里保留有序对的方向。 -/
lemma count_eq (f : Fin n → ℤ) (hi : Function.Injective f) (A : Finset ℤ)
    (hA : ∀ x, x ∈ A ↔ ∃ i, f i = x) : (zeros f).card = (pairs A).card := by
  refine card_bij (fun t _ => (f t.1, f t.2.1)) ?_ ?_ ?_
  · rintro ⟨i,j,k⟩ ht
    obtain ⟨hne, he⟩ := mem_int.mp ht
    exact mem_pairs.mpr ⟨⟨(hA _).mpr ⟨i,rfl⟩, (hA _).mpr ⟨j,rfl⟩⟩,
      hi.ne hne, (hA _).mpr ⟨k,he.symm⟩⟩
  · rintro ⟨i,j,k⟩ ht ⟨i',j',k'⟩ ht' he
    change (f i, f j) = (f i', f j') at he
    have hi₁ : i = i' := hi (Prod.mk.inj he).1
    have hj₁ : j = j' := hi (Prod.mk.inj he).2
    subst i'
    subst j'
    have hk := hi ((mem_int.mp ht).2.symm.trans (mem_int.mp ht').2)
    rw [hk]
  · rintro ⟨x,y⟩ h
    obtain ⟨⟨hx,hy⟩,hne,hz⟩ := mem_pairs.mp h
    obtain ⟨i,rfl⟩ := (hA _).mp hx
    obtain ⟨j,rfl⟩ := (hA _).mp hy
    obtain ⟨k,hk⟩ := (hA _).mp hz
    exact ⟨(i,j,k), mem_int.mpr ⟨fun h => hne (congrArg f h), hk.symm⟩, rfl⟩

lemma upper (A : Finset ℤ) (hA : A.card = n) : (pairs A).card ≤ (levels n).card := by
  let e : Fin n ≃ A := (Finset.equivFinOfCardEq hA).symm
  let f : Fin n → ℤ := fun i => (e i).val
  have hi : Function.Injective f := Subtype.val_injective.comp e.injective
  have hr : ∀ x, x ∈ A ↔ ∃ i, f i = x := by
    intro x
    constructor
    · intro hx
      obtain ⟨i, h⟩ := e.surjective ⟨x,hx⟩
      exact ⟨i, congrArg Subtype.val h⟩
    · rintro ⟨i,rfl⟩
      exact (e i).property
  obtain ⟨v,hv,hsub⟩ := realize f hi
  rw [← count_eq f hi A hr]
  calc
    _ ≤ (zeros v).card := card_le_card hsub
    _ = (range (zeros v).card).card := (card_range _).symm
    _ ≤ _ := card_le_card fun _ hx => mem_biUnion.mpr ⟨v,hv,hx⟩

lemma lower (n : ℕ) : (levels n).card ≤ Green24.max013AffineTranslates n := by
  have hs : levels n ⊆ range (Green24.max013AffineTranslates n) := by
    intro k hk
    obtain ⟨v,hv,hk⟩ := mem_biUnion.mp hk
    obtain ⟨f,hi,hsub⟩ := to_int v (all_inj hv)
    let A := univ.image f
    have hA : A.card = n := by simp [A, card_image_of_injective _ hi]
    have hr : ∀ x, x ∈ A ↔ ∃ i, f i = x := by simp [A]
    apply mem_range.mpr
    apply lt_of_lt_of_le (mem_range.mp hk)
    apply le_trans (card_le_card hsub)
    rw [count_eq f hi A hr]
    unfold Green24.max013AffineTranslates
    refine le_csSup ?_ ⟨A,hA,rfl⟩
    refine ⟨(levels n).card, ?_⟩
    rintro _ ⟨B,hB,rfl⟩
    exact upper B hB
  simpa only [card_range] using card_le_card hs

end AffineRows

/-- 整数消元生成的矩阵族所覆盖的层数。 -/
def OMA.answer : ℕ → ℕ := fun n => (AffineRows.levels n).card

theorem OMA.solution : Green24.green_24.answer = OMA.answer → type_of% @Green24.green_24 := by
  intro h
  rw [h]
  intro n
  apply le_antisymm _ (AffineRows.lower n)
  unfold Green24.max013AffineTranslates
  apply csSup_le
  · exact ⟨_, (Finset.range n).image Int.ofNat, by
      rw [Finset.card_image_of_injective _ Int.ofNat_injective, Finset.card_range], rfl⟩
  · rintro _ ⟨A,hA,rfl⟩
    exact AffineRows.upper A hA
