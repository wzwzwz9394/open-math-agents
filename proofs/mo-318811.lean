import OMAStatements.S_mo_318811

/- 基于 Yang–Yu–Zhu (arXiv:2508.03623, §3) 的三次覆盖，直接在函数域中计算。 -/
open OMA.S_mo_318811

namespace CubicCover
noncomputable section
open IntermediateField
variable {k L : Type} [Field k] [Field L] [Algebra k L]

-- 若 s³ 在 E 中有立方根，则它与 s 的比值是常数。否则最小多项式次数为 3。
open Polynomial in
lemma odd_cube [IsAlgClosed k] (E : IntermediateField k L) (s : L) (hs : s ≠ 0)
    (h : s ^ 3 ∈ E) (hg : E⟮s⟯ = ⊤) : Odd (Module.finrank E L) := by
  let a : E := ⟨s ^ 3, h⟩
  by_cases hb : ∃ b : E, b ^ 3 = a
  · obtain ⟨b,hb⟩ := hb
    have he : (b : L) ^ 3 = s ^ 3 := congrArg Subtype.val hb
    have hr : (↑b / s : L) ^ 3 = 1 := by rw [div_pow, he, div_self (pow_ne_zero _ hs)]
    have ha : ↑b / s ∈ algebraicClosure k L := by
      apply mem_algebraicClosure_iff.mpr
      apply IsAlgebraic.of_pow (show 0 < 3 by decide)
      rw [hr]
      exact isAlgebraic_one
    rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k L)] at ha
    have hm : ↑b / s ∈ E := (bot_le : (⊥ : IntermediateField k L) ≤ E) ha
    have hb0 : (b : L) ≠ 0 := fun h0 => by
      rw [h0, zero_pow (by decide)] at he
      exact (pow_ne_zero _ hs) he.symm
    have hsm : s ∈ E := by
      rw [← show (↑b : L) / (↑b / s) = s by field_simp]
      exact E.div_mem b.property hm
    have htop : E = ⊤ := by
      apply top_unique
      intro x _
      have hx : x ∈ E⟮s⟯ := hg.symm ▸ mem_top
      have hl : E⟮s⟯ ≤ ⊥ := adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
        (mem_bot.mpr ⟨⟨s,hsm⟩,rfl⟩))
      obtain ⟨b,hb⟩ := mem_bot.mp (hl hx)
      rw [← hb]
      exact b.property
    rw [htop, IntermediateField.finrank_top]
    exact odd_one
  · have hi : Irreducible (X ^ 3 - C a) :=
      X_pow_sub_C_irreducible_of_prime (by decide) (not_exists.mp hb)
    have hm := monic_X_pow_sub_C a (show (3 : ℕ) ≠ 0 by decide)
    have he : Polynomial.aeval s (X ^ 3 - C a) = 0 := by
      simp only [map_sub, map_pow, aeval_X, aeval_C]
      exact sub_self _
    have hd := IntermediateField.adjoin.finrank (show IsIntegral E s from ⟨_,hm,he⟩)
    rw [hg, IntermediateField.finrank_top', ← minpoly.eq_of_irreducible_of_monic hi he hm,
      natDegree_X_pow_sub_C] at hd
    rw [hd]
    exact ⟨1,rfl⟩

open MvPolynomial

abbrev P (k : Type) [Field k] := MvPolynomial (Fin 3) k

def rhs (k : Type) [Field k] : P k :=
  X 0 ^ 3 + X 1 ^ 2 * X 2 - X 1 * X 2 ^ 2

def affine (k : Type) [Field k] : MvPolynomial (Fin 4) k :=
  X 0 ^ 2 - (X 0 + (X 1 ^ 3 + X 2 ^ 2 * X 3 - X 2 * X 3 ^ 2))

-- 将 z、w 置零后，等式左边若非常数则次数为偶数，不能等于 X³。
open Polynomial in
lemma no_root (p : Polynomial k) : p ^ 2 - p ≠ Polynomial.X ^ 3 := by
  intro h
  have d := congrArg Polynomial.natDegree h
  rw [natDegree_X_pow] at d
  by_cases hp : p.natDegree = 0
  · have he := natDegree_sub_le (p ^ 2) p
    rw [d, natDegree_pow, hp] at he
    norm_num at he
  · rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_pow]; omega),
      natDegree_pow] at d
    omega

lemma no_poly (p : P k) : p ^ 2 - p ≠ rhs k := by
  intro he
  have h := congrArg (aeval ![Polynomial.X,0,0] : P k →ₐ[k] Polynomial k) he
  apply no_root ((aeval ![Polynomial.X,0,0] : P k →ₐ[k] Polynomial k) p)
  simpa [rhs] using h

omit [Algebra k L] in
open Polynomial in
lemma quad_min [Algebra (P k) L] (hinj : Function.Injective (algebraMap (P k) L))
    (x : L) (hx : x ^ 2 - x = algebraMap (P k) L (rhs k)) :
    ∀ q : Polynomial (P k), Polynomial.aeval x q = 0 →
      (Polynomial.X ^ 2 - (Polynomial.X + Polynomial.C (rhs k))) ∣ q := by
  let instTF : Module.IsTorsionFree (P k) L := Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  let m := (Polynomial.X ^ 2 - (Polynomial.X + Polynomial.C (rhs k)))
  have hm : m.Monic := monic_X_pow_sub (by rw [degree_X_add_C]; norm_num)
  have he : Polynomial.aeval x m = 0 := by
    simp only [m, map_sub, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    linear_combination hx
  have hi : IsIntegral (P k) x := ⟨m,hm,he⟩
  have hmin : m = minpoly (P k) x := by
    apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) hm
      (minpoly.isIntegrallyClosed_dvd hi he)
    unfold m
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X_add_C, natDegree_X_pow]; decide),
      natDegree_X_pow, minpoly.two_le_natDegree_iff hi]
    rintro ⟨p,hp⟩
    apply no_poly p
    apply hinj
    rw [map_sub, map_pow, hp, hx]
  intro q hq
  change m ∣ q
  rw [hmin]
  exact minpoly.isIntegrallyClosed_dvd hi hq

lemma kernel (x y z w : L) (hi : AlgebraicIndependent k ![y,z,w])
    (hx : x ^ 2 - x = y ^ 3 + z ^ 2 * w - z * w ^ 2) :
    RingHom.ker (aeval ![x,y,z,w] : MvPolynomial (Fin 4) k →ₐ[k] L).toRingHom =
      Ideal.span {affine k} := by
  let g : P k →ₐ[k] L := aeval ![y,z,w]
  let instAlg : Algebra (P k) L := g.toRingHom.toAlgebra
  have inj : Function.Injective (algebraMap (P k) L) :=
    algebraicIndependent_iff_injective_aeval.mp hi
  have hx' : x ^ 2 - x = algebraMap (P k) L (rhs k) := by
    change _ = g _
    simp [g,rhs,hx]
  let e := MvPolynomial.finSuccEquiv k 3
  have he : (aeval ![x,y,z,w] : MvPolynomial (Fin 4) k →ₐ[k] L).toRingHom =
      (Polynomial.aeval x : Polynomial (P k) →ₐ[P k] L).toRingHom.comp e.toRingEquiv.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change aeval _ (C c) = Polynomial.aeval x (e (C c))
      rw [aeval_C, show e (C c) = Polynomial.C (C c) by simp [e,finSuccEquiv_apply],
        Polynomial.aeval_C]
      exact (g.commutes c).symm
    · intro i
      change aeval _ (X i) = Polynomial.aeval x (e (X i))
      rw [aeval_X]
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [show e (X 0) = Polynomial.X from finSuccEquiv_X_zero .., Polynomial.aeval_X]
        rfl
      · rw [show e (X j.succ) = Polynomial.C (X j) from finSuccEquiv_X_succ ..,
          Polynomial.aeval_C]
        change _ = g (X j)
        rw [show g (X j) = ![y,z,w] j from aeval_X _ _]
        fin_cases j <;> rfl
  have hf : e (affine k) = Polynomial.X ^ 2 - (Polynomial.X + Polynomial.C (rhs k)) := by
    simp [e, affine, rhs, finSuccEquiv_apply, Fin.cases]
    rfl
  apply le_antisymm
  · intro p hp
    rw [RingHom.mem_ker, he] at hp
    rw [Ideal.mem_span_singleton]
    have hd : e (affine k) ∣ e p := hf.symm ▸ quad_min inj x hx' (e p) hp
    exact (map_dvd_iff e).mp hd
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    change aeval ![x,y,z,w] (affine k) = (0 : L)
    simp [affine]
    linear_combination hx

-- x 和 s 都在 k(y,z,w) 上代数，故 y、z、w 构成超越基。
lemma finish [IsAlgClosed k] (x y z w s : L)
    (htr : Cardinal.mk (Fin 3) ≤ Algebra.trdeg k L)
    (hx : x ^ 2 - x = y ^ 3 + z ^ 2 * w - z * w ^ 2)
    (hs : s ≠ 0) (hc : s ^ 3 = x / (z ^ 2 * w))
    (generate : ∀ E : IntermediateField k L, s ∈ E → y ∈ E → z ∈ E → w ∈ E → E = ⊤) :
    AlgebraicIndependent k ![y,z,w] ∧
    Odd (Module.finrank (adjoin k (Set.range ![x,y,z,w])) L) := by
  constructor
  · let E := adjoin k (Set.range ![y,z,w])
    have hy : y ∈ E := IntermediateField.subset_adjoin k _ ⟨0,rfl⟩
    have hz : z ∈ E := IntermediateField.subset_adjoin k _ ⟨1,rfl⟩
    have hw : w ∈ E := IntermediateField.subset_adjoin k _ ⟨2,rfl⟩
    let D := algebraicClosure E L
    have inc : ∀ {b : L}, b ∈ E → b ∈ D := fun {b} h => D.algebraMap_mem (⟨b,h⟩ : E)
    have hm : x ∈ D := by
      let a : E := ⟨_, E.sub_mem (E.add_mem (pow_mem hy 3) (E.mul_mem (pow_mem hz 2) hw))
        (E.mul_mem hz (pow_mem hw 2))⟩
      apply mem_algebraicClosure_iff'.mpr
      refine ⟨Polynomial.X ^ 2 - (Polynomial.X + Polynomial.C a),
        Polynomial.monic_X_pow_sub (by rw [Polynomial.degree_X_add_C]; norm_num), ?_⟩
      change Polynomial.aeval x (Polynomial.X ^ 2 - (Polynomial.X + Polynomial.C a)) = 0
      simp only [map_sub, map_pow, map_add, Polynomial.aeval_X, Polynomial.aeval_C]
      change x ^ 2 - (x + (y ^ 3 + z ^ 2 * w - z * w ^ 2)) = 0
      linear_combination hx
    have hsm : s ∈ D := by
      apply mem_algebraicClosure_iff.mpr
      apply IsAlgebraic.of_pow (show 0 < 3 by decide)
      rw [hc]
      exact mem_algebraicClosure_iff.mp (D.div_mem hm (D.mul_mem (pow_mem (inc hz) 2) (inc hw)))
    have ht : D = ⊤ := by
      have h := generate (D.restrictScalars k) hsm (inc hy) (inc hz) (inc hw)
      exact top_unique fun b _ => show b ∈ D.restrictScalars k from h.symm ▸ mem_top
    have alg : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range ![y,z,w])) L :=
      IntermediateField.isAlgebraic_adjoin_iff_top.mp ((algebraicClosure.eq_top_iff E L).mp ht)
    exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k ![y,z,w] htr).1
  · let E := adjoin k (Set.range ![x,y,z,w])
    have hxm : x ∈ E := IntermediateField.subset_adjoin k _ ⟨0,rfl⟩
    have hy : y ∈ E := IntermediateField.subset_adjoin k _ ⟨1,rfl⟩
    have hz : z ∈ E := IntermediateField.subset_adjoin k _ ⟨2,rfl⟩
    have hw : w ∈ E := IntermediateField.subset_adjoin k _ ⟨3,rfl⟩
    apply odd_cube E s hs
    · rw [hc]
      exact E.div_mem hxm (E.mul_mem (pow_mem hz 2) hw)
    · let D := E⟮s⟯
      have inc : ∀ {b : L}, b ∈ E → b ∈ D := fun {b} h => D.algebraMap_mem (⟨b,h⟩ : E)
      have h := generate (D.restrictScalars k) (mem_adjoin_simple_self E s) (inc hy) (inc hz) (inc hw)
      exact top_unique fun b _ => show b ∈ D.restrictScalars k from h.symm ▸ mem_top

def cubic (k : Type) [Field k] : MvPolynomial (Fin 5) k :=
  X 0 * X 1 ^ 2 - X 1 * X 0 ^ 2 - (X 2 ^ 3 + X 3 ^ 2 * X 4 - X 3 * X 4 ^ 2)

lemma cubic_hom (k : Type) [Field k] : (cubic k).IsHomogeneous 3 := by
  have h := isHomogeneous_X (σ := Fin 5) k
  exact (((h 0).mul ((h 1).pow 2)).sub ((h 1).mul ((h 0).pow 2))).sub
    ((((h 2).pow 3).add (((h 3).pow 2).mul (h 4))).sub ((h 3).mul ((h 4).pow 2)))

lemma chart (k : Type) [Field k] : dehomogenize (cubic k) = affine k := by
  simp [dehomogenize,cubic,affine,Fin.cases]
  change (X 0 : MvPolynomial (Fin 4) k) ^ 2 - X 0 -
    (X 1 ^ 3 + X 2 ^ 2 * X 3 - X 2 * X 3 ^ 2) = _
  ring

lemma pair_zero [CharZero k] {a b : k}
    (ha : b ^ 2 - 2 * a * b = 0) (hb : 2 * a * b - a ^ 2 = 0) : a = 0 ∧ b = 0 := by
  have ea : a ^ 3 = 0 := by linear_combination (-4*a/3)*ha + (2*b/3 - a)*hb
  have e : a = 0 := eq_zero_of_pow_eq_zero ea
  rw [e] at ha
  exact ⟨e, eq_zero_of_pow_eq_zero (show b ^ 2 = 0 by simpa using ha)⟩

lemma smooth [CharZero k] (v : Fin 5 → k) (hv : v ≠ 0) :
    ∃ i : Fin 5, eval v (pderiv i (cubic k)) ≠ 0 := by
  by_contra! h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  simp +decide [cubic, pderiv_X, Derivation.leibniz,
    smul_eq_mul] at h0 h1 h2 h3 h4
  obtain ⟨e0,e1⟩ := pair_zero (a := v 0) (b := v 1) (by linear_combination h0)
    (by linear_combination h1)
  obtain ⟨e3,e4⟩ := pair_zero (a := v 3) (b := v 4) (by linear_combination h3)
    (by linear_combination h4)
  apply hv
  funext i
  fin_cases i <;> assumption

lemma root [IsAlgClosed k] [CharZero k] :
    ∃ r : k, r ^ 2 + r + 1 = 0 ∧ r ≠ r ^ 2 := by
  obtain ⟨r,h⟩ := IsAlgClosed.exists_root
    ((Polynomial.X : Polynomial k) ^ 2 + (Polynomial.X + Polynomial.C 1)) (by
      rw [Polynomial.degree_add_eq_left_of_degree_lt (by
        rw [Polynomial.degree_X_add_C,Polynomial.degree_X_pow]; norm_num),
        Polynomial.degree_X_pow]; norm_num)
  have hr : r ^ 2 + r + 1 = 0 := by simpa [Polynomial.IsRoot,add_assoc] using h
  refine ⟨r,hr,fun he => ?_⟩
  have : (1 : k) = 0 := by
    linear_combination ((3-2*r)/3)*hr - ((2*r+1)/3)*he
  exact one_ne_zero this

def vars (k : Type) [Field k] (i : Fin 3) : FunctionField k :=
  algebraMap (P k) (FunctionField k) (X i)

lemma indep (k : Type) [Field k] : AlgebraicIndependent k (vars k) :=
  (algebraicIndependent_X (Fin 3) k).map' (f := IsScalarTower.toAlgHom k (P k) (FunctionField k))
    (IsFractionRing.injective (P k) (FunctionField k))

lemma generate_vars (E : IntermediateField k (FunctionField k)) (h : ∀ i, vars k i ∈ E) :
    E = ⊤ := by
  have hp : ∀ p : P k, algebraMap (P k) (FunctionField k) p ∈ E := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => exact E.algebraMap_mem a
    | add p q u v => rw [map_add]; exact E.add_mem u v
    | mul_X p i u => rw [map_mul]; exact E.mul_mem u (h i)
  apply top_unique
  intro x _
  obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective (P k) x
  exact E.div_mem (hp p) (hp q)

-- 以三个独立变量 A、U、T 解出 s。两个特化保证分母非零且 s 不是常数。
lemma solve_linear (A U T : L) (r : k) (hr : r ≠ r ^ 2)
    (hi : AlgebraicIndependent k ![A,U,T]) :
    ∃ s : L, (∀ c : k, s ≠ algebraMap k L c) ∧
      (A ^ 3 - 1) * U * (s - 1) =
        (s - (algebraMap k L r) ^ 2) * U ^ 2 + (s - algebraMap k L r) * T ^ 3 := by
  let g : P k →ₐ[k] L := aeval ![A,U,T]
  have inj : Function.Injective g := algebraicIndependent_iff_injective_aeval.mp hi
  let D : P k := (X 0 ^ 3 - 1) * X 1 - X 1 ^ 2 - X 2 ^ 3
  let N : P k := (X 0 ^ 3 - 1) * X 1 - C r ^ 2 * X 1 ^ 2 - C r * X 2 ^ 3
  have hd : g D ≠ 0 := by
    intro h
    have e := inj (h.trans (map_zero g).symm)
    have h' := congrArg (eval ![(1 : k),0,1]) e
    simp [D] at h'
  let s := g N / g D
  have eq : g N = s * g D := (div_mul_cancel₀ _ hd).symm
  refine ⟨s,?_,?_⟩
  · intro c he
    rw [he] at eq
    have ep : N = C c * D := inj (by rw [map_mul,eq]; simp [g])
    have h1 := congrArg (eval ![(1 : k),0,1]) ep
    have h2 := congrArg (eval ![(1 : k),1,0]) ep
    simp [N,D] at h1 h2
    exact hr (h1.trans h2.symm)
  · simp [g,N,D] at eq
    linear_combination -eq

lemma nonzero_vars (A U T : L) (hi : AlgebraicIndependent k ![A,U,T]) :
    A ≠ 0 ∧ U ≠ 0 := by
  have h (i : Fin 3) := (algebraicIndependent_iff_injective_aeval.mp hi).ne
    (X_ne_zero (R := k) i)
  exact ⟨by simpa using h 0, by simpa using h 1⟩

lemma transform (A U T s r : L) (hr : r ^ 2 + r + 1 = 0)
    (h1 : s - 1 ≠ 0) (h2 : s - r ≠ 0)
    (he : (A ^ 3 - 1) * U * (s - 1) = (s - r ^ 2) * U ^ 2 + (s - r) * T ^ 3) :
    let u := U / ((s - 1) ^ 2 * (s - r))
    let t := T / (s - 1)
    (A ^ 3 - 1) * u = (s ^ 3 - 1) * u ^ 2 + t ^ 3 := by
  have hf : s ^ 3 - 1 = (s - 1) * (s - r) * (s - r ^ 2) := by
    linear_combination (s - 1) * (s - r + 1) * hr
  dsimp only
  rw [hf]
  field_simp
  linear_combination he

lemma identity (A s u t : L) (hs : s ≠ 0) (hu : u ≠ 0)
    (he : (A ^ 3 - 1) * u = (s ^ 3 - 1) * u ^ 2 + t ^ 3) :
    let x := A ^ 3 / (s ^ 3 * u)
    let z := -A / s ^ 2
    let w := z / u
    let y := -w * t
    x ^ 2 - x = y ^ 3 + z ^ 2 * w - z * w ^ 2 := by
  dsimp only
  field_simp
  linear_combination A ^ 3 * he

lemma parametrization [IsAlgClosed k] [CharZero k] (A U T : L)
    (hi : AlgebraicIndependent k ![A,U,T])
    (gen : ∀ E : IntermediateField k L, A ∈ E → U ∈ E → T ∈ E → E = ⊤) :
    ∃ f : Fin 4 → L, RingHom.ker (aeval f : MvPolynomial (Fin 4) k →ₐ[k] L).toRingHom =
      Ideal.span {dehomogenize (cubic k)} ∧
      Odd (Module.finrank (adjoin k (Set.range f)) L) := by
  obtain ⟨r,hr,hr'⟩ := root (k := k)
  obtain ⟨s,hn,he⟩ := solve_linear A U T r hr' hi
  obtain ⟨ha,hU⟩ := nonzero_vars A U T hi
  let R := algebraMap k L r
  have hR : R ^ 2 + R + 1 = 0 := by
    simpa [R] using congrArg (algebraMap k L) hr
  have hs : s ≠ 0 := by simpa using hn 0
  have h1 : s - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using hn 1)
  have h2 : s - R ≠ 0 := sub_ne_zero.mpr (hn r)
  let u := U / ((s - 1) ^ 2 * (s - R))
  let t := T / (s - 1)
  have hu : u ≠ 0 := div_ne_zero hU (mul_ne_zero (pow_ne_zero _ h1) h2)
  let x := A ^ 3 / (s ^ 3 * u)
  let z := -A / s ^ 2
  let w := z / u
  let y := -w * t
  have hz : z ≠ 0 := div_ne_zero (neg_ne_zero.mpr ha) (pow_ne_zero _ hs)
  have hw : w ≠ 0 := div_ne_zero hz hu
  have hx : x ^ 2 - x = y ^ 3 + z ^ 2 * w - z * w ^ 2 :=
    identity A s u t hs hu (transform A U T s R hR h1 h2 he)
  have hc : (-s) ^ 3 = x / (z ^ 2 * w) := by
    dsimp only [x,w,z]
    field_simp
  -- 知道 s 后，从 z、w、y 依次恢复 A、u、t，进而恢复原参数 U、T。
  have hgen : ∀ E : IntermediateField k L, -s ∈ E → y ∈ E → z ∈ E → w ∈ E → E = ⊤ := by
    intro E hn' hym hzm hwm
    have hsm : s ∈ E := by simpa using E.neg_mem hn'
    have hum : u ∈ E := by
      rw [← show z / w = u by dsimp only [w]; field_simp]
      exact E.div_mem hzm hwm
    have htm : t ∈ E := by
      rw [← show y / (-w) = t by dsimp only [y]; field_simp]
      exact E.div_mem hym (E.neg_mem hwm)
    have hsm1 : s - 1 ∈ E := E.sub_mem hsm (one_mem E)
    have hsm2 : s - R ∈ E := E.sub_mem hsm (E.algebraMap_mem r)
    apply gen
    · rw [← show -z * s ^ 2 = A by dsimp only [z]; field_simp]
      exact E.mul_mem (E.neg_mem hzm) (pow_mem hsm 2)
    · rw [← show u * ((s - 1) ^ 2 * (s - R)) = U from
        div_mul_cancel₀ U (mul_ne_zero (pow_ne_zero _ h1) h2)]
      exact E.mul_mem hum (E.mul_mem (pow_mem hsm1 2) hsm2)
    · rw [← show t * (s - 1) = T from div_mul_cancel₀ T h1]
      exact E.mul_mem htm hsm1
  obtain ⟨hi',ho⟩ := finish x y z w (-s) hi.cardinalMk_le_trdeg hx (neg_ne_zero.mpr hs) hc hgen
  exact ⟨![x,y,z,w], by rw [chart]; exact kernel x y z w hi' hx, ho⟩

lemma coordinates (k : Type) [Field k] [IsAlgClosed k] [CharZero k] :
    ∃ f : Fin 4 → FunctionField k,
      RingHom.ker (aeval f : MvPolynomial (Fin 4) k →ₐ[k] FunctionField k).toRingHom =
        Ideal.span {dehomogenize (cubic k)} ∧
      Odd (Module.finrank (adjoin k (Set.range f)) (FunctionField k)) := by
  apply parametrization (vars k 0) (vars k 1) (vars k 2)
  · rw [show ![vars k 0, vars k 1, vars k 2] = vars k by funext i; fin_cases i <;> rfl]
    exact indep k
  · intro E h0 h1 h2
    apply generate_vars
    intro i
    fin_cases i <;> assumption

lemma cubic_ne [CharZero k] : cubic k ≠ 0 := by
  intro h
  obtain ⟨i,hi⟩ := smooth (1 : Fin 5 → k) one_ne_zero
  simp [h] at hi

end
end CubicCover

open CubicCover in
theorem OMA.solution : type_of% @OMA.S_mo_318811.main := by
  exact ⟨ℂ, inferInstance, inferInstance, cubic ℂ, cubic_ne, cubic_hom ℂ,
    fun v hv _ => smooth v hv, coordinates ℂ⟩
