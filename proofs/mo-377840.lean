import OMAStatements.S_mo_377840

open scoped BigOperators nonZeroDivisors
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Descent377840

variable {ι R S : Type*} [Fintype ι] [CommRing R] [CommRing S]

-- 每列以 f j 的同一次幂为分母，行表示相容的局部截面。
def Part (f g : ι → R) : Prop :=
  ∃ (n : ℕ) (a : ι → ι → R),
    (∀ j, ∑ i, g i * a i j = f j ^ n) ∧
    ∀ i j k, f k ^ n * a i j = f j ^ n * a i k

lemma Part.map {f g : ι → R} (h : Part f g) (φ : R →+* S) :
    Part (φ ∘ f) (φ ∘ g) := by
  obtain ⟨n, a, ha, hb⟩ := h
  refine ⟨n, fun i j => φ (a i j), fun j => ?_, fun i j k => ?_⟩
  · simpa [map_sum] using congrArg φ (ha j)
  · simpa using congrArg φ (hb i j k)

set_option maxHeartbeats 1200000 in
lemma Part.raise [DecidableEq ι] {f g : ι → R} (h : Part f g) (r : ι) :
    Part f (fun i => if i = r then g i ^ 2 else g i) := by
  classical
  obtain ⟨n, a, ha, hb⟩ := h
  refine ⟨n+n, fun i j => if i = r then a r j ^ 2 else
    a i j * (f j ^ n + g r * a r j), fun j => ?_, fun i j k => ?_⟩
  · calc
      _ = ∑ i, (g i * a i j * (f j ^ n + g r * a r j) -
            if i = r then g r * a r j * f j ^ n else 0) := by
              apply Finset.sum_congr rfl
              intro i _
              by_cases hi : i = r <;> simp [hi] <;> ring
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ha, Finset.sum_ite_eq',
                       if_pos (Finset.mem_univ _), pow_add]; ring
  · rw [pow_add, pow_add]
    by_cases hi : i = r <;> simp only [hi, ↓reduceIte]
    · linear_combination (f k ^ n * a r j + f j ^ n * a r k) * hb r j k
    · linear_combination f k ^ n * (f j ^ n + g r * a r j) * hb i j k +
         f j ^ n * a i k * g r * hb r j k

lemma Part.powers {f : ι → R} (h : Part f f) (m : ℕ) :
    Part f (fun i => f i ^ m) := by
  classical
  have step {g : ι → R} (hg : Part f g) (s : Finset ι) :
      Part f (fun i => if i ∈ s then g i ^ 2 else g i) := by
    induction s using Finset.induction_on with
    | empty => simpa
    | @insert r s hr ih =>
      convert ih.raise r using 1
      funext i
      by_cases hi : i = r <;> simp [hi, hr]
  have dbl (n : ℕ) : Part f (fun i => f i ^ (2^n)) := by
    induction n with
    | zero => simpa
    | succ n ih => simpa [pow_succ (2 : ℕ) n, pow_mul] using step ih Finset.univ
  obtain ⟨n, a, ha, hb⟩ := dbl m
  have hm : m ≤ 2 ^ m := (Nat.lt_two_pow_self).le
  refine ⟨n, fun i j => f i ^ (2^m - m) * a i j, fun j => ?_, fun i j k => ?_⟩
  · simp_rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hm]
    exact ha j
  · linear_combination f i ^ (2^m-m) * hb i j k


-- 提升模 c 的分解。先逐列修正总和，保持交叠处的误差为 c 的倍数。
set_option maxHeartbeats 1200000 in
lemma liftPart (f : ι → R) (c : R)
    (h : let q := Ideal.Quotient.mk (Ideal.span {c}); Part (q ∘ f) (q ∘ f)) :
    ∃ (n : ℕ) (b : ι → ι → R), (∀ j, ∑ i, f i * b i j = f j ^ n) ∧
      ∀ i j k, ∃ d, f k ^ n * b i j - f j ^ n * b i k = c * d := by
  classical
  let q := Ideal.Quotient.mk (Ideal.span {c})
  obtain ⟨n, a, ha, hb⟩ := h
  choose u hu using fun i j => (show ∃ x, q x = a i j from Ideal.Quotient.mk_surjective _)
  let e := fun j => f j ^ n - ∑ i, f i * u i j
  let b := fun i j => f j * u i j + if i = j then e j else 0
  have he (j) : q (e j) = 0 := by
    simp only [e, map_sub, map_pow, map_sum, map_mul, hu]
    exact sub_eq_zero.mpr (ha j).symm
  have hq (i j) : q (b i j) = q (f j) * a i j := by
    simp [b, apply_ite q, hu, he]
  refine ⟨n+1, b, fun j => ?_, fun i j k => ?_⟩
  · simp only [b, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp_rw [mul_left_comm (f _) (f j) (u _ j), ← Finset.mul_sum]
    dsimp [e]
    ring
  · rw [← dvd_def, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    change q _ = 0
    rw [map_sub, map_mul, map_mul, hq, hq, map_pow, map_pow]
    have eq : q (f k) ^ n * a i j = q (f j) ^ n * a i k := hb i j k
    linear_combination q (f k) * q (f j) * eq

def Mult (f : ι → R) (c : R) : Prop :=
  ∀ n : ℕ, ∃ (m : ℕ) (p : ι → ι → R),
    (∀ j, ∑ i, f i ^ n * p i j = c * f j ^ m) ∧
    (∀ i j k, f k ^ m * p i j = f j ^ m * p i k) ∧
    ∀ i j x, c * x = 0 → p i j * x = 0

set_option maxHeartbeats 1200000 in
lemma patch (f : ι → R) (c : R) (hc : Mult f c)
    (h : let q := Ideal.Quotient.mk (Ideal.span {c}); Part (q ∘ f) (q ∘ f)) :
    Part f f := by
  obtain ⟨n, b, hb, hd⟩ := liftPart f c h
  choose d hd using hd
  obtain ⟨m, p, hp, hp', hp0⟩ := hc n
  refine ⟨n+m, fun i j => f j ^ m * b i j - ∑ r, p r j * d i j r,
    fun j => ?_, fun i j k => ?_⟩
  · simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun i r => f i * (p r j * d i j r))]
    have hz (r) : ∑ i, f i * (p r j * d i j r) = 0 := by
      simp_rw [mul_left_comm (f _) (p r j), ← Finset.mul_sum]
      apply hp0
      simp_rw [Finset.mul_sum, mul_left_comm c (f _), ← hd, mul_sub,
        Finset.sum_sub_distrib, mul_left_comm (f _) (f r ^ n) (b _ j),
        mul_left_comm (f _) (f j ^ n) (b _ r), ← Finset.mul_sum, hb]
      ring
    simp_rw [hz, Finset.sum_const_zero, sub_zero, mul_left_comm (f _) (f j ^ m) (b _ j),
      ← Finset.mul_sum, hb, pow_add, mul_comm (f j ^ m)]
  · have he (r) : p r j * (f k ^ n * d i j r - f j ^ n * d i k r - f r ^ n * d i j k) = 0 := by
      apply hp0
      simp only [mul_sub, mul_left_comm c (_ ^ n), ← hd]
      ring
    have hs : (∑ r, f k ^ (n+m) * (p r j * d i j r)) -
        (∑ r, f j ^ (n+m) * (p r k * d i k r)) =
        f k ^ m * ((c * f j ^ m) * d i j k) := by
      rw [← hp j, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro r _
      linear_combination f k ^ m * he r + f j ^ n * d i k r * hp' r j k
    simp only [mul_sub, Finset.mul_sum]
    linear_combination f j ^ m * f k ^ m * hd i j k - hs


-- 在分式域上选取非零线性泛函，再对有限生成元统一清分母。
set_option maxHeartbeats 1200000 in
lemma linearMult [IsDomain R] [IsDomain S] [Algebra R S] [Module.Finite R S]
    (hi : Function.Injective (algebraMap R S)) :
    ∃ L : S →ₗ[R] R, L 1 ≠ 0 := by
  let K := FractionRing R
  let E := FractionRing S
  let u := algebraMap S E
  have hu : Function.Injective (u.comp (algebraMap R S)) :=
    (IsFractionRing.injective S E).comp hi
  let : Algebra K E := (IsFractionRing.lift (K := K) hu).toAlgebra
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero K (one_ne_zero (α := E))
  let g : S →ₗ[R] K :=
    { toFun := fun x => l (u x)
      map_add' := by intros; simp
      map_smul' := by
        intro a x
        change l (u (a • x)) = a • l (u x)
        rw [Algebra.smul_def, map_mul, Algebra.smul_def, ← smul_eq_mul (algebraMap R K a), ← map_smul l,
          Algebra.smul_def]
        have he : algebraMap K E (algebraMap R K a) = u (algebraMap R S a) :=
          IsFractionRing.lift_algebraMap hu a
        rw [he] }
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := S)
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples R⁰ s g
  have hint (x : S) : IsLocalization.IsInteger R ((d : R) • g x) := by
    have hx : x ∈ Submodule.span R (s : Set S) := hs.symm ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy => exact hd y hy
    | zero => simpa using (IsLocalization.isInteger_zero (R := R) (S := K))
    | add y z _ _ hy hz => rw [map_add, smul_add]; exact IsLocalization.isInteger_add hy hz
    | smul a y _ hy => rw [map_smul, smul_comm]; exact IsLocalization.isInteger_smul hy
  choose v hv using (show ∀ x : S, ∃ r : R, algebraMap R K r = (d : R) • g x from hint)
  have inj := IsFractionRing.injective R K
  refine ⟨{ toFun := v
            map_add' := by intros; apply inj; simp [hv, smul_add]
            map_smul' := by
              intro a x
              change v (a • x) = a * v x
              apply inj
              rw [hv, map_smul, smul_comm, map_mul, hv, Algebra.smul_def a] }, ?_⟩
  change v 1 ≠ 0
  intro he
  have h := hv 1
  rw [he, map_zero, Algebra.smul_def] at h
  exact (mul_ne_zero (mt IsFractionRing.to_map_eq_zero_iff.mp
    (nonZeroDivisors.ne_zero d.prop)) (show g 1 ≠ 0 by simpa [g] using hl)) h.symm

set_option maxHeartbeats 1200000 in
lemma domainMult [IsDomain R] [IsDomain S] [Algebra R S] [Algebra.IsIntegral R S]
    (hi : Function.Injective (algebraMap R S)) (f : ι → R)
    (h : Part (algebraMap R S ∘ f) (algebraMap R S ∘ f)) :
    ∃ c : R, c ≠ 0 ∧ Mult f c := by
  obtain ⟨n, a, ha, hb⟩ := h
  let s := Set.range (fun ij : ι × ι => a ij.1 ij.2)
  let T := Algebra.adjoin R s
  have : Module.Finite R T := Algebra.finite_adjoin_of_finite_of_isIntegral
    (Set.finite_range _) (fun x _ => Algebra.IsIntegral.isIntegral x)
  have ht : Part (algebraMap R T ∘ f) (algebraMap R T ∘ f) := by
    refine ⟨n, fun i j => ⟨a i j, Algebra.subset_adjoin (show a i j ∈ s from ⟨(i,j), rfl⟩)⟩,
      fun j => ?_, fun i j k => ?_⟩
    · apply (show Function.Injective T.val from fun _ _ e => Subtype.ext e)
      simpa [map_sum] using ha j
    · apply (show Function.Injective T.val from fun _ _ e => Subtype.ext e)
      simpa using hb i j k
  obtain ⟨L, hL⟩ := linearMult (S := T) (R := R) (fun x y e => hi (congrArg T.val e))
  refine ⟨L 1, hL, fun r => ?_⟩
  obtain ⟨m, p, hp, hp'⟩ := ht.powers r
  have leq (x : R) (y : T) : L (algebraMap R T x * y) = x * L y := by
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  refine ⟨m, fun i j => L (p i j), fun j => ?_, fun i j k => ?_,
    fun i j x hx => by rw [(mul_eq_zero.mp hx).resolve_left hL, mul_zero]⟩
  · have e := congrArg L (hp j)
    simp only [Function.comp_apply, ← map_pow, map_sum, leq] at e
    rw [e, mul_comm, ← leq, mul_one]
  · simpa only [Function.comp_apply, ← map_pow, leq] using congrArg L (hp' i j k)


def Good (f : ι → R) (I : Ideal R) :=
  Part (Ideal.Quotient.mk I ∘ f) (Ideal.Quotient.mk I ∘ f)

set_option maxHeartbeats 1200000 in
lemma small (f : ι → R) (C : Set (Ideal R)) (hC : IsChain (· ≤ ·) C)
    (hne : C.Nonempty) (h : Good f (sSup C)) : ∃ I ∈ C, Good f I := by
  obtain ⟨n,a,ha,hb⟩ := h
  let q := Ideal.Quotient.mk (sSup C)
  choose b hb' using fun i j => (show ∃ x, q x = a i j from Ideal.Quotient.mk_surjective _)
  let e := fun j => (∑ i, f i * b i j) - f j ^ n
  let d := fun t : ι × ι × ι => f t.2.2 ^ n * b t.1 t.2.1 - f t.2.1 ^ n * b t.1 t.2.2
  let s := Set.range e ∪ Set.range d
  have hs : Ideal.span s ≤ sSup C := by
    apply Ideal.span_le.mpr
    rintro _ (⟨j,rfl⟩|⟨⟨i,j,k⟩,rfl⟩)
    · apply Ideal.Quotient.eq.mp
      simpa only [map_sum, map_mul, map_pow, hb', q, Function.comp_apply] using
        (show q (∑ i, f i * b i j) = q (f j ^ n) by
          simp only [map_sum, map_mul, map_pow, hb']; exact ha j)
    · apply Ideal.Quotient.eq.mp
      change q (f k ^ n * b i j) = q (f j ^ n * b i k)
      simp only [map_mul, map_pow, hb']
      exact hb i j k
  have hf : (Ideal.span s).FG := Submodule.fg_span
    ((Set.finite_range e).union (Set.finite_range d))
  obtain ⟨I,hI,hi⟩ := (CompleteLattice.isCompactElement_iff_le_of_directed_sSup_le _ _).mp
    ((Submodule.fg_iff_compact _).mp hf) C hne hC.directedOn hs
  have hsub := Ideal.span_le.mp hi
  refine ⟨I,hI,n,fun i j => Ideal.Quotient.mk I (b i j),fun j => ?_,fun i j k => ?_⟩
  · have he : e j ∈ I := hsub (.inl ⟨j,rfl⟩)
    simpa only [Function.comp_apply, map_pow, map_sum, map_mul] using
      (Ideal.Quotient.eq.mpr (show (∑ i, f i * b i j) - f j ^ n ∈ I from he))
  · have he : d (i,j,k) ∈ I := hsub (.inr ⟨(i,j,k),rfl⟩)
    simpa only [Function.comp_apply, map_pow, map_mul] using
      (Ideal.Quotient.eq.mpr (show f k ^ n * b i j - f j ^ n * b i k ∈ I from he))

set_option maxHeartbeats 1200000 in
lemma zeroDivMult (f : ι → R) {c d : R} (hcd : c*d = 0)
    (h : Good f (Ideal.span {d})) : Mult f c := by
  intro n
  let q := Ideal.Quotient.mk (Ideal.span {d})
  obtain ⟨m,a,ha,hb⟩ := Part.powers h n
  choose b hb' using fun i j => (show ∃ x, q x = a i j from Ideal.Quotient.mk_surjective _)
  have lift (x y : R) (h : q x = q y) : c*x = c*y := by
    obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)
    rw [← sub_eq_zero, ← mul_sub, hz, ← mul_assoc, hcd, zero_mul]
  refine ⟨m,fun i j => c * b i j,fun j => ?_,fun i j k => ?_,fun i j x hx => ?_⟩
  · simp_rw [mul_left_comm (_ ^ n) c, ← Finset.mul_sum]
    apply lift
    simp only [map_sum, map_mul, map_pow, hb']
    exact ha j
  · rw [mul_left_comm _ c, mul_left_comm (f j ^ m) c]
    apply lift
    simp only [map_mul, map_pow, hb']
    exact hb i j k
  · change c * b i j * x = 0
    rw [mul_comm c, mul_assoc, hx, mul_zero]

set_option maxHeartbeats 1200000 in
lemma descent (φ : R →+* S) (hi : φ.IsIntegral)
    (hk : RingHom.ker φ ≤ nilradical R) (f : ι → R)
    (hp : Part (φ ∘ f) (φ ∘ f)) : Part f f := by
  classical
  let := φ.toAlgebra
  have : Algebra.IsIntegral R S := ⟨hi⟩
  by_contra bad
  have bad0 : ¬Good f ⊥ := by
    intro h
    exact bad (Part.map h (Ideal.Quotient.lift ⊥ (RingHom.id R)
      (fun a ha => show a = 0 from ha)))
  obtain ⟨P, -, hP⟩ : ∃ P, ⊥ ≤ P ∧ Maximal (fun I => ¬Good f I) P := by
    refine zorn_le_nonempty₀ {I | ¬Good f I} (fun C hC hch J hJ =>
      ⟨sSup C, ?_, fun I hI => le_sSup hI⟩) ⊥ bad0
    intro h
    obtain ⟨I,hI,hi⟩ := small f C hch ⟨J,hJ⟩ h
    exact hC hI hi
  let q := Ideal.Quotient.mk P
  have good (c : R ⧸ P) (hc : c ≠ 0) : Good (q ∘ f) (Ideal.span {c}) := by
    let ψ := (Ideal.Quotient.mk (Ideal.span {c})).comp q
    have hlt : P < RingHom.ker ψ := by
      obtain ⟨x,hx⟩ := (show ∃ x, q x = c from Ideal.Quotient.mk_surjective _)
      refine lt_of_le_not_ge (fun a ha => ?_) (fun hle => hc ?_)
      · change Ideal.Quotient.mk _ (q a) = 0
        rw [show q a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
      · rw [← hx]
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        apply hle
        change Ideal.Quotient.mk _ (q x) = 0
        rw [hx]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    exact Part.map (show Good f (RingHom.ker ψ) from not_not.mp (hP.not_prop_of_gt hlt))
      ψ.kerLift
  apply hP.prop
  have finish (c : R ⧸ P) (hc : c ≠ 0) (hm : Mult (q ∘ f) c) : Good f P :=
    patch _ c hm (good c hc)
  by_cases hprime : P.IsPrime
  · obtain ⟨Q, -, hQ, he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal S)
      (hk.trans (nilradical_le_prime P))
    subst P
    obtain ⟨c,hc,hm⟩ := domainMult (S := S ⧸ Q) Ideal.algebraMap_quotient_injective
      (Ideal.Quotient.mk (Q.comap (algebraMap R S)) ∘ f) (hp.map (Ideal.Quotient.mk Q))
    exact finish c hc hm
  · by_cases ht : P = ⊤
    · have hz (x : R ⧸ P) : x = 0 := by
        obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [ht]; trivial)
      exact ⟨1,fun _ _ => 0,fun _ => (hz _).trans (hz _).symm,
        fun _ _ _ => (hz _).trans (hz _).symm⟩
    rw [Ideal.isPrime_iff, and_iff_right ht] at hprime
    push Not at hprime
    obtain ⟨x,y,hxy,hx,hy⟩ := hprime
    exact finish (q x) (mt Ideal.Quotient.eq_zero_iff_mem.mp hx)
      (zeroDivMult _ (by rw [← map_mul]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hxy)
        (good (q y) (mt Ideal.Quotient.eq_zero_iff_mem.mp hy)))


-- 有限多个局部等式可以使用同一个指数。
lemma uniform {α : Type*} [Finite α] (P : α → ℕ → Prop)
    (h : ∀ i, ∃ n, P i n) (hm : ∀ i n d, P i n → P i (d+n)) :
    ∃ n, ∀ i, P i n := by
  choose n hn using h
  obtain ⟨m, hle⟩ := Finite.exists_le n
  exact ⟨m, fun i => by simpa [Nat.sub_add_cancel (hle i)] using hm i (n i) (m-n i) (hn i)⟩

universe u
variable {T : Scheme.{u}}

noncomputable def res {U V : T.Opens} (h : V ≤ U) : Γ(T,U) →+* Γ(T,V) :=
  (T.presheaf.map (homOfLE h).op).hom

lemma res_res {U V W : T.Opens} (h : V ≤ U) (g : W ≤ V) (x : Γ(T,U)) :
    res g (res h x) = res (g.trans h) x := by
  exact TopCat.Presheaf.restrict_restrict g h x

noncomputable def rt (U : T.Opens) : Γ(T,⊤) →+* Γ(T,U) := res le_top

lemma res_rt {V U : T.Opens} (h : V ≤ U) (x : Γ(T,⊤)) :
    res h (rt U x) = rt V x := res_res _ _ _

lemma kill [IsAffine T] (f a b : Γ(T,⊤))
    (h : rt (T.basicOpen f) a = rt (T.basicOpen f) b) :
    ∃ n : ℕ, f ^ n * a = f ^ n * b := by
  have := (isAffineOpen_top T).isLocalization_basicOpen f
  exact IsLocalization.Away.exists_of_eq (S := Γ(T,T.basicOpen f)) f h

lemma spanTop {U : T.Opens} (hU : IsAffineOpen U)
    (f : ι → Γ(T,⊤)) (hu : (⨆ i, T.basicOpen (f i)) = U) :
    ∃ x : ι → Γ(T,U), ∑ i, rt U (f i) * x i = 1 := by
  have ht : Ideal.span (Set.range (rt U ∘ f)) = ⊤ := by
    apply hU.self_le_iSup_basicOpen_iff.mp
    calc
      U = ⨆ i, T.basicOpen (f i) := hu.symm
      _ ≤ _ := by
        apply iSup_le
        intro i
        refine le_iSup_of_le ⟨_, ⟨i,rfl⟩⟩ ?_
        change T.basicOpen (f i) ≤ T.basicOpen (T.presheaf.map (homOfLE le_top).op (f i))
        rw [T.basicOpen_res, le_inf_iff]
        exact ⟨(le_iSup (fun i => T.basicOpen (f i)) i).trans_eq hu, le_rfl⟩
  obtain ⟨x,hx⟩ := Ideal.mem_span_range_iff_exists_fun.mp (ht.ge (Submodule.mem_top (x := 1)))
  exact ⟨x, by simpa [mul_comm] using hx⟩

set_option maxHeartbeats 1200000 in
lemma partOfOpen [IsAffine T] (f : ι → Γ(T,⊤)) {U : T.Opens}
    (hu : (⨆ i, T.basicOpen (f i)) = U) (hU : IsAffineOpen U) : Part f f := by
  let V := fun i => T.basicOpen (f i)
  have hv (j) : V j ≤ U := (le_iSup V j).trans_eq hu
  obtain ⟨x,hx⟩ := spanTop hU f hu
  obtain ⟨n,hn⟩ := uniform (fun ij : ι × ι => fun n => ∃ a : Γ(T,⊤),
      rt (V ij.2) a = rt (V ij.2) (f ij.2) ^ n * res (hv ij.2) (x ij.1))
    (fun ij => exists_eq_pow_mul_of_isAffineOpen T _ (isAffineOpen_top T) _ _)
    (by
      rintro ⟨i,j⟩ n d ⟨a,ha⟩
      refine ⟨f j ^ d * a, ?_⟩
      simp only [map_mul, map_pow, ha, pow_add, mul_assoc])
  choose a ha using fun i j => hn (i,j)
  have e (i j) : rt (V j) (a i j) = rt (V j) (f j) ^ n * res (hv j) (x i) := ha i j
  have he (j) : ∃ m : ℕ, f j ^ m * (∑ i, f i * a i j) = f j ^ m * f j ^ n := by
    apply kill
    change rt (V j) _ = rt (V j) _
    simp only [map_sum, map_mul, e, map_pow]
    simp_rw [mul_left_comm (rt (V j) (f _)) (_ ^ n), ← Finset.mul_sum]
    have he' := congrArg (res (hv j)) hx
    simp only [map_sum, map_mul, res_rt, map_one] at he'
    rw [he',mul_one]
  have hd (t : ι × ι × ι) : ∃ m : ℕ, (f t.2.1 * f t.2.2) ^ m *
      (f t.2.2 ^ n * a t.1 t.2.1) = (f t.2.1 * f t.2.2) ^ m *
      (f t.2.1 ^ n * a t.1 t.2.2) := by
    rcases t with ⟨i,j,k⟩
    apply kill
    let W := T.basicOpen (f j * f k)
    have r (l) (hl : W ≤ V l) := congrArg (res hl) (e i l)
    have rj := r j (by unfold W; rw [T.basicOpen_mul]; exact inf_le_left)
    have rk := r k (by unfold W; rw [T.basicOpen_mul]; exact inf_le_right)
    simp only [map_mul, map_pow, res_rt, res_res] at rj rk
    change rt W _ = rt W _
    rw [map_mul, map_mul, rj, rk, map_pow, map_pow]
    ring
  obtain ⟨m,hm⟩ := uniform (fun j m => f j ^ m * (∑ i, f i * a i j) = f j ^ m * f j ^ n)
    he (fun i m d h => by rw [pow_add, mul_assoc, h, ← mul_assoc])
  obtain ⟨l,hl⟩ := uniform (fun t : ι × ι × ι => fun m => (f t.2.1 * f t.2.2) ^ m *
      (f t.2.2 ^ n * a t.1 t.2.1) = (f t.2.1 * f t.2.2) ^ m *
      (f t.2.1 ^ n * a t.1 t.2.2)) hd
    (fun i m d h => by rw [pow_add, mul_assoc, h, ← mul_assoc])
  refine ⟨l+m+n, fun i j => f j ^ (l+m) * a i j, fun j => ?_, fun i j k => ?_⟩
  · simp_rw [mul_left_comm (f _) (_ ^ _), ← Finset.mul_sum, pow_add, mul_assoc, hm]
  · have hh := hl (i,j,k)
    simp only [mul_pow] at hh
    linear_combination (f j ^ m * f k ^ m) * hh


set_option maxHeartbeats 1200000 in
lemma openOfPart [IsAffine T] (f : ι → Γ(T,⊤)) {U : T.Opens}
    (hu : (⨆ i, T.basicOpen (f i)) = U) (h : Part f f) : IsAffineOpen U := by
  obtain ⟨n,a,ha,hb⟩ := h
  let V := fun i => T.basicOpen (f i)
  have hv (j) : V j ≤ U := (le_iSup V j).trans_eq hu
  have hunit (j) : IsUnit (rt (V j) (f j) ^ n) :=
    (RingedSpace.isUnit_res_basicOpen T.toRingedSpace (f j)).pow _
  choose b hdiv using fun i j => (hunit j).dvd (a := rt (V j) (a i j))
  have glue (i) : ∃ x : Γ(T,U), ∀ j, res (hv j) x = b i j := by
    refine (T.sheaf.existsUnique_gluing' V U (fun j => homOfLE (hv j)) hu.ge (b i) ?_).exists
    intro j k
    let W := V j ⊓ V k
    have hl : W ≤ V j := inf_le_left
    have hr : W ≤ V k := inf_le_right
    change res hl (b i j) = res hr (b i k)
    have ul := (hunit j).map (res hl)
    have ur := (hunit k).map (res hr)
    have el := congrArg (res hl) (hdiv i j)
    have er := congrArg (res hr) (hdiv i k)
    simp only [map_mul, map_pow, res_rt] at el er ul ur
    apply (ur.mul ul).mul_left_cancel
    have e := congrArg (rt W) (hb i j k)
    rw [map_mul, map_mul, el, er, map_pow, map_pow] at e
    rw [mul_assoc, e, ← mul_assoc, mul_comm (rt W (f j) ^ n)]
  choose x hx using glue
  apply isAffineOpen_of_isAffineOpen_basicOpen U (Set.range (rt U ∘ f))
  · apply (Ideal.eq_top_iff_one _).mpr
    refine Ideal.mem_span_range_iff_exists_fun.mpr ⟨x, ?_⟩
    refine T.sheaf.eq_of_locally_eq' V U (fun j => homOfLE (hv j)) hu.ge _ _ (fun j => ?_)
    change res (hv j) (∑ i, x i * rt U (f i)) = res (hv j) 1
    simp only [map_sum, map_mul, res_rt, hx, map_one]
    apply (hunit j).mul_left_cancel
    rw [mul_one, Finset.mul_sum]
    have e := congrArg (rt (V j)) (ha j)
    simp only [map_sum, map_mul, map_pow, hdiv] at e
    refine Eq.trans ?_ e
    exact Finset.sum_congr rfl fun i _ => by ring
  · rintro _ ⟨i,rfl⟩
    change IsAffineOpen (T.basicOpen (T.presheaf.map (homOfLE le_top).op (f i)))
    rw [T.basicOpen_res, inf_eq_right.mpr (hv i)]
    exact (isAffineOpen_top T).basicOpen _

set_option maxHeartbeats 1200000 in
lemma descendOpen {Y : Scheme.{u}} [IsAffine T] (p : Y ⟶ T)
    [IsIntegralHom p] [Surjective p] (U : T.Opens)
    (h : IsAffineOpen (p ⁻¹ᵁ U)) : IsAffineOpen U := by
  have : IsAffine Y := isAffine_of_isAffineHom p
  have hcu : IsCompact (U : Set T) := by
    have hh := h.isCompact.image p.continuous
    change IsCompact (p '' (p ⁻¹' (U : Set T))) at hh
    rwa [Set.image_preimage_eq _ p.surjective] at hh
  obtain ⟨s,hs,he⟩ := isCompact_and_isOpen_iff_finite_and_eq_biUnion_basicOpen.mp
    ⟨hcu, U.isOpen⟩
  let := hs.fintype
  let f := fun i : s => i.val
  have hu : (⨆ i, T.basicOpen (f i)) = U := by
    ext1
    simpa [f, TopologicalSpace.Opens.coe_iSup] using he.symm
  have hk : RingHom.ker p.appTop.hom ≤ nilradical Γ(T,⊤) := by
    intro x hx
    rw [mem_nilradical, Scheme.isNilpotent_iff_basicOpen_eq_bot]
    have hz : p.appTop x = 0 := hx
    have e : p ⁻¹ᵁ T.basicOpen x = ⊥ := by
      rw [Scheme.preimage_basicOpen_top, hz, Scheme.basicOpen_zero]
    apply bot_unique
    intro y hy
    obtain ⟨z,rfl⟩ := p.surjective y
    exact (show z ∈ (⊥ : Y.Opens) from e.le hy).elim
  apply openOfPart f hu
  apply descent p.appTop.hom (IsIntegralHom.isIntegral_app p ⊤ (isAffineOpen_top T)) hk
  refine partOfOpen _ ?_ h
  rw [← hu, Scheme.Hom.preimage_iSup]
  simp only [Scheme.preimage_basicOpen_top]
  rfl

set_option maxHeartbeats 1200000 in
lemma descendScheme {X B Y : Scheme.{u}} [IsAffine T] (j : X ⟶ T) (g : T ⟶ B)
    (p : Y ⟶ B) [IsOpenImmersion j] [IsIntegralHom p] [Surjective p]
    [IsAffine (pullback (j ≫ g) p)] : IsAffine X := by
  have : IsAffine (pullback j (pullback.fst g p)) :=
    .of_isIso (pullbackRightPullbackFstIso g p j).hom
  have h : IsAffineOpen j.opensRange := by
    apply descendOpen (pullback.fst g p)
    rw [← Scheme.Hom.opensRange_pullbackSnd]
    exact isAffineOpen_opensRange _
  have : IsAffine j.opensRange.toScheme := h
  exact .of_isIso (IsOpenImmersion.isoOfRangeEq j j.opensRange.ι Subtype.range_val.symm).hom

lemma specSurj {A D : CommRingCat.{u}} (φ : A ⟶ D) (hi : φ.hom.IsIntegral)
    (hk : RingHom.ker φ.hom ≤ nilradical A) : Surjective (Spec.map φ) := by
  let := φ.hom.toAlgebra
  have : Algebra.IsIntegral A D := ⟨hi⟩
  constructor
  change Function.Surjective (PrimeSpectrum.comap φ.hom)
  rintro ⟨P,hP⟩
  obtain ⟨Q,-,hQ,rfl⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal D)
    (hk.trans (nilradical_le_prime P))
  exact ⟨⟨Q,hQ⟩,rfl⟩

open OMA.S_mo_377840

set_option maxHeartbeats 1200000 in
lemma normProps (A : CommRingCat.{u}) :
    IsIntegralHom (affineNormalization A).hom ∧ Surjective (affineNormalization A).hom := by
  let K := (p : ↥(minimalPrimes A)) → FractionRing (A ⧸ p.val)
  let f : A →+* K := RingHom.pi fun p =>
    (algebraMap (A ⧸ p.val) (FractionRing (A ⧸ p.val))).comp (Ideal.Quotient.mk p.val)
  let := f.toAlgebra
  let φ := CommRingCat.ofHom (algebraMap A (integralClosure A K))
  have hi : φ.hom.IsIntegral := integralClosure.isIntegral
  refine ⟨(IsIntegralHom.SpecMap_iff (φ := φ)).mpr hi, specSurj φ hi ?_⟩
  intro x hx
  have h : f x = 0 := congrArg (fun y : integralClosure A K => y.val)
    (show algebraMap A (integralClosure A K) x = 0 from hx)
  change x ∈ (⊥ : Ideal A).radical
  rw [← Ideal.sInf_minimalPrimes]
  apply Ideal.mem_sInf.mpr
  intro P hP
  let p : ↥(minimalPrimes A) := ⟨P,hP⟩
  exact Ideal.Quotient.eq_zero_iff_mem.mp
    (IsFractionRing.to_map_eq_zero_iff.mp (show
      algebraMap (A ⧸ p.val) (FractionRing (A ⧸ p.val)) (Ideal.Quotient.mk p.val x) = 0
      from congrFun h p))

end Descent377840

theorem OMA.solution : type_of% @OMA.S_mo_377840.main := by
  intro A k X j hj h
  obtain ⟨hi,hs⟩ := Descent377840.normProps A
  exact Descent377840.descendScheme j (CategoryTheory.over _ (Spec A))
    (OMA.S_mo_377840.affineNormalization A).hom

