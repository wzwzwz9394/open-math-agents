import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @drdedge

-- Source: https://github.com/drdedge/open-math-agents/blob/4697bb4a63cd9c39afb246c3aeb71e300b943211/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H4.R1.H3.R1.H4.R1.H1.R1.lean
-- Source: https://github.com/drdedge/open-math-agents/blob/4827edc48d473031753b2ed0e2b5657fcf5e21f7/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H4.R1.H3.R1.H3.R1.H1.R1.H1.R1.H2.lean

/-!
# Frobenius eigenvalues on the signed new part

Work with an integral family of prime operators and a residual action
with a perfect pairing. On the new part the local Frobenius sum acts
through the bad prime operator. Passing from a common left eigenvector
to a right eigenvector recovers the required Frobenius eigenvalue even
when the residual Hecke module is not semisimple.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup
open IsDedekindDomain NumberField Ideal
open scoped MatrixGroups Classical

private lemma residueField_card_eq_prime (v : HeightOneSpectrum (RingOfIntegers ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  let p : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  let : Fact (p : ℕ).Prime := ⟨p.2⟩
  let e₁ : v.adicCompletionIntegers ℚ ≃+* ℤ_[p] :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  let e : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod p :=
    (IsLocalRing.ResidueField.mapEquiv e₁).trans PadicInt.residueField
  rw [Nat.card_congr e.toEquiv, Nat.card_zmod]

private lemma reduce_relations (n : ℕ) (v : Fin n → ℂ) (hv : v ≠ 0)
    (l : ℕ) [Fact l.Prime] :
    ∃ x : Fin n → ZMod l, x ≠ 0 ∧ ∀ r : Fin n → ℤ,
      (∑ i, (r i : ℂ) * v i) = 0 → (∑ i, (r i : ZMod l) * x i) = 0 := by
  let W : Submodule (ZMod l) (Fin n → ZMod l) :=
    { carrier := {y | ∃ r : Fin n → ℤ, (∀ i, (r i : ZMod l) = y i) ∧
          (∑ i, (r i : ℂ) * v i) = 0}
      zero_mem' := ⟨0, by simp, by simp⟩
      add_mem' := by
        rintro y z ⟨r, hr, er⟩ ⟨s, hs, es⟩
        refine ⟨r + s, ?_, ?_⟩
        · intro i
          simp only [Pi.add_apply, Int.cast_add, hr, hs]
        · simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib,
            er, es, add_zero]
      smul_mem' := by
        rintro c y ⟨r, hr, er⟩
        refine ⟨fun i => (c.val : ℤ) * r i, ?_, ?_⟩
        · intro i
          simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, hr,
            Pi.smul_apply, smul_eq_mul]
        · simp only [Int.cast_mul, mul_assoc, ← Finset.mul_sum, er, mul_zero] }
  have hW : W ≠ ⊤ := by
    intro ht
    have liftRow (i : Fin n) : ∃ r : Fin n → ℤ,
        (∀ j, (r j : ZMod l) = (1 : Matrix (Fin n) (Fin n) (ZMod l)) i j) ∧
        (∑ j, (r j : ℂ) * v j) = 0 := by
      change (fun j => (1 : Matrix (Fin n) (Fin n) (ZMod l)) i j) ∈ W
      rw [ht]
      exact Submodule.mem_top
    choose r hr using liftRow
    let B : Matrix (Fin n) (Fin n) ℤ := Matrix.of r
    have hm : (Int.castRingHom (ZMod l)).mapMatrix B = 1 := by
      ext i j
      exact (hr i).1 j
    have hc : ((Int.castRingHom ℂ).mapMatrix B).mulVec v = 0 := by
      funext i
      exact (hr i).2
    have hd : B.det = 0 := by
      by_contra hn
      apply hv
      refine Matrix.eq_zero_of_mulVec_eq_zero ?_ hc
      rw [← RingHom.map_det]
      exact Int.cast_ne_zero.mpr hn
    have h := (Int.castRingHom (ZMod l)).map_det B
    rw [hd, map_zero, hm, Matrix.det_one] at h
    exact zero_ne_one h
  obtain ⟨φ, hφ, hk⟩ := W.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hW)
  let b := Pi.basisFun (ZMod l) (Fin n)
  let x : Fin n → ZMod l := fun i => φ (b i)
  have repr (y : Fin n → ZMod l) : (∑ i, y i * x i) = φ y := by
    simpa only [b, x, map_sum, map_smul, Pi.basisFun_repr, smul_eq_mul]
      using congrArg φ (b.sum_repr y)
  have hx : x ≠ 0 := by
    intro hz
    apply hφ
    apply LinearMap.ext
    intro y
    rw [← repr y, hz]
    simp
  refine ⟨x, hx, ?_⟩
  intro r hr
  have hmem : (fun i => (r i : ZMod l)) ∈ W := ⟨r, fun _ => rfl, hr⟩
  exact (repr (fun i => (r i : ZMod l))).trans (LinearMap.mem_ker.mp (hk hmem))

private def shifted {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (a : ℤ) :
    Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => M i j - if i = j then a else 0

private lemma shifted_iff {n : ℕ} {K : Type} [Field K]
    (M : Matrix (Fin n) (Fin n) ℤ) (a : ℤ) (x : Fin n → K) :
    ((shifted M a).map (Int.castRingHom K)).mulVec x = 0 ↔
      (M.map (Int.castRingHom K)).mulVec x = (a : K) • x := by
  have h : (shifted M a).map (Int.castRingHom K) =
      M.map (Int.castRingHom K) - (a : K) • (1 : Matrix (Fin n) (Fin n) K) := by
    ext i j
    by_cases he : i = j <;> simp [shifted, Matrix.one_apply, he]
  rw [h, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]


private theorem reduce_line (n : ℕ) (T : ℕ → Matrix (Fin n) (Fin n) ℤ) (a : ℕ → ℤ)
    (S : Set ℕ) (p : ℕ) (e : ℤ) (z : Fin n → ℂ) (hz : z ≠ 0)
    (he : ∀ q ∈ S, ((T q).map (Int.castRingHom ℂ)).mulVec z = (a q : ℂ) • z)
    (hp : ((T p).map (Int.castRingHom ℂ)).mulVec z = (e : ℂ) • z)
    (l : ℕ) [Fact l.Prime] :
    ∃ w : Fin n → ZMod l, w ≠ 0 ∧
      (∀ q ∈ S, ((T q).map (Int.castRingHom (ZMod l))).mulVec w = (a q : ZMod l) • w) ∧
      ((T p).map (Int.castRingHom (ZMod l))).mulVec w = (e : ZMod l) • w := by
  obtain ⟨w,hw,rel⟩ := reduce_relations n z hz l
  have send (q : ℕ) (u : ℤ) (h : ((T q).map (Int.castRingHom ℂ)).mulVec z = (u : ℂ) • z) :
      ((T q).map (Int.castRingHom (ZMod l))).mulVec w = (u : ZMod l) • w := by
    apply (shifted_iff (T q) u w).mp
    have hq := (shifted_iff (T q) u z).mpr h
    funext i
    exact rel (fun j => shifted (T q) u i j) (congrFun hq i)
  exact ⟨w,hw,fun q hq => send q _ (he q hq),send p _ hp⟩

def H1 : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 ℚ),
  let p := Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
  ∀ M : ℕ, 0 < M → ¬ p ∣ M → ∀ a : ℕ → ℤ,
  let S := {q : ℕ | q.Prime ∧ ¬ q ∣ p * M}
  let C (N : ℕ) := CuspForm ((Gamma0 N).map (mapGL ℝ)) 2
  let U (q : ℕ) (f : ℍ → ℂ) (z : ℍ) := (q : ℂ)⁻¹*∑ j ∈ Finset.range q, f (ofComplex (((z : ℂ)+j)/q))
  let E (f : ℍ → ℂ) := ∀ q : ℕ, q.Prime → ¬ q ∣ p * M → ∀ z : ℍ, (q : ℂ)*f (ofComplex ((q : ℂ)*(z : ℂ)))+U q f z = (a q : ℂ)*f z
  let O := ∃ f : C M, f ≠ 0 ∧ E f
  ∃ (n : ℕ) (T : ℕ → Matrix (Fin n) (Fin n) ℤ),
    (∀ e : ℤ, (e = 0 ∧ O) ∨ ((e = 1 ∨ e = -1) ∧ ¬ O ∧ ∃ f : C (p * M), f ≠ 0 ∧ E f ∧ U p f = (e : ℂ) • ⇑f) →
    ∃ x : Fin n → ℂ, x ≠ 0 ∧ (∀ q ∈ S, ((T q).map (Int.castRingHom ℂ)).mulVec x = (a q : ℂ) • x) ∧
      ((T p).map (Int.castRingHom ℂ)).mulVec x = (e : ℂ) • x) ∧
    ∃ c : ℕ, ∀ (l : ℕ) [Fact l.Prime], c < l → ∀ (D : Type) [Field D] [NumberField D],
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (_ : Algebra D L),
    let G := L ≃ₐ[ℚ] L
    let k := ZMod l
    let t q := (T q).map (Int.castRingHom k)
    ∃ r : G →* Matrix (Fin n) (Fin n) k, (∃ z : L, IsPrimitiveRoot z l) ∧
      (∀ q ∈ S, ∀ g, Commute (t q) (r g)) ∧ (∀ q ∈ S, ∀ s ∈ S, Commute (t q) (t s)) ∧
      (∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver v.asIdeal) (_ : Finite (𝓞 L ⧸ Q)),
        let F := arithFrobAt ℤ G Q
        (O → ∀ i ∈ Q.inertia G, r i = 1) ∧ (¬ O →
          r F+(p : k) • r F⁻¹ = ((p : k)+1) • t p ∧
          ∃ b : LinearMap.BilinForm k (Fin n → k), b.Nondegenerate ∧
          (∀ q ∈ S, ∀ x y, b ((t q).mulVec x) y = b x ((t q).mulVec y)) ∧
          ∀ x y, b ((r F).mulVec x) ((r F).mulVec y) = (p : k)*b x y)) ∧
      ∃ B : ℕ, ∀ q : ℕ, q.Prime → B < q →
      ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (span {(q : ℤ)})) (_ : Finite (𝓞 L ⧸ Q)),
      let g := arithFrobAt ℤ G Q
      r g+(q : k) • r g⁻¹ = t q

def H2 : Prop :=
  ∀ (k : Type) [Field k] (n : ℕ) (T : ℕ → Matrix (Fin n) (Fin n) k)
    (S : Set ℕ) (a : ℕ → k) (F J : Matrix (Fin n) (Fin n) k) (p e : k),
  e ^ 2 = 1 → F * J = 1 →
  (∀ q ∈ S, Commute (T q) F) →
  (∀ q ∈ S, ∀ r ∈ S, Commute (T q) (T r)) →
  (∃ b : LinearMap.BilinForm k (Fin n → k), b.Nondegenerate ∧
    (∀ q ∈ S, ∀ x y, b ((T q).mulVec x) y = b x ((T q).mulVec y)) ∧
    ∀ x y, b (F.mulVec x) (F.mulVec y) = p * b x y) →
  ∀ x : Fin n → k, x ≠ 0 → (∀ q ∈ S, (T q).mulVec x = a q • x) →
    (F + p • J).mulVec x = ((p + 1) * e) • x →
  ∃ y : Fin n → k, y ≠ 0 ∧ (∀ q ∈ S, (T q).mulVec y = a q • y) ∧
    F.mulVec y = (e * p) • y

def H3 : Prop :=
  ∀ (G k : Type) [Group G] [Field k] (n : ℕ)
    (T : ℕ → Matrix (Fin n) (Fin n) k) (a : ℕ → k) (S : Set ℕ),
    (∃ x : Fin n → k, x ≠ 0 ∧ ∀ q ∈ S, (T q).mulVec x = a q • x) →
  ∀ ρ : G →* Matrix (Fin n) (Fin n) k, (∀ q ∈ S, ∀ g, Commute (T q) (ρ g)) →
  ∃ (A : Type) (_ : Ring A) (_ : Nontrivial A) (_ : Algebra k A) (τ : G →* A),
    (∀ i, ρ i = 1 → τ i = 1) ∧
    (∀ q ∈ S, ∀ g, ρ g + (q : k) • ρ g⁻¹ = T q →
      τ g + (q : k) • τ g⁻¹ = algebraMap k A (a q)) ∧
    ∀ (g : G) (μ : k), (∃ y : Fin n → k, y ≠ 0 ∧
      (∀ q ∈ S, (T q).mulVec y = a q • y) ∧ (ρ g).mulVec y = μ • y) →
    ∃ X : A, X ≠ 0 ∧ τ g * X = μ • X

set_option maxHeartbeats 700000 in
theorem main : H1 → H2 → H3 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro geometry second restrictAction v p M hM hpM a x y hxy N U E old W P hex
  let S : Set ℕ := {q | q.Prime ∧ ¬ q ∣ N}
  have hp : p.Prime := by
    unfold p
    rw [residueField_card_eq_prime v]
    exact (Rat.HeightOneSpectrum.primesEquiv v).2
  have hN : 0 < N := Nat.mul_pos hp.pos hM
  obtain ⟨n,T,liftLine,c,action⟩ := geometry v M hM hpM a
  have complexLine (e : ℤ) (h : P e) :
      ∃ z : Fin n → ℂ, z ≠ 0 ∧
        (∀ q ∈ S, ((T q).map (Int.castRingHom ℂ)).mulVec z = (a q : ℂ) • z) ∧
        ((T p).map (Int.castRingHom ℂ)).mulVec z = (e : ℂ) • z := by
    apply liftLine e
    rcases h with h | ⟨hs, ho, f, hf, he, hu⟩
    · exact Or.inl h
    · exact Or.inr ⟨hs, ho, f, hf, he, funext (fun z => (hu z).1)⟩
  refine ⟨c, ?_⟩
  intro l hl hlc D _ _
  obtain ⟨L, hL, hn, hg, hd, r, hζ, hc, hcomm, hloc, B, hfrob⟩ := action l hlc D
  let t := fun q => (T q).map (Int.castRingHom (ZMod l))
  let α := fun q => (a q : ZMod l)
  have line (e : ℤ) (he : P e) :
      ∃ z : Fin n → ZMod l, z ≠ 0 ∧
        (∀ q ∈ S, (t q).mulVec z = α q • z) ∧ (t p).mulVec z = (e : ZMod l) • z := by
    obtain ⟨z, hz, good, atp⟩ := complexLine e he
    exact reduce_line n T a S p e z hz good atp l
  obtain ⟨e₀,h₀⟩ := hex
  obtain ⟨z, hz, hgood, _⟩ := line e₀ h₀
  let G := L ≃ₐ[ℚ] L
  obtain ⟨A, hA, hne, hal, τ, hker, htr, hev⟩ :=
    restrictAction G (ZMod l) n t α S ⟨z,hz,hgood⟩ r hc
  refine ⟨L,hL,hn,hg,hd,hζ,A,hA,hne,hal,τ,⟨max B N,?_⟩,?_⟩
  · intro q hq hgt Q hQ hov hfin g
    have hqS : q ∈ S := ⟨hq, fun h => not_lt_of_ge (Nat.le_of_dvd hN h)
      (lt_of_le_of_lt (le_max_right _ _) hgt)⟩
    exact htr q hqS g (hfrob q hq (lt_of_le_of_lt (le_max_left _ _) hgt) Q hQ hov hfin)
  · intro Q hQ hov hfin e he
    obtain ⟨hu,hf⟩ := hloc Q hQ hov hfin
    constructor
    · intro he0 i hi
      have ho : old := by
        rcases he with h | ⟨hs, _⟩
        · exact h.2
        · omega
      exact hker i (hu ho i hi)
    · intro he0
      obtain ⟨w,hw,hwg,hwp⟩ := line e he
      have he' : (e = 1 ∨ e = -1) ∧ ¬old := by
        rcases he with h | h
        · exact (he0 h.1).elim
        · exact ⟨h.1, h.2.1⟩
      obtain ⟨hfrobp, hb⟩ := hf he'.2
      let F := arithFrobAt ℤ G Q
      have he2 : (e : ZMod l) ^ 2 = 1 := by
        rcases he'.1 with h | h <;> rw [h] <;> norm_num
      have hi : r F * r F⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      apply hev F
      apply second (ZMod l) n t S α (r F) (r F⁻¹) (p : ZMod l) (e : ZMod l) he2 hi
        (fun q hq => hc q hq F) hcomm hb w hw hwg
      rw [hfrobp, Matrix.smul_mulVec]
      change ((p : ZMod l) + 1) • (t p).mulVec w = _
      rw [hwp, smul_smul]

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1
