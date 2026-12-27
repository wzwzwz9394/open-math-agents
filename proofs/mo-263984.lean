import OMAStatements.S_mo_263984
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_263984

variable {R A B : Type} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

lemma split (d : A →ₗ[R] B) [Module.Projective R (LinearMap.range d)] :
    ∃ (s : LinearMap.range d →ₗ[R] A) (p : A →ₗ[R] LinearMap.ker d),
      (∀ b, d (s b) = b) ∧ (∀ z : LinearMap.ker d, p z = z) := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property d.rangeRestrict LinearMap.id
    d.surjective_rangeRestrict
  have h1 : ∀ b, d (s b) = b := fun b => congr(($hs b).1)
  refine ⟨s, LinearMap.codRestrict _ (LinearMap.id - s ∘ₗ d.rangeRestrict) ?_, h1, ?_⟩
  · intro x
    simp [h1]
  · intro z
    have : d.rangeRestrict (z : A) = 0 := Subtype.ext z.2
    apply Subtype.ext
    simp [this]

lemma projKer (d : A →ₗ[R] B) [Module.Projective R A] [Module.Projective R (LinearMap.range d)] :
    Module.Projective R (LinearMap.ker d) := by
  obtain ⟨-, p, -, h⟩ := split d
  exact .of_split (LinearMap.ker d).subtype p (LinearMap.ext h)

-- One half of a chain map: `f0` extends `φ0` on the cycles and is compatible with any extension
-- of `φ1`.
lemma half (d0 : A →ₗ[R] B) (d1 : B →ₗ[R] A) (h10 : d1 ∘ₗ d0 = 0)
    [Module.Projective R (LinearMap.range d0)]
    (φ0 : LinearMap.ker d0 →ₗ[R] LinearMap.ker d0) (φ1 : LinearMap.ker d1 →ₗ[R] LinearMap.ker d1)
    (h1 : ∀ z : LinearMap.ker d1, (z : B) ∈ LinearMap.range d0 → (φ1 z : B) ∈ LinearMap.range d0) :
    ∃ f0 : A →ₗ[R] A, (∀ z : LinearMap.ker d0, f0 z = φ0 z) ∧
      ∀ f1 : B →ₗ[R] B, (∀ z : LinearMap.ker d1, f1 z = φ1 z) → d0 ∘ₗ f0 = f1 ∘ₗ d0 := by
  obtain ⟨s, p, hs, hp⟩ := split d0
  have hle := LinearMap.range_le_ker_iff.2 h10
  let ψ := LinearMap.codRestrict _ ((LinearMap.ker d1).subtype ∘ₗ φ1 ∘ₗ Submodule.inclusion hle)
    fun b => h1 _ b.2
  refine ⟨(LinearMap.ker d0).subtype ∘ₗ φ0 ∘ₗ p + s ∘ₗ ψ ∘ₗ d0.rangeRestrict, fun z => ?_,
    fun f1 hf1 => ?_⟩
  · have : d0.rangeRestrict (z : A) = 0 := Subtype.ext z.2
    simp [this, hp]
  · ext x
    have e3 : (ψ (d0.rangeRestrict x) : B) = f1 (d0 x) := (hf1 ⟨d0 x, hle ⟨x, rfl⟩⟩).symm
    simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, hs, e3, Submodule.subtype_apply,
      LinearMap.map_coe_ker, zero_add]

lemma htpy (d0 : A →ₗ[R] B) (d1 : B →ₗ[R] A)
    [Module.Projective R (LinearMap.range d0)] [Module.Projective R (LinearMap.range d1)]
    (f0 : A →ₗ[R] A) (h : ∀ z, d0 z = 0 → f0 z ∈ LinearMap.range d1) :
    ∃ t : A →ₗ[R] B, ∀ z, d0 z = 0 → d1 (t z) = f0 z := by
  obtain ⟨_, p, _, hp⟩ := split d0
  obtain ⟨s, _, hs, _⟩ := split d1
  exact ⟨s ∘ₗ LinearMap.codRestrict _ (f0 ∘ₗ (LinearMap.ker d0).subtype) (fun z => h z z.2) ∘ₗ p,
    fun z hz => by simp [hs, hp ⟨z, hz⟩]; rfl⟩

-- A map that is bijective on homology has an inverse there, given on the cycles.
lemma inv (d0 : A →ₗ[R] B) (d1 : B →ₗ[R] A) [Module.Projective R (LinearMap.ker d0)]
    (f0 : A →ₗ[R] A) (hk : ∀ z, d0 z = 0 → d0 (f0 z) = 0)
    (hi : ∀ z, d0 z = 0 → f0 z ∈ LinearMap.range d1 → z ∈ LinearMap.range d1)
    (hs : ∀ w, d0 w = 0 → ∃ z, d0 z = 0 ∧ f0 z - w ∈ LinearMap.range d1) :
    ∃ φ : LinearMap.ker d0 →ₗ[R] LinearMap.ker d0,
      (∀ z : LinearMap.ker d0, (z : A) ∈ LinearMap.range d1 → (φ z : A) ∈ LinearMap.range d1) ∧
      (∀ z : LinearMap.ker d0, f0 (φ z) - z ∈ LinearMap.range d1) := by
  obtain ⟨φ, h⟩ := Module.projective_lifting_property
    ((Submodule.mkQ _ : _ →ₗ[R] H d0 d1) ∘ₗ
      LinearMap.codRestrict _ (f0 ∘ₗ (LinearMap.ker d0).subtype) fun z => hk z z.2)
    (Submodule.mkQ _) fun w => by
      obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ w
      obtain ⟨z, hz, h⟩ := hs w w.2
      exact ⟨⟨z, hz⟩, (Submodule.Quotient.eq _).2 h⟩
  have e : ∀ z : LinearMap.ker d0, f0 (φ z) - z ∈ LinearMap.range d1 := fun z =>
    ((Submodule.Quotient.eq _).1 (LinearMap.congr_fun h z) :)
  exact ⟨φ, fun z hz => hi _ (φ z).2 (by simpa using Submodule.add_mem _ (e z) hz), e⟩

lemma lin (f : ℤ →ₗ[ℤ] ℤ) (x : ℤ) : f x = x * f 1 := by
  simpa using f.map_smul x 1

lemma partOne (d0 : A →ₗ[R] B) (d1 : B →ₗ[R] A) [Module.Projective R (LinearMap.ker d0)]
    (p0 : H d0 d1 →ₗ[R] H d0 d1) : ∃ φ : LinearMap.ker d0 →ₗ[R] LinearMap.ker d0,
      (∀ z : LinearMap.ker d0, (z : A) ∈ LinearMap.range d1 → (φ z : A) ∈ LinearMap.range d1) ∧
      ∀ z, (Submodule.Quotient.mk (φ z) : H d0 d1) = p0 (Submodule.Quotient.mk z) := by
  obtain ⟨φ, h⟩ := Module.projective_lifting_property (Submodule.mkQ _)
    (p0 ∘ₗ Submodule.mkQ _) (Submodule.mkQ_surjective _)
  refine ⟨φ, fun z hz => ?_, LinearMap.congr_fun h⟩
  have e : (Submodule.Quotient.mk z : H d0 d1) = 0 := (Submodule.Quotient.mk_eq_zero _).2 hz
  simpa [e] using LinearMap.congr_fun h z

end OMA_Helpers

open OMA_Helpers OMA.S_mo_263984 in
theorem OMA.solution : type_of% @OMA.S_mo_263984.main := by
  refine ⟨?_, ?_⟩
  · intro R C0 C1 _ _ _ _ _ _ _ d0 d1 h10 h01 _ _
    have := projKer d0
    have := projKer d1
    have sq : ∀ f0 f1 g0 g1, IsChain d0 d1 f0 f1 → IsChain d0 d1 g0 g1 → ZeroH d0 d1 f0 f1 →
        ZeroH d0 d1 g0 g1 → Null d0 d1 (g0 ∘ₗ f0) (g1 ∘ₗ f1) := by
      intro f0 f1 g0 g1 hf hg zf zg
      obtain ⟨t0, ht0⟩ := htpy d0 d1 f0 zf.1
      obtain ⟨t1, ht1⟩ := htpy d1 d0 f1 zf.2
      obtain ⟨s0, hs0⟩ := htpy d0 d1 g0 zg.1
      obtain ⟨s1, hs1⟩ := htpy d1 d0 g1 zg.2
      have k10 : ∀ x, d1 (d0 x) = 0 := LinearMap.congr_fun h10
      have k01 : ∀ x, d0 (d1 x) = 0 := LinearMap.congr_fun h01
      have F0 : ∀ x, d0 (f0 x) = f1 (d0 x) := LinearMap.congr_fun hf.1
      have F1 : ∀ x, d1 (f1 x) = f0 (d1 x) := LinearMap.congr_fun hf.2
      have G0 : ∀ x, d0 (g0 x) = g1 (d0 x) := LinearMap.congr_fun hg.1
      have G1 : ∀ x, d1 (g1 x) = g0 (d1 x) := LinearMap.congr_fun hg.2
      refine ⟨g1 ∘ₗ t0 + s0 ∘ₗ (f0 - d1 ∘ₗ t0 - t1 ∘ₗ d0),
        g0 ∘ₗ t1 + s1 ∘ₗ (f1 - d0 ∘ₗ t1 - t0 ∘ₗ d1), ?_, ?_⟩
      · ext x
        have e1 := hs0 (f0 x - d1 (t0 x) - t1 (d0 x)) (by
          simp [F0, k01, ht1 _ (k10 x)])
        simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_add, e1, G1,
          ht1 _ (k10 x), k10, sub_self, map_zero]
        simp only [map_sub]
        abel
      · ext x
        have e1 := hs1 (f1 x - d0 (t1 x) - t0 (d1 x)) (by
          simp [F1, k10, ht0 _ (k01 x)])
        simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_add, e1, G0,
          ht0 _ (k01 x), k01, sub_self, map_zero]
        simp only [map_sub]
        abel
    refine ⟨fun p0 p1 => ?_, sq, fun f0 f1 hf i0 s0 i1 s1 => ?_⟩
    · obtain ⟨φ0, a0, b0⟩ := partOne d0 d1 p0
      obtain ⟨φ1, a1, b1⟩ := partOne d1 d0 p1
      obtain ⟨f0, c0, e0⟩ := half d0 d1 h10 φ0 φ1 a1
      obtain ⟨f1, c1, e1⟩ := half d1 d0 h01 φ1 φ0 a0
      exact ⟨f0, f1, ⟨e0 f1 c1, e1 f0 c0⟩, fun z => by simp [c0, b0], fun z => by simp [c1, b1]⟩
    · have F0 : ∀ x, d0 (f0 x) = f1 (d0 x) := LinearMap.congr_fun hf.1
      have F1 : ∀ x, d1 (f1 x) = f0 (d1 x) := LinearMap.congr_fun hf.2
      have K0 : ∀ z, d0 z = 0 → d0 (f0 z) = 0 := fun z hz => by rw [F0, hz, map_zero]
      have K1 : ∀ z, d1 z = 0 → d1 (f1 z) = 0 := fun z hz => by rw [F1, hz, map_zero]
      obtain ⟨φ0, a0, b0⟩ := inv d0 d1 f0 K0 i0 s0
      obtain ⟨φ1, a1, b1⟩ := inv d1 d0 f1 K1 i1 s1
      obtain ⟨g0, c0, e0⟩ := half d0 d1 h10 φ0 φ1 a1
      obtain ⟨g1, c1, e1⟩ := half d1 d0 h01 φ1 φ0 a0
      have G0 : ∀ x, d0 (g0 x) = g1 (d0 x) := LinearMap.congr_fun (e0 g1 c1)
      have G1 : ∀ x, d1 (g1 x) = g0 (d1 x) := LinearMap.congr_fun (e1 g0 c0)
      have r0 : ∀ z, d0 z = 0 → f0 (g0 z) - z ∈ LinearMap.range d1 := fun z hz => by
        simpa [← c0] using b0 ⟨z, hz⟩
      have r1 : ∀ z, d1 z = 0 → f1 (g1 z) - z ∈ LinearMap.range d0 := fun z hz => by
        simpa [← c1] using b1 ⟨z, hz⟩
      have l0 : ∀ z, d0 z = 0 → g0 (f0 z) - z ∈ LinearMap.range d1 := fun z hz =>
        i0 _ (by simp [G0, F0, hz]) (by simpa using r0 _ (K0 z hz))
      have l1 : ∀ z, d1 z = 0 → g1 (f1 z) - z ∈ LinearMap.range d0 := fun z hz =>
        i1 _ (by simp [G1, F1, hz]) (by simpa using r1 _ (K1 z hz))
      -- square zero, applied to `u` and `-u`
      have N := fun u0 u1 (hu : IsChain d0 d1 u0 u1) (zu : ZeroH d0 d1 u0 u1) =>
        sq u0 u1 (-u0) (-u1) hu ⟨by simp [hu.1], by simp [hu.2]⟩ zu
          (by simpa [ZeroH] using zu)
      refine ⟨g0 + g0 - g0 ∘ₗ f0 ∘ₗ g0, g1 + g1 - g1 ∘ₗ f1 ∘ₗ g1,
        ⟨by ext x; simp [F0, G0], by ext x; simp [F1, G1]⟩, ?_, ?_⟩
      · convert N (f0 ∘ₗ g0 - LinearMap.id) (f1 ∘ₗ g1 - LinearMap.id)
          ⟨by ext x; simp [F0, G0], by ext x; simp [F1, G1]⟩ ⟨r0, r1⟩ using 1 <;>
          (ext x; simp; abel)
      · convert N (g0 ∘ₗ f0 - LinearMap.id) (g1 ∘ₗ f1 - LinearMap.id)
          ⟨by ext x; simp [F0, G0], by ext x; simp [F1, G1]⟩ ⟨l0, l1⟩ using 1 <;>
          (ext x; simp; abel)
  · intro n hn d0 d1 h0 h1
    have odd : ∀ g0 g1, OddChain d0 d1 g0 g1 ↔ g0 = 0 := by
      subst h0 h1
      exact fun g0 g1 => by simp [OddChain, LinearMap.ext_ring_iff, hn, lin g0 n]
    refine ⟨?_, ?_, ?_, ?_, odd, ?_, fun g0 g1 k0 k1 hg hk => ?_⟩
    · let φ := (Int.castAddHom (ZMod n)).toIntLinearMap ∘ₗ (LinearMap.ker d0).subtype
      have hs : Function.Surjective φ := fun y =>
        let ⟨x, hx⟩ := ZMod.intCast_surjective y
        ⟨⟨x, by simp [h0]⟩, hx⟩
      have hk : (LinearMap.range d1).comap (LinearMap.ker d0).subtype = LinearMap.ker φ := by
        ext z
        change (∃ y, d1 y = (z : ℤ)) ↔ (((z : ℤ) : ZMod n) = 0)
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd, h1]
        constructor <;> rintro ⟨y, hy⟩ <;> exact ⟨y, by simpa using hy.symm⟩
      exact ⟨((Submodule.quotEquivOfEq _ _ hk).trans (φ.quotKerEquivOfSurjective hs)).toAddEquiv⟩
    · have : Subsingleton (LinearMap.ker d1) := ⟨fun a b => Subtype.ext <| by
        have ha := a.2; have hb := b.2; simp [h1, hn] at ha hb; rw [ha, hb]⟩
      exact (Submodule.mkQ_surjective _).subsingleton
    all_goals subst h0 h1
    · intro f0 f1
      simp [S_mo_263984.IsChain, LinearMap.ext_ring_iff, lin f0 n, hn, eq_comm]
    · intro f
      constructor
      · rintro ⟨s0, s1, h, -⟩
        exact ⟨s0 1, by simpa using LinearMap.congr_fun h 1⟩
      · rintro ⟨k, hk⟩
        refine ⟨k • LinearMap.id, 0, ?_, ?_⟩ <;> ext <;> simp [hk, mul_comm]
    · intro g1
      constructor
      · rintro ⟨s0, s1, -, h⟩
        exact ⟨s1 1 - s0 1, by simpa [lin s0 n, mul_sub] using LinearMap.congr_fun h 1⟩
      · rintro ⟨k, hk⟩
        refine ⟨0, k • LinearMap.id, ?_, ?_⟩ <;> ext <;> simp [hk]
    · simp [(odd _ _).1 hg, (odd _ _).1 hk]
