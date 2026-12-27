import OMAReductions.R_SerreUniformity_serre_uniformity_variants_bound_37_R1
import Mathlib

/-!
# The effective Serre bridge via one transvection

The only input using the assumed uniform tail asks for one p-cycle
under one Galois element on geometric p-torsion. Three further inputs
are the absence of invariant lines, determinant surjectivity and an
upper bound of p² on the number of geometric torsion points.

Taking successive differences along the cycle constructs a pair
realizing an elementary transvection. Its linear independence supplies
the matching lower bound on cardinality. We generate all invertible
matrices using composition alone, without classifying maximal subgroups.
-/

namespace OMA.R_SerreUniformity_serre_uniformity_variants_bound_37_R1_H2_R2

open SerreUniformity
open scoped Classical

section Generation

variable {p : ℕ} [Fact p.Prime]
variable (R : ZMod p → ZMod p → ZMod p → ZMod p → Prop)
variable (mul : ∀ {a b c d e f g h}, R a b c d → R e f g h →
    R (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h))

include mul in
lemma upper (one : R 1 1 0 1) (t : ZMod p) : R 1 t 0 1 := by
  have aux (n : ℕ) : R 1 (↑n+1) 0 1 := by
    induction n with
    | zero => simpa using one
    | succ n ih =>
      simpa [add_comm] using mul ih one
  simpa using aux (t-1).val

/- Normalize an element moving the first line to an antidiagonal
matrix W. Its square is a nonzero scalar, so a power of W² removes
the scalar in W U(s) W and leaves a lower transvection. -/
include mul in
lemma lower (up : ∀ t, R 1 t 0 1)
    (move : ∃ a b c d, R a b c d ∧ c ≠ 0 ∧ a*d-b*c ≠ 0) (t : ZMod p) :
    R 1 0 t 1 := by
  obtain ⟨a,b,c,d,h,hc,hd⟩ := move
  let u := b - a*d/c
  have hu : u ≠ 0 := by
    intro he
    have := (eq_div_iff hc).mp (sub_eq_zero.mp he)
    exact hd (by linear_combination -this)
  have w : R 0 u c 0 := by
    unfold u
    convert mul (mul (up (-a/c)) h) (up (-d/c)) using 1 <;> field_simp <;> ring
  let z := u*c
  have hz : z ≠ 0 := mul_ne_zero hu hc
  have diag : R z 0 0 z := by
    simpa [z,mul_comm] using mul w w
  have scalar (n : ℕ) : R (z^n) 0 0 (z^n) := by
    induction n with
    | zero => simpa using up 0
    | succ n ih => simpa [pow_succ] using mul ih diag
  have inv : z * z^(p-2) = 1 := by
    rw [← pow_succ', show p-2+1 = p-1 by have := (Fact.out : p.Prime).two_le; omega]
    exact ZMod.pow_card_sub_one_eq_one hz
  have step : R z 0 (t*z) z := by
    unfold z
    convert mul (mul w (up (t*u/c))) w using 1 <;> field_simp <;> ring
  simpa [mul_assoc,inv] using mul step (scalar (p-2))

/- With a nonzero lower-left entry, three alternating transvections
suffice. One extra row operation puts a triangular matrix in this case. -/
include mul in
lemma special (up : ∀ t, R 1 t 0 1) (lo : ∀ t, R 1 0 t 1)
    (a b c d : ZMod p) (det : a*d-b*c = 1) : R a b c d := by
  have pivot (x y z w : ZMod p) (hz : z ≠ 0) (h : x*w-y*z = 1) : R x y z w := by
    have m : R x ((x*w-1)/z) z w := by
      convert mul (mul (up ((x-1)/z)) (lo z)) (up ((w-1)/z)) using 1 <;> field_simp <;> ring
    rwa [show (x*w-1)/z = y from (div_eq_iff hz).mpr (by linear_combination h)] at m
  by_cases hc : c = 0
  · subst c
    have ha : a ≠ 0 := by intro he; simp [he] at det
    have m := pivot a b a (b+d) ha (by linear_combination det)
    convert mul (lo (-1)) m using 1 <;> ring
  · exact pivot _ _ _ _ hc det

include mul in
theorem generate (one : R 1 1 0 1)
    (move : ∃ a b c d, R a b c d ∧ c ≠ 0 ∧ a*d-b*c ≠ 0)
    (dets : ∀ z, z ≠ 0 → ∃ a b c d, R a b c d ∧ a*d-b*c = z)
    (a b c d : ZMod p) (det : a*d-b*c ≠ 0) : R a b c d := by
  have up := upper R mul one
  have sl := special R mul up (lower R mul up move)
  let z := a*d-b*c
  have hz : z ≠ 0 := det
  obtain ⟨e,f,g,h,m,hm⟩ := dets z hz
  have left := sl ((a*h-b*g)/z) ((b*e-a*f)/z) ((c*h-d*g)/z) ((d*e-c*f)/z) (by
    field_simp
    unfold z at hm ⊢
    linear_combination (a*d-b*c)*hm)
  convert mul left m using 1 <;> field_simp
  · linear_combination -a*hm
  · linear_combination -b*hm
  · linear_combination -c*hm
  · linear_combination -d*hm

end Generation

lemma coordinates {p : ℕ} [Fact p.Prime]
    (f : (ZMod p × ZMod p) ≃+ (ZMod p × ZMod p)) :
    ∃ a b c d : ZMod p, a*d-b*c ≠ 0 ∧
      ∀ x y, f (x,y) = (a*x+b*y, c*x+d*y) := by
  obtain ⟨a,c,hac⟩ : ∃ a c, f (1,0) = (a,c) := ⟨_,_,rfl⟩
  obtain ⟨b,d,hbd⟩ : ∃ b d, f (0,1) = (b,d) := ⟨_,_,rfl⟩
  have act (x y : ZMod p) : f (x,y) = (a*x+b*y, c*x+d*y) := by
    have split : (x,y) = x.val • ((1,0) : ZMod p × ZMod p) + y.val • ((0,1) : ZMod p × ZMod p) := by
      ext <;> simp [nsmul_eq_mul]
    rw [split, map_add, map_nsmul, map_nsmul, hac, hbd]
    ext <;> simp [nsmul_eq_mul, mul_comm]
  refine ⟨a,b,c,d,?_,act⟩
  intro bad
  have z : (d,-c) = (0 : ZMod p × ZMod p) := by
    apply f.map_eq_zero_iff.mp
    rw [act]
    ext <;> simp <;> first | ring1 | linear_combination bad
  have w : (b,-a) = (0 : ZMod p × ZMod p) := by
    apply f.map_eq_zero_iff.mp
    rw [act]
    ext <;> simp <;> first | ring1 | linear_combination -bad
  have h0 : f (1,0) = 0 := by
    simp at z w
    simp [hac,w.2,z.2]
  simpa using f.map_eq_zero_iff.mp h0


lemma frame {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [Finite V] (card : Nat.card V ≤ p^2) (g : V ≃+ V) (Q : V)
    (move : g Q ≠ Q) (step : g (g Q) - g Q = g Q - Q) :
    ∃ e : (ZMod p × ZMod p) ≃+ V, ∀ x y, g (e (x,y)) = e (x+y,y) := by
  let P := g Q - Q
  have pn : P ≠ 0 := sub_ne_zero.mpr move
  have gp : g P = P := by unfold P; rw [map_sub,step]
  have gq : g Q = P+Q := by unfold P; abel
  have lin (x : ZMod p) (v : V) : g (x • v) = x • g v := by
    have cast (w : V) : x • w = x.val • w := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
    rw [cast, map_nsmul, ← cast]
  let F : (ZMod p × ZMod p) →+ V :=
    { toFun := fun v => v.1 • P + v.2 • Q
      map_zero' := by simp
      map_add' := by intro u v; simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel }
  have act (x y : ZMod p) : g (F (x,y)) = F (x+y,y) := by
    change g (x • P + y • Q) = (x+y) • P + y • Q
    rw [map_add,lin,lin,gp,gq,smul_add,add_smul,add_assoc]
  have ker (v : ZMod p × ZMod p) (h : F v = 0) : v = 0 := by
    obtain ⟨x,y⟩ := v
    have h' := act x y
    rw [h,map_zero] at h'
    change 0 = (x+y) • P + y • Q at h'
    change x • P + y • Q = 0 at h
    rw [add_smul,add_right_comm,h,zero_add] at h'
    have hy := (smul_eq_zero.mp h'.symm).resolve_right pn
    rw [hy,zero_smul,add_zero] at h
    exact Prod.ext ((smul_eq_zero.mp h).resolve_right pn) hy
  have bij : Function.Bijective F := by
    rw [Nat.bijective_iff_injective_and_card]
    have inj : Function.Injective F :=
      fun x y h => sub_eq_zero.mp (ker (x-y) (by rw [map_sub,h,sub_self]))
    refine ⟨inj, le_antisymm (Nat.card_le_card_of_injective F inj) ?_⟩
    rw [Nat.card_prod,Nat.card_zmod,← sq]
    exact card
  exact ⟨AddEquiv.ofBijective F bij,act⟩

lemma induced {A : Type*} [AddCommGroup A] {p : ℕ}
    [Finite (AddSubgroup.torsionBy A (p : ℤ))]
    (f : A →+ A) (inj : Function.Injective f) :
    let T := AddSubgroup.torsionBy A (p : ℤ)
    ∃ g : T ≃+ T, ∀ P : T, (g P).val = f P.val := by
  intro T
  let G : T →+ T :=
    { toFun := fun P => ⟨f P.val, AddSubgroup.torsionBy.nsmul_iff.mpr (by
        rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp P.property, map_zero])⟩
      map_zero' := Subtype.ext (map_zero f)
      map_add' := fun x y => Subtype.ext (map_add f x.val y.val) }
  have injG : Function.Injective G := fun x y h =>
    Subtype.ext (inj (congrArg Subtype.val h))
  exact ⟨AddEquiv.ofBijective G ((Nat.bijective_iff_injective_and_card G).mpr ⟨injG,rfl⟩), fun _ => rfl⟩

/-- From one orbit of length p we obtain a vector of nilpotent height two
for g−1. There is no need to know how g acts on the other orbits. -/
lemma cycle {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (g : V ≃+ V) (Q : V) (move : g Q ≠ Q) (period : g^[p] Q = Q) :
    ∃ v : V, g v ≠ v ∧ g (g v) - g v = g v - v := by
  classical
  let : Nontrivial V := ⟨g Q,Q,move⟩
  let : CharP (Module.End (ZMod p) V) p :=
    CharP.of_ringHom_of_ne_zero (algebraMap (ZMod p) _) p (Fact.out : p.Prime).ne_zero
  let L : Module.End (ZMod p) V := g.toAddMonoidHom.toZModLinearMap p
  let D := L - 1
  have vanish : D^[p] Q = 0 := by
    rw [← Module.End.pow_apply, show D = L-1 from rfl,
      sub_pow_char_of_commute p (Commute.one_right L), one_pow, LinearMap.sub_apply,
      Module.End.one_apply, Module.End.pow_apply]
    exact sub_eq_zero.mpr period
  have ex : ∃ n : ℕ, D^[n] (D Q) = 0 := by
    refine ⟨p-1, ?_⟩
    rw [← Function.iterate_succ_apply, show (p-1).succ = p by have := (Fact.out : p.Prime).pos; omega, vanish]
  have h := Nat.find_spec ex
  have nz : Nat.find ex ≠ 0 := by
    intro e
    rw [e] at h
    exact move (sub_eq_zero.mp h)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero nz
  have last : D^[k] (D Q) ≠ 0 := Nat.find_min ex (by omega : k < Nat.find ex)
  rw [hk, Function.iterate_succ_apply', ← Function.iterate_succ_apply,
    Function.iterate_succ_apply' D k Q] at h
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply'] at last
  refine ⟨D^[k] Q, sub_ne_zero.mp last, ?_⟩
  change g (g (D^[k] Q) - D^[k] Q) - (g (D^[k] Q) - D^[k] Q) = 0 at h
  rw [map_sub] at h
  exact sub_eq_zero.mp h

/-- One geometric torsion point has orbit length p under some Galois element.
Only this input uses the assumed eventual bound. -/
def H1 : Prop :=
  ∀ C : ℕ,
    (∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmJInvariants →
      ∀ p : ℕ, p.Prime → C < p → HasFullTorsionAction E p) →
    ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmJInvariants →
      ∀ p : ℕ, p.Prime → 37 < p → p ≤ C →
      let T := AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ)
      ∃ (Q : T) (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
        let g := WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom
        g Q.val ≠ Q.val ∧ g^[p] Q.val = Q.val

/-- No nonzero torsion point generates a Galois-stable line. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmJInvariants →
    ∀ p : ℕ, p.Prime → 37 < p →
    let T := AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ)
    ∀ P : T, P ≠ 0 → ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      ∀ n : ℕ, WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom P.val ≠ n • P.val

/-- Prescribing the determinant only on the two basis vectors. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmJInvariants →
    ∀ p : ℕ, p.Prime → 37 < p →
    let T := AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ)
    ∀ e : (ZMod p × ZMod p) ≃+ T,
    ∀ z : ZMod p, z ≠ 0 → ∃ a b c d : ZMod p, a*d-b*c = z ∧
      ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        let g := WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom
        g (e (1,0)).val = (e (a,c)).val ∧ g (e (0,1)).val = (e (b,d)).val

/-- Only the upper bound on geometric p-torsion is required. -/
def H4 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∀ p : ℕ, p.Prime → 37 < p →
    let T := AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ)
    Finite T ∧ Nat.card T ≤ p^2

theorem main : H1 → H2 → H3 → H4 → OMA.R_SerreUniformity_serre_uniformity_variants_bound_37_R1.H2 := by
  intro orbit irreducible determinant size C tail E _ hE p hp h37 hC
  let : Fact p.Prime := ⟨hp⟩
  let T := AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ)
  have card : Nat.card T ≤ p^2 := (size E p hp h37).2
  let : Finite T := (size E p hp h37).1
  let : Module (ZMod p) T := AddSubgroup.torsionBy.zmodModule
  have lift (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
      ∃ g : T ≃+ T, ∀ P : T, (g P).val = WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom P.val :=
    induced (p := p) _ (WeierstrassCurve.Affine.Point.map_injective (W' := E) σ.toAlgHom)
  obtain ⟨Q,τ,hmove,hstep⟩ := orbit C tail E hE p hp h37 hC
  obtain ⟨g,hg⟩ := lift τ
  have moved : g Q ≠ Q := fun h => hmove ((hg Q).symm.trans (congrArg Subtype.val h))
  have period : g^[p] Q = Q := by
    apply Subtype.ext
    have it (n : ℕ) : (g^[n] Q).val =
        (WeierstrassCurve.Affine.Point.map (W' := E) τ.toAlgHom)^[n] Q.val := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hg,ih]
    exact (it p).trans hstep
  obtain ⟨v,hv,step⟩ := cycle (p := p) g Q moved period
  obtain ⟨e,he⟩ := frame (p := p) card g v hv step
  have hτ (x y : ZMod p) : WeierstrassCurve.Affine.Point.map (W' := E) τ.toAlgHom (e (x,y)).val = (e (x+y,y)).val := by
    rw [← hg,he]
  have mat (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
      ∃ a b c d : ZMod p, a*d-b*c ≠ 0 ∧
        ∀ x y, WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom (e (x,y)).val =
          (e (a*x+b*y,c*x+d*y)).val := by
    obtain ⟨s,hs⟩ := lift σ
    obtain ⟨a,b,c,d,hd,hm⟩ := coordinates ((e.trans s).trans e.symm)
    refine ⟨a,b,c,d,hd,fun x y => ?_⟩
    rw [← hs, ← hm]
    simp only [AddEquiv.trans_apply,AddEquiv.apply_symm_apply]
  let R (a b c d : ZMod p) : Prop :=
      ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        ∀ x y, WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom (e (x,y)).val =
          (e (a*x+b*y,c*x+d*y)).val
  have mul : ∀ {a b c d i j k l}, R a b c d → R i j k l →
      R (a*i+b*k) (a*j+b*l) (c*i+d*k) (c*j+d*l) := by
    rintro a b c d i j k l ⟨σ,hσ⟩ ⟨ρ,hρ⟩
    refine ⟨ρ.trans σ, ?_⟩
    intro x y
    change WeierstrassCurve.Affine.Point.map (W' := E)
      (σ.toAlgHom.comp ρ.toAlgHom) (e (x,y)).val = _
    rw [← WeierstrassCurve.Affine.Point.map_map, hρ, hσ]
    ring_nf
  have one : R 1 1 0 1 := by
    refine ⟨τ, ?_⟩
    intro x y
    simpa only [one_mul,zero_mul,zero_add] using hτ x y
  have move : ∃ a b c d, R a b c d ∧ c ≠ 0 ∧ a*d-b*c ≠ 0 := by
    have e0 : e (1,0) ≠ 0 := by simp
    obtain ⟨σ,hs⟩ := irreducible E hE p hp h37 (e (1,0)) e0
    obtain ⟨a,b,c,d,hd,hm⟩ := mat σ
    refine ⟨a,b,c,d,⟨σ,hm⟩,?_,hd⟩
    intro hc
    apply hs a.val
    rw [hm, ← AddSubgroup.coe_nsmul, ← map_nsmul]
    simp [hc,nsmul_eq_mul]
  have dets : ∀ z, z ≠ 0 → ∃ a b c d, R a b c d ∧ a*d-b*c = z := by
    intro z hz
    obtain ⟨a,b,c,d,hd,σ,hac,hbd⟩ := determinant E hE p hp h37 e z hz
    obtain ⟨a',b',c',d',_,hm⟩ := mat σ
    have ac : (a',c') = (a,c) := by
      apply e.injective
      apply Subtype.ext
      simpa using (hm 1 0).symm.trans hac
    have bd : (b',d') = (b,d) := by
      apply e.injective
      apply Subtype.ext
      simpa using (hm 0 1).symm.trans hbd
    cases ac
    cases bd
    exact ⟨_,_,_,_,⟨σ,hm⟩,hd⟩
  change ∀ f : T ≃+ T, _
  intro f
  obtain ⟨a,b,c,d,hd,hf⟩ := coordinates ((e.trans f).trans e.symm)
  obtain ⟨σ,hσ⟩ := generate R mul one move dets a b c d hd
  refine ⟨σ, ?_⟩
  intro P
  obtain ⟨⟨x,y⟩,rfl⟩ := e.surjective P
  rw [hσ, ← hf x y]
  simp only [AddEquiv.trans_apply, AddEquiv.apply_symm_apply]

end OMA.R_SerreUniformity_serre_uniformity_variants_bound_37_R1_H2_R2
