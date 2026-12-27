import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R2_H3_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R2.H1.R2.H3.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R2.H1.R2.H3.R1.H2
-- Credit: @dchaplinsky

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R2_H3_R1_H2_R1

-- Source: https://arxiv.org/abs/math/0610290 (T. and V. Dokchitser, Theorem 1.4).
-- H1 is a formulation of the parity comparison for the 2-primary Selmer rank.
-- No parity theorem for curves is assumed in the abstract abelian group lemmas.
-- The ancestor torsion_two_pow_growth supplies existence of a constant tail.

/- With no rational point of order two, the point quotient counts the point
contribution. The other factor counts elements of Sha killed by two which
admit compatible halves. It is the eventual ratio of torsion layer sizes.
At finite depth these images can be larger. An upper test at ONE depth
and a lower test at EVERY depth suffice, both with a factor-four margin,
when combined with parity. We prove the converse as well. -/

namespace Layer

/-- Each fiber of multiplication by 2^n is a translate of its kernel.
On the next torsion subgroup the image consists of liftable 2-torsion. -/
theorem image_card {G : Type*} [AddCommGroup G] (n : ℕ) :
    Nat.card {x : G // (2^(n+1) : ℕ) • x = 0} =
      Nat.card {x : G // (2^n : ℕ) • x = 0} *
      Nat.card {x : G // (2 : ℕ) • x = 0 ∧ ∃ y : G, (2^n : ℕ) • y = x} := by
  let A := {x : G // (2^n : ℕ) • x = 0}
  let B := {x : G // (2 : ℕ) • x = 0 ∧ ∃ y : G, (2^n : ℕ) • y = x}
  let C := {x : G // (2^(n+1) : ℕ) • x = 0}
  let rep (b : B) : G := Classical.choose b.property.2
  have lift (b : B) : (2^n : ℕ) • rep b = b.val := Classical.choose_spec b.property.2
  let addRep : A × B → C := fun p => ⟨p.1.val + rep p.2, by
    rw [pow_succ', mul_smul, smul_add, p.1.property, zero_add, lift]
    exact p.2.property.1⟩
  rw [← Nat.card_prod]
  symm
  refine Nat.card_congr (Equiv.ofBijective addRep ⟨?_, ?_⟩)
  · rintro ⟨x,u⟩ ⟨y,v⟩ h
    have e : x.val + rep u = y.val + rep v := congrArg Subtype.val h
    have uv : u = v := by
      apply Subtype.ext
      have h' := congrArg (fun z : G => (2^n : ℕ) • z) e
      simpa only [smul_add, x.property, y.property, zero_add, lift] using h'
    subst v
    exact Prod.ext (Subtype.ext (add_right_cancel e)) rfl
  · intro z
    have hz : (2 : ℕ) • ((2^n : ℕ) • z.val) = 0 := by
      rw [← mul_smul, ← pow_succ']
      exact z.property
    let u : B := ⟨(2^n : ℕ) • z.val, hz, z.val, rfl⟩
    have hk : (2^n : ℕ) • (z.val - rep u) = 0 := by
      rw [smul_sub, lift]
      exact sub_self _
    refine ⟨(⟨z.val - rep u, hk⟩, u), Subtype.ext ?_⟩
    exact sub_add_cancel z.val (rep u)

end Layer

namespace Layer

theorem descend {G : Type*} [AddCommGroup G] {n m : ℕ} (h : n ≤ m) {x : G}
    (lift : ∃ y : G, (2^m : ℕ) • y = x) : ∃ y : G, (2^n : ℕ) • y = x := by
  obtain ⟨y,rfl⟩ := lift
  refine ⟨(2^(m-n) : ℕ) • y, ?_⟩
  rw [← mul_smul,← pow_add,Nat.add_sub_of_le h]

/-- At every level of a constant growth tail, the image already equals the
intersection of all images. The first cardinal comparison is valid even
at earlier levels. -/
theorem stable {G : Type*} [AddCommGroup G] {N e : ℕ}
    (h : ∀ n ≥ N, Nat.card {x : G // (2^n : ℕ) • x = 0} ≠ 0 ∧
      Nat.card {x : G // (2^(n+1) : ℕ) • x = 0} =
        2^e * Nat.card {x : G // (2^n : ℕ) • x = 0}) :
    Finite {x : G // (2 : ℕ) • x = 0} ∧
    (∀ n : ℕ, 2^e ≤ Nat.card {x : G // (2 : ℕ) • x = 0 ∧ ∃ y : G, (2^n : ℕ) • y = x}) ∧
    (∀ n ≥ N, Nat.card {x : G // (2 : ℕ) • x = 0 ∧ ∃ y : G, (2^n : ℕ) • y = x} = 2^e) ∧
    (∀ n ≥ N, ∀ x : G, (2 : ℕ) • x = 0 → (∃ y : G, (2^n : ℕ) • y = x) →
      ∀ k : ℕ, ∃ y : G, (2^k : ℕ) • y = x) ∧
    Nat.card {x : G // (2 : ℕ) • x = 0 ∧ ∀ k : ℕ, ∃ y : G, (2^k : ℕ) • y = x} = 2^e := by
  let I : ℕ → Set G := fun n => {x | (2 : ℕ) • x = 0 ∧ ∃ y : G, (2^n : ℕ) • y = x}
  have exact_size (n : ℕ) (hn : N ≤ n) : (I n).ncard = 2^e := by
    obtain ⟨pos,eq⟩ := h n hn
    rw [image_card,mul_comm (2^e)] at eq
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero pos) eq
  have two : Finite {x : G // (2 : ℕ) • x = 0} := by
    let J := {x : G // (2^(N+1) : ℕ) • x = 0}
    let : Finite J := Nat.finite_of_card_ne_zero (h (N+1) (by omega)).1
    let f : {x : G // (2 : ℕ) • x = 0} → J :=
      fun x => ⟨x.1,by rw [pow_succ,mul_smul,x.2,smul_zero]⟩
    exact Finite.of_injective f (fun _ _ he => Subtype.ext (congrArg (fun z : J => z.val) he))
  have down : Antitone I := by
    intro n m hnm x hx
    exact ⟨hx.1,descend hnm hx.2⟩
  have small (n : ℕ) : (I n).Finite :=
    (Set.finite_coe_iff.mp (show Finite ↥{x : G | (2 : ℕ) • x = 0} from two)).subset
      (fun _ hx => hx.1)
  have incl (n : ℕ) (hn : N ≤ n) (x : G) (hx : (2 : ℕ) • x = 0)
      (lift : ∃ y : G, (2^n : ℕ) • y = x) (k : ℕ) : ∃ y : G, (2^k : ℕ) • y = x := by
    have eq : I (max n k) = I n := by
      apply Set.eq_of_subset_of_ncard_le (down (le_max_left n k)) _ (small n)
      rw [exact_size n hn,exact_size _ (hn.trans (le_max_left n k))]
    have hmem : x ∈ I (max n k) := eq.symm ▸ (show x ∈ I n from ⟨hx,lift⟩)
    exact (down (le_max_right n k) hmem).2
  refine ⟨two,?_,exact_size,incl,?_⟩
  · intro n
    change 2^e ≤ (I n).ncard
    rw [← exact_size (max N n) (le_max_left N n)]
    exact Set.ncard_le_ncard (down (le_max_right N n)) (small n)
  · have eq : {x : G | (2 : ℕ) • x = 0 ∧ ∀ k : ℕ, ∃ y : G, (2^k : ℕ) • y = x} = I N := by
      ext x
      exact ⟨fun h => ⟨h.1,h.2 N⟩,fun h => ⟨h.1,incl N le_rfl x h.1 h.2⟩⟩
    exact (congrArg Set.ncard eq).trans (exact_size N le_rfl)

end Layer

namespace Lift

/-- All halves differ by 2-torsion. If each half failed at some depth,
those depths would have a common bound, contradicting one deeper lift. -/
private theorem half {G : Type*} [AddCommGroup G]
    (hfin : Finite {x : G // (2 : ℕ) • x = 0}) {x : G}
    (hx : ∀ n : ℕ, ∃ y : G, (2^n : ℕ) • y = x) :
    ∃ a : G, (2 : ℕ) • a = x ∧ ∀ n : ℕ, ∃ y : G, (2^n : ℕ) • y = a := by
  obtain ⟨a,ha⟩ := hx 1
  rw [pow_one] at ha
  let A := {w : G // (2 : ℕ) • w = 0}
  let : Finite A := hfin
  by_contra! fail
  have bad : ∀ w : A, ∃ n : ℕ, ∀ y : G, (2^n : ℕ) • y ≠ w.val + a := by
    intro w
    apply fail
    rw [smul_add, w.property, zero_add, ha]
  choose k hk using bad
  obtain ⟨N,hN⟩ := Finite.bddAbove_range k
  obtain ⟨z,hz⟩ := hx (N+1)
  rw [pow_succ', mul_smul] at hz
  let w : A := ⟨(2^N : ℕ) • z - a, by rw [smul_sub, hz, ha, sub_self]⟩
  have le : k w ≤ N := hN (Set.mem_range_self w)
  apply hk w ((2^(N - k w) : ℕ) • z)
  rw [← mul_smul, ← pow_add, Nat.add_sub_of_le le]
  exact (sub_add_cancel ((2^N : ℕ) • z) a).symm

/-- With finite 2-torsion, divisibility at every depth is equivalent to
a single infinite sequence of compatible halves. -/
theorem coherent {G : Type*} [AddCommGroup G]
    (hfin : Finite {x : G // (2 : ℕ) • x = 0}) (x : G) :
    (∀ n : ℕ, ∃ y : G, (2^n : ℕ) • y = x) ↔
      ∃ z : ℕ → G, z 0 = x ∧ ∀ n : ℕ, (2 : ℕ) • z (n+1) = z n := by
  constructor
  · intro hx
    let S := {v : G // ∀ n : ℕ, ∃ y : G, (2^n : ℕ) • y = v}
    have step : ∀ v : S, ∃ w : S, (2 : ℕ) • w.val = v.val := by
      intro v
      obtain ⟨a,ha,h⟩ := half hfin v.property
      exact ⟨⟨a,h⟩,ha⟩
    choose next hnext using step
    let start : S := ⟨x,hx⟩
    refine ⟨fun n => (next^[n] start).val, rfl, ?_⟩
    intro n
    change (2 : ℕ) • (next^[n.succ] start).val = (next^[n] start).val
    rw [Function.iterate_succ_apply']
    exact hnext _
  · rintro ⟨z,hz,step⟩ n
    refine ⟨z n, ?_⟩
    induction n with
    | zero => simpa only [pow_zero, one_smul] using hz
    | succ n ih => rw [pow_succ, mul_smul, step, ih]

end Lift

namespace QPower

/-- Each coset modulo doubles has order dividing two. Thus the finite
quotient has cardinality a power of two, including the trivial case. -/
theorem dyadic {G : Type*} [AddCommGroup G]
    (h : Nat.card (G ⧸ (nsmulAddMonoidHom (α := G) 2).range) ≠ 0) :
    ∃ r : ℕ, Nat.card (G ⧸ (nsmulAddMonoidHom (α := G) 2).range) = 2^r := by
  let S := (nsmulAddMonoidHom (α := G) 2).range
  have vanish (x : G ⧸ S) : (2 : ℕ) • x = 0 := by
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective S x
    rw [← map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff (N := S) (2 • y)).mpr ⟨y,rfl⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Finite (Multiplicative (G ⧸ S)) := Nat.finite_of_card_ne_zero h
  have pg : IsPGroup 2 (Multiplicative (G ⧸ S)) := by
    intro x
    refine ⟨1, ?_⟩
    apply Multiplicative.toAdd.injective
    rw [pow_one, toAdd_pow, toAdd_one]
    exact vanish x.toAdd
  exact (IsPGroup.iff_card (G := Multiplicative (G ⧸ S)) (p := 2)).mp pg

end QPower

namespace QPower

private theorem residue (m : ℕ) : 2^m % 3 = 1 + m%2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [pow_succ, Nat.mul_mod, ih, show 2 % 3 = 2 by decide]
    rcases Nat.mod_two_eq_zero_or_one m with e|e <;> rw [e] <;> omega

/-- Among powers of two, a residue mod three and strict factor-four
bounds determine the exponent exactly. -/
theorem squeeze {m d : ℕ} (p : 2^m % 3 = 2^d % 3)
    (lo : 2^d < 4*2^m) (hi : 2^m < 4*2^d) : m = d := by
  rw [residue,residue] at p
  have a : m < d+2 := by
    by_contra! h
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) h
    rw [pow_add] at le
    omega
  have b : d < m+2 := by
    by_contra! h
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) h
    rw [pow_add] at le
    omega
  omega

end QPower

/-- The order-two elements which admit a coherent system of halves have
cardinality equal to the exact eventual ratio of consecutive layers. -/
theorem compatible_count {S : Type*} [AddCommGroup S] {e N : ℕ}
    (h : ∀ n ≥ N, Nat.card {x : S // (2^n : ℕ) • x = 0} ≠ 0 ∧
      Nat.card {x : S // (2^(n+1) : ℕ) • x = 0} =
        2^e * Nat.card {x : S // (2^n : ℕ) • x = 0}) :
    Nat.card {x : S // (2 : ℕ) • x = 0 ∧
      ∃ z : ℕ → S, z 0 = x ∧ ∀ n : ℕ, (2 : ℕ) • z (n+1) = z n} = 2^e := by
  obtain ⟨ft,_,_,_,size⟩ := Layer.stable h
  have eq : {x : S | (2 : ℕ) • x = 0 ∧
      ∃ z : ℕ → S, z 0 = x ∧ ∀ n : ℕ, (2 : ℕ) • z (n+1) = z n} =
      {x : S | (2 : ℕ) • x = 0 ∧ ∀ k : ℕ, ∃ y : S, (2^k : ℕ) • y = x} := by
    ext x
    exact and_congr_right (fun _ => (Lift.coherent ft x).symm)
  exact (congrArg Set.ncard eq).trans size

/-- This equivalence has no arithmetic geometry hypotheses. Finiteness of
the quotient by doubles follows from the lower comparison at one level. -/
theorem criterion (G S : Type*) [AddCommGroup G] [AddCommGroup S]
    (d e N : ℕ)
    (h : ∀ n ≥ N, Nat.card {x : S // (2^n : ℕ) • x = 0} ≠ 0 ∧
      Nat.card {x : S // (2^(n+1) : ℕ) • x = 0} =
        2^e * Nat.card {x : S // (2^n : ℕ) • x = 0}) :
    let q := Nat.card (G ⧸ (nsmulAddMonoidHom (α := G) 2).range)
    let I := fun n : ℕ => Nat.card {x : S // (2 : ℕ) • x = 0 ∧ ∃ y : S, (2^n : ℕ) • y = x}
    let D := Nat.card {x : S // (2 : ℕ) • x = 0 ∧
      ∃ z : ℕ → S, z 0 = x ∧ ∀ n : ℕ, (2 : ℕ) • z (n+1) = z n}
    q * 2^e = 2^d ↔
      (q*D) % 3 = 2^d % 3 ∧ (∃ n : ℕ, q*I n < 4*2^d) ∧ (∀ n : ℕ, 2^d < 4*(q*I n)) := by
  intro q I D
  obtain ⟨_,bound,stable,_,_⟩ := Layer.stable h
  have late : I N = 2^e := stable N le_rfl
  have core : D = 2^e := compatible_count h
  have mono (n : ℕ) : q*2^e ≤ q*I n := Nat.mul_le_mul_left _ (bound n)
  constructor
  · intro eq
    have pos := Nat.two_pow_pos d
    refine ⟨by rw [core,eq],⟨N,by rw [late,eq];omega⟩,?_⟩
    intro n
    have := mono n
    omega
  · rintro ⟨par,⟨n,upper⟩,lower⟩
    have lo := lower N
    rw [late] at lo
    have hi := lt_of_le_of_lt (mono n) upper
    rw [core] at par
    have nonzero : q ≠ 0 := by
      intro hz
      rw [hz,zero_mul,mul_zero] at lo
      omega
    obtain ⟨b,hb⟩ := QPower.dyadic (G := G) nonzero
    change q = 2^b at hb
    rw [hb,← pow_add] at lo hi par ⊢
    rw [QPower.squeeze par lo hi]

/-- Parity. The residues of powers of two modulo three alternate. -/
def H1 : Prop :=
  ∀ A B : ℤ, 4*A^3+27*B^2 ≠ 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m : ℤ)^4 ∣ A ∧ (m : ℤ)^6 ∣ B)) →
    (∀ r : ℤ, r^3+A*r+B ≠ 0) →
    let W : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    ∀ (L : ℂ → ℂ) (d : ℕ), HasseWeil.HasMeromorphicContinuation W L →
      meromorphicOrderAt L 1 = d → 2 ≤ d →
      Finite {x : W.tateShafarevich // (2 : ℕ) • x = 0} →
      let q := Nat.card (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) 2).range)
      let D := Nat.card {x : W.tateShafarevich // (2 : ℕ) • x = 0 ∧
        ∃ z : ℕ → W.tateShafarevich, z 0 = x ∧ ∀ n : ℕ, (2 : ℕ) • z (n+1) = z n}
      (q*D) % 3 = 2^d % 3

/-- Some finite level suffices for the upper estimate. -/
def H2 : Prop :=
  ∀ A B : ℤ, 4*A^3+27*B^2 ≠ 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m : ℤ)^4 ∣ A ∧ (m : ℤ)^6 ∣ B)) →
    (∀ r : ℤ, r^3+A*r+B ≠ 0) →
    let W : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    ∀ (L : ℂ → ℂ) (d : ℕ), HasseWeil.HasMeromorphicContinuation W L →
      meromorphicOrderAt L 1 = d → 2 ≤ d →
      Finite {x : W.tateShafarevich // (2 : ℕ) • x = 0} →
      let q := Nat.card (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) 2).range)
      ∃ n : ℕ, q * Nat.card {x : W.tateShafarevich // (2 : ℕ) • x = 0 ∧
        ∃ y : W.tateShafarevich, (2^n : ℕ) • y = x} < 4*2^d

/-- The lower estimate is needed even at arbitrarily deep levels. -/
def H3 : Prop :=
  ∀ A B : ℤ, 4*A^3+27*B^2 ≠ 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m : ℤ)^4 ∣ A ∧ (m : ℤ)^6 ∣ B)) →
    (∀ r : ℤ, r^3+A*r+B ≠ 0) →
    let W : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    ∀ (L : ℂ → ℂ) (d : ℕ), HasseWeil.HasMeromorphicContinuation W L →
      meromorphicOrderAt L 1 = d → 2 ≤ d →
      Finite {x : W.tateShafarevich // (2 : ℕ) • x = 0} →
      let q := Nat.card (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) 2).range)
      ∀ n : ℕ, 2^d < 4 * (q * Nat.card {x : W.tateShafarevich // (2 : ℕ) • x = 0 ∧
        ∃ y : W.tateShafarevich, (2^n : ℕ) • y = x})

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R2_H3_R1.H2 := by
  intro h1 h2 h3 A B disc prim root W s L d cont ord high e N h
  have ft := (Layer.stable (G := W.tateShafarevich) h).1
  apply (criterion W.Point W.tateShafarevich d e N h).mpr
  exact ⟨h1 A B disc prim root L d cont ord high ft,
    h2 A B disc prim root L d cont ord high ft,
    h3 A B disc prim root L d cont ord high ft⟩

theorem iff_parity_and_bounds : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R2_H3_R1.H2 ↔ H1 ∧ H2 ∧ H3 := by
  constructor
  · intro step
    refine ⟨?_,?_,?_⟩
    all_goals
      intro A B disc prim root W L d cont ord high ft
      obtain ⟨e,N,h⟩ := OMA.BSDLayerArithmetic.torsion_two_pow_growth ft
      have eq := step A B disc prim root L d cont ord high e N h
      have hs := (criterion W.Point W.tateShafarevich d e N h).mp eq
    · exact hs.1
    · exact hs.2.1
    · exact hs.2.2
  · rintro ⟨h1,h2,h3⟩
    exact main h1 h2 h3

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R2_H3_R1_H2_R1
