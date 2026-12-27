import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R1_H2_R2

/-!
# Parity from square products of dyadic kernel sizes

The finite-level criterion below only asks for one odd gap somewhere in
each tail. The consecutive growth lemma is reproduced with credit from
reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R1.H3.R2.lean (blob 71edeb366becb21261d4807939a68a5d073deb63),
adapted there from the rational-field argument of Ilya Polishchuk.
-/

open WeierstrassCurve

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R1_H2_R2_H2_R2

/-- Finiteness of Sha[2], the same statement as weakBSD.R1.H3.R2.H2. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Finite {x : E.tateShafarevich // 2 • x = 0}

/-- Products of counts at arbitrarily late dyadic levels of opposite parity.
The gap can vary and neither count is required to be a square on its own. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : Affine K) [E.IsElliptic],
    ∀ N : ℕ, ∃ m h : ℕ, N ≤ m ∧ Odd h ∧
      IsSquare (Nat.card {x : E.tateShafarevich // (2 ^ m : ℕ) • x = 0} *
        Nat.card {x : E.tateShafarevich // (2 ^ (m+h) : ℕ) • x = 0})

/-- The growth factor of sufficiently late kernels is the size of the
persistent subgroup. From weakBSD.R1.H3.R2, as credited above. -/
theorem eventual_growth {A : Type*} [AddCommGroup A]
    (hfin : Finite {x : A // (2 : ℕ) • x = 0}) :
    let V := {x : A // (2 : ℕ) • x = 0 ∧ ∀ j : ℕ, ∃ y : A, (2 ^ j : ℕ) • y = x}
    ∃ N : ℕ, ∀ n ≥ N,
      Nat.card {x : A // (2 ^ n : ℕ) • x = 0} ≠ 0 ∧
      Nat.card {x : A // (2 ^ (n+1) : ℕ) • x = 0} =
        2 ^ (Nat.log 2 (Nat.card V)) * Nat.card {x : A // (2 ^ n : ℕ) • x = 0} := by
  dsimp only
  let V := {x : A | (2 : ℕ) • x = 0 ∧ ∀ j : ℕ, ∃ y : A, (2 ^ j : ℕ) • y = x}
  let K (n : ℕ) := (nsmulAddMonoidHom (α := A) (2 ^ n)).ker
  let f (n : ℕ) := (nsmulAddMonoidHom (α := A) (2 ^ n)).comp (K (n+1)).subtype
  have hstep (n : ℕ) : K n ≤ K (n+1) := by
    intro x hx
    change 2 ^ n • x = 0 at hx
    change 2 ^ (n+1) • x = 0
    rw [pow_succ', mul_smul, hx, smul_zero]
  have htwo (n : ℕ) (x : (f n).range) : (2 : ℕ) • x.val = 0 := by
    obtain ⟨y, hy⟩ := x.property
    rw [← hy]
    change 2 • (2 ^ n • (y : A)) = 0
    rw [← mul_smul, ← pow_succ']
    exact y.property
  have hfinite (n : ℕ) : Finite (f n).range :=
    Finite.of_injective (fun x : (f n).range => (⟨x.val, htwo n x⟩ : {a : A // (2 : ℕ) • a = 0}))
      (fun _ _ h => Subtype.ext (congrArg (fun y : {a : A // (2 : ℕ) • a = 0} => (y : A)) h))
  have hdown (n : ℕ) : (f (n+1)).range ≤ (f n).range := by
    rintro x ⟨y, rfl⟩
    refine ⟨⟨2 • (y : A), ?_⟩, ?_⟩
    · change (2 ^ (n+1) : ℕ) • (2 • (y : A)) = 0
      rw [← mul_smul, ← pow_succ]
      exact y.property
    · change (2 ^ n : ℕ) • (2 • (y : A)) = (2 ^ (n+1) : ℕ) • (y : A)
      rw [← mul_smul, ← pow_succ]
  let size (n : ℕ) := Nat.card (f n).range
  have hanti : Antitone size := antitone_nat_of_succ_le fun n =>
    Nat.card_le_card_of_injective (Set.inclusion (hdown n)) (Set.inclusion_injective _)
  have hrec (n : ℕ) : Nat.card (K (n+1)) = size n * Nat.card (K n) := by
    have hk : (f n).ker = (K n).addSubgroupOf (K (n+1)) := rfl
    have he := AddSubgroup.addSubgroupOfEquivOfLe (hstep n)
    have hcard : Nat.card (f n).ker = Nat.card (K n) := hk ▸ Nat.card_congr he.toEquiv
    have hh := (f n).ker.card_mul_index
    rw [AddSubgroup.index_ker, hcard, mul_comm] at hh
    exact hh.symm
  have hpos (n : ℕ) : Nat.card (K n) ≠ 0 := by
    induction n with
    | zero =>
      have : Subsingleton (K 0) := ⟨fun x y => by
        have hx := x.property
        have hy := y.property
        change (2 ^ 0 : ℕ) • (x : A) = 0 at hx
        change (2 ^ 0 : ℕ) • (y : A) = 0 at hy
        apply Subtype.ext
        simpa using (hx.trans hy.symm)⟩
      simp
    | succ n ih =>
      rw [hrec]
      exact Nat.mul_ne_zero (Nat.card_pos (α := (f n).range)).ne' ih
  obtain ⟨N, hN⟩ := Nat.sInf_mem (Set.range_nonempty size)
  have hgroup : IsPGroup 2 (Multiplicative (f N).range) := by
    intro x
    refine ⟨1, ?_⟩
    change (2 ^ 1 : ℕ) • x.toAdd = 0
    apply Subtype.ext
    simpa using htwo N x.toAdd
  obtain ⟨r, hr⟩ := hgroup.exists_card_eq
  change size N = 2 ^ r at hr
  have heq (n : ℕ) (hn : N ≤ n) : size n = size N :=
    le_antisymm (hanti hn) (hN ▸ Nat.sInf_le (Set.mem_range_self n))
  have hantiR : Antitone (fun n => (f n).range) := antitone_nat_of_succ_le hdown
  have hstable (n : ℕ) (hn : N ≤ n) : ((f n).range : Set A) = (f N).range := by
    apply (Set.toFinite ((f N).range : Set A)).eq_of_subset_of_card_le (hantiR hn)
    exact (heq n hn).ge
  have hV : ((f N).range : Set A) = V := by
    ext x
    constructor
    · intro hx
      refine ⟨htwo N ⟨x, hx⟩, fun j => ?_⟩
      have hlarge : x ∈ (f (max N j)).range := by
        change x ∈ ((f (max N j)).range : Set A)
        rw [hstable _ (le_max_left N j)]
        exact hx
      obtain ⟨y, hy⟩ := hantiR (le_max_right N j) hlarge
      exact ⟨y.val, hy⟩
    · rintro ⟨ht, hdiv⟩
      obtain ⟨y, rfl⟩ := hdiv N
      refine ⟨⟨y, ?_⟩, rfl⟩
      change (2 ^ (N+1) : ℕ) • y = 0
      rwa [pow_succ', mul_smul]
  have hlog : Nat.log 2 (Nat.card V) = r := by
    have hcard : Nat.card V = 2 ^ r := hV ▸ hr
    rw [hcard, Nat.log_pow (by decide)]
  refine ⟨N, fun n hn => ⟨hpos n, ?_⟩⟩
  change Nat.card (K (n+1)) = 2 ^ (Nat.log 2 (Nat.card V)) * Nat.card (K n)
  rw [hrec, heq n hn, hr, hlog]

/-- Multiplying by an arbitrary nonzero square does not affect the
square class of a power of two. -/
theorem square_test {a : ℕ} (ha : a ≠ 0) (e : ℕ) :
    IsSquare (a * (2 ^ e * a)) ↔ Even e := by
  constructor
  · rintro ⟨b,hb⟩
    have eq : a * (2 ^ e * a) = b ^ 2 := hb.trans (pow_two b).symm
    have ht : 2 ^ e ≠ (0 : ℕ) := pow_ne_zero _ (by decide)
    have hf := congrArg (fun t : ℕ => t.factorization 2) eq
    simp only [Nat.factorization_mul ha (Nat.mul_ne_zero ht ha),
      Nat.factorization_mul ht ha, Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_pow b 2, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hf
    rw [Nat.even_iff]
    omega
  · rintro ⟨b,rfl⟩
    refine ⟨a * 2 ^ b, ?_⟩
    rw [pow_add]
    ac_rfl

/-- For any eventually geometric sequence of nonzero kernel sizes, two
late counts have square product precisely when the gap or the exponent
is even. -/
theorem late_square_iff {a : ℕ → ℕ} {d N : ℕ}
    (growth : ∀ n ≥ N, a n ≠ 0 ∧ a (n+1) = 2^d * a n)
    (m h : ℕ) (hm : N ≤ m) :
    IsSquare (a m * a (m+h)) ↔ Even d ∨ Even h := by
  have step : a (m+h) = 2 ^ (d*h) * a m := by
    induction h with
    | zero => simp
    | succ h ih =>
      rw [← Nat.add_assoc, (growth (m+h) (by omega)).2, ih, Nat.mul_succ, pow_add]
      ac_rfl
  rw [step, square_test (growth m hm).1, Nat.even_mul]

/-- The exact criterion in both directions. It makes no finiteness
assumption on the whole group, only on its subgroup killed by two. -/
theorem parity_iff_cofinal_square {A : Type*} [AddCommGroup A]
    (hfin : Finite {x : A // (2 : ℕ) • x = 0}) :
    let V := {x : A // (2 : ℕ) • x = 0 ∧ ∀ j : ℕ, ∃ y : A, (2 ^ j : ℕ) • y = x}
    Even (Nat.log 2 (Nat.card V)) ↔
      ∀ N : ℕ, ∃ m h : ℕ, N ≤ m ∧ Odd h ∧
        IsSquare (Nat.card {x : A // (2 ^ m : ℕ) • x = 0} *
          Nat.card {x : A // (2 ^ (m+h) : ℕ) • x = 0}) := by
  let a (n : ℕ) := Nat.card {x : A // (2 ^ n : ℕ) • x = 0}
  obtain ⟨N, growth⟩ := eventual_growth hfin
  constructor
  · intro even B
    refine ⟨max N B, 1, le_max_right _ _, odd_one, ?_⟩
    exact (late_square_iff (a := a) growth _ 1 (le_max_left _ _)).mpr (Or.inl even)
  · intro cofinal
    obtain ⟨m, h, hm, ho, sq⟩ := cofinal N
    exact ((late_square_iff (a := a) growth m h hm).mp sq).resolve_right (Nat.not_even_iff_odd.mpr ho)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R1_H2_R2.H2 := by
  intro finite squares K _ _ _ E _
  exact (parity_iff_cofinal_square (finite K E)).mpr (squares K E)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R1_H2_R2_H2_R2

