import OMAReductions.R_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem_R1_H1_R2

/-!
Adapted under Apache License 2.0 from OpenAI, "Heilbronn's triangle problem" (2026),
repo https://github.com/openai/math, commit 3344da59991ed94f9ba711217b29c1d760badfa6,
path lean/OAI/Geometry/HeilbronnTriangle, license Apache-2.0.
Statement wp-improving-lower-and-upper-bounds-for-the-heilbronn-triangle-problem credited to @whiteblueman;
reduction R1 credited to @queelius (Alexander Richard Towell).
This closed atomic reduction tree packages the 195-module (1.01 MB) formal proof of
Heilbronn's power-law lower bound together with a Bertrand-postulate interpolation bridge
for all sufficiently large n into 2 reductions and 3 leaf proofs (each <= 420 KB).
-/


namespace OAI.Problem355.PrimePowerData
theorem e_unique {p k : ℕ} {C : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))}
    (d d' : PrimePowerData p k C) (hp : p.Prime) : d.e = d'.e := by
  have hindex := (d.row_lattice_index hp.ne_zero).symm.trans
    (d'.row_lattice_index hp.ne_zero)
  rw [d.b_unique d' hp] at hindex
  exact Nat.pow_right_injective hp.two_le
    (Nat.mul_left_cancel (pow_pos hp.pos _) hindex)
end OAI.Problem355.PrimePowerData


-- === MOD: OAI.Geometry.HeilbronnTriangle.SmithDigitMoment ===
section

namespace OAI


namespace Problem355.PrimePowerData

open scoped BigOperators

public noncomputable def ofArray {X : Type*} {B k : ℕ}
    (hB : B.Prime) (hk : 0 < k)
    (digit : Fin 3 → Fin 3 → Fin k → X → Fin B)
    (hpos : ∀ a c v x, 0 < (digit a c v x).val)
    (f : Fin 3 → Fin 3 → Fin k → X) :
    PrimePowerData B k (ConditionalMatrix.arrayMatrix digit f k) :=
  ofUnit hB (ConditionalMatrix.encoded_isUnit hB hk hk
    (fun v => digit 0 0 v (f 0 0 v)) (fun v => hpos 0 0 v (f 0 0 v)))

theorem array_moment_le_two {X : Type*} [Fintype X] [Nonempty X]
    {B k : ℕ} (hB : B.Prime) (hk : 0 < k)
    (digit : Fin 3 → Fin 3 → Fin k → X → Fin B)
    (hinj : ∀ a c v, Function.Injective (digit a c v))
    (hpos : ∀ a c v x, 0 < (digit a c v x).val)
    (d : ∀ f : Fin 3 → Fin 3 → Fin k → X,
      PrimePowerData B k (ConditionalMatrix.arrayMatrix digit f k))
    (hsmall : (B : ℝ) * (1 / (Fintype.card X : ℝ)) ^ 4 ≤ 1 / 2) :
    (∑ f : Fin 3 → Fin 3 → Fin k → X,
      (1 / (Fintype.card (Fin 3 → Fin 3 → Fin k → X) : ℝ)) *
        (B : ℝ) ^ (d f).b) ≤ 2 := by
  exact ConditionalMatrix.array_moment_le_two_of_diagonal hB hk digit hinj hpos
    (fun f => (d f).b) (fun f => (d f).e) (fun f => (d f).b_le_e)
    (fun f => (d f).e_le_k) (fun f => (d f).left) (fun f => (d f).right)
    (fun f => (d f).diagonalization) hsmall

theorem chosen_array_moment_le_two {X : Type*} [Fintype X] [Nonempty X]
    {B k : ℕ} (hB : B.Prime) (hk : 0 < k)
    (digit : Fin 3 → Fin 3 → Fin k → X → Fin B)
    (hinj : ∀ a c v, Function.Injective (digit a c v))
    (hpos : ∀ a c v x, 0 < (digit a c v x).val)
    (hsmall : (B : ℝ) * (1 / (Fintype.card X : ℝ)) ^ 4 ≤ 1 / 2) :
    (∑ f : Fin 3 → Fin 3 → Fin k → X,
      (1 / (Fintype.card (Fin 3 → Fin 3 → Fin k → X) : ℝ)) *
        (B : ℝ) ^ (ofArray hB hk digit hpos f).b) ≤ 2 :=
  array_moment_le_two hB hk digit hinj hpos (ofArray hB hk digit hpos) hsmall

theorem collision_moment_le_six_div {Λ X : Type*}
    [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] [Fintype X] [Nonempty X]
    {B k : ℕ} (hB : B.Prime) (hk : 0 < k)
    (digit : Λ → Λ → Λ → Fin 3 → Fin 3 → Fin k → X → Fin B)
    (hinj : ∀ a b c i l v, Function.Injective (digit a b c i l v))
    (hpos : ∀ a b c i l v x, 0 < (digit a b c i l v x).val)
    (d : ∀ a b c : Λ, ∀ f : Fin 3 → Fin 3 → Fin k → X,
      PrimePowerData B k (ConditionalMatrix.arrayMatrix (digit a b c) f k))
    (hsmall : (B : ℝ) * (1 / (Fintype.card X : ℝ)) ^ 4 ≤ 1 / 2) :
    (∑ a : Λ, ∑ b : Λ, ∑ c : Λ, ∑ f : Fin 3 → Fin 3 → Fin k → X,
      (1 / (Fintype.card (Fin 3 → Fin 3 → Fin k → X) : ℝ)) *
        (if a = b ∨ a = c ∨ b = c then (B : ℝ) ^ (d a b c f).b else 0)) /
          (Fintype.card Λ : ℝ) ^ 3 ≤ 6 / (Fintype.card Λ : ℝ) := by
  apply ConditionalMatrix.collision_moment_le_six_div hB hk digit hinj hpos
    (fun a b c f => (d a b c f).b) (fun a b c f => (d a b c f).b_le_k) _ hsmall
  intro a b c j _ hj f hf
  have h := ((d a b c f).minors_vanish_iff hB hj).mpr hf
  rwa [ConditionalMatrix.arrayMatrix_map hj] at h

end Problem355.PrimePowerData

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.MainDigitLaw ===
section

namespace OAI


noncomputable section


namespace Problem355.MainDigitLaw

open Parameters FiniteFieldLabels
open scoped BigOperators

variable {r : ℕ} [Fact r.Prime]

public abbrev Sample (r : ℕ) := Fin (r ^ 9)
public abbrev Latent (r : ℕ) [Fact r.Prime] :=
  DigitColumnLaw.Latent (Label r) (Sample r) heilbronnK
public abbrev Array (r : ℕ) := DigitColumnLaw.Array (Sample r) heilbronnK

variable (D : PrimeParameterData heilbronnK r)

omit [Fact r.Prime] in
lemma alphabet_bound : r * r ^ 9 < D.B := by
  convert D.alphabet_lt_base using 1
  ring

public def digit (label : Label r) (a : Fin 3) (v : Fin heilbronnK)
    (x : Sample r) : Fin D.B :=
  ConditionalMatrix.prescribedDigit (alphabet_bound D)
    (fun i _ w => MainResidueSystem.finiteResidue r i w label) a 0 v x

lemma digit_injective (label : Label r) (a : Fin 3) (v : Fin heilbronnK) :
    Function.Injective (digit D label a v) :=
  ConditionalMatrix.prescribedDigit_injective (alphabet_bound D)
    (fun i _ w => MainResidueSystem.finiteResidue r i w label) a 0 v

lemma digit_positive (label : Label r) (a : Fin 3) (v : Fin heilbronnK)
    (x : Sample r) : 0 < (digit D label a v x).val :=
  ConditionalMatrix.prescribedDigit_positive (alphabet_bound D)
    (fun i _ w => MainResidueSystem.finiteResidue r i w label) a 0 v x

lemma digit_le (label : Label r) (a : Fin 3) (v : Fin heilbronnK)
    (x : Sample r) : (digit D label a v x).val ≤ r ^ 10 := by
  have hb := (DigitUnits.digitFiberEquiv_bounds
    (MainResidueSystem.finiteResidue r a v label) (r ^ 9) x).2.1
  change (digit D label a v x).val ≤ r * r ^ 9 at hb
  convert hb using 1
  ring

lemma digit_residue (label : Label r) (a : Fin 3) (v : Fin heilbronnK)
    (x : Sample r) :
    ((digit D label a v x).val : ZMod r) =
      MainResidueSystem.finiteResidue r a v label :=
  ConditionalMatrix.prescribedDigit_residue (alphabet_bound D)
    (fun i _ w => MainResidueSystem.finiteResidue r i w label) a 0 v x

public def column (x : Latent r) : Fin 3 → ZMod (D.B ^ heilbronnK) :=
  @DigitColumnLaw.residueColumn (Label r) (Sample r) D.B heilbronnK (digit D) x

public def arrayDigit (labels : Fin 3 → Label r) :
    Fin 3 → Fin 3 → Fin heilbronnK → Sample r → Fin D.B :=
  fun a c v x => digit D (labels c) a v x

public def matrix (labels : Fin 3 → Label r) (f : Array r) :
    Matrix (Fin 3) (Fin 3) (ZMod (D.B ^ heilbronnK)) :=
  @ConditionalMatrix.arrayMatrix (Sample r) D.B heilbronnK
    (arrayDigit D labels) f heilbronnK

lemma column_matrix (s : Fin 3 → Latent r) :
    (fun a c => column D (s c) a) =
      matrix D (DigitColumnLaw.tripleEquiv s).1 (DigitColumnLaw.tripleEquiv s).2 := rfl

public def smith (labels : Fin 3 → Label r) (f : Array r) :
    PrimePowerData D.B heilbronnK (matrix D labels f) :=
  PrimePowerData.ofArray (X := Sample r) (B := D.B) (k := heilbronnK)
    D.base_prime heilbronnK_pos (arrayDigit D labels)
    (fun a c v x => digit_positive D (labels c) a v x) f

omit [Fact r.Prime] in
lemma moment_parameter :
    (D.B : ℝ) * (1 / (Fintype.card (Sample r) : ℝ)) ^ 4 ≤ 1 / 2 := by
  have hr : (r : ℝ) ≠ 0 := by exact_mod_cast D.r_pos.ne'
  have hid : (r : ℝ) / (r : ℝ) ^ 10 = 1 / (r : ℝ) ^ 9 := by
    field_simp
  simpa only [Sample, Fintype.card_fin, Nat.cast_pow, hid] using D.digit_moment_bound

theorem conditional_moment (labels : Fin 3 → Label r) :
    (∑ f : Array r, DigitColumnLaw.uniformWeight (Array r) f *
      (D.B : ℝ) ^ (smith D labels f).b) ≤ 2 := by
  let : NeZero (r ^ 9) := ⟨pow_ne_zero _ D.r_pos.ne'⟩
  exact PrimePowerData.array_moment_le_two (X := Sample r) (B := D.B) (k := heilbronnK)
    D.base_prime heilbronnK_pos
    (arrayDigit D labels) (fun a c v => digit_injective D (labels c) a v)
    (fun a c v x => digit_positive D (labels c) a v x)
    (smith D labels) (moment_parameter D)

theorem triple_moment [Fintype (Label r)] :
    (∑ s : Fin 3 → Latent r,
      ConditionalSamples.productWeight (DigitColumnLaw.uniformWeight (Latent r)) s *
        (D.B : ℝ) ^ (smith D (DigitColumnLaw.tripleEquiv s).1
          (DigitColumnLaw.tripleEquiv s).2).b) ≤ 2 :=
  DigitColumnLaw.expectation_triple_le _ 2 (conditional_moment D)

end Problem355.MainDigitLaw

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.FiniteMixtures ===
section

namespace OAI


namespace Problem355.ConditionalSamples

noncomputable section

variable {α β ι : Type*}

public def mixtureWeight [Fintype β] (p : β → ℝ) (ν : β → α → ℝ) (a : α) : ℝ :=
  ∑ b, p b * ν b a

lemma mixtureWeight_nonneg [Fintype β] (p : β → ℝ) (ν : β → α → ℝ)
    (hp : ∀ b, 0 ≤ p b) (hν : ∀ b a, 0 ≤ ν b a) (a : α) :
    0 ≤ mixtureWeight p ν a :=
  Finset.sum_nonneg fun b _ => mul_nonneg (hp b) (hν b a)

lemma sum_mixtureWeight [Fintype α] [Fintype β]
    (p : β → ℝ) (ν : β → α → ℝ)
    (hp : ∑ b, p b = 1) (hν : ∀ b, ∑ a, ν b a = 1) :
    ∑ a, mixtureWeight p ν a = 1 := by
  unfold mixtureWeight
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hν, mul_one]
  exact hp

lemma productWeight_mixture [Fintype ι] [DecidableEq ι] [Fintype β]
    (p : β → ℝ) (ν : β → α → ℝ) (x : ι → α) :
    productWeight (mixtureWeight p ν) x =
      ∑ labels : ι → β, productWeight p labels * ∏ i, ν (labels i) (x i) := by
  classical
  unfold productWeight mixtureWeight
  have h := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset β))
    (fun i b => p b * ν b (x i))
  simpa [Finset.prod_mul_distrib] using h

lemma expectation_productWeight_mixture
    [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β]
    (p : β → ℝ) (ν : β → α → ℝ) (F : (ι → α) → ℝ) :
    (∑ x : ι → α, productWeight (mixtureWeight p ν) x * F x) =
      ∑ labels : ι → β, productWeight p labels *
        ∑ x : ι → α, (∏ i, ν (labels i) (x i)) * F x := by
  simp_rw [productWeight_mixture, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro labels _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

end
end Problem355.ConditionalSamples

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.CRTLifting ===
section

namespace OAI


namespace Problem355.CRT

public abbrev ResidueLift (M L a : ℕ) := {x : Fin (L * M) // x.val % M = a}

public def residueLiftEquiv (M L a : ℕ) (hM : 0 < M) (ha : a < M) :
    ResidueLift M L a ≃ Fin L where
  toFun x := ⟨x.val.val / M, (Nat.div_lt_iff_lt_mul hM).2 x.val.isLt⟩
  invFun j := ⟨⟨a + M * j.val, by
    have hj := j.isLt
    nlinarith⟩, by
    change (a + M * j.val) % M = a
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]⟩
  left_inv x := by
    apply Subtype.ext
    apply Fin.ext
    change a + M * (x.val.val / M) = x.val.val
    calc
      a + M * (x.val.val / M) = x.val.val % M + M * (x.val.val / M) := by
        exact congrArg (fun z => z + M * (x.val.val / M)) x.property.symm
      _ = x.val.val := Nat.mod_add_div _ _
  right_inv j := by
    apply Fin.ext
    change (a + M * j.val) / M = j.val
    rw [Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt ha, zero_add]

theorem card_residueLift (M L a : ℕ) (hM : 0 < M) (ha : a < M) :
    Fintype.card (ResidueLift M L a) = L := by
  simpa using Fintype.card_congr (residueLiftEquiv M L a hM ha)

public abbrev DoubleResidueLift (h q L a b : ℕ) :=
  {x : Fin (L * (h * q)) // x.val % h = a ∧ x.val % q = b}

public def crtRepresentative (h q : ℕ) (hc : h.Coprime q) (a b : ℕ) : ℕ :=
  Nat.chineseRemainder hc a b

 theorem doubleResidue_iff (h q a b x : ℕ) (hh : 0 < h) (hq : 0 < q)
    (hc : h.Coprime q) (ha : a < h) (hb : b < q) :
    (x % h = a ∧ x % q = b) ↔
      x % (h * q) = crtRepresentative h q hc a b := by
  have hr : crtRepresentative h q hc a b < h * q :=
    Nat.chineseRemainder_lt_mul hc a b (Nat.ne_of_gt hh) (Nat.ne_of_gt hq)
  have hrep := (Nat.chineseRemainder hc a b).property
  change (x % h = a ∧ x % q = b) ↔
    x % (h * q) = (Nat.chineseRemainder hc a b).val
  change (Nat.chineseRemainder hc a b).val < h * q at hr
  rw [← Nat.mod_eq_of_lt hr]
  change (x % h = a ∧ x % q = b) ↔
    Nat.ModEq (h * q) x (Nat.chineseRemainder hc a b).val
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hc]
  constructor
  · rintro ⟨hxa, hxb⟩
    constructor
    · exact (show Nat.ModEq h x a from by simpa [Nat.ModEq, Nat.mod_eq_of_lt ha] using hxa).trans hrep.1.symm
    · exact (show Nat.ModEq q x b from by simpa [Nat.ModEq, Nat.mod_eq_of_lt hb] using hxb).trans hrep.2.symm
  · rintro ⟨hxa, hxb⟩
    constructor
    · simpa [Nat.ModEq, Nat.mod_eq_of_lt ha] using hxa.trans hrep.1
    · simpa [Nat.ModEq, Nat.mod_eq_of_lt hb] using hxb.trans hrep.2

public def doubleResidueLiftEquiv (h q L a b : ℕ) (hh : 0 < h) (hq : 0 < q)
    (hc : h.Coprime q) (ha : a < h) (hb : b < q) :
    DoubleResidueLift h q L a b ≃ Fin L :=
  (Equiv.subtypeEquivRight fun (x : Fin (L * (h * q))) => doubleResidue_iff h q a b x.val hh hq hc ha hb).trans
    (residueLiftEquiv (h * q) L (crtRepresentative h q hc a b)
      (Nat.mul_pos hh hq)
      (Nat.chineseRemainder_lt_mul hc a b (Nat.ne_of_gt hh) (Nat.ne_of_gt hq)))

theorem card_doubleResidueLift (h q L a b : ℕ) (hh : 0 < h) (hq : 0 < q)
    (hc : h.Coprime q) (ha : a < h) (hb : b < q) :
    Fintype.card (DoubleResidueLift h q L a b) = L := by
  simpa using Fintype.card_congr (doubleResidueLiftEquiv h q L a b hh hq hc ha hb)

public abbrev ResidueBox (h q L d : ℕ) (a b : Fin d → ℕ) :=
  {u : Fin d → Fin (L * (h * q)) //
    ∀ i, (u i).val % h = a i ∧ (u i).val % q = b i}

theorem card_residueBox (h q L d : ℕ) (hh : 0 < h) (hq : 0 < q)
    (hc : h.Coprime q) (a b : Fin d → ℕ)
    (ha : ∀ i, a i < h) (hb : ∀ i, b i < q) :
    Fintype.card (ResidueBox h q L d a b) = L ^ d := by
  calc
    Fintype.card (ResidueBox h q L d a b) =
        Fintype.card (∀ i : Fin d, DoubleResidueLift h q L (a i) (b i)) :=
      Fintype.card_congr (Equiv.subtypePiEquivPi
        (β := fun _ : Fin d => Fin (L * (h * q)))
        (p := fun i x => x.val % h = a i ∧ x.val % q = b i))
    _ = ∏ i : Fin d, Fintype.card (DoubleResidueLift h q L (a i) (b i)) :=
      Fintype.card_pi
    _ = L ^ d := by
      simp [card_doubleResidueLift h q L _ _ hh hq hc, ha, hb]

theorem card_column_lifts (h q L : ℕ) (hh : 0 < h) (hq : 0 < q)
    (hc : h.Coprime q) (a b : Fin 3 → ℕ)
    (ha : ∀ i, a i < h) (hb : ∀ i, b i < q) :
    Fintype.card (ResidueBox h q L 3 a b) = L ^ 3 :=
  card_residueBox h q L 3 hh hq hc a b ha hb

theorem translate_box_length (h q L x : ℕ) :
    (L * (h * q) + x) % h = x % h ∧
    (L * (h * q) + x) % q = x % q := by
  constructor <;> simp [Nat.add_mod, Nat.mul_mod]

public def intervalEquiv (N : ℕ) (t : ℤ) : Fin N ≃ Set.Ico t (t + N) where
  toFun j := ⟨t + j.val, by constructor <;> omega⟩
  invFun x := ⟨(x.val - t).toNat, by
    have hx : t ≤ x.val ∧ x.val < t + N := x.property
    omega⟩
  left_inv j := by
    apply Fin.ext
    simp
  right_inv x := by
    apply Subtype.ext
    have hx : t ≤ x.val ∧ x.val < t + N := x.property
    change t + ↑(x.val - t).toNat = x.val
    omega

public abbrev IntegerDoubleResidueLift (h q L a b : ℕ) (t : ℤ) :=
  {x : Set.Ico t (t + (L * (h * q) : ℕ)) //
    x.val % (h : ℤ) = (a : ℤ) ∧ x.val % (q : ℤ) = (b : ℤ)}

public def integerDoubleResidueLiftEquiv (h q L a b : ℕ) (t : ℤ)
    (htH : t % (h : ℤ) = 0) (htQ : t % (q : ℤ) = 0) :
    DoubleResidueLift h q L a b ≃ IntegerDoubleResidueLift h q L a b t :=
  Equiv.subtypeEquiv (intervalEquiv (L * (h * q)) t) (by
    intro x
    change (x.val % h = a ∧ x.val % q = b) ↔
      ((t + (x.val : ℤ)) % (h : ℤ) = (a : ℤ) ∧
       (t + (x.val : ℤ)) % (q : ℤ) = (b : ℤ))
    simp only [Int.add_emod, htH, htQ, zero_add, Nat.mod_mod,
      ← Int.natCast_mod, Int.natCast_inj])

theorem card_integerDoubleResidueLift (h q L a b : ℕ) (hh : 0 < h) (hq : 0 < q)
    (hc : h.Coprime q) (ha : a < h) (hb : b < q) (t : ℤ)
    (htH : t % (h : ℤ) = 0) (htQ : t % (q : ℤ) = 0) :
    Fintype.card (IntegerDoubleResidueLift h q L a b t) = L := by
  rw [← Fintype.card_congr (integerDoubleResidueLiftEquiv h q L a b t htH htQ)]
  exact card_doubleResidueLift h q L a b hh hq hc ha hb

public abbrev IntegerResidueBox (h q L d : ℕ) (a b : Fin d → ℕ) (t : Fin d → ℤ) :=
  ∀ i, IntegerDoubleResidueLift h q L (a i) (b i) (t i)

theorem card_integerResidueBox (h q L d : ℕ) (hh : 0 < h) (hq : 0 < q)
    (hc : h.Coprime q) (a b : Fin d → ℕ)
    (ha : ∀ i, a i < h) (hb : ∀ i, b i < q) (t : Fin d → ℤ)
    (htH : ∀ i, t i % (h : ℤ) = 0) (htQ : ∀ i, t i % (q : ℤ) = 0) :
    Fintype.card (IntegerResidueBox h q L d a b t) = L ^ d := by
  change Fintype.card (∀ i, IntegerDoubleResidueLift h q L (a i) (b i) (t i)) = _
  rw [Fintype.card_pi]
  simp [card_integerDoubleResidueLift h q L _ _ hh hq hc, ha, hb, htH, htQ]

public def integerBoxColumn {h q L d : ℕ} {a b : Fin d → ℕ} {t : Fin d → ℤ}
    (u : IntegerResidueBox h q L d a b t) : Fin d → ℤ :=
  fun i => (u i).val.val

theorem integerBoxColumn_injective {h q L d : ℕ} {a b : Fin d → ℕ} {t : Fin d → ℤ} :
    Function.Injective (@integerBoxColumn h q L d a b t) := by
  intro u v huv
  funext i
  apply Subtype.ext
  apply Subtype.ext
  exact congrFun huv i

public noncomputable def integerColumnLifts (h q L d : ℕ) (a b : Fin d → ℕ) (t : Fin d → ℤ) :
    Finset (Fin d → ℤ) := by
  classical
  exact Finset.univ.image (@integerBoxColumn h q L d a b t)

 theorem mem_integerColumnLifts_iff (h q L d : ℕ) (a b : Fin d → ℕ) (t v : Fin d → ℤ) :
    v ∈ integerColumnLifts h q L d a b t ↔
      ∀ i, (t i ≤ v i ∧ v i < t i + (L * (h * q) : ℕ)) ∧
        v i % (h : ℤ) = (a i : ℤ) ∧ v i % (q : ℤ) = (b i : ℤ) := by
  classical
  simp only [integerColumnLifts, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, rfl⟩ i
    exact ⟨(u i).val.property, (u i).property⟩
  · intro hv
    exact ⟨fun i => ⟨⟨v i, (hv i).1⟩, (hv i).2⟩, rfl⟩

theorem card_integerColumnLifts (h q L d : ℕ) (hh : 0 < h) (hq : 0 < q)
    (hc : h.Coprime q) (a b : Fin d → ℕ)
    (ha : ∀ i, a i < h) (hb : ∀ i, b i < q) (t : Fin d → ℤ)
    (htH : ∀ i, t i % (h : ℤ) = 0) (htQ : ∀ i, t i % (q : ℤ) = 0) :
    (integerColumnLifts h q L d a b t).card = L ^ d := by
  classical
  rw [integerColumnLifts, Finset.card_image_of_injective _ integerBoxColumn_injective,
    Finset.card_univ]
  exact card_integerResidueBox h q L d hh hq hc a b ha hb t htH htQ

end Problem355.CRT

noncomputable section

namespace Problem355.CRT

public def zmodResidueLiftEquiv (m t : ℕ) [NeZero m] (r : ZMod m) :
    {x : Fin (t * m) // (x.val : ZMod m) = r} ≃ Fin t where
  toFun x := x.val.divNat
  invFun y := ⟨finProdFinEquiv (y, ⟨r.val, r.val_lt⟩), by
    change ((r.val + m * y.val : ℕ) : ZMod m) = r
    simp⟩
  left_inv x := by
    apply Subtype.ext
    apply Fin.ext
    change r.val + m * (x.val.val / m) = x.val.val
    have hr : x.val.val % m = r.val := by
      simpa using congrArg ZMod.val x.property
    rw [← hr]
    exact Nat.mod_add_div _ _
  right_inv y := by
    apply Fin.ext
    change (r.val + m * y.val) / m = y.val
    rw [Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero (NeZero.ne m)),
      Nat.div_eq_of_lt r.val_lt, Nat.zero_add]

theorem card_residue_lifts (m t : ℕ) [NeZero m] (r : ZMod m) :
    Fintype.card {x : Fin (t * m) // (x.val : ZMod m) = r} = t := by
  rw [Fintype.card_congr (zmodResidueLiftEquiv m t r), Fintype.card_fin]

theorem crt_residue_iff (h q : ℕ) (hc : h.Coprime q)
    (a : ZMod h) (b : ZMod q) (x : ℕ) :
    ((x : ZMod h) = a ∧ (x : ZMod q) = b) ↔
      (x : ZMod (h * q)) = (ZMod.chineseRemainder hc).symm (a, b) := by
  constructor
  · intro hx
    apply (ZMod.chineseRemainder hc).injective
    simpa only [map_natCast, RingEquiv.apply_symm_apply, Prod.ext_iff, Prod.fst_natCast, Prod.snd_natCast] using hx
  · intro hx
    have hh := congrArg (ZMod.chineseRemainder hc) hx
    simpa only [map_natCast, RingEquiv.apply_symm_apply, Prod.ext_iff, Prod.fst_natCast, Prod.snd_natCast] using hh

public def crtLiftEquiv (h q t : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (a : ZMod h) (b : ZMod q) :
    {x : Fin (t * (h * q)) //
      (x.val : ZMod h) = a ∧ (x.val : ZMod q) = b} ≃ Fin t :=
  (Equiv.subtypeEquivRight fun (x : Fin (t * (h * q))) => crt_residue_iff h q hc a b x.val).trans
    (zmodResidueLiftEquiv (h * q) t ((ZMod.chineseRemainder hc).symm (a, b)))

theorem card_crt_lifts (h q t : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (a : ZMod h) (b : ZMod q) :
    Fintype.card {x : Fin (t * (h * q)) //
      (x.val : ZMod h) = a ∧ (x.val : ZMod q) = b} = t := by
  rw [Fintype.card_congr (crtLiftEquiv h q t hc a b), Fintype.card_fin]

public def crtVectorLiftEquiv (h q t d : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (a : Fin d → ZMod h) (b : Fin d → ZMod q) :
    {x : Fin d → Fin (t * (h * q)) // ∀ i,
      ((x i).val : ZMod h) = a i ∧ ((x i).val : ZMod q) = b i} ≃
      (Fin d → Fin t) :=
  Equiv.subtypePiEquivPi.trans
    (Equiv.piCongrRight fun i => crtLiftEquiv h q t hc (a i) (b i))

theorem card_crt_vector_lifts (h q t d : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (a : Fin d → ZMod h) (b : Fin d → ZMod q) :
    Fintype.card {x : Fin d → Fin (t * (h * q)) // ∀ i,
      ((x i).val : ZMod h) = a i ∧ ((x i).val : ZMod q) = b i} = t ^ d := by
  rw [Fintype.card_congr (crtVectorLiftEquiv h q t d hc a b)]
  simp

public def intIntervalEquiv (N : ℕ) (s : ℤ) : Fin N ≃ Set.Ico s (s + N) where
  toFun x := ⟨s + x.val, by
    constructor
    · omega
    · have hx := x.is_lt
      omega⟩
  invFun x := ⟨(x.val - s).toNat, by
    rcases x.property with ⟨hx0, hx1⟩
    omega⟩
  left_inv x := by
    apply Fin.ext
    simp
  right_inv x := by
    apply Subtype.ext
    rcases x.property with ⟨hx0, hx1⟩
    dsimp
    omega

public def intCRTLiftEquiv (h q t : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (s : ℤ) (a : ZMod h) (b : ZMod q) :
    {x : Set.Ico s (s + (t * (h * q) : ℕ)) //
      (x.val : ZMod h) = a ∧ (x.val : ZMod q) = b} ≃ Fin t := by
  let e := (intIntervalEquiv (t * (h * q)) s).subtypeEquiv
    (p := fun x => (x.val : ZMod h) = a - (s : ZMod h) ∧
      (x.val : ZMod q) = b - (s : ZMod q))
    (q := fun x => (x.val : ZMod h) = a ∧ (x.val : ZMod q) = b)
    (by
      intro x
      change ((x.val : ZMod h) = a - (s : ZMod h) ∧
        (x.val : ZMod q) = b - (s : ZMod q)) ↔
        (((s + x.val : ℤ) : ZMod h) = a ∧ ((s + x.val : ℤ) : ZMod q) = b)
      simp only [eq_sub_iff_add_eq, Int.cast_add, Int.cast_natCast]
      simp only [add_comm])
  exact e.symm.trans (crtLiftEquiv h q t hc (a - (s : ZMod h)) (b - (s : ZMod q)))

theorem card_int_crt_lifts (h q t : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (s : ℤ) (a : ZMod h) (b : ZMod q) :
    Fintype.card {x : Set.Ico s (s + (t * (h * q) : ℕ)) //
      (x.val : ZMod h) = a ∧ (x.val : ZMod q) = b} = t := by
  rw [Fintype.card_congr (intCRTLiftEquiv h q t hc s a b), Fintype.card_fin]

public def intCRTVectorLiftEquiv (h q t d : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (s : Fin d → ℤ)
    (a : Fin d → ZMod h) (b : Fin d → ZMod q) :
    {x : (i : Fin d) → Set.Ico (s i) (s i + (t * (h * q) : ℕ)) // ∀ i,
      ((x i).val : ZMod h) = a i ∧ ((x i).val : ZMod q) = b i} ≃
      (Fin d → Fin t) :=
  Equiv.subtypePiEquivPi.trans
    (Equiv.piCongrRight fun i => intCRTLiftEquiv h q t hc (s i) (a i) (b i))

theorem card_int_crt_vector_lifts (h q t d : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (s : Fin d → ℤ)
    (a : Fin d → ZMod h) (b : Fin d → ZMod q) :
    Fintype.card
      {x : (i : Fin d) → Set.Ico (s i) (s i + (t * (h * q) : ℕ)) // ∀ i,
        ((x i).val : ZMod h) = a i ∧ ((x i).val : ZMod q) = b i} = t ^ d := by
  rw [Fintype.card_congr (intCRTVectorLiftEquiv h q t d hc s a b)]
  simp

theorem card_int_crt_vector_lifts_of_dvd (h q N d : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (hN : h * q ∣ N) (s : Fin d → ℤ)
    (a : Fin d → ZMod h) (b : Fin d → ZMod q) :
    Fintype.card
      {x : (i : Fin d) → Set.Ico (s i) (s i + N) // ∀ i,
        ((x i).val : ZMod h) = a i ∧ ((x i).val : ZMod q) = b i} =
      (N / (h * q)) ^ d := by
  have heq : N / (h * q) * (h * q) = N := Nat.div_mul_cancel hN
  have H := card_int_crt_vector_lifts h q (N / (h * q)) d hc s a b
  rw [heq] at H
  exact H

theorem int_crt_vector_lifts_nonempty (h q t d : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (ht : 0 < t) (s : Fin d → ℤ)
    (a : Fin d → ZMod h) (b : Fin d → ZMod q) :
    Nonempty
      {x : (i : Fin d) → Set.Ico (s i) (s i + (t * (h * q) : ℕ)) // ∀ i,
        ((x i).val : ZMod h) = a i ∧ ((x i).val : ZMod q) = b i} :=
  ⟨(intCRTVectorLiftEquiv h q t d hc s a b).symm (fun _ => ⟨0, ht⟩)⟩

end Problem355.CRT

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.IntegerSampling ===
section

namespace OAI


noncomputable section

namespace Problem355.IntegerSampling

public abbrev Box (N d : ℕ) (shift : Fin d → ℤ) :=
  (i : Fin d) → Set.Ico (shift i) (shift i + N)

public def residue (m : ℕ) {N d : ℕ} {shift : Fin d → ℤ} (x : Box N d shift) :
    Fin d → ZMod m := fun i => ((x i).val : ZMod m)

theorem card_joint_residue_fibre (h q L d : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (shift : Fin d → ℤ)
    (r : (Fin d → ZMod h) × (Fin d → ZMod q)) :
    (Finset.univ.filter (fun x : Box (L * (h * q)) d shift =>
      (residue h x, residue q x) = r)).card = L ^ d := by
  classical
  calc
    (Finset.univ.filter (fun x : Box (L * (h * q)) d shift =>
      (residue h x, residue q x) = r)).card =
        Fintype.card {x : Box (L * (h * q)) d shift //
          (residue h x, residue q x) = r} := (Fintype.card_subtype _).symm
    _ = Fintype.card {x : Box (L * (h * q)) d shift // ∀ i,
        ((x i).val : ZMod h) = r.1 i ∧ ((x i).val : ZMod q) = r.2 i} := by
      apply Fintype.card_congr
      exact Equiv.subtypeEquivRight fun x => by
        simp only [Prod.ext_iff, residue, funext_iff, forall_and]
    _ = L ^ d := CRT.card_int_crt_vector_lifts h q L d hc shift r.1 r.2

public def columnLaw (h q L : ℕ) (shift : Fin 3 → ℤ)
    (a : Fin 3 → ZMod h) (V : Finset (Fin 3 → ZMod q)) (s : ℕ)
    (x : Box (L * (h * q)) 3 shift) : ℝ :=
  LiftingProbability.conditionalColumnMass (residue h) (residue q) a V s L x

 theorem columnLaw_nonneg (h q L : ℕ) (shift : Fin 3 → ℤ)
    (a : Fin 3 → ZMod h) (V : Finset (Fin 3 → ZMod q)) (s : ℕ)
    (x : Box (L * (h * q)) 3 shift) : 0 ≤ columnLaw h q L shift a V s x :=
  LiftingProbability.conditionalColumnMass_nonneg (residue h) (residue q) a V s L x

theorem sum_columnLaw (h q L : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (hL : 0 < L) (shift : Fin 3 → ℤ)
    (a : Fin 3 → ZMod h) (V : Finset (Fin 3 → ZMod q)) (s : ℕ)
    (hs : 0 < s) (hV : V.card = s) :
    (∑ x, columnLaw h q L shift a V s x) = 1 := by
  classical
  apply LiftingProbability.sum_conditionalColumnMass (residue h) (residue q)
    a V s L hs hL hV
  exact card_joint_residue_fibre h q L 3 hc shift

theorem card_triple_joint_residue_fibre (h q L : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (shift : Fin 3 → ℤ)
    (r : (Fin 3 → Fin 3 → ZMod h) × (Fin 3 → Fin 3 → ZMod q)) :
    (Finset.univ.filter (fun x : Fin 3 → Box (L * (h * q)) 3 shift =>
      ((fun i => residue h (x i)), (fun i => residue q (x i))) = r)).card = L ^ 9 := by
  classical
  calc
    (Finset.univ.filter (fun x : Fin 3 → Box (L * (h * q)) 3 shift =>
      ((fun i => residue h (x i)), (fun i => residue q (x i))) = r)).card =
        Fintype.card {x : Fin 3 → Box (L * (h * q)) 3 shift //
          ((fun i => residue h (x i)), (fun i => residue q (x i))) = r} :=
      (Fintype.card_subtype _).symm
    _ = Fintype.card {x : Fin 3 → Box (L * (h * q)) 3 shift // ∀ i,
        (residue h (x i), residue q (x i)) = (r.1 i, r.2 i)} := by
      apply Fintype.card_congr
      exact Equiv.subtypeEquivRight fun x => by
        simp only [Prod.ext_iff, funext_iff, forall_and]
    _ = Fintype.card (∀ i : Fin 3, {x : Box (L * (h * q)) 3 shift //
        (residue h x, residue q x) = (r.1 i, r.2 i)}) :=
      Fintype.card_congr (Equiv.subtypePiEquivPi
        (β := fun _ : Fin 3 => Box (L * (h * q)) 3 shift)
        (p := fun i x => (residue h x, residue q x) = (r.1 i, r.2 i)))
    _ = ∏ i : Fin 3, Fintype.card {x : Box (L * (h * q)) 3 shift //
        (residue h x, residue q x) = (r.1 i, r.2 i)} := Fintype.card_pi
    _ = L ^ 9 := by
      simp only [Fintype.card_subtype, card_joint_residue_fibre h q L 3 hc shift,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]

theorem sum_tripleLaw {Ω : Type*} [Fintype Ω]
    (h q L : ℕ) [NeZero h] [NeZero q] (hc : h.Coprime q) (hL : 0 < L)
    (shift : Fin 3 → ℤ) (O : Finset (Fin 3 → Fin 3 → ZMod h)) (hO : O.Nonempty)
    (w : Ω → ℝ) (V : Ω → Finset (Fin 3 → ZMod q)) (s : ℕ) (hs : 0 < s)
    (hV : ∀ ω, (V ω).card = s) (hw : ∑ ω, w ω = 1) :
    (∑ x : Fin 3 → Box (L * (h * q)) 3 shift,
      LiftingProbability.liftedMass (fun x i => residue h (x i))
        (fun x i => residue q (x i)) O w V s (L ^ 9) x) = 1 := by
  classical
  apply LiftingProbability.sum_liftedMass _ _ O hO w V s (L ^ 9) hs (pow_pos hL _) hV hw
  exact card_triple_joint_residue_fibre h q L hc shift

public def samplingShift (N : ℕ) : Fin 3 → ℤ := ![0, 0, (N : ℤ)]

public def project {N : ℕ} (x : Box N 3 (samplingShift N)) : Point :=
  (((x 0).val : ℝ) / ((x 2).val : ℝ), ((x 1).val : ℝ) / ((x 2).val : ℝ))

theorem project_in_unitSquare {N : ℕ} (hN : 0 < N)
    (x : Box N 3 (samplingShift N)) : pointInUnitSquare (project x) := by
  have hx : 0 ≤ (x 0).val ∧ (x 0).val < (N : ℤ) := by
    simpa [samplingShift] using (x 0).property
  have hy : 0 ≤ (x 1).val ∧ (x 1).val < (N : ℤ) := by
    simpa [samplingShift] using (x 1).property
  have hz : (N : ℤ) ≤ (x 2).val ∧ (x 2).val < (N : ℤ) + N := by
    exact (x 2).property
  have hzpos : 0 < ((x 2).val : ℝ) := by
    have : (0 : ℤ) < (x 2).val := lt_of_lt_of_le (by exact_mod_cast hN) hz.1
    exact_mod_cast this
  unfold pointInUnitSquare project
  exact ⟨div_nonneg (by exact_mod_cast hx.1) hzpos.le,
    (div_le_one hzpos).mpr (by exact_mod_cast hx.2.le.trans hz.1),
    div_nonneg (by exact_mod_cast hy.1) hzpos.le,
    (div_le_one hzpos).mpr (by exact_mod_cast hy.2.le.trans hz.1)⟩

end Problem355.IntegerSampling

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.Deletion ===
section

namespace OAI


namespace Problem355.Alteration

theorem exists_large_subset_avoiding {α : Type*} (S : Finset α)
    (F : Finset (Finset α)) (hne : ∀ B ∈ F, B.Nonempty) :
    ∃ T : Finset α, T ⊆ S ∧ S.card ≤ T.card + F.card ∧
      ∀ B ∈ F, ¬ B ⊆ T := by
  classical
  let chooseVertex (B : {B // B ∈ F}) : α := (hne B.1 B.2).choose
  have chooseVertex_mem (B : {B // B ∈ F}) : chooseVertex B ∈ B.1 :=
    (hne B.1 B.2).choose_spec
  let D : Finset α := F.attach.image chooseVertex
  have hD : D.card ≤ F.card := by
    calc
      D.card ≤ F.attach.card := Finset.card_image_le
      _ = F.card := Finset.card_attach
  refine ⟨S \ D, Finset.sdiff_subset, ?_, ?_⟩
  · exact (Finset.card_le_card_sdiff_add_card (s := S) (t := D)).trans (Nat.add_le_add_left hD _)
  · intro B hB hBT
    let b : {B // B ∈ F} := ⟨B, hB⟩
    have hbD : chooseVertex b ∈ D := Finset.mem_image.mpr ⟨b, Finset.mem_attach _ _, rfl⟩
    exact (Finset.mem_sdiff.mp (hBT (chooseVertex_mem b))).2 hbD

theorem exists_large_subset_avoiding_sub {α : Type*} (S : Finset α)
    (F : Finset (Finset α)) (hne : ∀ B ∈ F, B.Nonempty) :
    ∃ T : Finset α, T ⊆ S ∧ S.card - F.card ≤ T.card ∧
      ∀ B ∈ F, ¬ B ⊆ T := by
  obtain ⟨T, hTS, hcard, havoid⟩ := exists_large_subset_avoiding S F hne
  exact ⟨T, hTS, by omega, havoid⟩

theorem exists_subset_card_eq_avoiding {α : Type*} (S : Finset α)
    (F : Finset (Finset α)) (hne : ∀ B ∈ F, B.Nonempty)
    (n : ℕ) (hbudget : n + F.card ≤ S.card) :
    ∃ T : Finset α, T ⊆ S ∧ T.card = n ∧ ∀ B ∈ F, ¬ B ⊆ T := by
  obtain ⟨U, hUS, hcard, havoid⟩ := exists_large_subset_avoiding S F hne
  have hnU : n ≤ U.card := by omega
  obtain ⟨T, hTU, hTcard⟩ := Finset.exists_subset_card_eq hnU
  exact ⟨T, hTU.trans hUS, hTcard, fun B hB hBT => havoid B hB (hBT.trans hTU)⟩

end Problem355.Alteration

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.SampleDeletion ===
section

namespace OAI


namespace Problem355.Alteration

public noncomputable def collisionEdges {ι β : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → β) :
    Finset (Finset ι) := by
  classical
  exact (S.powersetCard 2).filter (fun e =>
    ∃ i ∈ e, ∃ j ∈ e, i ≠ j ∧ f i = f j)

public noncomputable def badTripleEdges {ι β : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → β)
    (bad : β → β → β → Prop) : Finset (Finset ι) := by
  classical
  exact (S.powersetCard 3).filter (fun e =>
    ∃ i ∈ e, ∃ j ∈ e, ∃ k ∈ e,
      i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ bad (f i) (f j) (f k))

theorem pair_mem_collisionEdges {ι β : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → β)
    {i j : ι} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) (hf : f i = f j) :
    {i, j} ∈ collisionEdges S f := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hij⟩, ?_⟩
  · simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hi hj
  · exact ⟨i, by simp, j, by simp, hij, hf⟩

theorem triple_mem_badTripleEdges {ι β : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → β)
    (bad : β → β → β → Prop) {i j k : ι}
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hbad : bad (f i) (f j) (f k)) :
    {i, j, k} ∈ badTripleEdges S f bad := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powersetCard.mpr ⟨?_,
    Finset.card_triple_eq_three_iff.mpr ⟨hij, hik, hjk⟩⟩, ?_⟩
  · simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hi (And.intro hj hk)
  · exact ⟨i, by simp, j, by simp, k, by simp, hij, hik, hjk, hbad⟩

theorem collisionEdges_card_le {ι β : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → β) :
    (collisionEdges S f).card ≤ Nat.choose S.card 2 := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_powersetCard 2 S)

theorem badTripleEdges_card_le {ι β : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → β)
    (bad : β → β → β → Prop) :
    (badTripleEdges S f bad).card ≤ Nat.choose S.card 3 := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_powersetCard 3 S)

theorem exists_sample_subset_avoiding {ι β : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → β)
    (bad : β → β → β → Prop) (n : ℕ)
    (hbudget : n + (collisionEdges S f).card + (badTripleEdges S f bad).card ≤ S.card) :
    ∃ T : Finset ι, T ⊆ S ∧ T.card = n ∧ Set.InjOn f (T : Set ι) ∧
      ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T,
        i ≠ j → i ≠ k → j ≠ k → ¬ bad (f i) (f j) (f k) := by
  classical
  let F := collisionEdges S f ∪ badTripleEdges S f bad
  have hne : ∀ e ∈ F, e.Nonempty := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · have hc : e.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
      exact Finset.card_pos.mp (by omega)
    · have hc : e.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
      exact Finset.card_pos.mp (by omega)
  have hFcard : F.card ≤ (collisionEdges S f).card + (badTripleEdges S f bad).card :=
    Finset.card_union_le _ _
  obtain ⟨T, hTS, hcard, havoid⟩ :=
    exists_subset_card_eq_avoiding S F hne n (by omega)
  refine ⟨T, hTS, hcard, ?_, ?_⟩
  · intro i hi j hj hf
    change i ∈ T at hi
    change j ∈ T at hj
    by_contra hij
    have he : {i, j} ∈ F := Finset.mem_union_left _
      (pair_mem_collisionEdges S f (hTS hi) (hTS hj) hij hf)
    exact havoid _ he (by simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hi hj)
  · intro i hi j hj k hk hij hik hjk hbad
    have he : {i, j, k} ∈ F := Finset.mem_union_right _
      (triple_mem_badTripleEdges S f bad (hTS hi) (hTS hj) (hTS hk) hij hik hjk hbad)
    exact havoid _ he (by simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hi (And.intro hj hk))

end Problem355.Alteration

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.RandomAlteration ===
section

namespace OAI


namespace Problem355.Alteration

theorem weighted_card_eq_sum {Ω α : Type*} [DecidableEq α] (outcomes : Finset Ω) (E : Finset α)
    (weight : Ω → ℝ) (A : Ω → Finset α)
    (hA : ∀ ω ∈ outcomes, A ω ⊆ E) :
    (∑ ω ∈ outcomes, weight ω * (A ω).card) =
      ∑ a ∈ E, ∑ ω ∈ outcomes, if a ∈ A ω then weight ω else 0 := by
  classical
  calc
    (∑ ω ∈ outcomes, weight ω * (A ω).card) =
        ∑ ω ∈ outcomes, ∑ a ∈ E, if a ∈ A ω then weight ω else 0 := by
      apply Finset.sum_congr rfl
      intro ω hω
      have hfilter : E.filter (fun a => a ∈ A ω) = A ω := by
        ext a
        simp only [Finset.mem_filter]
        exact ⟨And.right, fun ha => ⟨hA ω hω ha, ha⟩⟩
      have hcard : ((A ω).card : ℝ) = ∑ a ∈ E, if a ∈ A ω then 1 else 0 := by
        rw [Finset.sum_boole, hfilter]
      rw [hcard, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      split_ifs <;> simp
    _ = _ := Finset.sum_comm

theorem weighted_card_le {Ω α : Type*} [DecidableEq α] (outcomes : Finset Ω) (E : Finset α)
    (weight : Ω → ℝ) (A : Ω → Finset α) (bound : ℝ)
    (hA : ∀ ω ∈ outcomes, A ω ⊆ E)
    (hmarginal : ∀ a ∈ E,
      (∑ ω ∈ outcomes, if a ∈ A ω then weight ω else 0) ≤ bound) :
    (∑ ω ∈ outcomes, weight ω * (A ω).card) ≤ (E.card : ℝ) * bound := by
  classical
  rw [weighted_card_eq_sum outcomes E weight A hA]
  calc
    (∑ a ∈ E, ∑ ω ∈ outcomes, if a ∈ A ω then weight ω else 0) ≤
        ∑ _a ∈ E, bound := Finset.sum_le_sum hmarginal
    _ = _ := by simp

theorem exists_nat_lt_of_weighted_sum_lt {Ω : Type*} (outcomes : Finset Ω)
    (weight : Ω → ℝ) (g : Ω → ℕ) (m : ℕ)
    (hweight : ∀ ω ∈ outcomes, 0 ≤ weight ω)
    (hnorm : ∑ ω ∈ outcomes, weight ω = 1)
    (hmean : (∑ ω ∈ outcomes, weight ω * g ω) < (m : ℝ)) :
    ∃ ω ∈ outcomes, g ω < m := by
  by_contra hnone
  push Not at hnone
  have hle : (m : ℝ) ≤ ∑ ω ∈ outcomes, weight ω * g ω := by
    calc
      (m : ℝ) = ∑ ω ∈ outcomes, weight ω * m := by
        rw [← Finset.sum_mul, hnorm, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun ω hω =>
        mul_le_mul_of_nonneg_left (by exact_mod_cast hnone ω hω) (hweight ω hω)
  exact (not_lt_of_ge hle) hmean

theorem exists_good_sample_of_marginal_bounds {Ω ι β : Type*} [DecidableEq ι]
    (outcomes : Finset Ω) (weight : Ω → ℝ) (S : Finset ι)
    (f : Ω → ι → β) (bad : β → β → β → Prop) (n : ℕ)
    (hweight : ∀ ω ∈ outcomes, 0 ≤ weight ω)
    (hnorm : ∑ ω ∈ outcomes, weight ω = 1)
    (hn : n ≤ S.card) (p q : ℝ)
    (hpair : ∀ e ∈ S.powersetCard 2,
      (∑ ω ∈ outcomes, if e ∈ collisionEdges S (f ω) then weight ω else 0) ≤ p)
    (htriple : ∀ e ∈ S.powersetCard 3,
      (∑ ω ∈ outcomes, if e ∈ badTripleEdges S (f ω) bad then weight ω else 0) ≤ q)
    (hsmall : (Nat.choose S.card 2 : ℝ) * p + (Nat.choose S.card 3 : ℝ) * q <
      ((S.card - n + 1 : ℕ) : ℝ)) :
    ∃ ω ∈ outcomes, ∃ T : Finset ι, T ⊆ S ∧ T.card = n ∧
      Set.InjOn (f ω) (T : Set ι) ∧
      ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T,
        i ≠ j → i ≠ k → j ≠ k → ¬ bad (f ω i) (f ω j) (f ω k) := by
  classical
  have hpairMean := weighted_card_le outcomes (S.powersetCard 2) weight
    (fun ω => collisionEdges S (f ω)) p
    (fun ω _ => Finset.filter_subset _ _) hpair
  have htripleMean := weighted_card_le outcomes (S.powersetCard 3) weight
    (fun ω => badTripleEdges S (f ω) bad) q
    (fun ω _ => Finset.filter_subset _ _) htriple
  simp only [Finset.card_powersetCard] at hpairMean htripleMean
  let g : Ω → ℕ := fun ω =>
    (collisionEdges S (f ω)).card + (badTripleEdges S (f ω) bad).card
  have hmean : (∑ ω ∈ outcomes, weight ω * g ω) < ((S.card - n + 1 : ℕ) : ℝ) := by
    calc
      (∑ ω ∈ outcomes, weight ω * g ω) =
          (∑ ω ∈ outcomes, weight ω * (collisionEdges S (f ω)).card) +
          (∑ ω ∈ outcomes, weight ω * (badTripleEdges S (f ω) bad).card) := by
        simp only [g, Nat.cast_add, mul_add, Finset.sum_add_distrib]
      _ ≤ (Nat.choose S.card 2 : ℝ) * p + (Nat.choose S.card 3 : ℝ) * q :=
        add_le_add hpairMean htripleMean
      _ < _ := hsmall
  obtain ⟨ω, hω, hg⟩ := exists_nat_lt_of_weighted_sum_lt outcomes weight g
    (S.card - n + 1) hweight hnorm hmean
  have hbudget : n + (collisionEdges S (f ω)).card +
      (badTripleEdges S (f ω) bad).card ≤ S.card := by
    dsimp [g] at hg
    omega
  obtain ⟨T, hTS, hcard, hinj, hgood⟩ :=
    exists_sample_subset_avoiding S (f ω) bad n hbudget
  exact ⟨ω, hω, T, hTS, hcard, hinj, hgood⟩

end Problem355.Alteration

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.GeometricAlteration ===
section

namespace OAI


namespace Problem355.Alteration

public def smallTriangle (a : ℝ) (p q r : Point) : Prop :=
  p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ triangleArea p q r < a

theorem image_configuration {ι : Type*} (T : Finset ι) (f : ι → Point) (a : ℝ)
    (hinj : Set.InjOn f (T : Set ι))
    (hsquare : ∀ i ∈ T, pointInUnitSquare (f i))
    (hgood : ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T,
      i ≠ j → i ≠ k → j ≠ k → ¬ smallTriangle a (f i) (f j) (f k)) :
    ∃ P : Finset Point, P.card = T.card ∧ pointsInUnitSquare P ∧
      triangleAreasAtLeast P a := by
  classical
  refine ⟨T.image f, Finset.card_image_of_injOn hinj, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact hsquare i hi
  · intro p hp q hq r hr hpq hpr hqr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr
    have hij : i ≠ j := fun h => hpq (congrArg f h)
    have hik : i ≠ k := fun h => hpr (congrArg f h)
    have hjk : j ≠ k := fun h => hqr (congrArg f h)
    apply le_of_not_gt
    intro harea
    exact hgood i hi j hj k hk hij hik hjk ⟨hpq, hpr, hqr, harea⟩

theorem exists_point_configuration_of_marginal_bounds
    {Ω ι : Type*} [DecidableEq ι]
    (outcomes : Finset Ω) (weight : Ω → ℝ) (S : Finset ι)
    (f : Ω → ι → Point) (n : ℕ) (a : ℝ)
    (hweight : ∀ ω ∈ outcomes, 0 ≤ weight ω)
    (hnorm : ∑ ω ∈ outcomes, weight ω = 1)
    (hsquare : ∀ ω ∈ outcomes, ∀ i ∈ S, pointInUnitSquare (f ω i))
    (hn : n ≤ S.card) (p q : ℝ)
    (hpair : ∀ e ∈ S.powersetCard 2,
      (∑ ω ∈ outcomes, if e ∈ collisionEdges S (f ω) then weight ω else 0) ≤ p)
    (htriple : ∀ e ∈ S.powersetCard 3,
      (∑ ω ∈ outcomes,
        if e ∈ badTripleEdges S (f ω) (smallTriangle a) then weight ω else 0) ≤ q)
    (hsmall : (Nat.choose S.card 2 : ℝ) * p + (Nat.choose S.card 3 : ℝ) * q <
      ((S.card - n + 1 : ℕ) : ℝ)) :
    ∃ P : Finset Point, P.card = n ∧ pointsInUnitSquare P ∧
      triangleAreasAtLeast P a := by
  obtain ⟨ω, hω, T, hTS, hcard, hinj, hgood⟩ :=
    exists_good_sample_of_marginal_bounds outcomes weight S f (smallTriangle a) n
      hweight hnorm hn p q hpair htriple hsmall
  obtain ⟨P, hPcard, hPsquare, hParea⟩ := image_configuration T (f ω) a hinj
    (fun i hi => hsquare ω hω i (hTS hi)) hgood
  exact ⟨P, hPcard.trans hcard, hPsquare, hParea⟩

end Problem355.Alteration

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.SamplingErrors ===
section

namespace OAI


namespace Problem355.SamplingErrors

lemma log_bound_of_polynomial_bound {r N : ℝ} {m : ℕ}
    (hr : 1 ≤ r) (hN1 : 1 ≤ N) (hN : N ≤ r ^ m) :
    0 ≤ Real.log (2 * N) ∧ Real.log (2 * N) ≤ (m + 1 : ℝ) * r := by
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr
  have hN0 : 0 < N := lt_of_lt_of_le (by norm_num) hN1
  have hlogr : Real.log r ≤ r := Real.log_le_self hr0.le
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlogN : Real.log N ≤ (m : ℝ) * Real.log r := by
    simpa only [Real.log_pow] using Real.log_le_log hN0 hN
  constructor
  · apply Real.log_nonneg
    linarith
  · rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hN0.ne']
    have hm : (m : ℝ) * Real.log r ≤ (m : ℝ) * r :=
      mul_le_mul_of_nonneg_left hlogr (Nat.cast_nonneg m)
    nlinarith

lemma pair_error_le {r H n : ℝ} (hr : 1 ≤ r) (hH : r ≤ H)
    (hn : n ≤ r * H ^ 15) :
    n * H ^ 6 / (H ^ 10) ^ 3 ≤ 1 / r ^ 8 := by
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr
  have hH0 : 0 < H := hr0.trans_le hH
  calc
    n * H ^ 6 / (H ^ 10) ^ 3 ≤
        (r * H ^ 15) * H ^ 6 / (H ^ 10) ^ 3 := by
      gcongr
    _ = r / H ^ 9 := by field_simp
    _ ≤ r / r ^ 9 := by gcongr
    _ = 1 / r ^ 8 := by field_simp

lemma triple_error_le {r N n τ h B L A : ℝ}
    (hr : 1 ≤ r) (hN : 0 < N) (ht : 0 < τ)
    (hh0 : 0 ≤ h)
    (hn : n ^ 2 * τ ≤ r ^ 2 * N ^ 3)
    (hh : h ≤ 3 * B * τ) (hB : B ≤ r ^ 31)
    (hL : L ^ 2 ≤ A ^ 2 * r ^ 2) :
    n ^ 2 * L ^ 2 * h / (N ^ 3 * r ^ 41) ≤ 3 * A ^ 2 / r ^ 6 := by
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr
  have hn' : n ^ 2 ≤ r ^ 2 * N ^ 3 / τ := (le_div_iff₀ ht).mpr hn
  calc
    n ^ 2 * L ^ 2 * h / (N ^ 3 * r ^ 41) ≤
        (r ^ 2 * N ^ 3 / τ) * (A ^ 2 * r ^ 2) * (3 * B * τ) /
          (N ^ 3 * r ^ 41) := by
      gcongr
    _ ≤ (r ^ 2 * N ^ 3 / τ) * (A ^ 2 * r ^ 2) * (3 * r ^ 31 * τ) /
          (N ^ 3 * r ^ 41) := by
      gcongr
    _ = 3 * A ^ 2 / r ^ 6 := by field_simp

lemma sample_le_power {r H n τ : ℝ} (hr : 1 ≤ r) (hH : r ≤ H)
    (ht : 1 ≤ τ) (hn : n ^ 2 * τ ≤ r ^ 2 * (H ^ 10) ^ 3) :
    n ≤ r * H ^ 15 := by
  have hr0 : 0 ≤ r := le_trans (by norm_num) hr
  have hH0 : 0 ≤ H := hr0.trans hH
  have hnn : n ^ 2 ≤ n ^ 2 * τ := le_mul_of_one_le_right (sq_nonneg n) ht
  have heq : (r * H ^ 15) ^ 2 = r ^ 2 * (H ^ 10) ^ 3 := by ring
  have hpos : 0 ≤ r * H ^ 15 := by positivity
  nlinarith

lemma triple_error_log_le {r H n τ h B : ℝ} {m : ℕ}
    (hr : 1 ≤ r) (hH : r ≤ H) (ht : 1 ≤ τ) (hh0 : 0 ≤ h)
    (hn : n ^ 2 * τ ≤ r ^ 2 * (H ^ 10) ^ 3)
    (hh : h ≤ 3 * B * τ) (hB : B ≤ r ^ 31)
    (hpoly : H ^ 10 ≤ r ^ m) :
    n ^ 2 * (Real.log (2 * H ^ 10)) ^ 2 * h /
      ((H ^ 10) ^ 3 * r ^ 41) ≤ 3 * (m + 1 : ℝ) ^ 2 / r ^ 6 := by
  have hH1 : 1 ≤ H := hr.trans hH
  have hN1 : 1 ≤ H ^ 10 := one_le_pow₀ hH1
  have hlog := log_bound_of_polynomial_bound hr hN1 hpoly
  apply triple_error_le hr (lt_of_lt_of_le (by norm_num) hN1)
    (lt_of_lt_of_le (by norm_num) ht) hh0 hn hh hB
  simpa only [mul_pow] using (sq_le_sq₀ hlog.1 (by positivity)).mpr hlog.2

lemma errors_small {r A Cpair Ctriple epair etriple : ℝ}
    (hr : 1 ≤ r) (hCp : 0 ≤ Cpair) (hCt : 0 ≤ Ctriple)
    (hp : epair ≤ 1 / r ^ 8) (ht : etriple ≤ 3 * A ^ 2 / r ^ 6)
    (hlarge : 4 * Cpair + 24 * Ctriple * A ^ 2 < r) :
    4 * Cpair * epair + 8 * Ctriple * etriple < 1 := by
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr
  have hr8 : r ≤ r ^ 8 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hr (by norm_num : 1 ≤ 8))
  have hr6 : r ≤ r ^ 6 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hr (by norm_num : 1 ≤ 6))
  calc
    4 * Cpair * epair + 8 * Ctriple * etriple ≤
        4 * Cpair * (1 / r ^ 8) + 8 * Ctriple * (3 * A ^ 2 / r ^ 6) :=
      add_le_add (mul_le_mul_of_nonneg_left hp (by positivity))
        (mul_le_mul_of_nonneg_left ht (by positivity))
    _ = (4 * Cpair) / r ^ 8 + (24 * Ctriple * A ^ 2) / r ^ 6 := by ring
    _ ≤ (4 * Cpair) / r + (24 * Ctriple * A ^ 2) / r :=
      add_le_add (div_le_div_of_nonneg_left (by positivity) hr0 hr8)
        (div_le_div_of_nonneg_left (by positivity) hr0 hr6)
    _ = (4 * Cpair + 24 * Ctriple * A ^ 2) / r := by ring
    _ < 1 := (div_lt_one hr0).mpr hlarge

theorem relative_error_lt_one {r H n τ h B Cpair Ctriple : ℝ} {m : ℕ}
    (hr : 1 ≤ r) (hH : r ≤ H) (ht : 1 ≤ τ) (hh0 : 0 ≤ h)
    (hn : n ^ 2 * τ ≤ r ^ 2 * (H ^ 10) ^ 3)
    (hh : h ≤ 3 * B * τ) (hB : B ≤ r ^ 31)
    (hpoly : H ^ 10 ≤ r ^ m)
    (hCp : 0 ≤ Cpair) (hCt : 0 ≤ Ctriple)
    (hlarge : 4 * Cpair + 24 * Ctriple * (m + 1 : ℝ) ^ 2 < r) :
    4 * Cpair * (n * H ^ 6 / (H ^ 10) ^ 3) +
      8 * Ctriple * (n ^ 2 * (Real.log (2 * H ^ 10)) ^ 2 * h /
        ((H ^ 10) ^ 3 * r ^ 41)) < 1 := by
  exact errors_small hr hCp hCt
    (pair_error_le hr hH (sample_le_power hr hH ht hn))
    (triple_error_log_le hr hH ht hh0 hn hh hB hpoly) hlarge

end Problem355.SamplingErrors

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.FinalSampling ===
section

namespace OAI


noncomputable section

namespace Problem355.FinalSampling

open Finset

lemma deletion_margin {n : ℕ} {p q : ℝ} (hn : 0 < n)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hrelative : 4 * (n : ℝ) * p + 8 * (n : ℝ) ^ 2 * q < 1) :
    (Nat.choose (2 * n) 2 : ℝ) * p + (Nat.choose (2 * n) 3 : ℝ) * q <
      ((2 * n - n + 1 : ℕ) : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hc2 : (Nat.choose (2 * n) 2 : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by
    have hc : (Nat.choose (2 * n) 2 : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast Nat.choose_le_pow (2 * n) 2
    norm_num [mul_pow] at hc
    exact hc
  have hc3 : (Nat.choose (2 * n) 3 : ℝ) ≤ 8 * (n : ℝ) ^ 3 := by
    have hc : (Nat.choose (2 * n) 3 : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ 3 := by
      exact_mod_cast Nat.choose_le_pow (2 * n) 3
    norm_num [mul_pow] at hc
    exact hc
  calc
    (Nat.choose (2 * n) 2 : ℝ) * p + (Nat.choose (2 * n) 3 : ℝ) * q ≤
        4 * (n : ℝ) ^ 2 * p + 8 * (n : ℝ) ^ 3 * q :=
      add_le_add (mul_le_mul_of_nonneg_right hc2 hp)
        (mul_le_mul_of_nonneg_right hc3 hq)
    _ = (4 * (n : ℝ) * p + 8 * (n : ℝ) ^ 2 * q) * n := by ring
    _ < (n : ℝ) := by simpa using mul_lt_mul_of_pos_right hrelative hn0
    _ < ((2 * n - n + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show n < 2 * n - n + 1 by omega)

theorem power_configuration_of_marginal_bounds
    {Ω ι : Type*} [DecidableEq ι]
    (outcomes : Finset Ω) (weight : Ω → ℝ) (S : Finset ι)
    (f : Ω → ι → Point) (n : ℕ)
    (r H τ h B Cpair Ctriple : ℝ) (m : ℕ)
    (hn : 3 ≤ n) (hcard : S.card = 2 * n)
    (hr : 64 ≤ r) (hH : r ≤ H) (ht : 1 ≤ τ) (hh0 : 0 ≤ h)
    (hsample : (n : ℝ) ^ 2 * τ ≤ r ^ 2 * (H ^ 10) ^ 3)
    (hh : h ≤ 3 * B * τ) (hB : B ≤ r ^ 31)
    (hpoly : H ^ 10 ≤ r ^ m)
    (hCp : 0 ≤ Cpair) (hCt : 0 ≤ Ctriple)
    (hlarge : 4 * Cpair + 24 * Ctriple * (m + 1 : ℝ) ^ 2 < r)
    (hsize : (n : ℝ) ≤ Real.rpow r (100000 * (heilbronnK : ℝ)))
    (harea : r ^ 2 / 64 ≤ (n : ℝ) ^ 2 * (τ / (16 * (H ^ 10) ^ 3)))
    (hweight : ∀ ω ∈ outcomes, 0 ≤ weight ω)
    (hnorm : ∑ ω ∈ outcomes, weight ω = 1)
    (hsquare : ∀ ω ∈ outcomes, ∀ i ∈ S, pointInUnitSquare (f ω i))
    (hpair : ∀ e ∈ S.powersetCard 2,
      (∑ ω ∈ outcomes,
        if e ∈ Alteration.collisionEdges S (f ω) then weight ω else 0) ≤
          Cpair * H ^ 6 / (H ^ 10) ^ 3)
    (htriple : ∀ e ∈ S.powersetCard 3,
      (∑ ω ∈ outcomes,
        if e ∈ Alteration.badTripleEdges S (f ω)
          (Alteration.smallTriangle (τ / (16 * (H ^ 10) ^ 3))) then weight ω else 0) ≤
          Ctriple * (Real.log (2 * H ^ 10)) ^ 2 * h /
            ((H ^ 10) ^ 3 * r ^ 41)) :
    ∃ P : Finset Point, P.card = n ∧ pointsInUnitSquare P ∧
      triangleAreasAtLeast P (Real.rpow (n : ℝ) (-2 + heilbronnExponent)) := by
  classical
  have hr1 : 1 ≤ r := by linarith
  have hH0 : 0 < H := lt_of_lt_of_le (by linarith : 0 < r) hH
  have hn0 : 0 < n := by omega
  have hrelative := SamplingErrors.relative_error_lt_one hr1 hH ht hh0
    hsample hh hB hpoly hCp hCt hlarge
  have hrelative' :
      4 * (n : ℝ) * (Cpair * H ^ 6 / (H ^ 10) ^ 3) +
      8 * (n : ℝ) ^ 2 * (Ctriple * (Real.log (2 * H ^ 10)) ^ 2 * h /
        ((H ^ 10) ^ 3 * r ^ 41)) < 1 := by
    convert hrelative using 1; ring
  have hbudget := deletion_margin hn0
    (show 0 ≤ Cpair * H ^ 6 / (H ^ 10) ^ 3 by positivity)
    (show 0 ≤ Ctriple * (Real.log (2 * H ^ 10)) ^ 2 * h /
      ((H ^ 10) ^ 3 * r ^ 41) by positivity) hrelative'
  obtain ⟨P, hPn, hPsquare, hParea⟩ :=
    Alteration.exists_point_configuration_of_marginal_bounds outcomes weight S f n
      (τ / (16 * (H ^ 10) ^ 3)) hweight hnorm hsquare
      (by rw [hcard]; omega) _ _ hpair htriple (by simpa [hcard] using hbudget)
  refine ⟨P, hPn, hPsquare, ?_⟩
  have hK : 0 < (heilbronnK : ℝ) := by
    by_contra hK
    have he : 100000 * (heilbronnK : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by norm_num) (le_of_not_gt hK)
    have hpow : Real.rpow r (100000 * (heilbronnK : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hr1 he
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hpower := scaled_area_implies_heilbronn_power
    (show (0 : ℝ) < n by exact_mod_cast hn0) hr hK hsize harea
  have hpower' : Real.rpow (n : ℝ) (-2 + heilbronnExponent) ≤
      τ / (16 * (H ^ 10) ^ 3) := by
    simpa only [heilbronnExponent] using hpower
  intro p hp q hq s hs hpq hps hqs
  exact hpower'.trans (hParea p hp q hq s hs hpq hps hqs)

end Problem355.FinalSampling

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.SharedGeometricAlteration ===
section

namespace OAI


open Finset

noncomputable section

namespace Problem355.SharedGeometricAlteration

lemma triangleArea_swap_left (p q r : Point) : triangleArea p q r = triangleArea q p r := by
  unfold triangleArea
  have h : (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1) =
      -((p.1 - q.1) * (r.2 - q.2) - (p.2 - q.2) * (r.1 - q.1)) := by ring
  rw [h, abs_neg]

lemma triangleArea_swap_right (p q r : Point) : triangleArea p q r = triangleArea p r q := by
  unfold triangleArea
  have h : (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1) =
      -((r.1 - p.1) * (q.2 - p.2) - (r.2 - p.2) * (q.1 - p.1)) := by ring
  rw [h, abs_neg]

lemma pair_collision_iff {I : Type*} [DecidableEq I] (S : Finset I) (f : I → Point)
    {i j : I} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) :
    {i, j} ∈ Alteration.collisionEdges S f ↔ f i = f j := by
  classical
  constructor
  · intro h
    simp only [Alteration.collisionEdges, mem_filter] at h
    obtain ⟨u, hu, v, hv, huv, he⟩ := h.2
    simp only [mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> aesop
  · exact Alteration.pair_mem_collisionEdges S f hi hj hij

lemma triple_bad_iff {I : Type*} [DecidableEq I] (S : Finset I) (f : I → Point)
    (a : ℝ) {i j k : I} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    {i, j, k} ∈ Alteration.badTripleEdges S f (Alteration.smallTriangle a) ↔
      Alteration.smallTriangle a (f i) (f j) (f k) := by
  classical
  constructor
  · intro h
    obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw, he⟩ := (mem_filter.mp h).2
    simp only [mem_insert, mem_singleton] at hu hv hw
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      rcases hw with rfl | rfl | rfl <;>
      simp_all [Alteration.smallTriangle, ne_comm, triangleArea_swap_left, triangleArea_swap_right]
  · exact Alteration.triple_mem_badTripleEdges S f (Alteration.smallTriangle a)
      hi hj hk hij hik hjk

variable {Θ X : Type*} [Fintype Θ] [Fintype X]

public def pairMass (ρ : Θ → ℝ) (μ : Θ → X → ℝ) (point : Θ → X → Point) : ℝ := by
  classical
  exact ∑ z : Θ × (Fin 2 → X),
    if point z.1 (z.2 0) = point z.1 (z.2 1)
      then ConditionalSamples.sharedWeight ρ μ z else 0

public def tripleMass (ρ : Θ → ℝ) (μ : Θ → X → ℝ) (point : Θ → X → Point) (a : ℝ) : ℝ := by
  classical
  exact ∑ z : Θ × (Fin 3 → X),
    if Alteration.smallTriangle a (point z.1 (z.2 0)) (point z.1 (z.2 1))
        (point z.1 (z.2 2))
      then ConditionalSamples.sharedWeight ρ μ z else 0

theorem exists_configuration (m n : ℕ) (hn : n ≤ m) (a p q : ℝ)
    (ρ : Θ → ℝ) (μ : Θ → X → ℝ) (point : Θ → X → Point)
    (hρ0 : ∀ θ, 0 ≤ ρ θ) (hρ1 : ∑ θ, ρ θ = 1)
    (hμ0 : ∀ θ x, 0 ≤ μ θ x) (hμ1 : ∀ θ, ∑ x, μ θ x = 1)
    (hsquare : ∀ θ x, pointInUnitSquare (point θ x))
    (hpair : pairMass ρ μ point ≤ p) (htriple : tripleMass ρ μ point a ≤ q)
    (hbudget : (Nat.choose m 2 : ℝ) * p + (Nat.choose m 3 : ℝ) * q <
      ((m - n + 1 : ℕ) : ℝ)) :
    ∃ P : Finset Point, P.card = n ∧ pointsInUnitSquare P ∧ triangleAreasAtLeast P a := by
  classical
  let W : Θ × (Fin m → X) → ℝ := ConditionalSamples.sharedWeight ρ μ
  let f : (Θ × (Fin m → X)) → Fin m → Point := fun z i => point z.1 (z.2 i)
  apply Alteration.exists_point_configuration_of_marginal_bounds
    (univ : Finset (Θ × (Fin m → X))) W (univ : Finset (Fin m)) f n a
    (fun z _ => ConditionalSamples.sharedWeight_nonneg ρ μ hρ0 hμ0 z)
    (ConditionalSamples.sum_sharedWeight ρ μ hρ1 hμ1)
    (fun z _ i _ => hsquare z.1 (z.2 i)) (by simpa using hn) p q
  · intro e he
    obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp he).2
    have hiff (z : Θ × (Fin m → X)) :
        {i, j} ∈ Alteration.collisionEdges univ (f z) ↔
          point z.1 (z.2 i) = point z.1 (z.2 j) :=
      pair_collision_iff univ (f z) (mem_univ i) (mem_univ j) hij
    have hm := ConditionalSamples.shared_pair_marginal ρ μ hμ1 hij
      (fun θ x y => if point θ x = point θ y then (1 : ℝ) else 0)
    have heq : (∑ z : Θ × (Fin m → X),
        if {i, j} ∈ Alteration.collisionEdges univ (f z) then W z else 0) =
          pairMass ρ μ point := by
      simp_rw [hiff]
      simpa only [W, pairMass, mul_ite, mul_one, mul_zero] using hm
    exact heq.trans_le hpair
  · intro e he
    obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := card_eq_three.mp (mem_powersetCard.mp he).2
    have hiff (z : Θ × (Fin m → X)) :
        {i, j, k} ∈ Alteration.badTripleEdges univ (f z) (Alteration.smallTriangle a) ↔
          Alteration.smallTriangle a (point z.1 (z.2 i)) (point z.1 (z.2 j))
            (point z.1 (z.2 k)) :=
      triple_bad_iff univ (f z) a (mem_univ i) (mem_univ j) (mem_univ k) hij hik hjk
    have hm := ConditionalSamples.shared_triple_marginal ρ μ hμ1 hij hik hjk
      (fun θ x y z => if Alteration.smallTriangle a (point θ x) (point θ y) (point θ z)
        then (1 : ℝ) else 0)
    have heq : (∑ z : Θ × (Fin m → X),
        if {i, j, k} ∈ Alteration.badTripleEdges univ (f z) (Alteration.smallTriangle a)
          then W z else 0) = tripleMass ρ μ point a := by
      simp_rw [hiff]
      simpa only [W, tripleMass, mul_ite, mul_one, mul_zero] using hm
    exact heq.trans_le htriple
  · simpa using hbudget

end Problem355.SharedGeometricAlteration

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.ParameterSampling ===
section

namespace OAI


noncomputable section

namespace Problem355.ParameterSampling

open Parameters Parameters.PrimeParameterData

public structure PointLaw where
  Environment : Type
  Column : Type
  environmentFintype : Fintype Environment
  columnFintype : Fintype Column
  rho : Environment → ℝ
  mu : Environment → Column → ℝ
  point : Environment → Column → Point
  rho_nonneg : ∀ θ, 0 ≤ rho θ
  rho_sum : @Finset.sum Environment ℝ _ Finset.univ rho = 1
  mu_nonneg : ∀ θ x, 0 ≤ mu θ x
  mu_sum : ∀ θ, @Finset.sum Column ℝ _ Finset.univ (mu θ) = 1
  in_square : ∀ θ x, pointInUnitSquare (point θ x)

public instance (L : PointLaw) : Fintype L.Environment := L.environmentFintype
public instance (L : PointLaw) : Fintype L.Column := L.columnFintype

public def PointLaw.pairProbability (L : PointLaw) : ℝ :=
  SharedGeometricAlteration.pairMass L.rho L.mu L.point

public def PointLaw.tripleProbability (L : PointLaw) (a : ℝ) : ℝ :=
  SharedGeometricAlteration.tripleMass L.rho L.mu L.point a

lemma r_le_sampleCard {k r : ℕ} (D : PrimeParameterData k r) : r ≤ D.sampleCard := by
  have ht : (0 : ℝ) < D.tau := by exact_mod_cast D.tau_pos
  have hratio : (1 : ℝ) ≤ (D.N : ℝ) ^ 3 / D.tau :=
    (le_div_iff₀ ht).2 (by simpa using D.real_bounds.2.2.1)
  have hsqrt : (1 : ℝ) ≤ Real.sqrt ((D.N : ℝ) ^ 3 / D.tau) := by
    simpa using Real.sqrt_le_sqrt hratio
  apply Nat.le_floor
  simpa using mul_le_mul_of_nonneg_left hsqrt (Nat.cast_nonneg r)

lemma relative_error_lt_one {k r : ℕ} (D : PrimeParameterData k r)
    {Cp Ct : ℝ} (hCp : 0 ≤ Cp) (hCt : 0 ≤ Ct)
    (hlarge : 4 * Cp + 24 * Ct * (31620 * k + 1 : ℝ) ^ 2 < r) :
    4 * (D.sampleCard : ℝ) * (Cp * (D.M : ℝ) ^ 6 / (D.N : ℝ) ^ 3) +
      8 * (D.sampleCard : ℝ) ^ 2 *
        (Ct * (Real.log (2 * (D.N : ℝ))) ^ 2 * D.h /
          ((D.N : ℝ) ^ 3 * (r : ℝ) ^ 41)) < 1 := by
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast D.r_pos
  have hM : (r : ℝ) ≤ D.M := by exact_mod_cast D.r_le_M
  have ht : (1 : ℝ) ≤ D.tau := D.real_bounds.2.1
  have hN : (D.N : ℝ) = (D.M : ℝ) ^ 10 := by simp only [N, Nat.cast_pow]
  have hs : (D.sampleCard : ℝ) ^ 2 * D.tau ≤ (r : ℝ) ^ 2 * ((D.M : ℝ) ^ 10) ^ 3 := by
    rw [← hN]
    exact sample_floor_square_bound (Nat.cast_nonneg r) (Nat.cast_nonneg D.N)
      (by exact_mod_cast D.tau_pos)
  have hh : (D.h : ℝ) ≤ 3 * (D.B : ℝ) * D.tau := by
    exact_mod_cast power_le_three_base_threshold D.base_ge_three D.two_le_k
  have hb : (D.B : ℝ) ≤ (r : ℝ) ^ 31 := by exact_mod_cast D.base_polynomial
  have hp : (D.M : ℝ) ^ 10 ≤ (r : ℝ) ^ (31620 * k) := by
    rw [← hN]
    exact D.real_bounds.2.2.2.2
  have hl : 4 * Cp + 24 * Ct * ((31620 * k : ℕ) + 1 : ℝ) ^ 2 < r := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hlarge
  have he := SamplingErrors.relative_error_lt_one hr hM ht (Nat.cast_nonneg D.h)
    hs hh hb hp hCp hCt hl
  rw [← hN] at he
  convert he using 1; ring

theorem configuration_of_law {k r : ℕ} (D : PrimeParameterData k r)
    (L : PointLaw) {Cp Ct : ℝ} (hCp : 0 ≤ Cp) (hCt : 0 ≤ Ct)
    (hlarge : 4 * Cp + 24 * Ct * (31620 * k + 1 : ℝ) ^ 2 < r)
    (hpair : L.pairProbability ≤ Cp * (D.M : ℝ) ^ 6 / (D.N : ℝ) ^ 3)
    (htriple : L.tripleProbability (D.tau / (16 * (D.N : ℝ) ^ 3)) ≤
      Ct * (Real.log (2 * (D.N : ℝ))) ^ 2 * D.h / ((D.N : ℝ) ^ 3 * (r : ℝ) ^ 41)) :
    ∃ P : Finset Point, P.card = D.sampleCard ∧ pointsInUnitSquare P ∧
      triangleAreasAtLeast P (D.tau / (16 * (D.N : ℝ) ^ 3)) := by
  have hn : 0 < D.sampleCard := D.r_pos.trans_le (r_le_sampleCard D)
  have hbudget := FinalSampling.deletion_margin hn
    (show 0 ≤ Cp * (D.M : ℝ) ^ 6 / (D.N : ℝ) ^ 3 by positivity)
    (show 0 ≤ Ct * (Real.log (2 * (D.N : ℝ))) ^ 2 * D.h /
      ((D.N : ℝ) ^ 3 * (r : ℝ) ^ 41) by positivity)
    (relative_error_lt_one D hCp hCt hlarge)
  exact SharedGeometricAlteration.exists_configuration (2 * D.sampleCard) D.sampleCard
    (by omega) _ _ _ L.rho L.mu L.point L.rho_nonneg L.rho_sum L.mu_nonneg L.mu_sum
    L.in_square hpair htriple hbudget

theorem heilbronn_power_lower_bound_of_point_laws
    (Cp Ct : ℝ) (hCp : 0 ≤ Cp) (hCt : 0 ≤ Ct)
    (hconstruction : ∃ r0 : ℕ, ∀ r : ℕ, r0 ≤ r → r.Prime → Odd r →
      ∀ D : PrimeParameterData heilbronnK r, ∃ L : PointLaw,
        L.pairProbability ≤ Cp * (D.M : ℝ) ^ 6 / (D.N : ℝ) ^ 3 ∧
        L.tripleProbability (D.tau / (16 * (D.N : ℝ) ^ 3)) ≤
          Ct * (Real.log (2 * (D.N : ℝ))) ^ 2 * D.h /
            ((D.N : ℝ) ^ 3 * (r : ℝ) ^ 41)) :
    0 < heilbronnExponent ∧
      ∃ n : ℕ → ℕ, ∃ P : ℕ → Finset Point,
        Filter.Tendsto n Filter.atTop Filter.atTop ∧
        ∀ j : ℕ, 3 ≤ n j ∧ (P j).card = n j ∧ pointsInUnitSquare (P j) ∧
          triangleAreasAtLeast (P j)
            (Real.rpow (n j : ℝ) (-2 + heilbronnExponent)) := by
  obtain ⟨r0, hc⟩ := hconstruction
  obtain ⟨r1, hr1⟩ := exists_nat_gt
    (4 * Cp + 24 * Ct * (31620 * (heilbronnK : ℝ) + 1) ^ 2)
  apply heilbronn_power_lower_bound_of_large_prime_configurations
  refine ⟨max r0 r1, ?_⟩
  intro r hr hp ho D
  obtain ⟨L, hpair, htriple⟩ := hc r ((le_max_left _ _).trans hr) hp ho D
  have hlarge : 4 * Cp + 24 * Ct * (31620 * (heilbronnK : ℝ) + 1) ^ 2 < r :=
    hr1.trans_le (by exact_mod_cast (le_max_right r0 r1).trans hr)
  exact configuration_of_law D L hCp hCt hlarge hpair htriple

end Problem355.ParameterSampling

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.IntegerPointLaw ===
section

namespace OAI


noncomputable section

namespace Problem355.IntegerPointLaw

open IntegerSampling ConditionalSamples ParameterSampling

public def ofMixture {Θ D : Type} [Fintype Θ] [Fintype D]
    (h q L s : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (hL : 0 < L) (hs : 0 < s)
    (rho : Θ → ℝ) (p : D → ℝ)
    (a : Θ → D → Fin 3 → ZMod h)
    (V : Θ → Finset (Fin 3 → ZMod q))
    (hrho : ∀ θ, 0 ≤ rho θ) (hsum : ∑ θ, rho θ = 1)
    (hp : ∀ d, 0 ≤ p d) (hpsum : ∑ d, p d = 1)
    (hV : ∀ θ, (V θ).card = s) : PointLaw where
  Environment := Θ
  Column := Box (L * (h * q)) 3 (samplingShift (L * (h * q)))
  environmentFintype := inferInstance
  columnFintype := inferInstance
  rho := rho
  mu := fun θ => mixtureWeight p (fun d => columnLaw h q L
    (samplingShift (L * (h * q))) (a θ d) (V θ) s)
  point := fun _ x => project x
  rho_nonneg := hrho
  rho_sum := hsum
  mu_nonneg := fun θ x => mixtureWeight_nonneg p _ hp
    (fun d x => columnLaw_nonneg h q L _ (a θ d) (V θ) s x) x
  mu_sum := fun θ => sum_mixtureWeight p _ hpsum
    (fun d => sum_columnLaw h q L hc hL _ (a θ d) (V θ) s hs (hV θ))
  in_square := fun _ x => project_in_unitSquare
    (mul_pos hL (mul_pos (NeZero.pos h) (NeZero.pos q))) x

public def ofIndependentEnvironments {Θ Ω D : Type}
    [Fintype Θ] [Fintype Ω] [Fintype D]
    (h q L s : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (hL : 0 < L) (hs : 0 < s)
    (rho : Θ → ℝ) (w : Ω → ℝ) (p : D → ℝ)
    (a : Θ → D → Fin 3 → ZMod h)
    (V : Ω → Finset (Fin 3 → ZMod q))
    (hrho : ∀ θ, 0 ≤ rho θ) (hsum : ∑ θ, rho θ = 1)
    (hw : ∀ ω, 0 ≤ w ω) (hwsum : ∑ ω, w ω = 1)
    (hp : ∀ d, 0 ≤ p d) (hpsum : ∑ d, p d = 1)
    (hV : ∀ ω, (V ω).card = s) : PointLaw :=
  ofMixture h q L s hc hL hs (fun z : Θ × Ω => rho z.1 * w z.2) p
    (fun z d => a z.1 d) (fun z => V z.2)
    (fun z => mul_nonneg (hrho z.1) (hw z.2))
    (by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, hwsum, mul_one]
      exact hsum)
    hp hpsum (fun z => hV z.2)

public def ofSpecialLinear {Ω D : Type} [Fintype Ω] [Fintype D]
    (h q L s : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (hL : 0 < L) (hs : 0 < s)
    (w : Ω → ℝ) (p : D → ℝ) (c : D → Fin 3 → ZMod h)
    (V : Ω → Finset (Fin 3 → ZMod q))
    (hw : ∀ ω, 0 ≤ w ω) (hwsum : ∑ ω, w ω = 1)
    (hp : ∀ d, 0 ≤ p d) (hpsum : ∑ d, p d = 1)
    (hV : ∀ ω, (V ω).card = s) : PointLaw := by
  classical
  let G := Matrix.SpecialLinearGroup (Fin 3) (ZMod h)
  apply ofIndependentEnvironments h q L s hc hL hs
    (fun _ : G => 1 / (Nat.card G : ℝ)) w p (fun g d => g • c d) V
  · intro g
    positivity
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Nat.card_eq_fintype_card]
    exact mul_one_div_cancel (by positivity)
  · exact hw
  · exact hwsum
  · exact hp
  · exact hpsum
  · exact hV

end Problem355.IntegerPointLaw

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.GcdPairCount ===
section

namespace OAI


namespace Problem355.GcdPairCount

open Finset

lemma sum_dvd_indicator (M d c : ℕ) :
    (∑ s ∈ Ioc 0 M, if d ∣ s then c else 0) = (M / d) * c := by
  rw [← Finset.sum_filter]
  simp [Nat.Ioc_filter_dvd_card_eq_div]

lemma common_divisor_square_sum (M d : ℕ) :
    (∑ s ∈ Ioc 0 M, ∑ t ∈ Ioc 0 M,
      if d ∣ s ∧ d ∣ t then d ^ 2 else 0) = (d * (M / d)) ^ 2 := by
  simp_rw [ite_and]
  simp_rw [Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp_rw [sum_dvd_indicator]
  ring

theorem sum_gcd_sq_le_cube (M : ℕ) :
    (∑ s ∈ Ioc 0 M, ∑ t ∈ Ioc 0 M, (Nat.gcd s t) ^ 2) ≤ M ^ 3 := by
  have hpoint (s : ℕ) (hs : s ∈ Ioc 0 M) (t : ℕ) (ht : t ∈ Ioc 0 M) :
      (Nat.gcd s t) ^ 2 ≤ ∑ d ∈ Ioc 0 M,
        if d ∣ s ∧ d ∣ t then d ^ 2 else 0 := by
    have hs' := Finset.mem_Ioc.mp hs
    have hg : Nat.gcd s t ∈ Ioc 0 M := by
      exact Finset.mem_Ioc.mpr ⟨Nat.gcd_pos_of_pos_left t hs'.1,
        (Nat.gcd_le_left t hs'.1).trans hs'.2⟩
    have h := Finset.single_le_sum
      (f := fun d => if d ∣ s ∧ d ∣ t then d ^ 2 else 0)
      (fun _ _ => Nat.zero_le _) hg
    simpa [Nat.gcd_dvd_left, Nat.gcd_dvd_right] using h
  calc
    (∑ s ∈ Ioc 0 M, ∑ t ∈ Ioc 0 M, (Nat.gcd s t) ^ 2)
        ≤ ∑ s ∈ Ioc 0 M, ∑ t ∈ Ioc 0 M, ∑ d ∈ Ioc 0 M,
            if d ∣ s ∧ d ∣ t then d ^ 2 else 0 := by
      exact Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun t ht => hpoint s hs t ht
    _ = ∑ s ∈ Ioc 0 M, ∑ d ∈ Ioc 0 M, ∑ t ∈ Ioc 0 M,
          if d ∣ s ∧ d ∣ t then d ^ 2 else 0 := by
      apply Finset.sum_congr rfl
      intro s hs
      exact Finset.sum_comm
    _ = ∑ d ∈ Ioc 0 M, ∑ s ∈ Ioc 0 M, ∑ t ∈ Ioc 0 M,
          if d ∣ s ∧ d ∣ t then d ^ 2 else 0 := Finset.sum_comm
    _ = ∑ d ∈ Ioc 0 M, (d * (M / d)) ^ 2 := by
      exact Finset.sum_congr rfl fun d hd => common_divisor_square_sum M d
    _ ≤ ∑ d ∈ Ioc 0 M, M ^ 2 := by
      apply Finset.sum_le_sum
      intro d hd
      exact Nat.pow_le_pow_left (Nat.mul_div_le M d) 2
    _ = M ^ 3 := by simp [pow_succ, Nat.mul_comm]

end Problem355.GcdPairCount

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.ProportionalPairs ===
section

namespace OAI


open Finset

noncomputable section

namespace Problem355.ProportionalPairs

theorem proportional_parameter (a b x y : ℕ) (ha : 0 < a) (_hb : 0 < b)
    (hx : x < a) (hxy : a * y = b * x) :
    ∃ k < Nat.gcd a b,
      x = (a / Nat.gcd a b) * k ∧ y = (b / Nat.gcd a b) * k := by
  let g := Nat.gcd a b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hag : g * (a / g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hbg : g * (b / g) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hap : 0 < a / g := by nlinarith
  have hxy' : (a / g) * y = (b / g) * x := by
    apply Nat.mul_left_cancel hg
    simpa only [← mul_assoc, hag, hbg] using hxy
  have hd : a / g ∣ x :=
    (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
      ⟨y, hxy'.symm⟩
  obtain ⟨k, hk⟩ := hd
  refine ⟨k, ?_, hk, ?_⟩
  · nlinarith
  · apply Nat.mul_left_cancel hap
    rw [hxy', hk]
    ring

theorem card_coordinate_pairs_le_gcd (N a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hNa : N ≤ a) :
    ((range N ×ˢ range N).filter fun p : ℕ × ℕ => a * p.2 = b * p.1).card ≤
      Nat.gcd a b := by
  let S := (range N ×ˢ range N).filter fun p : ℕ × ℕ => a * p.2 = b * p.1
  let g := Nat.gcd a b
  let f : ℕ × ℕ → ℕ := fun p => p.1 / (a / g)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hag : g * (a / g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hap : 0 < a / g := by nlinarith
  have hparam (p : ℕ × ℕ) (hp : p ∈ S) :
      ∃ k < g, p.1 = (a / g) * k ∧ p.2 = (b / g) * k := by
    have hp' := mem_filter.mp hp
    have hxp := mem_range.mp (mem_product.mp hp'.1).1
    exact proportional_parameter a b p.1 p.2 ha hb (lt_of_lt_of_le hxp hNa) hp'.2
  have hf (p : ℕ × ℕ) (hp : p ∈ S) : f p < g := by
    obtain ⟨k, hk, hx, hy⟩ := hparam p hp
    simpa only [f, hx, Nat.mul_div_right _ hap] using hk
  have hinj : Set.InjOn f ↑S := by
    intro p hp q hq hpq
    obtain ⟨k, hk, hx, hy⟩ := hparam p hp
    obtain ⟨l, hl, qx, qy⟩ := hparam q hq
    have hkl : k = l := by
      simpa only [f, hx, qx, Nat.mul_div_right _ hap] using hpq
    apply Prod.ext <;> simp_all
  simpa only [card_range] using
    (Finset.card_le_card_of_injOn f (fun p hp => mem_range.mpr (hf p hp)) hinj)

theorem sum_gcd_sq_le_cube_of_subset (M : ℕ) (H : Finset ℕ)
    (hH : H ⊆ Ico 1 (M + 1)) :
    (∑ a ∈ H, ∑ b ∈ H, Nat.gcd a b ^ 2) ≤ M ^ 3 := by
  calc
    _ ≤ ∑ a ∈ H, ∑ b ∈ Ico 1 (M + 1), Nat.gcd a b ^ 2 := by
      exact sum_le_sum fun a _ => sum_le_sum_of_subset hH
    _ ≤ ∑ a ∈ Ico 1 (M + 1), ∑ b ∈ Ico 1 (M + 1), Nat.gcd a b ^ 2 :=
      sum_le_sum_of_subset hH
    _ ≤ M ^ 3 := by
      have heq : Ico 1 (M + 1) = Ioc 0 M := by
        ext a
        simp only [mem_Ico, mem_Ioc]
        omega
      rw [heq]
      exact GcdPairCount.sum_gcd_sq_le_cube M

public def coordinatePairs (N a b : ℕ) : Finset (ℕ × ℕ) :=
  (range N ×ˢ range N).filter fun p => a * p.2 = b * p.1

public def proportionalPairParameters (N : ℕ) : Finset (Σ _a : ℕ, Σ _b : ℕ, (ℕ × ℕ) × (ℕ × ℕ)) :=
  (Ico N (2 * N)).sigma fun a =>
    (Ico N (2 * N)).sigma fun b => coordinatePairs N a b ×ˢ coordinatePairs N a b

theorem card_proportionalPairParameters_le (N : ℕ) (hN : 0 < N) :
    (proportionalPairParameters N).card ≤ 8 * N ^ 3 := by
  have hH : Ico N (2 * N) ⊆ Ico 1 (2 * N + 1) := by
    intro a ha
    simp only [mem_Ico] at ha ⊢
    omega
  calc
    _ = ∑ a ∈ Ico N (2 * N), ∑ b ∈ Ico N (2 * N),
        (coordinatePairs N a b).card ^ 2 := by
      simp only [proportionalPairParameters, card_sigma, card_product, pow_two]
    _ ≤ ∑ a ∈ Ico N (2 * N), ∑ b ∈ Ico N (2 * N), Nat.gcd a b ^ 2 := by
      apply sum_le_sum
      intro a ha
      apply sum_le_sum
      intro b hb
      apply Nat.pow_le_pow_left
      exact card_coordinate_pairs_le_gcd N a b
        (lt_of_lt_of_le hN (mem_Ico.mp ha).1)
        (lt_of_lt_of_le hN (mem_Ico.mp hb).1) (mem_Ico.mp ha).1
    _ ≤ (2 * N) ^ 3 := sum_gcd_sq_le_cube_of_subset (2 * N) _ hH
    _ = 8 * N ^ 3 := by ring

public abbrev NatColumn := (ℕ × ℕ) × ℕ

public def columnBox (N : ℕ) : Finset NatColumn :=
  (range N ×ˢ range N) ×ˢ Ico N (2 * N)

public def Proportional (u v : NatColumn) : Prop :=
  u.2 * v.1.1 = v.2 * u.1.1 ∧ u.2 * v.1.2 = v.2 * u.1.2

public instance (u v : NatColumn) : Decidable (Proportional u v) :=
  inferInstanceAs (Decidable (_ ∧ _))

public def proportionalPairs (N : ℕ) : Finset (NatColumn × NatColumn) :=
  (columnBox N ×ˢ columnBox N).filter fun p => Proportional p.1 p.2

theorem card_proportionalPairs_le (N : ℕ) (hN : 0 < N) :
    (proportionalPairs N).card ≤ 8 * N ^ 3 := by
  let f : NatColumn × NatColumn → Σ _a : ℕ, Σ _b : ℕ, (ℕ × ℕ) × (ℕ × ℕ) :=
    fun p => ⟨p.1.2, p.2.2, (p.1.1.1, p.2.1.1), (p.1.1.2, p.2.1.2)⟩
  have hf : Set.MapsTo f ↑(proportionalPairs N) ↑(proportionalPairParameters N) := by
    intro p hp
    change p ∈ proportionalPairs N at hp
    change f p ∈ proportionalPairParameters N
    have hfilter := Finset.mem_filter.mp hp
    have hpairs := Finset.mem_product.mp hfilter.1
    have hleft := Finset.mem_product.mp hpairs.1
    have hright := Finset.mem_product.mp hpairs.2
    have hleftCoords := Finset.mem_product.mp hleft.1
    have hrightCoords := Finset.mem_product.mp hright.1
    simp only [f, proportionalPairParameters, mem_sigma, mem_product,
      coordinatePairs, mem_filter]
    exact ⟨hleft.2, hright.2,
      ⟨⟨hleftCoords.1, hrightCoords.1⟩, hfilter.2.1⟩,
      ⟨⟨hleftCoords.2, hrightCoords.2⟩, hfilter.2.2⟩⟩
  have hinj : Function.Injective f := by
    rintro ⟨⟨⟨px, py⟩, pz⟩, ⟨⟨qx, qy⟩, qz⟩⟩
      ⟨⟨⟨rx, ry⟩, rz⟩, ⟨⟨sx, sy⟩, sz⟩⟩ h
    simp only [f, Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at h ⊢
    tauto
  exact (card_le_card_of_injOn f hf hinj.injOn).trans
    (card_proportionalPairParameters_le N hN)

public def project (u : NatColumn) : ℝ × ℝ :=
  ((u.1.1 : ℝ) / u.2, (u.1.2 : ℝ) / u.2)

theorem project_eq_iff_proportional (u v : NatColumn) (hu : 0 < u.2) (hv : 0 < v.2) :
    project u = project v ↔ Proportional u v := by
  have hu' : (u.2 : ℝ) ≠ 0 := by exact_mod_cast hu.ne'
  have hv' : (v.2 : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  simp only [project, Prod.mk.injEq, div_eq_div_iff hu' hv', Proportional]
  constructor
  · rintro ⟨hx, hy⟩
    norm_cast at hx hy
    constructor <;> nlinarith
  · rintro ⟨hx, hy⟩
    constructor
    · exact_mod_cast (show u.1.1 * v.2 = v.1.1 * u.2 by nlinarith)
    · exact_mod_cast (show u.1.2 * v.2 = v.1.2 * u.2 by nlinarith)

theorem card_equal_projection_pairs_le (N : ℕ) (hN : 0 < N) :
    ((columnBox N ×ˢ columnBox N).filter fun p => project p.1 = project p.2).card ≤
      8 * N ^ 3 := by
  classical
  have heq : ((columnBox N ×ˢ columnBox N).filter fun p => project p.1 = project p.2) =
      proportionalPairs N := by
    ext p
    simp only [mem_filter, proportionalPairs]
    constructor
    · rintro ⟨hp, he⟩
      have hp' := mem_product.mp hp
      have hu := (mem_product.mp hp'.1).2
      have hv := (mem_product.mp hp'.2).2
      exact ⟨hp, (project_eq_iff_proportional _ _
        (lt_of_lt_of_le hN (mem_Ico.mp hu).1)
        (lt_of_lt_of_le hN (mem_Ico.mp hv).1)).mp he⟩
    · rintro ⟨hp, he⟩
      have hp' := mem_product.mp hp
      have hu := (mem_product.mp hp'.1).2
      have hv := (mem_product.mp hp'.2).2
      exact ⟨hp, (project_eq_iff_proportional _ _
        (lt_of_lt_of_le hN (mem_Ico.mp hu).1)
        (lt_of_lt_of_le hN (mem_Ico.mp hv).1)).mpr he⟩
  rw [heq]
  exact card_proportionalPairs_le N hN

theorem card_equal_projection_pairs_le_of_subset (N : ℕ) (hN : 0 < N)
    (U V : Finset NatColumn) (hU : U ⊆ columnBox N) (hV : V ⊆ columnBox N) :
    ((U ×ˢ V).filter fun p => project p.1 = project p.2).card ≤ 8 * N ^ 3 := by
  classical
  exact (card_le_card (filter_subset_filter _ (product_subset_product hU hV))).trans
    (card_equal_projection_pairs_le N hN)

theorem uniform_collision_fraction_le (N Q L : ℕ) (hQ : 0 < Q) (hL : 0 < L)
    (hN : N = Q * L) (U V : Finset NatColumn)
    (hU : U ⊆ columnBox N) (hV : V ⊆ columnBox N)
    (hUc : U.card = L ^ 3) (hVc : V.card = L ^ 3) :
    (((U ×ˢ V).filter fun p => project p.1 = project p.2).card : ℝ) /
        ((U.card : ℝ) * (V.card : ℝ)) ≤ 8 * (Q : ℝ) ^ 6 / (N : ℝ) ^ 3 := by
  classical
  have hNpos : 0 < N := by rw [hN]; positivity
  have hcount : (((U ×ˢ V).filter fun p => project p.1 = project p.2).card : ℝ) ≤
      8 * (N : ℝ) ^ 3 := by
    exact_mod_cast card_equal_projection_pairs_le_of_subset N hNpos U V hU hV
  have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hLr : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  rw [hUc, hVc]
  push_cast
  calc
    _ ≤ (8 * (N : ℝ) ^ 3) / ((L : ℝ) ^ 3 * (L : ℝ) ^ 3) :=
      div_le_div_of_nonneg_right hcount (by positivity)
    _ = 8 * (Q : ℝ) ^ 6 / (N : ℝ) ^ 3 := by
      rw [hN]
      push_cast
      field_simp

end Problem355.ProportionalPairs

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.LiftCollisions ===
section

namespace OAI


open Finset

noncomputable section

namespace Problem355.LiftCollisions

public abbrev Column := Fin 3 → ℤ

public def InBox (N : ℕ) (u : Column) : Prop :=
  0 ≤ u 0 ∧ u 0 < N ∧ 0 ≤ u 1 ∧ u 1 < N ∧ (N : ℤ) ≤ u 2 ∧ u 2 < 2 * N

public def natColumn (u : Column) : ProportionalPairs.NatColumn :=
  (((u 0).toNat, (u 1).toNat), (u 2).toNat)

public def intColumn (u : ProportionalPairs.NatColumn) : Column :=
  ![(u.1.1 : ℤ), (u.1.2 : ℤ), (u.2 : ℤ)]

lemma nonneg_of_inBox {N : ℕ} {u : Column} (hu : InBox N u) : ∀ i, 0 ≤ u i := by
  intro i
  fin_cases i <;> dsimp <;> simp only [InBox] at hu <;> omega

lemma intColumn_natColumn {u : Column} (hu : ∀ i, 0 ≤ u i) :
    intColumn (natColumn u) = u := by
  funext i
  fin_cases i <;> simp [intColumn, natColumn, Int.toNat_of_nonneg (hu _)]

lemma natColumn_mem_box {N : ℕ} {u : Column} (hu : InBox N u) :
    natColumn u ∈ ProportionalPairs.columnBox N := by
  simp only [natColumn, ProportionalPairs.columnBox, mem_product, mem_range, mem_Ico]
  simp only [InBox] at hu
  omega

public def project (u : Column) : ℝ × ℝ :=
  ((u 0 : ℝ) / (u 2 : ℝ), (u 1 : ℝ) / (u 2 : ℝ))

lemma project_intColumn (u : ProportionalPairs.NatColumn) :
    project (intColumn u) = ProportionalPairs.project u := by
  simp [project, intColumn, ProportionalPairs.project]

lemma project_natColumn {u : Column} (hu : ∀ i, 0 ≤ u i) :
    ProportionalPairs.project (natColumn u) = project u := by
  rw [← project_intColumn, intColumn_natColumn hu]

theorem card_equal_projection_pairs_le (N : ℕ) (hN : 0 < N)
    (U V : Finset Column) (hU : ∀ u ∈ U, InBox N u) (hV : ∀ v ∈ V, InBox N v) :
    ((U ×ˢ V).filter fun p => project p.1 = project p.2).card ≤ 8 * N ^ 3 := by
  classical
  let f : Column × Column → ProportionalPairs.NatColumn × ProportionalPairs.NatColumn :=
    fun p => (natColumn p.1, natColumn p.2)
  let T := ((ProportionalPairs.columnBox N ×ˢ ProportionalPairs.columnBox N).filter
    fun p => ProportionalPairs.project p.1 = ProportionalPairs.project p.2)
  let S := ((U ×ˢ V).filter fun p => project p.1 = project p.2)
  have hf : Set.MapsTo f ↑S ↑T := by
    intro p hp
    change p ∈ S at hp
    change f p ∈ T
    obtain ⟨hp, he⟩ := mem_filter.mp hp
    obtain ⟨hu, hv⟩ := mem_product.mp hp
    have hbu := hU p.1 hu
    have hbv := hV p.2 hv
    exact mem_filter.mpr ⟨mem_product.mpr ⟨natColumn_mem_box hbu, natColumn_mem_box hbv⟩,
      by simpa only [f, project_natColumn (nonneg_of_inBox hbu),
        project_natColumn (nonneg_of_inBox hbv)] using he⟩
  have hi : Set.InjOn f ↑S := by
    intro p hp q hq hpq
    change p ∈ S at hp
    change q ∈ S at hq
    have hp' := mem_product.mp (mem_filter.mp hp).1
    have hq' := mem_product.mp (mem_filter.mp hq).1
    have h1 := congrArg (fun z => intColumn z.1) hpq
    have h2 := congrArg (fun z => intColumn z.2) hpq
    simp only [f, intColumn_natColumn (nonneg_of_inBox (hU _ hp'.1)),
      intColumn_natColumn (nonneg_of_inBox (hU _ hq'.1))] at h1
    simp only [f, intColumn_natColumn (nonneg_of_inBox (hV _ hp'.2)),
      intColumn_natColumn (nonneg_of_inBox (hV _ hq'.2))] at h2
    exact Prod.ext h1 h2
  exact (card_le_card_of_injOn f hf hi).trans
    (ProportionalPairs.card_equal_projection_pairs_le N hN)

theorem uniform_collision_fraction_le (N Q L : ℕ) (hQ : 0 < Q) (hL : 0 < L)
    (hN : N = Q * L) (U V : Finset Column)
    (hU : ∀ u ∈ U, InBox N u) (hV : ∀ v ∈ V, InBox N v)
    (hUc : U.card = L ^ 3) (hVc : V.card = L ^ 3) :
    (((U ×ˢ V).filter fun p => project p.1 = project p.2).card : ℝ) /
        ((U.card : ℝ) * (V.card : ℝ)) ≤ 8 * (Q : ℝ) ^ 6 / (N : ℝ) ^ 3 := by
  classical
  have hNpos : 0 < N := by rw [hN]; positivity
  have hcount : (((U ×ˢ V).filter fun p => project p.1 = project p.2).card : ℝ) ≤
      8 * (N : ℝ) ^ 3 := by
    exact_mod_cast card_equal_projection_pairs_le N hNpos U V hU hV
  have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hLr : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  rw [hUc, hVc]
  push_cast
  calc
    _ ≤ (8 * (N : ℝ) ^ 3) / ((L : ℝ) ^ 3 * (L : ℝ) ^ 3) :=
      div_le_div_of_nonneg_right hcount (by positivity)
    _ = 8 * (Q : ℝ) ^ 6 / (N : ℝ) ^ 3 := by
      rw [hN]
      push_cast
      field_simp

public def samplingShift (N : ℕ) : Fin 3 → ℤ := ![0, 0, (N : ℤ)]

public def lifts (h q L : ℕ) (a b : Fin 3 → ℕ) : Finset Column :=
  CRT.integerColumnLifts h q L 3 a b (samplingShift (L * (h * q)))

lemma lifts_inBox (h q L : ℕ) (a b : Fin 3 → ℕ) (u : Column)
    (hu : u ∈ lifts h q L a b) : InBox (L * (h * q)) u := by
  have hv := (CRT.mem_integerColumnLifts_iff h q L 3 a b
    (samplingShift (L * (h * q))) u).mp hu
  have h0 := (hv 0).1
  have h1 := (hv 1).1
  have h2 := (hv 2).1
  simp [samplingShift] at h0 h1 h2
  dsimp [InBox]
  omega

lemma card_lifts (h q L : ℕ) (hh : 0 < h) (hq : 0 < q) (hc : h.Coprime q)
    (a b : Fin 3 → ℕ) (ha : ∀ i, a i < h) (hb : ∀ i, b i < q) :
    (lifts h q L a b).card = L ^ 3 := by
  apply CRT.card_integerColumnLifts h q L 3 hh hq hc a b ha hb
  · intro i
    fin_cases i <;> simp [samplingShift, Int.mul_emod]
  · intro i
    fin_cases i <;> simp [samplingShift, Int.mul_emod]

theorem crt_uniform_collision_fraction_le (h q L : ℕ)
    (hh : 0 < h) (hq : 0 < q) (hL : 0 < L) (hc : h.Coprime q)
    (a₁ b₁ a₂ b₂ : Fin 3 → ℕ)
    (ha₁ : ∀ i, a₁ i < h) (hb₁ : ∀ i, b₁ i < q)
    (ha₂ : ∀ i, a₂ i < h) (hb₂ : ∀ i, b₂ i < q) :
    (((lifts h q L a₁ b₁ ×ˢ lifts h q L a₂ b₂).filter
      fun p => project p.1 = project p.2).card : ℝ) /
        (((lifts h q L a₁ b₁).card : ℝ) * ((lifts h q L a₂ b₂).card : ℝ)) ≤
      8 * ((h * q : ℕ) : ℝ) ^ 6 / ((L * (h * q) : ℕ) : ℝ) ^ 3 := by
  apply uniform_collision_fraction_le _ (h * q) L (Nat.mul_pos hh hq) hL (Nat.mul_comm _ _)
  · exact lifts_inBox h q L a₁ b₁
  · exact lifts_inBox h q L a₂ b₂
  · exact card_lifts h q L hh hq hc a₁ b₁ ha₁ hb₁
  · exact card_lifts h q L hh hq hc a₂ b₂ ha₂ hb₂

end Problem355.LiftCollisions

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.IntegerSamplingPairs ===
section

namespace OAI


noncomputable section

open scoped BigOperators

namespace Problem355.IntegerSamplingPairs

open LiftCollisions

public def collisionMass {X : Type*} [Fintype X] (col : X → Column)
    (p q : X → ℝ) : ℝ := by
  classical
  exact ∑ x, ∑ y, if project (col x) = project (col y) then p x * q y else 0

theorem collisionMass_le {X : Type*} [Fintype X]
    (col : X → Column) (hcol : Function.Injective col)
    (N Q L : ℕ) (hQ : 0 < Q) (hL : 0 < L) (hN : N = Q * L)
    (hbox : ∀ x, InBox N (col x)) (p q : X → ℝ)
    (hq0 : ∀ x, 0 ≤ q x)
    (hp : ∀ x, p x ≤ 1 / (L : ℝ) ^ 3)
    (hq : ∀ x, q x ≤ 1 / (L : ℝ) ^ 3) :
    collisionMass col p q ≤ 8 * (Q : ℝ) ^ 6 / (N : ℝ) ^ 3 := by
  classical
  let U := Finset.univ.image col
  let S : Finset (X × X) := Finset.univ.filter
    (fun z => project (col z.1) = project (col z.2))
  let T := (U ×ˢ U).filter (fun z => project z.1 = project z.2)
  let f : X × X → Column × Column := fun z => (col z.1, col z.2)
  have hf : Set.MapsTo f ↑S ↑T := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_image.mpr ⟨z.1, Finset.mem_univ _, rfl⟩,
       Finset.mem_image.mpr ⟨z.2, Finset.mem_univ _, rfl⟩⟩,
      (Finset.mem_filter.mp hz).2⟩
  have hi : Set.InjOn f ↑S := by
    intro a ha b hb hab
    exact Prod.ext (hcol (congrArg Prod.fst hab)) (hcol (congrArg Prod.snd hab))
  have hU : ∀ u ∈ U, InBox N u := by
    intro u hu
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
    exact hbox x
  have hNpos : 0 < N := by rw [hN]; positivity
  have hcount : (S.card : ℝ) ≤ 8 * (N : ℝ) ^ 3 := by
    exact_mod_cast (Finset.card_le_card_of_injOn f hf hi).trans
      (card_equal_projection_pairs_le N hNpos U U hU hU)
  have hsum : collisionMass col p q = ∑ z ∈ S, p z.1 * q z.2 := by
    simp only [collisionMass, S, Finset.sum_filter, Fintype.sum_prod_type]
  have hLne : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hQne : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  rw [hsum]
  calc
    (∑ z ∈ S, p z.1 * q z.2) ≤
        ∑ _z ∈ S, (1 / (L : ℝ) ^ 3) * (1 / (L : ℝ) ^ 3) := by
      apply Finset.sum_le_sum
      intro z hz
      exact mul_le_mul (hp z.1) (hq z.2) (hq0 z.2) (by positivity)
    _ = (S.card : ℝ) * ((1 / (L : ℝ) ^ 3) * (1 / (L : ℝ) ^ 3)) := by simp
    _ ≤ (8 * (N : ℝ) ^ 3) * ((1 / (L : ℝ) ^ 3) * (1 / (L : ℝ) ^ 3)) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = 8 * (Q : ℝ) ^ 6 / (N : ℝ) ^ 3 := by
      rw [hN]
      push_cast
      field_simp

theorem conditionalColumnMass_le {X A B : Type*}
    (f : X → A) (g : X → B) (a : A) (V : Finset B)
    (s L : ℕ) (hs : 0 < s) (x : X) :
    LiftingProbability.conditionalColumnMass f g a V s L x ≤ 1 / (L : ℝ) ^ 3 := by
  classical
  unfold LiftingProbability.conditionalColumnMass
  split_ifs
  · have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
    by_cases hL : L = 0
    · simp [hL]
    · apply one_div_le_one_div_of_le (by positivity)
      nlinarith [pow_nonneg (Nat.cast_nonneg L : (0 : ℝ) ≤ L) 3]
  · positivity

theorem mixture_mass_le {I X : Type*} [Fintype I]
    (w : I → ℝ) (p : I → X → ℝ) (C : ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    (hp : ∀ i x, p i x ≤ C) (x : X) :
    (∑ i, w i * p i x) ≤ C := by
  calc
    (∑ i, w i * p i x) ≤ ∑ i, w i * C :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hp i x) (hw0 i))
    _ = C := by rw [← Finset.sum_mul, hw, one_mul]

theorem conditional_collisionMass_le {X A B : Type*} [Fintype X]
    (col : X → Column) (hcol : Function.Injective col)
    (N Q L : ℕ) (hQ : 0 < Q) (hL : 0 < L) (hN : N = Q * L)
    (hbox : ∀ x, InBox N (col x)) (f : X → A) (g : X → B)
    (a₁ a₂ : A) (V₁ V₂ : Finset B) (s₁ s₂ : ℕ)
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    collisionMass col
      (LiftingProbability.conditionalColumnMass f g a₁ V₁ s₁ L)
      (LiftingProbability.conditionalColumnMass f g a₂ V₂ s₂ L) ≤
      8 * (Q : ℝ) ^ 6 / (N : ℝ) ^ 3 := by
  apply collisionMass_le col hcol N Q L hQ hL hN hbox
  · exact LiftingProbability.conditionalColumnMass_nonneg f g a₂ V₂ s₂ L
  · exact conditionalColumnMass_le f g a₁ V₁ s₁ L hs₁
  · exact conditionalColumnMass_le f g a₂ V₂ s₂ L hs₂

theorem mixture_collisionMass_le {X I J : Type*}
    [Fintype X] [Fintype I] [Fintype J]
    (col : X → Column) (hcol : Function.Injective col)
    (N Q L : ℕ) (hQ : 0 < Q) (hL : 0 < L) (hN : N = Q * L)
    (hbox : ∀ x, InBox N (col x))
    (w : I → ℝ) (v : J → ℝ) (p : I → X → ℝ) (q : J → X → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hv0 : ∀ j, 0 ≤ v j)
    (hw : ∑ i, w i = 1) (hv : ∑ j, v j = 1)
    (hq0 : ∀ j x, 0 ≤ q j x)
    (hp : ∀ i x, p i x ≤ 1 / (L : ℝ) ^ 3)
    (hq : ∀ j x, q j x ≤ 1 / (L : ℝ) ^ 3) :
    collisionMass col (fun x => ∑ i, w i * p i x)
      (fun x => ∑ j, v j * q j x) ≤
      8 * (Q : ℝ) ^ 6 / (N : ℝ) ^ 3 := by
  apply collisionMass_le col hcol N Q L hQ hL hN hbox
  · intro x
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (hv0 j) (hq0 j x))
  · exact mixture_mass_le w p _ hw0 hw hp
  · exact mixture_mass_le v q _ hv0 hv hq

theorem collisionMass_eq_finTwo {X : Type*} [Fintype X]
    (col : X → Column) (p : X → ℝ) :
    collisionMass col p p =
      ∑ x : Fin 2 → X, (∏ i, p (x i)) *
        (if project (col (x 0)) = project (col (x 1)) then 1 else 0) := by
  classical
  symm
  calc
    _ = ∑ z : X × X,
        if project (col z.1) = project (col z.2) then p z.1 * p z.2 else 0 := by
      apply Fintype.sum_equiv (finTwoArrowEquiv X)
      intro x
      simp only [Fin.prod_univ_two]
      change (p (x 0) * p (x 1)) * (if _ then 1 else 0) = _
      split_ifs <;> simp_all
    _ = collisionMass col p p := by
      simp only [collisionMass, Fintype.sum_prod_type]

public def boxColumn {N : ℕ} (x : IntegerSampling.Box N 3 (IntegerSampling.samplingShift N)) :
    Column := fun i => (x i).val

theorem boxColumn_injective (N : ℕ) :
    Function.Injective (@boxColumn N) := by
  intro x y h
  funext i
  exact Subtype.ext (congrFun h i)

theorem boxColumn_inBox {N : ℕ}
    (x : IntegerSampling.Box N 3 (IntegerSampling.samplingShift N)) :
    InBox N (boxColumn x) := by
  have hx := (x 0).property
  have hy := (x 1).property
  have hz : (N : ℤ) ≤ (x 2).val ∧ (x 2).val < (N : ℤ) + N := (x 2).property
  simp [IntegerSampling.samplingShift] at hx hy
  change 0 ≤ (x 0).val ∧ (x 0).val < N ∧ 0 ≤ (x 1).val ∧ (x 1).val < N ∧
    (N : ℤ) ≤ (x 2).val ∧ (x 2).val < 2 * N
  omega

@[simp] theorem project_boxColumn {N : ℕ}
    (x : IntegerSampling.Box N 3 (IntegerSampling.samplingShift N)) :
    project (boxColumn x) = IntegerSampling.project x := rfl

theorem columnLaw_collision_le (h q L s₁ s₂ : ℕ)
    (hh : 0 < h) (hq : 0 < q) (hL : 0 < L) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (a₁ a₂ : Fin 3 → ZMod h) (V₁ V₂ : Finset (Fin 3 → ZMod q)) :
    (∑ x : IntegerSampling.Box (L * (h * q)) 3
        (IntegerSampling.samplingShift (L * (h * q))), ∑ y,
      if IntegerSampling.project x = IntegerSampling.project y then
        IntegerSampling.columnLaw h q L _ a₁ V₁ s₁ x *
          IntegerSampling.columnLaw h q L _ a₂ V₂ s₂ y else 0) ≤
      8 * ((h * q : ℕ) : ℝ) ^ 6 / ((L * (h * q) : ℕ) : ℝ) ^ 3 := by
  have H := conditional_collisionMass_le boxColumn (boxColumn_injective _)
    (L * (h * q)) (h * q) L (Nat.mul_pos hh hq) hL (Nat.mul_comm _ _)
    boxColumn_inBox (IntegerSampling.residue h) (IntegerSampling.residue q)
    a₁ a₂ V₁ V₂ s₁ s₂ hs₁ hs₂
  simp only [collisionMass, project_boxColumn, IntegerSampling.columnLaw] at H ⊢
  convert H using 1
  congr 1

theorem box_finTwo_collision_le (N Q L : ℕ)
    (hQ : 0 < Q) (hL : 0 < L) (hN : N = Q * L)
    (p : IntegerSampling.Box N 3 (IntegerSampling.samplingShift N) → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hp : ∀ x, p x ≤ 1 / (L : ℝ) ^ 3) :
    (∑ x : Fin 2 → IntegerSampling.Box N 3 (IntegerSampling.samplingShift N),
      (∏ i, p (x i)) *
        (if IntegerSampling.project (x 0) = IntegerSampling.project (x 1) then 1 else 0)) ≤
      8 * (Q : ℝ) ^ 6 / (N : ℝ) ^ 3 := by
  have H := collisionMass_le boxColumn (boxColumn_injective N)
    N Q L hQ hL hN boxColumn_inBox p p hp0 hp hp
  rw [collisionMass_eq_finTwo] at H
  simp only [project_boxColumn] at H
  convert H using 1
  congr 1

theorem mixture_columnLaw_finTwo_collision_le {I : Type*} [Fintype I]
    (h q L : ℕ) (hh : 0 < h) (hq : 0 < q) (hL : 0 < L)
    (w : I → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    (a : I → Fin 3 → ZMod h) (V : I → Finset (Fin 3 → ZMod q))
    (s : I → ℕ) (hs : ∀ i, 0 < s i) :
    (∑ x : Fin 2 → IntegerSampling.Box (L * (h * q)) 3
        (IntegerSampling.samplingShift (L * (h * q))),
      (∏ j, ∑ i, w i * IntegerSampling.columnLaw h q L _ (a i) (V i) (s i) (x j)) *
        (if IntegerSampling.project (x 0) = IntegerSampling.project (x 1) then 1 else 0)) ≤
      8 * ((h * q : ℕ) : ℝ) ^ 6 / ((L * (h * q) : ℕ) : ℝ) ^ 3 := by
  let p := fun x : IntegerSampling.Box (L * (h * q)) 3
      (IntegerSampling.samplingShift (L * (h * q))) =>
    ∑ i, w i * IntegerSampling.columnLaw h q L _ (a i) (V i) (s i) x
  have hp0 : ∀ x, 0 ≤ p x := by
    intro x
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw0 i)
      (IntegerSampling.columnLaw_nonneg h q L _ (a i) (V i) (s i) x))
  have hp : ∀ x, p x ≤ 1 / (L : ℝ) ^ 3 := by
    apply mixture_mass_le w _ _ hw0 hw
    intro i x
    exact conditionalColumnMass_le _ _ (a i) (V i) (s i) L (hs i) x
  have H := box_finTwo_collision_le _ (h * q) L (Nat.mul_pos hh hq) hL
    (Nat.mul_comm _ _) p hp0 hp
  convert H using 1

end Problem355.IntegerSamplingPairs

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.IntegerSharedCollisions ===
section

namespace OAI


noncomputable section

namespace Problem355.IntegerSamplingPairs

theorem pairMass_eq_average {Θ X : Type*} [Fintype Θ] [Fintype X]
    (rho : Θ → ℝ) (mu : Θ → X → ℝ) (point : Θ → X → Point) :
    SharedGeometricAlteration.pairMass rho mu point =
      ∑ θ, rho θ * ∑ x : Fin 2 → X, (∏ i, mu θ (x i)) *
        (if point θ (x 0) = point θ (x 1) then 1 else 0) := by
  classical
  simp only [SharedGeometricAlteration.pairMass, Fintype.sum_prod_type,
    ConditionalSamples.sharedWeight, ConditionalSamples.productWeight, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro θ hθ
  apply Finset.sum_congr rfl
  intro x hx
  split_ifs <;> simp

theorem shared_box_pairMass_le {Θ : Type*} [Fintype Θ]
    (N Q L : ℕ) (hQ : 0 < Q) (hL : 0 < L) (hN : N = Q * L)
    (rho : Θ → ℝ)
    (mu : Θ → IntegerSampling.Box N 3 (IntegerSampling.samplingShift N) → ℝ)
    (hrho0 : ∀ θ, 0 ≤ rho θ) (hrho : ∑ θ, rho θ = 1)
    (hmu0 : ∀ θ x, 0 ≤ mu θ x)
    (hmu : ∀ θ x, mu θ x ≤ 1 / (L : ℝ) ^ 3) :
    SharedGeometricAlteration.pairMass rho mu (fun _ => IntegerSampling.project) ≤
      8 * (Q : ℝ) ^ 6 / (N : ℝ) ^ 3 := by
  rw [pairMass_eq_average]
  calc
    _ ≤ ∑ θ, rho θ * (8 * (Q : ℝ) ^ 6 / (N : ℝ) ^ 3) := by
      apply Finset.sum_le_sum
      intro θ hθ
      apply mul_le_mul_of_nonneg_left _ (hrho0 θ)
      exact box_finTwo_collision_le N Q L hQ hL hN (mu θ) (hmu0 θ) (hmu θ)
    _ = _ := by rw [← Finset.sum_mul, hrho, one_mul]

theorem shared_mixture_columnLaw_pairMass_le {Θ I : Type*}
    [Fintype Θ] [Fintype I]
    (h q L : ℕ) (hh : 0 < h) (hq : 0 < q) (hL : 0 < L)
    (rho : Θ → ℝ) (hrho0 : ∀ θ, 0 ≤ rho θ) (hrho : ∑ θ, rho θ = 1)
    (w : Θ → I → ℝ) (hw0 : ∀ θ i, 0 ≤ w θ i) (hw : ∀ θ, ∑ i, w θ i = 1)
    (a : Θ → I → Fin 3 → ZMod h)
    (V : Θ → I → Finset (Fin 3 → ZMod q))
    (s : Θ → I → ℕ) (hs : ∀ θ i, 0 < s θ i) :
    SharedGeometricAlteration.pairMass rho
      (fun θ x => ∑ i, w θ i * IntegerSampling.columnLaw h q L
        (IntegerSampling.samplingShift (L * (h * q))) (a θ i) (V θ i) (s θ i) x)
      (fun _ => IntegerSampling.project) ≤
      8 * ((h * q : ℕ) : ℝ) ^ 6 / ((L * (h * q) : ℕ) : ℝ) ^ 3 := by
  apply shared_box_pairMass_le _ (h * q) L (Nat.mul_pos hh hq) hL
    (Nat.mul_comm _ _) rho _ hrho0 hrho
  · intro θ x
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw0 θ i)
      (IntegerSampling.columnLaw_nonneg h q L _ (a θ i) (V θ i) (s θ i) x))
  · intro θ
    apply mixture_mass_le (w θ) _ _ (hw0 θ) (hw θ)
    intro i x
    exact conditionalColumnMass_le _ _ (a θ i) (V θ i) (s θ i) L (hs θ i) x

end Problem355.IntegerSamplingPairs

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.IntegerPointLawPairs ===
section

namespace OAI


noncomputable section

namespace Problem355.IntegerPointLaw

open IntegerSampling ConditionalSamples ParameterSampling

theorem ofMixture_pairProbability_le {Θ D : Type} [Fintype Θ] [Fintype D]
    (h q L s : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (hL : 0 < L) (hs : 0 < s)
    (rho : Θ → ℝ) (p : D → ℝ)
    (a : Θ → D → Fin 3 → ZMod h)
    (V : Θ → Finset (Fin 3 → ZMod q))
    (hrho : ∀ θ, 0 ≤ rho θ) (hsum : ∑ θ, rho θ = 1)
    (hp : ∀ d, 0 ≤ p d) (hpsum : ∑ d, p d = 1)
    (hV : ∀ θ, (V θ).card = s) :
    (ofMixture h q L s hc hL hs rho p a V hrho hsum hp hpsum hV).pairProbability ≤
      8 * ((h * q : ℕ) : ℝ) ^ 6 / ((L * (h * q) : ℕ) : ℝ) ^ 3 := by
  exact IntegerSamplingPairs.shared_mixture_columnLaw_pairMass_le
    h q L (NeZero.pos h) (NeZero.pos q) hL rho hrho hsum
    (fun _ => p) (fun _ => hp) (fun _ => hpsum) a (fun θ _ => V θ)
    (fun _ _ => s) (fun _ _ => hs)

theorem ofSpecialLinear_pairProbability_le {Ω D : Type}
    [Fintype Ω] [Fintype D]
    (h q L s : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (hL : 0 < L) (hs : 0 < s)
    (w : Ω → ℝ) (p : D → ℝ) (c : D → Fin 3 → ZMod h)
    (V : Ω → Finset (Fin 3 → ZMod q))
    (hw : ∀ ω, 0 ≤ w ω) (hwsum : ∑ ω, w ω = 1)
    (hp : ∀ d, 0 ≤ p d) (hpsum : ∑ d, p d = 1)
    (hV : ∀ ω, (V ω).card = s) :
    (ofSpecialLinear h q L s hc hL hs w p c V hw hwsum hp hpsum hV).pairProbability ≤
      8 * ((h * q : ℕ) : ℝ) ^ 6 / ((L * (h * q) : ℕ) : ℝ) ^ 3 := by
  unfold ofSpecialLinear ofIndependentEnvironments
  apply ofMixture_pairProbability_le

end Problem355.IntegerPointLaw

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.PrimeLiftParameters ===
section

namespace OAI


noncomputable section

namespace Problem355.Parameters.PrimeParameterData

variable {k r : ℕ} (D : PrimeParameterData k r)

public def liftMultiplicity : ℕ := D.M ^ 9

lemma liftMultiplicity_pos : 0 < D.liftMultiplicity :=
  pow_pos D.M_pos _

lemma liftMultiplicity_mul_moduli :
    D.liftMultiplicity * (D.h * D.q) = D.N := by
  change D.M ^ 9 * D.M = D.M ^ 10
  exact (pow_succ D.M 9).symm

lemma moduli_dvd_N : D.h * D.q ∣ D.N := by
  rw [← D.liftMultiplicity_mul_moduli]
  exact dvd_mul_left _ _

lemma N_div_moduli : D.N / (D.h * D.q) = D.liftMultiplicity := by
  rw [← D.liftMultiplicity_mul_moduli]
  exact Nat.mul_div_left _ D.M_pos

lemma h_pos : 0 < D.h := lt_of_lt_of_le (by norm_num : 0 < 3) D.h_ge_three

end Problem355.Parameters.PrimeParameterData

namespace Problem355.PrimeLiftParameters

open Parameters Parameters.PrimeParameterData ParameterSampling

variable {k r : ℕ}

public def pointLaw (D : PrimeParameterData k r)
    {Ω Δ : Type} [Fintype Ω] [Fintype Δ]
    (s : ℕ) (hs : 0 < s)
    (w : Ω → ℝ) (p : Δ → ℝ)
    (c : Δ → Fin 3 → ZMod D.h)
    (V : Ω → Finset (Fin 3 → ZMod D.q))
    (hw : ∀ ω, 0 ≤ w ω) (hwsum : ∑ ω, w ω = 1)
    (hp : ∀ δ, 0 ≤ p δ) (hpsum : ∑ δ, p δ = 1)
    (hV : ∀ ω, (V ω).card = s) : PointLaw := by
  letI : NeZero D.h := ⟨ne_of_gt D.h_pos⟩
  letI : NeZero D.q := ⟨D.auxiliary_prime.ne_zero⟩
  exact IntegerPointLaw.ofSpecialLinear D.h D.q D.liftMultiplicity s
    D.coprime D.liftMultiplicity_pos hs w p c V hw hwsum hp hpsum hV

theorem pairProbability_le (D : PrimeParameterData k r)
    {Ω Δ : Type} [Fintype Ω] [Fintype Δ]
    (s : ℕ) (hs : 0 < s)
    (w : Ω → ℝ) (p : Δ → ℝ)
    (c : Δ → Fin 3 → ZMod D.h)
    (V : Ω → Finset (Fin 3 → ZMod D.q))
    (hw : ∀ ω, 0 ≤ w ω) (hwsum : ∑ ω, w ω = 1)
    (hp : ∀ δ, 0 ≤ p δ) (hpsum : ∑ δ, p δ = 1)
    (hV : ∀ ω, (V ω).card = s) :
    (pointLaw D s hs w p c V hw hwsum hp hpsum hV).pairProbability ≤
      8 * (D.M : ℝ) ^ 6 / (D.N : ℝ) ^ 3 := by
  let : NeZero D.h := ⟨ne_of_gt D.h_pos⟩
  let : NeZero D.q := ⟨D.auxiliary_prime.ne_zero⟩
  have hpair := IntegerPointLaw.ofSpecialLinear_pairProbability_le
    D.h D.q D.liftMultiplicity s D.coprime D.liftMultiplicity_pos hs
    w p c V hw hwsum hp hpsum hV
  simpa only [pointLaw, D.liftMultiplicity_mul_moduli, M] using hpair

theorem configuration_of_triple_bound (D : PrimeParameterData k r)
    {Ω Δ : Type} [Fintype Ω] [Fintype Δ]
    (s : ℕ) (hs : 0 < s)
    (w : Ω → ℝ) (p : Δ → ℝ)
    (c : Δ → Fin 3 → ZMod D.h)
    (V : Ω → Finset (Fin 3 → ZMod D.q))
    (hw : ∀ ω, 0 ≤ w ω) (hwsum : ∑ ω, w ω = 1)
    (hp : ∀ δ, 0 ≤ p δ) (hpsum : ∑ δ, p δ = 1)
    (hV : ∀ ω, (V ω).card = s)
    {Ct : ℝ} (hCt : 0 ≤ Ct)
    (hlarge : 32 + 24 * Ct * (31620 * k + 1 : ℝ) ^ 2 < r)
    (htriple :
      (pointLaw D s hs w p c V hw hwsum hp hpsum hV).tripleProbability
          (D.tau / (16 * (D.N : ℝ) ^ 3)) ≤
        Ct * (Real.log (2 * (D.N : ℝ))) ^ 2 * D.h /
          ((D.N : ℝ) ^ 3 * (r : ℝ) ^ 41)) :
    ∃ P : Finset Point, P.card = D.sampleCard ∧ pointsInUnitSquare P ∧
      triangleAreasAtLeast P (D.tau / (16 * (D.N : ℝ) ^ 3)) := by
  apply configuration_of_law D
    (pointLaw D s hs w p c V hw hwsum hp hpsum hV)
    (Cp := 8) (Ct := Ct) (by norm_num) hCt
  · simpa only [show (4 : ℝ) * 8 = 32 by norm_num] using hlarge
  · exact pairProbability_le D s hs w p c V hw hwsum hp hpsum hV
  · exact htriple

end Problem355.PrimeLiftParameters

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.ActualPointLaw ===
section

namespace OAI


noncomputable section


namespace Problem355.ActualPointLaw

open Parameters FiniteFieldLabels

section WithAuxiliary
variable {r : ℕ} [Fact r.Prime] [Fintype (Label r)]

public def withAuxiliary (D : PrimeParameterData heilbronnK r)
    [Fact D.q.Prime] (A : AuxiliarySampling.Law D.q (D.h ^ 2)) :
    ParameterSampling.PointLaw := by
  letI : NeZero (r ^ 9) := ⟨pow_ne_zero _ D.r_pos.ne'⟩
  exact PrimeLiftParameters.pointLaw D A.size A.size_pos A.weight
    (DigitColumnLaw.uniformWeight (MainDigitLaw.Latent r))
    (MainDigitLaw.column D) A.sets A.weight_nonneg A.weight_sum
    (DigitColumnLaw.uniformWeight_nonneg _) (DigitColumnLaw.sum_uniformWeight _)
    A.sets_card

theorem withAuxiliary_pairProbability_le
    (D : PrimeParameterData heilbronnK r)
    [Fact D.q.Prime] (A : AuxiliarySampling.Law D.q (D.h ^ 2)) :
    (withAuxiliary D A).pairProbability ≤
      8 * (D.M : ℝ) ^ 6 / (D.N : ℝ) ^ 3 := by
  unfold withAuxiliary
  apply PrimeLiftParameters.pairProbability_le

end WithAuxiliary

variable {r : ℕ} [Fact r.Prime]

public def pointLaw (D : PrimeParameterData heilbronnK r) : ParameterSampling.PointLaw := by
  letI : Fintype (Label r) := Fintype.ofFinite (Label r)
  letI : Fact D.q.Prime := ⟨D.auxiliary_prime⟩
  have hH : 1 ≤ D.h ^ 2 := Nat.one_le_pow _ _ D.h_pos
  exact withAuxiliary D (Classical.choice
    (AuxiliarySampling.nonempty_law hH D.auxiliary_large))

theorem pairProbability_le (D : PrimeParameterData heilbronnK r) :
    (pointLaw D).pairProbability ≤ 8 * (D.M : ℝ) ^ 6 / (D.N : ℝ) ^ 3 := by
  let : Fintype (Label r) := Fintype.ofFinite (Label r)
  let : Fact D.q.Prime := ⟨D.auxiliary_prime⟩
  unfold pointLaw
  apply withAuxiliary_pairProbability_le

end Problem355.ActualPointLaw

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.BadTripleAverage ===
section

namespace OAI


namespace Problem355.Sampling

open Finset

variable {α Ω : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [Fintype Ω]

theorem bad_triple_average_le
    (weight D probability : α → α → α → Ω → ℝ)
    (A M : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hweight : ∀ a b c ω, 0 ≤ weight a b c ω)
    (hmoment : ∀ a b c, (∑ ω, weight a b c ω * D a b c ω) ≤ M)
    (hzero : ∀ a b c ω, a ≠ b → a ≠ c → b ≠ c → probability a b c ω = 0)
    (hbad : ∀ a b c ω, a = b ∨ a = c ∨ b = c →
      probability a b c ω ≤ A * D a b c ω) :
    (∑ a, ∑ b, ∑ c, ∑ ω, weight a b c ω * probability a b c ω) /
        (Fintype.card α : ℝ) ^ 3 ≤ 3 * A * M / (Fintype.card α : ℝ) := by
  have hbound (a b c : α) :
      (∑ ω, weight a b c ω * probability a b c ω) ≤ A * M := by
    by_cases hrep : a = b ∨ a = c ∨ b = c
    · calc
        (∑ ω, weight a b c ω * probability a b c ω) ≤
            ∑ ω, weight a b c ω * (A * D a b c ω) :=
          Finset.sum_le_sum fun ω _ =>
            mul_le_mul_of_nonneg_left (hbad a b c ω hrep) (hweight a b c ω)
        _ = A * (∑ ω, weight a b c ω * D a b c ω) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro ω hω
          ring
        _ ≤ A * M := mul_le_mul_of_nonneg_left (hmoment a b c) hA
    · have hab : a ≠ b := fun h => hrep (Or.inl h)
      have hac : a ≠ c := fun h => hrep (Or.inr (Or.inl h))
      have hbc : b ≠ c := fun h => hrep (Or.inr (Or.inr h))
      simp only [hzero a b c _ hab hac hbc, mul_zero, Finset.sum_const_zero]
      exact mul_nonneg hA hM
  have h := average_repeated_labels_le
    (fun a b c => ∑ ω, weight a b c ω * probability a b c ω)
    (A * M) (mul_nonneg hA hM) hbound (by
      intro a b c hab hac hbc
      simp only [hzero a b c _ hab hac hbc, mul_zero, Finset.sum_const_zero])
  simpa only [mul_assoc] using h

theorem bad_triple_average_le_six
    (weight D probability : α → α → α → Ω → ℝ)
    (A : ℝ) (hA : 0 ≤ A)
    (hweight : ∀ a b c ω, 0 ≤ weight a b c ω)
    (hmoment : ∀ a b c, (∑ ω, weight a b c ω * D a b c ω) ≤ 2)
    (hzero : ∀ a b c ω, a ≠ b → a ≠ c → b ≠ c → probability a b c ω = 0)
    (hbad : ∀ a b c ω, a = b ∨ a = c ∨ b = c →
      probability a b c ω ≤ A * D a b c ω) :
    (∑ a, ∑ b, ∑ c, ∑ ω, weight a b c ω * probability a b c ω) /
        (Fintype.card α : ℝ) ^ 3 ≤ 6 * A / (Fintype.card α : ℝ) := by
  have h := bad_triple_average_le weight D probability A 2 hA (by norm_num)
    hweight hmoment hzero hbad
  convert h using 1
  ring

theorem lifting_weighted_count_bound
    {h N D E orbit c₀ C L mass : ℝ}
    (hh : 0 < h) (hN : 0 < N) (hD : 0 < D) (hE : 0 < E)
    (ho : 0 < orbit) (hc₀ : 0 < c₀)
    (hmass : 0 ≤ mass)
    (horbit : c₀ * h ^ 8 / (D ^ 3 * E ^ 2) ≤ orbit)
    (hcount : mass ≤ C * L ^ 2 * N ^ 6 / (D ^ 2 * E ^ 2)) :
    h ^ 9 / (N ^ 9 * orbit) * mass ≤
      (C / c₀) * L ^ 2 * h * D / N ^ 3 := by
  have hinv : 1 / orbit ≤ (D ^ 3 * E ^ 2) / (c₀ * h ^ 8) := by
    apply (div_le_div_iff₀ ho (by positivity)).2
    have hl := (div_le_iff₀ (by positivity : 0 < D ^ 3 * E ^ 2)).1 horbit
    simpa only [one_mul, mul_one, mul_comm] using hl
  calc
    h ^ 9 / (N ^ 9 * orbit) * mass = (h ^ 9 / N ^ 9) * (1 / orbit) * mass := by
      ring
    _ ≤ (h ^ 9 / N ^ 9) * ((D ^ 3 * E ^ 2) / (c₀ * h ^ 8)) * mass :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hinv (by positivity)) hmass
    _ ≤ (h ^ 9 / N ^ 9) * ((D ^ 3 * E ^ 2) / (c₀ * h ^ 8)) *
        (C * L ^ 2 * N ^ 6 / (D ^ 2 * E ^ 2)) :=
      mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = (C / c₀) * L ^ 2 * h * D / N ^ 3 := by
      field_simp

theorem bad_triple_average_of_lifting_bounds
    (weight D E orbit mass probability : α → α → α → Ω → ℝ)
    {h N c₀ C L : ℝ} (hh : 0 < h) (hN : 0 < N) (hc₀ : 0 < c₀) (hC : 0 ≤ C)
    (hweight : ∀ a b c ω, 0 ≤ weight a b c ω)
    (hD : ∀ a b c ω, 0 < D a b c ω)
    (hE : ∀ a b c ω, 0 < E a b c ω)
    (ho : ∀ a b c ω, 0 < orbit a b c ω)
    (hmass : ∀ a b c ω, 0 ≤ mass a b c ω)
    (hmoment : ∀ a b c, (∑ ω, weight a b c ω * D a b c ω) ≤ 2)
    (hzero : ∀ a b c ω, a ≠ b → a ≠ c → b ≠ c → probability a b c ω = 0)
    (horbit : ∀ a b c ω, c₀ * h ^ 8 /
      ((D a b c ω) ^ 3 * (E a b c ω) ^ 2) ≤ orbit a b c ω)
    (hcount : ∀ a b c ω, a = b ∨ a = c ∨ b = c →
      mass a b c ω ≤ C * L ^ 2 * N ^ 6 /
        ((D a b c ω) ^ 2 * (E a b c ω) ^ 2))
    (hlift : ∀ a b c ω, a = b ∨ a = c ∨ b = c →
      probability a b c ω ≤ h ^ 9 / (N ^ 9 * orbit a b c ω) * mass a b c ω) :
    (∑ a, ∑ b, ∑ c, ∑ ω, weight a b c ω * probability a b c ω) /
      (Fintype.card α : ℝ) ^ 3 ≤
        6 * (C / c₀) * L ^ 2 * h / (N ^ 3 * (Fintype.card α : ℝ)) := by
  have h := bad_triple_average_le_six weight D probability
    ((C / c₀) * L ^ 2 * h / N ^ 3) (by positivity)
    hweight hmoment hzero (by
      intro a b c ω hrep
      calc
        probability a b c ω ≤
            h ^ 9 / (N ^ 9 * orbit a b c ω) * mass a b c ω :=
          hlift a b c ω hrep
        _ ≤ (C / c₀) * L ^ 2 * h * D a b c ω / N ^ 3 :=
          lifting_weighted_count_bound hh hN (hD a b c ω) (hE a b c ω)
            (ho a b c ω) hc₀ (hmass a b c ω) (horbit a b c ω) (hcount a b c ω hrep)
        _ = ((C / c₀) * L ^ 2 * h / N ^ 3) * D a b c ω := by ring)
  convert h using 1
  ring

end Problem355.Sampling

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.DigitBadTripleAverage ===
section

namespace OAI


noncomputable section

namespace Problem355.DigitBadTripleAverage

open scoped BigOperators
open DigitColumnLaw

public def labelTripleEquiv (Λ : Type*) : (Fin 3 → Λ) ≃ Λ × Λ × Λ where
  toFun l := (l 0, l 1, l 2)
  invFun t := ![t.1, t.2.1, t.2.2]
  left_inv l := by funext i; fin_cases i <;> rfl
  right_inv t := rfl

theorem uniform_label_average {Λ : Type*} [Fintype Λ]
    (F : (Fin 3 → Λ) → ℝ) :
    (∑ l : Fin 3 → Λ, uniformWeight (Fin 3 → Λ) l * F l) =
      (∑ a : Λ, ∑ b : Λ, ∑ c : Λ, F ![a, b, c]) /
        (Fintype.card Λ : ℝ) ^ 3 := by
  classical
  calc
    _ = ∑ t : Λ × Λ × Λ,
        F ![t.1, t.2.1, t.2.2] / (Fintype.card Λ : ℝ) ^ 3 := by
      apply Fintype.sum_equiv (labelTripleEquiv Λ)
      intro l
      change uniformWeight (Fin 3 → Λ) l * F l =
        F ![l 0, l 1, l 2] / (Fintype.card Λ : ℝ) ^ 3
      have hl : (![l 0, l 1, l 2] : Fin 3 → Λ) = l := by
        funext i; fin_cases i <;> rfl
      simp [uniformWeight, hl, div_eq_mul_inv, mul_comm]
    _ = _ := by simp only [Fintype.sum_prod_type, Finset.sum_div]

lemma injective_labels {Λ : Type*} {a b c : Λ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective (![a, b, c] : Fin 3 → Λ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

theorem expectation_le_six {Λ X : Type*}
    [Fintype Λ] [Nonempty Λ] [Fintype X] {k : ℕ}
    (D probability : (Fin 3 → Λ) → Array X k → ℝ)
    (A : ℝ) (hA : 0 ≤ A)
    (hmoment : ∀ labels,
      (∑ f : Array X k, uniformWeight (Array X k) f * D labels f) ≤ 2)
    (hzero : ∀ labels f, Function.Injective labels → probability labels f = 0)
    (hbad : ∀ labels f, ¬ Function.Injective labels →
      probability labels f ≤ A * D labels f) :
    (∑ s : Fin 3 → Latent Λ X k,
      ConditionalSamples.productWeight (uniformWeight (Latent Λ X k)) s *
        probability (tripleEquiv s).1 (tripleEquiv s).2) ≤
      6 * A / (Fintype.card Λ : ℝ) := by
  classical
  rw [expectation_triple, uniform_label_average]
  apply Sampling.bad_triple_average_le_six
    (fun _ _ _ f => uniformWeight (Array X k) f)
    (fun a b c f => D ![a, b, c] f)
    (fun a b c f => probability ![a, b, c] f) A hA
  · intro a b c f
    exact uniformWeight_nonneg _ f
  · intro a b c
    exact hmoment ![a, b, c]
  · intro a b c f hab hac hbc
    exact hzero _ f (injective_labels hab hac hbc)
  · intro a b c f hrep
    apply hbad
    intro hinj
    rcases hrep with hab | hac | hbc
    · have h := hinj (show (![a, b, c] : Fin 3 → Λ) 0 = ![a, b, c] 1 from hab)
      exact (by decide : (0 : Fin 3) ≠ 1) h
    · have h := hinj (show (![a, b, c] : Fin 3 → Λ) 0 = ![a, b, c] 2 from hac)
      exact (by decide : (0 : Fin 3) ≠ 2) h
    · have h := hinj (show (![a, b, c] : Fin 3 → Λ) 1 = ![a, b, c] 2 from hbc)
      exact (by decide : (1 : Fin 3) ≠ 2) h

theorem latent_expectation_le_six {Λ X : Type*}
    [Fintype Λ] [Nonempty Λ] [Fintype X] {k : ℕ}
    (D probability : (Fin 3 → Latent Λ X k) → ℝ)
    (A : ℝ) (hA : 0 ≤ A)
    (hmoment : ∀ labels,
      (∑ f : Array X k, uniformWeight (Array X k) f *
        D (tripleEquiv.symm (labels, f))) ≤ 2)
    (hzero : ∀ s, Function.Injective (fun i => (s i).1) → probability s = 0)
    (hbad : ∀ s, ¬ Function.Injective (fun i => (s i).1) →
      probability s ≤ A * D s) :
    (∑ s : Fin 3 → Latent Λ X k,
      ConditionalSamples.productWeight (uniformWeight (Latent Λ X k)) s *
        probability s) ≤ 6 * A / (Fintype.card Λ : ℝ) := by
  have h := expectation_le_six
    (fun labels f => D (tripleEquiv.symm (labels, f)))
    (fun labels f => probability (tripleEquiv.symm (labels, f))) A hA hmoment
    (fun labels f hi => hzero _ hi) (fun labels f hi => hbad _ hi)
  simpa only [Prod.mk.eta, Equiv.symm_apply_apply] using h

theorem expectation_le_six_prime_labels {r : ℕ} [Fact r.Prime]
    [Fintype (FiniteFieldLabels.Label r)] {X : Type*} [Fintype X] {k : ℕ}
    (D probability : (Fin 3 → FiniteFieldLabels.Label r) → Array X k → ℝ)
    (A : ℝ) (hA : 0 ≤ A)
    (hmoment : ∀ labels,
      (∑ f : Array X k, uniformWeight (Array X k) f * D labels f) ≤ 2)
    (hzero : ∀ labels f, Function.Injective labels → probability labels f = 0)
    (hbad : ∀ labels f, ¬ Function.Injective labels →
      probability labels f ≤ A * D labels f) :
    (∑ s : Fin 3 → Latent (FiniteFieldLabels.Label r) X k,
      ConditionalSamples.productWeight
        (uniformWeight (Latent (FiniteFieldLabels.Label r) X k)) s *
        probability (tripleEquiv s).1 (tripleEquiv s).2) ≤
      6 * A / (r : ℝ) ^ 41 := by
  have hc : Fintype.card (FiniteFieldLabels.Label r) = r ^ 41 := by
    rw [← Nat.card_eq_fintype_card, FiniteFieldLabels.card_label]
    rfl
  simpa only [hc, Nat.cast_pow] using
    expectation_le_six D probability A hA hmoment hzero hbad

theorem expectation_le_of_lifting_bound {r : ℕ} [Fact r.Prime]
    [Fintype (FiniteFieldLabels.Label r)] {X : Type*} [Fintype X] {k : ℕ}
    (D probability : (Fin 3 → FiniteFieldLabels.Label r) → Array X k → ℝ)
    (C R h N : ℝ) (hC : 0 ≤ C) (hh : 0 ≤ h) (hN : 0 < N)
    (hmoment : ∀ labels,
      (∑ f : Array X k, uniformWeight (Array X k) f * D labels f) ≤ 2)
    (hzero : ∀ labels f, Function.Injective labels → probability labels f = 0)
    (hbad : ∀ labels f, ¬ Function.Injective labels →
      probability labels f ≤ (64 / 21 : ℝ) * C * R ^ 2 * h * D labels f / N ^ 3) :
    (∑ s : Fin 3 → Latent (FiniteFieldLabels.Label r) X k,
      ConditionalSamples.productWeight
        (uniformWeight (Latent (FiniteFieldLabels.Label r) X k)) s *
        probability (tripleEquiv s).1 (tripleEquiv s).2) ≤
      (128 / 7 : ℝ) * C * R ^ 2 * h / (N ^ 3 * (r : ℝ) ^ 41) := by
  have hbound := expectation_le_six_prime_labels D probability
    ((64 / 21 : ℝ) * C * R ^ 2 * h / N ^ 3) (by positivity)
    hmoment hzero (by
      intro labels f hi
      convert hbad labels f hi using 1; ring)
  convert hbound using 1; ring

end Problem355.DigitBadTripleAverage

namespace Problem355.DigitColumnLaw

open scoped BigOperators

public def labelsEquiv (Λ : Type*) : (Fin 3 → Λ) ≃ Λ × Λ × Λ where
  toFun l := (l 0, l 1, l 2)
  invFun t := ![t.1, t.2.1, t.2.2]
  left_inv l := by funext i; fin_cases i <;> rfl
  right_inv t := rfl

theorem expectation_labels_le_of_repeated
    {Λ : Type*} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ]
    (F : (Fin 3 → Λ) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ l, F l ≤ M)
    (hzero : ∀ l, l 0 ≠ l 1 → l 0 ≠ l 2 → l 1 ≠ l 2 → F l = 0) :
    (∑ l : Fin 3 → Λ, uniformWeight (Fin 3 → Λ) l * F l) ≤
      3 * M / (Fintype.card Λ : ℝ) := by
  have h := Sampling.average_repeated_labels_le
    (fun a b c => F ![a, b, c]) M hM
    (fun a b c => hbound _) (fun a b c hab hac hbc => hzero _ hab hac hbc)
  have hs : (∑ l : Fin 3 → Λ, F l) = ∑ a, ∑ b, ∑ c, F ![a, b, c] := by
    calc
      _ = ∑ t : Λ × Λ × Λ, F ((labelsEquiv Λ).symm t) :=
        (labelsEquiv Λ).symm.sum_comp F |>.symm
      _ = _ := by simp only [Fintype.sum_prod_type]; rfl
  have he : (∑ l : Fin 3 → Λ, uniformWeight (Fin 3 → Λ) l * F l) =
      (∑ l : Fin 3 → Λ, F l) / (Fintype.card Λ : ℝ) ^ 3 := by
    unfold uniformWeight
    rw [← Finset.mul_sum]
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    ring
  rw [he, hs]
  exact h

theorem expectation_triple_le_of_repeated
    {Λ X : Type*} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] [Fintype X] {k : ℕ}
    (F : (Fin 3 → Λ) → Array X k → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ l, (∑ f : Array X k, uniformWeight (Array X k) f * F l f) ≤ M)
    (hzero : ∀ l f, l 0 ≠ l 1 → l 0 ≠ l 2 → l 1 ≠ l 2 → F l f = 0) :
    (∑ s : Fin 3 → Latent Λ X k,
      ConditionalSamples.productWeight (uniformWeight (Latent Λ X k)) s *
        F (tripleEquiv s).1 (tripleEquiv s).2) ≤
      3 * M / (Fintype.card Λ : ℝ) := by
  rw [expectation_triple]
  apply expectation_labels_le_of_repeated _ M hM hbound
  intro l hab hac hbc
  simp only [hzero l _ hab hac hbc, mul_zero, Finset.sum_const_zero]

theorem bad_triple_expectation_le
    {Λ X : Type*} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] [Fintype X] {k : ℕ}
    (D : (Fin 3 → Λ) → Array X k → ℝ)
    (p : (Fin 3 → Latent Λ X k) → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hmoment : ∀ l, (∑ f : Array X k, uniformWeight (Array X k) f * D l f) ≤ 2)
    (hbound : ∀ l f, p (tripleEquiv.symm (l, f)) ≤ A * D l f)
    (hzero : ∀ s, (s 0).1 ≠ (s 1).1 → (s 0).1 ≠ (s 2).1 →
      (s 1).1 ≠ (s 2).1 → p s = 0) :
    (∑ s : Fin 3 → Latent Λ X k,
      ConditionalSamples.productWeight (uniformWeight (Latent Λ X k)) s * p s) ≤
      6 * A / (Fintype.card Λ : ℝ) := by
  have h := expectation_triple_le_of_repeated
    (fun l f => p (tripleEquiv.symm (l, f))) (A * 2) (by positivity)
    (by
      intro l
      calc
        _ ≤ ∑ f : Array X k, uniformWeight (Array X k) f * (A * D l f) :=
          Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left
            (hbound l f) (uniformWeight_nonneg _ f)
        _ = A * ∑ f : Array X k, uniformWeight (Array X k) f * D l f := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro f _
          ring
        _ ≤ A * 2 := mul_le_mul_of_nonneg_left (hmoment l) hA)
    (by intro l f hab hac hbc; exact hzero _ hab hac hbc)
  simpa only [Prod.mk.eta, Equiv.symm_apply_apply,
    show 3 * (A * 2) = 6 * A by ring] using h

end Problem355.DigitColumnLaw

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.OrbitUniform ===
section

namespace OAI


namespace Problem355.OrbitUniform

variable {G X : Type*} [Group G] [MulAction G X]

theorem orbit_fiber_probability [Finite G] (x y : X)
    (hy : y ∈ MulAction.orbit G x) :
    (Nat.card {g : G // g • x = y} : ℝ) / Nat.card G =
      1 / Nat.card (MulAction.orbit G x) := by
  rw [OrbitCardinality.card_orbit_fiber x y hy,
    ← OrbitCardinality.orbit_card_mul_stabilizer_card (G := G) x, Nat.cast_mul]
  have hs : (Nat.card (MulAction.stabilizer G x) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := MulAction.stabilizer G x)).ne'
  rw [mul_comm (Nat.card (MulAction.orbit G x) : ℝ), div_mul_eq_div_div,
    div_self hs]

theorem uniform_mass_eq_fiber_probability [Fintype G] [DecidableEq X] (x y : X) :
    (∑ g : G, if g • x = y then (1 / (Nat.card G : ℝ)) else 0) =
      (Nat.card {g : G // g • x = y} : ℝ) / Nat.card G := by
  classical
  rw [Finset.sum_ite]
  simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_one_div]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem uniform_mass_of_mem_orbit [Fintype G] [DecidableEq X] (x y : X)
    (hy : y ∈ MulAction.orbit G x) :
    (∑ g : G, if g • x = y then (1 / (Nat.card G : ℝ)) else 0) =
      1 / Nat.card (MulAction.orbit G x) := by
  rw [uniform_mass_eq_fiber_probability]
  exact orbit_fiber_probability x y hy

theorem uniform_mass_of_not_mem_orbit [Fintype G] [DecidableEq X] (x y : X)
    (hy : y ∉ MulAction.orbit G x) :
    (∑ g : G, if g • x = y then (1 / (Nat.card G : ℝ)) else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro g _
  apply if_neg
  intro hg
  exact hy ⟨g, hg⟩

end Problem355.OrbitUniform

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.OrbitSampling ===
section

namespace OAI


noncomputable section

namespace Problem355.OrbitSampling

public def orbitFinset (G : Type*) {X : Type*} [Group G] [MulAction G X] [Fintype X]
    (x : X) : Finset X := by
  classical
  exact Finset.univ.filter (fun y => y ∈ MulAction.orbit G x)

 theorem mem_orbitFinset {G X : Type*} [Group G] [MulAction G X] [Fintype X]
    (x y : X) : y ∈ orbitFinset G x ↔ y ∈ MulAction.orbit G x := by
  classical
  simp [orbitFinset]

 theorem orbitFinset_nonempty {G X : Type*} [Group G] [MulAction G X] [Fintype X]
    (x : X) : (orbitFinset G x).Nonempty := by
  exact ⟨x, (mem_orbitFinset x x).mpr (MulAction.mem_orbit_self x)⟩

 theorem card_orbitFinset {G X : Type*} [Group G] [MulAction G X] [Fintype X]
    (x : X) : (orbitFinset G x).card = Nat.card (MulAction.orbit G x) := by
  classical
  simp only [orbitFinset, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem uniform_pushforward {G X : Type*} [Group G] [Fintype G]
    [MulAction G X] [Fintype X] (x y : X) :
    LiftingProbability.pushforwardMass (fun _ : G => 1 / (Nat.card G : ℝ))
      (fun g => g • x) y = LiftingProbability.mainMass (orbitFinset G x) y := by
  classical
  have hsum : LiftingProbability.pushforwardMass (fun _ : G => 1 / (Nat.card G : ℝ))
      (fun g => g • x) y =
      ∑ g : G, if g • x = y then 1 / (Nat.card G : ℝ) else 0 := by
    unfold LiftingProbability.pushforwardMass
    apply Finset.sum_congr rfl
    intro g hg
    by_cases h : g • x = y
    · simp [h]
    · simp [h, Ne.symm h]
  rw [hsum]
  by_cases hy : y ∈ MulAction.orbit G x
  · rw [OrbitUniform.uniform_mass_of_mem_orbit x y hy]
    have hym := (mem_orbitFinset x y).mpr hy
    simp [LiftingProbability.mainMass, hym, card_orbitFinset]
  · rw [OrbitUniform.uniform_mass_of_not_mem_orbit x y hy]
    have hym : y ∉ orbitFinset G x := mt (mem_orbitFinset x y).mp hy
    simp [LiftingProbability.mainMass, hym]

public abbrev MainGroup (h : ℕ) := Matrix.SpecialLinearGroup (Fin 3) (ZMod h)

theorem sl_averaged_columns_eq_liftedMass {Ω : Type*} [Fintype Ω]
    (h q L : ℕ) [NeZero h] [NeZero q] (shift : Fin 3 → ℤ)
    (C : Fin 3 → Fin 3 → ZMod h) (w : Ω → ℝ)
    (V : Ω → Finset (Fin 3 → ZMod q)) (s : ℕ)
    (x : Fin 3 → IntegerSampling.Box (L * (h * q)) 3 shift) :
    (∑ G : MainGroup h, (1 / (Nat.card (MainGroup h) : ℝ)) *
      ∑ ω, w ω * ∏ i,
        IntegerSampling.columnLaw h q L shift ((G • C) i) (V ω) s (x i)) =
      LiftingProbability.liftedMass
        (fun x i => IntegerSampling.residue h (x i))
        (fun x i => IntegerSampling.residue q (x i))
        (orbitFinset (MainGroup h) C) w V s (L ^ 9) x := by
  classical
  exact LiftingProbability.averaged_columns_eq_liftedMass
    (IntegerSampling.residue h) (IntegerSampling.residue q)
    (fun G : MainGroup h => G • C) (fun _ => 1 / (Nat.card (MainGroup h) : ℝ))
    w V (orbitFinset (MainGroup h) C) s L (uniform_pushforward C) x

theorem sl_action_transpose (h : ℕ) (G : MainGroup h)
    (C : Fin 3 → Fin 3 → ZMod h) :
    Matrix.transpose (G • C) = G.val * Matrix.transpose C := by
  ext i j
  rfl

theorem sl_action_det (h : ℕ) (G : MainGroup h)
    (C : Fin 3 → Fin 3 → ZMod h) :
    Matrix.det (Matrix.transpose (G • C)) = Matrix.det (Matrix.transpose C) := by
  rw [sl_action_transpose, Matrix.det_mul, G.property, one_mul]

public def integralMatrix {N : ℕ} {shift : Fin 3 → ℤ}
    (x : Fin 3 → IntegerSampling.Box N 3 shift) : Matrix (Fin 3) (Fin 3) ℤ :=
  fun i j => (x j i).val

theorem integralMatrix_reduction_of_mem_orbit (h q L : ℕ) [NeZero h]
    (shift : Fin 3 → ℤ) (C : Fin 3 → Fin 3 → ZMod h)
    (x : Fin 3 → IntegerSampling.Box (L * (h * q)) 3 shift)
    (hx : (fun i => IntegerSampling.residue h (x i)) ∈ orbitFinset (MainGroup h) C) :
    ∃ G : MainGroup h, (integralMatrix x).map (Int.cast : ℤ → ZMod h) =
      G.val * Matrix.transpose C := by
  obtain ⟨G, hG⟩ := (mem_orbitFinset C _).mp hx
  refine ⟨G, ?_⟩
  change Matrix.transpose (fun i => IntegerSampling.residue h (x i)) = G.val * Matrix.transpose C
  rw [← hG, sl_action_transpose]

theorem sl_exact_lifting_identity {Ω : Type*} [Fintype Ω]
    (h q L : ℕ) [NeZero h] [NeZero q] (hL : 0 < L) (shift : Fin 3 → ℤ)
    (C : Fin 3 → Fin 3 → ZMod h) (w : Ω → ℝ)
    (V : Ω → Finset (Fin 3 → ZMod q)) (s : ℕ) (hs : 0 < s)
    (E : Finset (Fin 3 → IntegerSampling.Box (L * (h * q)) 3 shift)) :
    (∑ x ∈ E, ∑ G : MainGroup h, (1 / (Nat.card (MainGroup h) : ℝ)) *
      ∑ ω, w ω * ∏ i,
        IntegerSampling.columnLaw h q L shift ((G • C) i) (V ω) s (x i)) =
      (h : ℝ) ^ 9 / ((L * (h * q) : ℕ) ^ 9 * ((orbitFinset (MainGroup h) C).card : ℝ)) *
        ∑ x ∈ E.filter (fun x =>
          (fun i => IntegerSampling.residue h (x i)) ∈ orbitFinset (MainGroup h) C),
          LiftingProbability.auxiliaryWeight q s w V
            (fun i => IntegerSampling.residue q (x i)) := by
  classical
  simp_rw [sl_averaged_columns_eq_liftedMass]
  exact LiftingProbability.exact_lifting_identity _ _ _ (orbitFinset_nonempty C)
    w V s h q L hs (Nat.pos_of_ne_zero (NeZero.ne h))
    (Nat.pos_of_ne_zero (NeZero.ne q)) hL E

end Problem355.OrbitSampling

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.HomogeneousGeometry ===
section

namespace OAI


noncomputable section

namespace Problem355.Homogeneous

public abbrev Column := Fin 3 → ℝ

public def project (u : Column) : ℝ × ℝ := (u 0 / u 2, u 1 / u 2)

public def columns (u v w : Column) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![u 0, v 0, w 0; u 1, v 1, w 1; u 2, v 2, w 2]

theorem project_cross_eq (u v w : Column)
    (hu : u 2 ≠ 0) (hv : v 2 ≠ 0) (hw : w 2 ≠ 0) :
    ((v 0 / v 2 - u 0 / u 2) * (w 1 / w 2 - u 1 / u 2) -
      (v 1 / v 2 - u 1 / u 2) * (w 0 / w 2 - u 0 / u 2)) =
      (columns u v w).det / (u 2 * v 2 * w 2) := by
  simp [columns, Matrix.det_fin_three]
  field_simp
  ring

theorem project_area_eq (u v w : Column)
    (hu : 0 < u 2) (hv : 0 < v 2) (hw : 0 < w 2) :
    triangleArea (project u) (project v) (project w) =
      |(columns u v w).det| / (2 * u 2 * v 2 * w 2) := by
  unfold triangleArea project
  dsimp only
  rw [project_cross_eq u v w (ne_of_gt hu) (ne_of_gt hv) (ne_of_gt hw),
    abs_div, abs_of_pos (mul_pos (mul_pos hu hv) hw), div_div]
  congr 1
  ring

public def InBox (N : ℝ) (u : Column) : Prop :=
  0 ≤ u 0 ∧ u 0 < N ∧ 0 ≤ u 1 ∧ u 1 < N ∧ N ≤ u 2 ∧ u 2 < 2 * N

theorem project_in_unit_square {N : ℝ} (hN : 0 < N) {u : Column}
    (hu : InBox N u) : pointInUnitSquare (project u) := by
  rcases hu with ⟨hu0, hu0N, hu1, hu1N, hNu2, _⟩
  have hu2 : 0 < u 2 := lt_of_lt_of_le hN hNu2
  exact ⟨div_nonneg hu0 hu2.le, (div_le_one hu2).2 (le_trans hu0N.le hNu2),
    div_nonneg hu1 hu2.le, (div_le_one hu2).2 (le_trans hu1N.le hNu2)⟩

theorem project_area_lower_bound {N τ : ℝ} (hN : 0 < N) (hτ : 0 ≤ τ)
    (u v w : Column)
    (hu : N ≤ u 2) (hu' : u 2 ≤ 2 * N)
    (hv : N ≤ v 2) (hv' : v 2 ≤ 2 * N)
    (hw : N ≤ w 2) (hw' : w 2 ≤ 2 * N)
    (hdet : τ ≤ |(columns u v w).det|) :
    τ / (16 * N ^ 3) ≤ triangleArea (project u) (project v) (project w) := by
  have hu0 : 0 < u 2 := lt_of_lt_of_le hN hu
  have hv0 : 0 < v 2 := lt_of_lt_of_le hN hv
  have hw0 : 0 < w 2 := lt_of_lt_of_le hN hw
  have hden0 : 0 < 2 * u 2 * v 2 * w 2 := by positivity
  have hden : 2 * u 2 * v 2 * w 2 ≤ 16 * N ^ 3 := by
    calc
      2 * u 2 * v 2 * w 2 ≤ 2 * (2 * N) * (2 * N) * (2 * N) := by gcongr
      _ = 16 * N ^ 3 := by ring
  rw [project_area_eq u v w hu0 hv0 hw0]
  exact (div_le_div_of_nonneg_left hτ hden0 hden).trans
    (div_le_div_of_nonneg_right hdet hden0.le)

theorem project_area_lower_bound_of_box {N τ : ℝ} (hN : 0 < N) (hτ : 0 ≤ τ)
    {u v w : Column} (hu : InBox N u) (hv : InBox N v) (hw : InBox N w)
    (hdet : τ ≤ |(columns u v w).det|) :
    τ / (16 * N ^ 3) ≤ triangleArea (project u) (project v) (project w) :=
  project_area_lower_bound hN hτ u v w hu.2.2.2.2.1 hu.2.2.2.2.2.le
    hv.2.2.2.2.1 hv.2.2.2.2.2.le hw.2.2.2.2.1 hw.2.2.2.2.2.le hdet

end Problem355.Homogeneous

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.DeterminantResidue ===
section

namespace OAI

namespace Problem355.DeterminantResidue

lemma small_eq_of_modEq {h τ a b : ℤ} (hwidth : 2 * τ < h)
    (ha : |a| ≤ τ) (hb : |b| ≤ τ) (hab : a ≡ b [ZMOD h]) : a = b := by
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have hdist : |b - a| < h := by
    rw [abs_lt]
    omega
  have hz := Int.eq_zero_of_abs_lt_dvd (Int.modEq_iff_dvd.mp hab) hdist
  omega

lemma small_eq_of_zmod_eq {h : ℕ} {τ a b : ℤ} (hwidth : 2 * τ < h)
    (ha : |a| ≤ τ) (hb : |b| ≤ τ) (hab : (a : ZMod h) = b) : a = b :=
  small_eq_of_modEq hwidth ha hb ((ZMod.intCast_eq_intCast_iff a b h).mp hab)

lemma small_residue_subsingleton {h : ℕ} {τ : ℤ} (hwidth : 2 * τ < h)
    (c : ZMod h) : Set.Subsingleton {a : ℤ | |a| ≤ τ ∧ (a : ZMod h) = c} := by
  intro a ha b hb
  exact small_eq_of_zmod_eq hwidth ha.1 hb.1 (ha.2.trans hb.2.symm)

lemma small_filter_eq_fiber {α : Type*} [DecidableEq α] (s : Finset α)
    (d : α → ℤ) {h : ℕ} {τ : ℤ} (hwidth : 2 * τ < h)
    (c : ZMod h) (hres : ∀ x ∈ s, (d x : ZMod h) = c)
    {a : α} (ha : a ∈ s) (hasmall : |d a| ≤ τ) :
    s.filter (fun x => |d x| ≤ τ) = s.filter (fun x => d x = d a) := by
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hx, hsmall⟩
    exact ⟨hx, small_eq_of_zmod_eq hwidth hsmall hasmall
      ((hres x hx).trans (hres a ha).symm)⟩
  · rintro ⟨hx, heq⟩
    exact ⟨hx, heq ▸ hasmall⟩

lemma sum_small_le_of_fiber_bound {α : Type*} [DecidableEq α]
    (s : Finset α) (d : α → ℤ) (w : α → ℝ) {h : ℕ} {τ : ℤ}
    (hwidth : 2 * τ < h) (c : ZMod h)
    (hres : ∀ x ∈ s, (d x : ZMod h) = c) {B : ℝ} (hB : 0 ≤ B)
    (hfiber : ∀ t : ℤ, |t| ≤ τ → ∑ x ∈ s.filter (fun x => d x = t), w x ≤ B) :
    ∑ x ∈ s.filter (fun x => |d x| ≤ τ), w x ≤ B := by
  by_cases hempty : (s.filter (fun x => |d x| ≤ τ)).Nonempty
  · obtain ⟨a, ha⟩ := hempty
    have hamem := (Finset.mem_filter.mp ha).1
    have hasmall := (Finset.mem_filter.mp ha).2
    rw [small_filter_eq_fiber s d hwidth c hres hamem hasmall]
    exact hfiber (d a) hasmall
  · rw [Finset.not_nonempty_iff_eq_empty.mp hempty]
    simpa using hB

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma cast_det (h : ℕ) (A : Matrix ι ι ℤ) :
    (A.det : ZMod h) = (A.map (Int.castRingHom (ZMod h))).det := by
  exact (Int.castRingHom (ZMod h)).map_det A

lemma det_residue_of_specialLinear {h : ℕ} (A : Matrix ι ι ℤ)
    (C : Matrix ι ι (ZMod h)) (G : Matrix.SpecialLinearGroup ι (ZMod h))
    (hA : A.map (Int.castRingHom (ZMod h)) = (G : Matrix ι ι (ZMod h)) * C) :
    (A.det : ZMod h) = C.det := by
  rw [cast_det h A, hA, Matrix.det_mul, G.prop, one_mul]

lemma small_determinants_eq_of_same_orbit {h : ℕ} {τ : ℤ}
    (hwidth : 2 * τ < h) (A B : Matrix ι ι ℤ)
    (C : Matrix ι ι (ZMod h))
    (G H : Matrix.SpecialLinearGroup ι (ZMod h))
    (hA : A.map (Int.castRingHom (ZMod h)) = (G : Matrix ι ι (ZMod h)) * C)
    (hB : B.map (Int.castRingHom (ZMod h)) = (H : Matrix ι ι (ZMod h)) * C)
    (ha : |A.det| ≤ τ) (hb : |B.det| ≤ τ) : A.det = B.det :=
  small_eq_of_zmod_eq hwidth ha hb
    ((det_residue_of_specialLinear A C G hA).trans
      (det_residue_of_specialLinear B C H hB).symm)

lemma cast_det_ne_zero_of_abs_lt {q : ℕ} (A : Matrix ι ι ℤ)
    (hne : A.det ≠ 0) (hsmall : |A.det| < q) : (A.det : ZMod q) ≠ 0 := by
  intro hz
  exact hne (Int.eq_zero_of_abs_lt_dvd
    ((ZMod.intCast_zmod_eq_zero_iff_dvd A.det q).mp hz) hsmall)

lemma affineIndependent_cols_mod_of_small_nonzero_det {q : ℕ} [Fact q.Prime]
    (A : Matrix ι ι ℤ) (hne : A.det ≠ 0) (hsmall : |A.det| < q) :
    AffineIndependent (ZMod q) (A.map (Int.castRingHom (ZMod q))).col := by
  apply LinearIndependent.affineIndependent
  apply Matrix.linearIndependent_cols_of_det_ne_zero
  rw [← cast_det q A]
  exact cast_det_ne_zero_of_abs_lt A hne hsmall

lemma sum_small_determinants_le {h : ℕ} {τ : ℤ} (hwidth : 2 * τ < h)
    (s : Finset (Matrix ι ι ℤ)) (C : Matrix ι ι (ZMod h))
    (horbit : ∀ A ∈ s, ∃ G : Matrix.SpecialLinearGroup ι (ZMod h),
      A.map (Int.castRingHom (ZMod h)) = (G : Matrix ι ι (ZMod h)) * C)
    (w : Matrix ι ι ℤ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hfiber : ∀ t : ℤ, |t| ≤ τ →
      ∑ A ∈ s.filter (fun A => A.det = t), w A ≤ B) :
    ∑ A ∈ s.filter (fun A => |A.det| ≤ τ), w A ≤ B := by
  apply sum_small_le_of_fiber_bound s Matrix.det w hwidth C.det _ hB hfiber
  intro A hA
  obtain ⟨G, hG⟩ := horbit A hA
  exact det_residue_of_specialLinear A C G hG

lemma sum_nonzero_det_weights_le {q : ℕ} [Fact q.Prime]
    (s : Finset (Matrix ι ι ℤ)) {t : ℤ} (ht : t ≠ 0) (htq : |t| < q)
    (hdet : ∀ A ∈ s, A.det = t) (w : Matrix ι ι ℤ → ℝ)
    {K M : ℝ} (hK : 0 ≤ K) (hcard : (s.card : ℝ) ≤ M)
    (hw : ∀ A ∈ s,
      AffineIndependent (ZMod q) (A.map (Int.castRingHom (ZMod q))).col → w A ≤ K) :
    ∑ A ∈ s, w A ≤ M * K := by
  calc
    ∑ A ∈ s, w A ≤ ∑ _A ∈ s, K := by
      apply Finset.sum_le_sum
      intro A hA
      apply hw A hA
      apply affineIndependent_cols_mod_of_small_nonzero_det A
      · simpa [hdet A hA] using ht
      · simpa [hdet A hA] using htq
    _ = (s.card : ℝ) * K := by simp
    _ ≤ M * K := mul_le_mul_of_nonneg_right hcard hK

end Problem355.DeterminantResidue

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.LiftedBadEvent ===
section

namespace OAI


namespace Problem355.LiftingProbability

open Finset

noncomputable section

 theorem auxiliaryWeight_nonneg {Ω B : Type*} [Fintype Ω]
    (q s : ℕ) (w : Ω → ℝ) (V : Ω → Finset B)
    (hw : ∀ ω, 0 ≤ w ω) (b : Fin 3 → B) :
    0 ≤ auxiliaryWeight q s w V b := by
  unfold auxiliaryWeight
  exact mul_nonneg (by positivity) (inclusionMass_nonneg w V hw b)

theorem lifted_small_event_eq_zero
    {X A Ω B : Type*} [DecidableEq X] [Fintype Ω]
    (f : X → A) (g : X → (Fin 3 → B)) (d : X → ℤ)
    (O : Finset A) (w : Ω → ℝ) (V : Ω → Finset B)
    (s M : ℕ) (S : Finset X) (τ : ℤ)
    (hlarge : ∀ x ∈ S, f x ∈ O → τ < |d x|) :
    (∑ x ∈ S.filter (fun x => |d x| ≤ τ), liftedMass f g O w V s M x) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro x hx
  have hxS := (Finset.mem_filter.mp hx).1
  have hxτ := (Finset.mem_filter.mp hx).2
  have hnot : f x ∉ O := fun hf => (not_lt_of_ge hxτ) (hlarge x hxS hf)
  simp [liftedMass, residueMass, mainMass, hnot]

theorem lifted_small_event_eq_zero_of_polynomial
    {X A Ω B : Type*} [DecidableEq X] [Fintype Ω]
    (f : X → A) (g : X → (Fin 3 → B)) (d : X → ℤ)
    (O : Finset A) (w : Ω → ℝ) (V : Ω → Finset B)
    (s M : ℕ) (S : Finset X) (τ : ℤ)
    (p : Polynomial ℤ) (base : ℤ) (hbase : 2 ≤ base) (k : ℕ)
    (hcoeff : ∀ i ≤ k, 50 * |p.coeff i| ≤ 3 * (base - 1))
    (hk : p.coeff k ≠ 0) (hτ : τ ≤ base ^ k / 2)
    (hres : ∀ x ∈ S, f x ∈ O → d x ≡ p.eval base [ZMOD base ^ (k + 1)]) :
    (∑ x ∈ S.filter (fun x => |d x| ≤ τ), liftedMass f g O w V s M x) = 0 := by
  apply lifted_small_event_eq_zero f g d O w V s M S τ
  intro x hx hf
  exact lt_of_le_of_lt hτ
    (DigitEncoding.polynomial_obstruction p base hbase k hcoeff hk (hres x hx hf))

theorem lifted_small_event_le
    {X A Ω B : Type*} [DecidableEq X] [DecidableEq A] [Fintype Ω]
    (f : X → A) (g : X → (Fin 3 → B)) (d : X → ℤ)
    (O : Finset A) (hO : O.Nonempty) (w : Ω → ℝ) (V : Ω → Finset B)
    (s h q L : ℕ) (hs : 0 < s) (hh : 0 < h) (hq : 0 < q) (hL : 0 < L)
    (hw : ∀ ω, 0 ≤ w ω) (S : Finset X)
    {τ : ℤ} (hwidth : 2 * τ < h) (c : ZMod h)
    (hres : ∀ x ∈ S, f x ∈ O → (d x : ZMod h) = c)
    {D E c₀ C R : ℝ} (hD : 0 < D) (hE : 0 < E) (hc₀ : 0 < c₀) (hC : 0 ≤ C)
    (horbit : c₀ * (h : ℝ) ^ 8 / (D ^ 3 * E ^ 2) ≤ (O.card : ℝ))
    (hcount : ∀ t : ℤ, |t| ≤ τ →
      (∑ x ∈ (S.filter (fun x => f x ∈ O)).filter (fun x => d x = t),
        auxiliaryWeight q s w V (g x)) ≤
          C * R ^ 2 * ((L * (h * q) : ℕ) : ℝ) ^ 6 / (D ^ 2 * E ^ 2)) :
    (∑ x ∈ S.filter (fun x => |d x| ≤ τ), liftedMass f g O w V s (L ^ 9) x) ≤
      (C / c₀) * R ^ 2 * (h : ℝ) * D / ((L * (h * q) : ℕ) : ℝ) ^ 3 := by
  classical
  rw [exact_lifting_identity f g O hO w V s h q L hs hh hq hL]
  rw [Finset.filter_comm]
  apply Sampling.lifting_weighted_count_bound
  · exact_mod_cast hh
  · exact_mod_cast (Nat.mul_pos hL (Nat.mul_pos hh hq))
  · exact hD
  · exact hE
  · exact_mod_cast Finset.card_pos.mpr hO
  · exact hc₀
  · exact Finset.sum_nonneg fun x hx => auxiliaryWeight_nonneg q s w V hw (g x)
  · exact horbit
  · apply DeterminantResidue.sum_small_le_of_fiber_bound
      (S.filter (fun x => f x ∈ O)) d (fun x => auxiliaryWeight q s w V (g x))
      hwidth c
    · intro x hx
      exact hres x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
    · positivity
    · exact hcount

end
end Problem355.LiftingProbability

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.ProjectiveBadEvent ===
section

namespace OAI


namespace Problem355.Homogeneous

open Finset
noncomputable section
open scoped Classical

public def projectedDistinct (u v w : Column) : Prop :=
  project u ≠ project v ∧ project u ≠ project w ∧ project v ≠ project w

public def integerColumn (A : Matrix (Fin 3) (Fin 3) ℤ) (j : Fin 3) : Column :=
  fun i => (A i j : ℝ)

 theorem integer_columns_det (A : Matrix (Fin 3) (Fin 3) ℤ) :
    (columns (integerColumn A 0) (integerColumn A 1) (integerColumn A 2)).det =
      (A.det : ℝ) := by
  simp [columns, integerColumn, Matrix.det_fin_three]

theorem smallTriangle_low_determinant {N τ : ℝ} (hN : 0 < N) (hτ : 0 ≤ τ)
    {u v w : Column} (hu : InBox N u) (hv : InBox N v) (hw : InBox N w)
    (hsmall : Alteration.smallTriangle (τ / (16 * N ^ 3))
      (project u) (project v) (project w)) :
    projectedDistinct u v w ∧ |(columns u v w).det| < τ := by
  refine ⟨⟨hsmall.1, hsmall.2.1, hsmall.2.2.1⟩, ?_⟩
  by_contra hn
  have hbound := project_area_lower_bound_of_box hN hτ hu hv hw (le_of_not_gt hn)
  exact (not_le_of_gt hsmall.2.2.2) hbound

theorem smallTriangle_integer_determinant {N : ℝ} {τ : ℤ}
    (hN : 0 < N) (hτ : 0 ≤ τ) {u v w : Column}
    (hu : InBox N u) (hv : InBox N v) (hw : InBox N w)
    (d : ℤ) (hd : (columns u v w).det = (d : ℝ))
    (hsmall : Alteration.smallTriangle ((τ : ℝ) / (16 * N ^ 3))
      (project u) (project v) (project w)) :
    projectedDistinct u v w ∧ |d| ≤ τ := by
  have h := smallTriangle_low_determinant hN (by exact_mod_cast hτ) hu hv hw hsmall
  refine ⟨h.1, ?_⟩
  have hreal : |(d : ℝ)| < (τ : ℝ) := by simpa only [hd] using h.2
  have hint : |d| < τ := by exact_mod_cast hreal
  exact hint.le

theorem smallTriangle_mass_le_distinct_low_determinant
    {X : Type*} [DecidableEq X] (S : Finset X)
    (u v w : X → Column) (d : X → ℤ) (μ : X → ℝ)
    {N : ℝ} {τ : ℤ} (hN : 0 < N) (hτ : 0 ≤ τ)
    (hu : ∀ x ∈ S, InBox N (u x)) (hv : ∀ x ∈ S, InBox N (v x))
    (hw : ∀ x ∈ S, InBox N (w x))
    (hd : ∀ x ∈ S, (columns (u x) (v x) (w x)).det = (d x : ℝ))
    (hμ : ∀ x ∈ S, 0 ≤ μ x) :
    (∑ x ∈ S.filter (fun x => Alteration.smallTriangle
      ((τ : ℝ) / (16 * N ^ 3)) (project (u x)) (project (v x)) (project (w x))), μ x) ≤
    ∑ x ∈ (S.filter (fun x => projectedDistinct (u x) (v x) (w x))).filter
      (fun x => |d x| ≤ τ), μ x := by
  classical
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    obtain ⟨hxS, hxsmall⟩ := Finset.mem_filter.mp hx
    have h := smallTriangle_integer_determinant hN hτ
      (hu x hxS) (hv x hxS) (hw x hxS) (d x) (hd x hxS) hxsmall
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxS, h.1⟩, h.2⟩
  · intro x hx _
    exact hμ x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1

end
end Problem355.Homogeneous

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.IntegerPointLawTriples ===
section

namespace OAI


noncomputable section

namespace Problem355.IntegerPointLaw

open IntegerSampling ConditionalSamples ParameterSampling
open Finset
open scoped Classical

theorem shared_mixture_expectation {Θ D X : Type*}
    [Fintype Θ] [Fintype D] [Fintype X]
    (rho : Θ → ℝ) (p : D → ℝ) (nu : Θ → D → X → ℝ)
    (F : (Fin 3 → X) → ℝ) :
    (∑ θ, rho θ * ∑ x : Fin 3 → X,
      productWeight (mixtureWeight p (nu θ)) x * F x) =
    ∑ d : Fin 3 → D, productWeight p d *
      ∑ x : Fin 3 → X, (∑ θ, rho θ * ∏ i, nu θ (d i) (x i)) * F x := by
  simp_rw [expectation_productWeight_mixture, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro θ _
  ring

theorem ofSpecialLinear_expectation {Ω D : Type} [Fintype Ω] [Fintype D]
    (h q L s : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (hL : 0 < L) (hs : 0 < s)
    (w : Ω → ℝ) (p : D → ℝ) (c : D → Fin 3 → ZMod h)
    (V : Ω → Finset (Fin 3 → ZMod q))
    (hw : ∀ ω, 0 ≤ w ω) (hwsum : ∑ ω, w ω = 1)
    (hp : ∀ d, 0 ≤ p d) (hpsum : ∑ d, p d = 1)
    (hV : ∀ ω, (V ω).card = s)
    (F : (Fin 3 → Box (L * (h * q)) 3 (samplingShift (L * (h * q)))) → ℝ) :
    let law := ofSpecialLinear h q L s hc hL hs w p c V hw hwsum hp hpsum hV
    (∑ z : law.Environment × (Fin 3 → law.Column),
      sharedWeight law.rho law.mu z * F z.2) =
    ∑ d : Fin 3 → D, productWeight p d *
      ∑ x, LiftingProbability.liftedMass
        (fun x i => residue h (x i)) (fun x i => residue q (x i))
        (OrbitSampling.orbitFinset (OrbitSampling.MainGroup h) (fun i => c (d i)))
        w V s (L ^ 9) x * F x := by
  classical
  dsimp only
  change (∑ z : (OrbitSampling.MainGroup h × Ω) ×
      (Fin 3 → Box (L * (h * q)) 3 (samplingShift (L * (h * q)))),
    ((1 / (Nat.card (OrbitSampling.MainGroup h) : ℝ)) * w z.1.2) *
      productWeight (mixtureWeight p (fun d => columnLaw h q L
        (samplingShift (L * (h * q))) (z.1.1 • c d) (V z.1.2) s)) z.2 * F z.2) = _
  rw [Fintype.sum_prod_type]
  simp_rw [mul_assoc]
  conv_lhs =>
    arg 2
    ext θ
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc]
  rw [shared_mixture_expectation]
  apply Finset.sum_congr rfl
  intro d _
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  rw [Fintype.sum_prod_type]
  simpa only [Finset.mul_sum, mul_assoc, Pi.smul_apply] using
    (OrbitSampling.sl_averaged_columns_eq_liftedMass h q L
      (samplingShift (L * (h * q))) (fun i => c (d i)) w V s x)

public def triangleEvent {N : ℕ} (a : ℝ)
    (x : Fin 3 → Box N 3 (samplingShift N)) : Prop :=
  Alteration.smallTriangle a (project (x 0)) (project (x 1)) (project (x 2))

public def badDeterminantEvent {N : ℕ} (τ : ℤ)
    (x : Fin 3 → Box N 3 (samplingShift N)) : Prop :=
  project (x 0) ≠ project (x 1) ∧ project (x 0) ≠ project (x 2) ∧
    project (x 1) ≠ project (x 2) ∧ |(OrbitSampling.integralMatrix x).det| ≤ τ

theorem column_inBox {N : ℕ} (x : Box N 3 (samplingShift N)) :
    Homogeneous.InBox (N : ℝ) (fun i => ((x i).val : ℝ)) := by
  have hx : 0 ≤ (x 0).val ∧ (x 0).val < (N : ℤ) := by
    simpa [samplingShift] using (x 0).property
  have hy : 0 ≤ (x 1).val ∧ (x 1).val < (N : ℤ) := by
    simpa [samplingShift] using (x 1).property
  have hz : (N : ℤ) ≤ (x 2).val ∧ (x 2).val < (N : ℤ) + N :=
    (x 2).property
  unfold Homogeneous.InBox
  dsimp only
  refine ⟨by exact_mod_cast hx.1, by exact_mod_cast hx.2,
    by exact_mod_cast hy.1, by exact_mod_cast hy.2,
    by exact_mod_cast hz.1, ?_⟩
  have hh : ((x 2).val : ℝ) < (N : ℝ) + N := by exact_mod_cast hz.2
  linarith

theorem triangleEvent_implies_badDeterminantEvent {N : ℕ} (hN : 0 < N)
    {τ : ℤ} (hτ : 0 ≤ τ) (x : Fin 3 → Box N 3 (samplingShift N))
    (hx : triangleEvent ((τ : ℝ) / (16 * (N : ℝ) ^ 3)) x) :
    badDeterminantEvent τ x := by
  have hcol (j : Fin 3) : Homogeneous.InBox (N : ℝ)
      (Homogeneous.integerColumn (OrbitSampling.integralMatrix x) j) :=
    column_inBox (x j)
  have he := Homogeneous.smallTriangle_integer_determinant
    (by exact_mod_cast hN) hτ (hcol 0) (hcol 1) (hcol 2)
    (OrbitSampling.integralMatrix x).det
    (Homogeneous.integer_columns_det (OrbitSampling.integralMatrix x)) hx
  exact ⟨he.1.1, he.1.2.1, he.1.2.2, he.2⟩

theorem ofSpecialLinear_tripleProbability_eq {Ω D : Type} [Fintype Ω] [Fintype D]
    (h q L s : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (hL : 0 < L) (hs : 0 < s)
    (w : Ω → ℝ) (p : D → ℝ) (c : D → Fin 3 → ZMod h)
    (V : Ω → Finset (Fin 3 → ZMod q))
    (hw : ∀ ω, 0 ≤ w ω) (hwsum : ∑ ω, w ω = 1)
    (hp : ∀ d, 0 ≤ p d) (hpsum : ∑ d, p d = 1)
    (hV : ∀ ω, (V ω).card = s) (a : ℝ) :
    (ofSpecialLinear h q L s hc hL hs w p c V hw hwsum hp hpsum hV).tripleProbability a =
    ∑ d : Fin 3 → D, productWeight p d *
      ∑ x ∈ (Finset.univ : Finset (Fin 3 → Box (L * (h * q)) 3
        (samplingShift (L * (h * q))))).filter (triangleEvent a), LiftingProbability.liftedMass
        (fun x i => residue h (x i)) (fun x i => residue q (x i))
        (OrbitSampling.orbitFinset (OrbitSampling.MainGroup h) (fun i => c (d i)))
        w V s (L ^ 9) x := by
  classical
  have he := ofSpecialLinear_expectation h q L s hc hL hs w p c V
    hw hwsum hp hpsum hV (fun x => if triangleEvent a x then 1 else 0)
  unfold PointLaw.tripleProbability SharedGeometricAlteration.tripleMass
  change (∑ z : (OrbitSampling.MainGroup h × Ω) ×
      (Fin 3 → Box (L * (h * q)) 3 (samplingShift (L * (h * q)))),
    if triangleEvent a z.2 then
      sharedWeight (ofSpecialLinear h q L s hc hL hs w p c V hw hwsum hp hpsum hV).rho
        (ofSpecialLinear h q L s hc hL hs w p c V hw hwsum hp hpsum hV).mu z
    else 0) = _
  simp only [ofSpecialLinear, ofIndependentEnvironments, ofMixture,
    Finset.sum_filter, mul_ite, mul_one, mul_zero] at he ⊢
  convert he using 1
  all_goals congr 1

theorem ofSpecialLinear_tripleProbability_le_badDeterminant {Ω D : Type}
    [Fintype Ω] [Fintype D]
    (h q L s : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (hL : 0 < L) (hs : 0 < s)
    (w : Ω → ℝ) (p : D → ℝ) (c : D → Fin 3 → ZMod h)
    (V : Ω → Finset (Fin 3 → ZMod q))
    (hw : ∀ ω, 0 ≤ w ω) (hwsum : ∑ ω, w ω = 1)
    (hp : ∀ d, 0 ≤ p d) (hpsum : ∑ d, p d = 1)
    (hV : ∀ ω, (V ω).card = s) {τ : ℤ} (hτ : 0 ≤ τ) :
    (ofSpecialLinear h q L s hc hL hs w p c V hw hwsum hp hpsum hV).tripleProbability
      ((τ : ℝ) / (16 * ((L * (h * q) : ℕ) : ℝ) ^ 3)) ≤
    ∑ d : Fin 3 → D, productWeight p d *
      ∑ x ∈ (Finset.univ : Finset (Fin 3 → Box (L * (h * q)) 3
        (samplingShift (L * (h * q))))).filter (badDeterminantEvent τ),
        LiftingProbability.liftedMass
          (fun x i => residue h (x i)) (fun x i => residue q (x i))
          (OrbitSampling.orbitFinset (OrbitSampling.MainGroup h) (fun i => c (d i)))
          w V s (L ^ 9) x := by
  classical
  rw [ofSpecialLinear_tripleProbability_eq]
  apply Finset.sum_le_sum
  intro d _
  apply mul_le_mul_of_nonneg_left _ (productWeight_nonneg p hp d)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
    exact triangleEvent_implies_badDeterminantEvent
      (mul_pos hL (mul_pos (NeZero.pos h) (NeZero.pos q))) hτ x
      (Finset.mem_filter.mp hx).2
  · intro x _ _
    exact LiftingProbability.liftedMass_nonneg _ _ _ w V s (L ^ 9) hw x

end Problem355.IntegerPointLaw

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.MainDigitObstruction ===
section

namespace OAI


noncomputable section

namespace Problem355.MainDigitObstruction

open FiniteFieldLabels Parameters

public def extendDigits {k : ℕ} (d : Fin k → ℕ) (v : ℕ) : ℤ :=
  if hv : v < k then d ⟨v, hv⟩ else 0

lemma extendDigits_at {k : ℕ} (d : Fin k → ℕ) (v : Fin k) :
    extendDigits d v.val = (d v : ℤ) := by
  simp only [extendDigits, dif_pos v.isLt]

lemma sum_extendDigits {B k : ℕ} (d : Fin k → ℕ) :
    (∑ v ∈ Finset.range k, extendDigits d v * (B : ℤ) ^ v) =
      ((∑ v : Fin k, d v * B ^ v.val : ℕ) : ℤ) := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [extendDigits_at, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]

theorem finite_small_det_forces_repeated_labels
    {r : ℕ} [Fact r.Prime] (hr : 2 < r)
    (D : PrimeParameterData heilbronnK r)
    (h : ℕ) (hh : h = D.h)
    (labels : Fin 3 → Label r)
    (d : Fin 3 → Fin 3 → Fin heilbronnK → ℕ)
    (hd : ∀ i j v, d i j v ≤ r ^ 10)
    (hresidue : ∀ i j v, (d i j v : ZMod r) =
      MainResidueSystem.finiteResidue r i v (labels j))
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (G : Matrix.SpecialLinearGroup (Fin 3) (ZMod h))
    (hAC : A.map (Int.castRingHom (ZMod h)) =
      G.val * (Matrix.of (fun i j =>
        ((∑ v : Fin heilbronnK, d i j v * D.B ^ v.val : ℕ) : ZMod h)) :
          Matrix (Fin 3) (Fin 3) (ZMod h)))
    (hsmall : |A.det| ≤ (D.tau : ℤ)) :
    ∃ i j : Fin 3, i ≠ j ∧ labels i = labels j := by
  let ds : Fin 3 → Fin 3 → ℕ → ℤ := fun i j => extendDigits (d i j)
  refine MainResidueSystem.small_det_forces_repeated_labels r hr D.B
    (r ^ 10 : ℕ) (by have := D.base_ge_three; omega) (by positivity)
    (by exact_mod_cast D.base_lower_original) labels ds ?_ ?_ A h hh G ?_ ?_
  · intro i j v hv
    change |extendDigits (d i j) v| ≤ ((r ^ 10 : ℕ) : ℤ)
    rw [show extendDigits (d i j) v = (d i j ⟨v, hv⟩ : ℤ) by
      simp only [extendDigits, dif_pos hv]]
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast hd i j ⟨v, hv⟩
  · intro i j v hv
    change ((extendDigits (d i j) v : ℤ) : ZMod r) = _
    simpa only [extendDigits, dif_pos hv, Int.cast_natCast,
      MainResidueSystem.finiteResidue] using hresidue i j ⟨v, hv⟩
  · have hmatrix :
        Matrix.map (fun i j => ∑ v ∈ Finset.range heilbronnK,
          ds i j v * (D.B : ℤ) ^ v) (Int.castRingHom (ZMod h)) =
          Matrix.of (fun i j =>
            ((∑ v : Fin heilbronnK, d i j v * D.B ^ v.val : ℕ) : ZMod h)) := by
      ext i j
      change (((∑ v ∈ Finset.range heilbronnK,
        extendDigits (d i j) v * (D.B : ℤ) ^ v) : ℤ) : ZMod h) = _
      rw [sum_extendDigits]
      simp only [Int.cast_natCast, Matrix.of_apply]
    rw [hmatrix]
    exact hAC
  · simpa only [PrimeParameterData.tau, threshold, Int.natCast_div,
      Nat.cast_pow, Nat.cast_ofNat] using hsmall

end Problem355.MainDigitObstruction

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.MainOrbitObstruction ===
section

namespace OAI


noncomputable section

namespace Problem355.MainOrbitObstruction

open OrbitSampling

public def columnResidue (h : ℕ) (A : Matrix (Fin 3) (Fin 3) ℤ) :
    Fin 3 → Fin 3 → ZMod h := fun j i => (A i j : ZMod h)

lemma reduction_of_mem_orbit (h : ℕ) [NeZero h]
    (C : Fin 3 → Fin 3 → ZMod h) (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hA : columnResidue h A ∈ orbitFinset (MainGroup h) C) :
    ∃ G : MainGroup h, A.map (Int.castRingHom (ZMod h)) =
      G.val * Matrix.transpose C := by
  obtain ⟨G, hG⟩ := (mem_orbitFinset C _).mp hA
  refine ⟨G, ?_⟩
  change Matrix.transpose (columnResidue h A) = G.val * Matrix.transpose C
  rw [← hG, sl_action_transpose]

public def encodedColumns (h B : ℕ) (d : Fin 3 → Fin 3 → ℕ → ℤ) :
    Fin 3 → Fin 3 → ZMod h :=
  fun j i => ((∑ v ∈ Finset.range heilbronnK, d i j v * (B : ℤ) ^ v : ℤ) : ZMod h)

variable (p : ℕ) [Fact p.Prime]

theorem small_det_forces_repeated_labels_of_mem_orbit (hp : 2 < p)
    (B : ℕ) (L : ℤ) (hB : 2 ≤ B) (hL : 0 ≤ L)
    (hbase : 100 * (heilbronnK : ℤ) ^ 2 * L ^ 3 < B)
    (labels : Fin 3 → FiniteFieldLabels.Label p)
    (d : Fin 3 → Fin 3 → ℕ → ℤ)
    (hd : ∀ i j v, v < heilbronnK → |d i j v| ≤ L)
    (hresidue : ∀ i j v, v < heilbronnK →
      (Int.castRingHom (ZMod p)) (d i j v) =
        MainResidueSystem.prescribedResidue p i v (labels j))
    (h : ℕ) [NeZero h] (hh : h = B ^ heilbronnK)
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hA : columnResidue h A ∈ orbitFinset (MainGroup h) (encodedColumns h B d))
    (hsmall : |A.det| ≤ (B : ℤ) ^ (heilbronnK - 1) / 2) :
    ∃ i j : Fin 3, i ≠ j ∧ labels i = labels j := by
  obtain ⟨G, hG⟩ := reduction_of_mem_orbit h (encodedColumns h B d) A hA
  exact MainResidueSystem.small_det_forces_repeated_labels p hp B L hB hL hbase
    labels d hd hresidue A h hh G hG hsmall

theorem det_abs_gt_of_injective_labels (hp : 2 < p)
    (B : ℕ) (L : ℤ) (hB : 2 ≤ B) (hL : 0 ≤ L)
    (hbase : 100 * (heilbronnK : ℤ) ^ 2 * L ^ 3 < B)
    (labels : Fin 3 → FiniteFieldLabels.Label p) (hinj : Function.Injective labels)
    (d : Fin 3 → Fin 3 → ℕ → ℤ)
    (hd : ∀ i j v, v < heilbronnK → |d i j v| ≤ L)
    (hresidue : ∀ i j v, v < heilbronnK →
      (Int.castRingHom (ZMod p)) (d i j v) =
        MainResidueSystem.prescribedResidue p i v (labels j))
    (h : ℕ) [NeZero h] (hh : h = B ^ heilbronnK)
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hA : columnResidue h A ∈ orbitFinset (MainGroup h) (encodedColumns h B d)) :
    (B : ℤ) ^ (heilbronnK - 1) / 2 < |A.det| := by
  by_contra hn
  obtain ⟨i, j, hij, heq⟩ := small_det_forces_repeated_labels_of_mem_orbit p hp
    B L hB hL hbase labels d hd hresidue h hh A hA (le_of_not_gt hn)
  exact hij (hinj heq)

theorem lifted_small_event_eq_zero_of_injective_labels
    {X Ω Y : Type*} [DecidableEq X] [Fintype Ω]
    (hp : 2 < p) (B : ℕ) (L : ℤ) (hB : 2 ≤ B) (hL : 0 ≤ L)
    (hbase : 100 * (heilbronnK : ℤ) ^ 2 * L ^ 3 < B)
    (labels : Fin 3 → FiniteFieldLabels.Label p) (hinj : Function.Injective labels)
    (d : Fin 3 → Fin 3 → ℕ → ℤ)
    (hd : ∀ i j v, v < heilbronnK → |d i j v| ≤ L)
    (hresidue : ∀ i j v, v < heilbronnK →
      (Int.castRingHom (ZMod p)) (d i j v) =
        MainResidueSystem.prescribedResidue p i v (labels j))
    (h : ℕ) [NeZero h] (hh : h = B ^ heilbronnK)
    (A : X → Matrix (Fin 3) (Fin 3) ℤ) (g : X → Fin 3 → Y)
    (w : Ω → ℝ) (V : Ω → Finset Y) (s M : ℕ) (S : Finset X)
    (τ : ℤ) (hτ : τ ≤ (B : ℤ) ^ (heilbronnK - 1) / 2) :
    (∑ x ∈ S.filter (fun x => |(A x).det| ≤ τ),
      LiftingProbability.liftedMass (fun x => columnResidue h (A x)) g
        (orbitFinset (MainGroup h) (encodedColumns h B d)) w V s M x) = 0 := by
  apply LiftingProbability.lifted_small_event_eq_zero
  intro x _ hx
  exact hτ.trans_lt (det_abs_gt_of_injective_labels p hp B L hB hL hbase
    labels hinj d hd hresidue h hh (A x) hx)

end Problem355.MainOrbitObstruction

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.MainDigitOrbitObstruction ===
section

namespace OAI


noncomputable section


namespace Problem355.MainDigitOrbitObstruction

open Parameters FiniteFieldLabels MainDigitLaw OrbitSampling

open scoped Classical

variable {r : ℕ} [Fact r.Prime]
variable (D : PrimeParameterData heilbronnK r)

public def columns (h : ℕ) (labels : Fin 3 → Label r) (f : MainDigitLaw.Array r) :
    Fin 3 → Fin 3 → ZMod h :=
  fun j i => ((∑ v : Fin heilbronnK,
    (digit D (labels j) i v (f i j v)).val * D.B ^ v.val : ℕ) : ZMod h)

lemma columns_eq_matrix (labels : Fin 3 → Label r) (f : MainDigitLaw.Array r) :
    columns D (D.B ^ heilbronnK) labels f =
      Matrix.transpose (MainDigitLaw.matrix D labels f) := rfl

lemma columns_eq_latent (z : Fin 3 → MainDigitLaw.Latent r) :
    columns D (D.B ^ heilbronnK) (DigitColumnLaw.tripleEquiv z).1
      (DigitColumnLaw.tripleEquiv z).2 = (fun j => MainDigitLaw.column D (z j)) := rfl

theorem small_det_forces_repeated_labels (hr : 2 < r)
    (h : ℕ) [NeZero h] (hh : h = D.h)
    (labels : Fin 3 → Label r) (f : MainDigitLaw.Array r)
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hA : MainOrbitObstruction.columnResidue h A ∈
      orbitFinset (MainGroup h) (columns D h labels f))
    (hsmall : |A.det| ≤ (D.tau : ℤ)) :
    ∃ i j : Fin 3, i ≠ j ∧ labels i = labels j := by
  obtain ⟨G, hG⟩ := MainOrbitObstruction.reduction_of_mem_orbit h
    (columns D h labels f) A hA
  exact MainDigitObstruction.finite_small_det_forces_repeated_labels hr D h hh labels
    (fun i j v => (digit D (labels j) i v (f i j v)).val)
    (fun i j v => digit_le D (labels j) i v (f i j v))
    (fun i j v => digit_residue D (labels j) i v (f i j v)) A G hG hsmall

theorem det_abs_gt_of_injective_labels (hr : 2 < r)
    (h : ℕ) [NeZero h] (hh : h = D.h)
    (labels : Fin 3 → Label r) (hinj : Function.Injective labels)
    (f : MainDigitLaw.Array r) (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hA : MainOrbitObstruction.columnResidue h A ∈
      orbitFinset (MainGroup h) (columns D h labels f)) :
    (D.tau : ℤ) < |A.det| := by
  by_contra hn
  obtain ⟨i, j, hij, heq⟩ := small_det_forces_repeated_labels D hr h hh labels f A hA
    (le_of_not_gt hn)
  exact hij (hinj heq)

theorem lifted_small_event_eq_zero
    {X Ω Y : Type*} [DecidableEq X] [Fintype Ω]
    (hr : 2 < r) (h : ℕ) [NeZero h] (hh : h = D.h)
    (labels : Fin 3 → Label r) (hinj : Function.Injective labels)
    (f : MainDigitLaw.Array r)
    (A : X → Matrix (Fin 3) (Fin 3) ℤ) (g : X → Fin 3 → Y)
    (w : Ω → ℝ) (V : Ω → Finset Y) (s M : ℕ) (S : Finset X) :
    (∑ x ∈ S.filter (fun x => |(A x).det| ≤ (D.tau : ℤ)),
      LiftingProbability.liftedMass
        (fun x => MainOrbitObstruction.columnResidue h (A x)) g
        (orbitFinset (MainGroup h) (columns D h labels f)) w V s M x) = 0 := by
  apply LiftingProbability.lifted_small_event_eq_zero
  intro x _ hx
  exact det_abs_gt_of_injective_labels D hr h hh labels hinj f (A x) hx

theorem badDeterminant_mass_eq_zero {Ω : Type*} [Fintype Ω]
    (hr : 2 < r) (h : ℕ) [NeZero h] (hh : h = D.h)
    (labels : Fin 3 → Label r) (hinj : Function.Injective labels)
    (f : MainDigitLaw.Array r) (N q s M : ℕ)
    (w : Ω → ℝ) (V : Ω → Finset (Fin 3 → ZMod q)) :
    (∑ x ∈ (Finset.univ : Finset (Fin 3 → IntegerSampling.Box N 3
        (IntegerSampling.samplingShift N))).filter
          (IntegerPointLaw.badDeterminantEvent (D.tau : ℤ)),
      LiftingProbability.liftedMass
        (fun x i => IntegerSampling.residue h (x i))
        (fun x i => IntegerSampling.residue q (x i))
        (orbitFinset (MainGroup h) (columns D h labels f)) w V s M x) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro x hx
  have hsmall : |(integralMatrix x).det| ≤ (D.tau : ℤ) :=
    (Finset.mem_filter.mp hx).2.2.2.2
  have hnot : (fun i => IntegerSampling.residue h (x i)) ∉
      orbitFinset (MainGroup h) (columns D h labels f) := by
    intro hOrbit
    exact (not_lt_of_ge hsmall)
      (det_abs_gt_of_injective_labels D hr h hh labels hinj f (integralMatrix x) hOrbit)
  simp only [LiftingProbability.liftedMass, LiftingProbability.residueMass,
    LiftingProbability.mainMass, hnot, ite_false, zero_mul, zero_div]

end Problem355.MainDigitOrbitObstruction

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.OrbitRowLattice ===
section

namespace OAI


namespace Problem355.OrbitRowLattice

open Matrix

variable {R : Type*} [CommRing R]

theorem rowImage_mul_left_unit
    (P : Matrix.GeneralLinearGroup (Fin 3) R) (C : Matrix (Fin 3) (Fin 3) R) :
    RowLattice.rowImage ((P : Matrix _ _ _) * C) = RowLattice.rowImage C := by
  ext y
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v ᵥ* (P : Matrix _ _ _), ?_⟩
    change v ᵥ* (P.val * C) = y at hv
    change (v ᵥ* P.val) ᵥ* C = y
    rw [Matrix.vecMul_vecMul]
    exact hv
  · rintro ⟨v, hv⟩
    refine ⟨v ᵥ* ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 3) R) : Matrix _ _ _), ?_⟩
    change (v ᵥ* (P⁻¹).val) ᵥ* (P.val * C) = y
    calc
      (v ᵥ* (P⁻¹).val) ᵥ* (P.val * C) = v ᵥ* C := by
        rw [Matrix.vecMul_vecMul, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
      _ = y := hv

theorem rowImage_eq_of_mem_slOrbit
    {C A : Matrix (Fin 3) (Fin 3) R} (hA : A ∈ Section04Orbit.slOrbit C) :
    RowLattice.rowImage A = RowLattice.rowImage C := by
  obtain ⟨g, rfl⟩ := hA
  exact rowImage_mul_left_unit (Matrix.SpecialLinearGroup.toGL g) C

theorem row_mem_rowImage (C : Matrix (Fin 3) (Fin 3) R) (i : Fin 3) :
    C i ∈ RowLattice.rowImage C := by
  refine ⟨Pi.single i 1, ?_⟩
  ext j
  simp [Matrix.single_vecMul]

theorem row_mem_integerRowLattice_of_reduction_mem_slOrbit
    (h : ℕ) (C : Matrix (Fin 3) (Fin 3) (ZMod h))
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hA : A.map (Int.castRingHom (ZMod h)) ∈ Section04Orbit.slOrbit C) (i : Fin 3) :
    A i ∈ RowLattice.integerRowLattice h C := by
  change (fun j => (A i j : ZMod h)) ∈ RowLattice.rowImage C
  rw [← rowImage_eq_of_mem_slOrbit hA]
  exact row_mem_rowImage (A.map (Int.castRingHom (ZMod h))) i

theorem det_eq_of_mem_slOrbit
    {C A : Matrix (Fin 3) (Fin 3) R} (hA : A ∈ Section04Orbit.slOrbit C) :
    A.det = C.det := by
  obtain ⟨g, rfl⟩ := hA
  rw [Matrix.det_mul, g.property, one_mul]

theorem det_cast_eq_of_reduction_mem_slOrbit
    (h : ℕ) (C : Matrix (Fin 3) (Fin 3) (ZMod h))
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hA : A.map (Int.castRingHom (ZMod h)) ∈ Section04Orbit.slOrbit C) :
    (A.det : ZMod h) = C.det := by
  have hd := det_eq_of_mem_slOrbit hA
  change (Int.castRingHom (ZMod h)) A.det = C.det
  rw [RingHom.map_det]
  exact hd

theorem small_representative_unique {a b h T : ℤ}
    (hmod : a ≡ b [ZMOD h]) (ha : |a| ≤ T) (hb : |b| ≤ T) (hT : 2 * T < h) :
    a = b := by
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have hab : |b - a| < h := abs_lt.mpr ⟨by omega, by omega⟩
  have hd : h ∣ |b - a| := (dvd_abs h (b - a)).mpr (Int.modEq_iff_dvd.mp hmod)
  have hz : |b - a| = 0 := Int.eq_zero_of_dvd_of_nonneg_of_lt (abs_nonneg _) hab hd
  exact (sub_eq_zero.mp (abs_eq_zero.mp hz)).symm

theorem small_determinants_unique
    (h : ℕ) (C : Matrix (Fin 3) (Fin 3) (ZMod h))
    (A B : Matrix (Fin 3) (Fin 3) ℤ)
    (hA : A.map (Int.castRingHom (ZMod h)) ∈ Section04Orbit.slOrbit C)
    (hB : B.map (Int.castRingHom (ZMod h)) ∈ Section04Orbit.slOrbit C)
    {T : ℤ} (ha : |A.det| ≤ T) (hb : |B.det| ≤ T) (hT : 2 * T < h) :
    A.det = B.det := by
  apply small_representative_unique (h := (h : ℤ)) (T := T) _ ha hb hT
  apply (ZMod.intCast_eq_intCast_iff _ _ h).mp
  exact (det_cast_eq_of_reduction_mem_slOrbit h C A hA).trans
    (det_cast_eq_of_reduction_mem_slOrbit h C B hB).symm

end Problem355.OrbitRowLattice

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.ConditionalBadTripleBound ===
section

namespace OAI


noncomputable section

namespace Problem355.ConditionalBadTripleBound

open OrbitSampling IntegerSampling LiftingProbability

public def orbitTransposeEquiv (h : ℕ) (C : Fin 3 → Fin 3 → ZMod h) :
    MulAction.orbit (MainGroup h) C ≃ Section04Orbit.slOrbit (Matrix.transpose C) where
  toFun A := ⟨Matrix.transpose A.val, by
    obtain ⟨G, hG⟩ := A.property
    exact ⟨G, by rw [← hG, sl_action_transpose]⟩⟩
  invFun A := ⟨Matrix.transpose A.val, by
    obtain ⟨G, hG⟩ := A.property
    refine ⟨G, ?_⟩
    have ht := (sl_action_transpose h G C).trans hG
    exact funext fun i => funext fun j => congrFun (congrFun ht j) i⟩
  left_inv A := by apply Subtype.ext; exact Matrix.transpose_transpose _
  right_inv A := by apply Subtype.ext; exact Matrix.transpose_transpose _

theorem card_sampling_orbit (h : ℕ) [NeZero h]
    (C : Fin 3 → Fin 3 → ZMod h) :
    (orbitFinset (MainGroup h) C).card =
      Nat.card (Section04Orbit.slOrbit (Matrix.transpose C)) := by
  rw [card_orbitFinset]
  exact Nat.card_congr (orbitTransposeEquiv h C)

theorem sampling_orbit_lower_bound {p k : ℕ} [NeZero (p ^ k)]
    (hp : p.Prime) (hk : 0 < k)
    (C : Fin 3 → Fin 3 → ZMod (p ^ k))
    (d : PrimePowerData p k (Matrix.transpose C)) :
    (21 / 64 : ℝ) * ((p ^ k : ℕ) : ℝ) ^ 8 /
      (((p ^ d.b : ℕ) : ℝ) ^ 3 * ((p ^ d.e : ℕ) : ℝ) ^ 2) ≤
        ((orbitFinset (MainGroup (p ^ k)) C).card : ℝ) := by
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [card_sampling_orbit]
  exact d.orbit_lower_bound hp hk

theorem integral_det_residue (h q L : ℕ) [NeZero h]
    (shift : Fin 3 → ℤ) (C : Fin 3 → Fin 3 → ZMod h)
    (x : Fin 3 → Box (L * (h * q)) 3 shift)
    (hx : (fun i => residue h (x i)) ∈ orbitFinset (MainGroup h) C) :
    ((integralMatrix x).det : ZMod h) = (Matrix.transpose C).det := by
  obtain ⟨G, hG⟩ := integralMatrix_reduction_of_mem_orbit h q L shift C x hx
  apply OrbitRowLattice.det_cast_eq_of_reduction_mem_slOrbit h (Matrix.transpose C)
    (integralMatrix x)
  exact ⟨G, hG.symm⟩

theorem conditional_small_mass_le {Ω : Type*} [Fintype Ω]
    {p k : ℕ} [NeZero (p ^ k)] (hp : p.Prime) (hk : 0 < k)
    (q L s : ℕ) (hq : 0 < q) (hL : 0 < L) (hs : 0 < s)
    (shift : Fin 3 → ℤ) (C : Fin 3 → Fin 3 → ZMod (p ^ k))
    (d : PrimePowerData p k (Matrix.transpose C))
    (w : Ω → ℝ) (V : Ω → Finset (Fin 3 → ZMod q))
    (hw : ∀ ω, 0 ≤ w ω)
    (S : Finset (Fin 3 → Box (L * (p ^ k * q)) 3 shift))
    {τ : ℤ} (hwidth : 2 * τ < (p ^ k : ℕ))
    {K R : ℝ} (hK : 0 ≤ K)
    (hcount : ∀ t : ℤ, |t| ≤ τ →
      (∑ x ∈ (S.filter (fun x =>
        (fun i => residue (p ^ k) (x i)) ∈ orbitFinset (MainGroup (p ^ k)) C)).filter
          (fun x => (integralMatrix x).det = t),
        auxiliaryWeight q s w V (fun i => residue q (x i))) ≤
          K * R ^ 2 * ((L * (p ^ k * q) : ℕ) : ℝ) ^ 6 /
            (((p ^ d.b : ℕ) : ℝ) ^ 2 * ((p ^ d.e : ℕ) : ℝ) ^ 2)) :
    (∑ x ∈ S.filter (fun x => |(integralMatrix x).det| ≤ τ),
      liftedMass (fun x i => residue (p ^ k) (x i))
        (fun x i => residue q (x i)) (orbitFinset (MainGroup (p ^ k)) C)
        w V s (L ^ 9) x) ≤
      (K / (21 / 64)) * R ^ 2 * ((p ^ k : ℕ) : ℝ) * ((p ^ d.b : ℕ) : ℝ) /
        ((L * (p ^ k * q) : ℕ) : ℝ) ^ 3 := by
  classical
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  exact lifted_small_event_le (D := ((p ^ d.b : ℕ) : ℝ))
    (E := ((p ^ d.e : ℕ) : ℝ))
    (fun x i => residue (p ^ k) (x i)) (fun x i => residue q (x i))
    (fun x => (integralMatrix x).det)
    (orbitFinset (MainGroup (p ^ k)) C) (orbitFinset_nonempty C) w V
    s (p ^ k) q L hs (pow_pos hp.pos _) hq hL hw S hwidth
    (Matrix.transpose C).det
    (fun x _ hxo => integral_det_residue (p ^ k) q L shift C x hxo)
    (by exact_mod_cast pow_pos hp.pos d.b)
    (by exact_mod_cast pow_pos hp.pos d.e)
    (by norm_num) hK (sampling_orbit_lower_bound hp hk C d) hcount

end Problem355.ConditionalBadTripleBound

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.AveragedBadTripleBound ===
section

namespace OAI


noncomputable section

namespace Problem355.ConditionalBadTripleBound

open OrbitSampling IntegerSampling LiftingProbability DigitColumnLaw

public def smallMass {Ω : Type*} [Fintype Ω]
    (h q L s : ℕ) [NeZero h] (shift : Fin 3 → ℤ)
    (C : Fin 3 → Fin 3 → ZMod h)
    (w : Ω → ℝ) (V : Ω → Finset (Fin 3 → ZMod q))
    (S : Finset (Fin 3 → Box (L * (h * q)) 3 shift)) (τ : ℤ) : ℝ := by
  classical
  exact ∑ x ∈ S.filter (fun x => |(integralMatrix x).det| ≤ τ),
    liftedMass (fun x i => residue h (x i)) (fun x i => residue q (x i))
      (orbitFinset (MainGroup h) C) w V s (L ^ 9) x

theorem averaged_small_mass_le
    {Λ X Ω : Type*} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ]
    [Fintype X] [Fintype Ω]
    {p k : ℕ} [NeZero (p ^ k)] (hp : p.Prime) (hk : 0 < k)
    (q L s : ℕ) (hq : 0 < q) (hL : 0 < L) (hs : 0 < s)
    (shift : Fin 3 → ℤ)
    (c : Latent Λ X k → Fin 3 → ZMod (p ^ k))
    (d : (z : Fin 3 → Latent Λ X k) →
      PrimePowerData p k (Matrix.transpose (fun j => c (z j))))
    (w : Ω → ℝ) (V : Ω → Finset (Fin 3 → ZMod q))
    (hw : ∀ ω, 0 ≤ w ω)
    (S : Finset (Fin 3 → Box (L * (p ^ k * q)) 3 shift))
    {τ : ℤ} (hwidth : 2 * τ < (p ^ k : ℕ))
    {K R : ℝ} (hK : 0 ≤ K)
    (hmoment : ∀ labels : Fin 3 → Λ,
      (∑ f : Array X k, uniformWeight (Array X k) f *
        ((p ^ (d (tripleEquiv.symm (labels, f))).b : ℕ) : ℝ)) ≤ 2)
    (hseparate : ∀ z : Fin 3 → Latent Λ X k,
      (z 0).1 ≠ (z 1).1 → (z 0).1 ≠ (z 2).1 → (z 1).1 ≠ (z 2).1 →
      ∀ x ∈ S, (fun i => residue (p ^ k) (x i)) ∈
        orbitFinset (MainGroup (p ^ k)) (fun j => c (z j)) →
          τ < |(integralMatrix x).det|)
    (hcount : ∀ z : Fin 3 → Latent Λ X k, ∀ t : ℤ, |t| ≤ τ →
      (∑ x ∈ (S.filter (fun x => (fun i => residue (p ^ k) (x i)) ∈
        orbitFinset (MainGroup (p ^ k)) (fun j => c (z j)))).filter
          (fun x => (integralMatrix x).det = t),
        auxiliaryWeight q s w V (fun i => residue q (x i))) ≤
          K * R ^ 2 * ((L * (p ^ k * q) : ℕ) : ℝ) ^ 6 /
            (((p ^ (d z).b : ℕ) : ℝ) ^ 2 * ((p ^ (d z).e : ℕ) : ℝ) ^ 2)) :
    (∑ z : Fin 3 → Latent Λ X k,
      ConditionalSamples.productWeight (uniformWeight (Latent Λ X k)) z *
        smallMass (p ^ k) q L s shift (fun j => c (z j)) w V S τ) ≤
      6 * (K / (21 / 64)) * R ^ 2 * ((p ^ k : ℕ) : ℝ) /
        (((L * (p ^ k * q) : ℕ) : ℝ) ^ 3 * (Fintype.card Λ : ℝ)) := by
  classical
  let A : ℝ := (K / (21 / 64)) * R ^ 2 * ((p ^ k : ℕ) : ℝ) /
    ((L * (p ^ k * q) : ℕ) : ℝ) ^ 3
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have h := bad_triple_expectation_le
    (fun labels f => ((p ^ (d (tripleEquiv.symm (labels, f))).b : ℕ) : ℝ))
    (fun z => smallMass (p ^ k) q L s shift (fun j => c (z j)) w V S τ)
    A hA hmoment (by
      intro labels f
      have hb := conditional_small_mass_le hp hk q L s hq hL hs shift
        (fun j => c ((tripleEquiv.symm (labels, f)) j))
        (d (tripleEquiv.symm (labels, f))) w V hw S hwidth hK
        (hcount (tripleEquiv.symm (labels, f)))
      unfold smallMass
      convert hb using 1; dsimp [A]; ring)
    (by
      intro z h01 h02 h12
      unfold smallMass
      exact lifted_small_event_eq_zero
        (fun x i => residue (p ^ k) (x i)) (fun x i => residue q (x i))
        (fun x => (integralMatrix x).det)
        (orbitFinset (MainGroup (p ^ k)) (fun j => c (z j)))
        w V s (L ^ 9) S τ (hseparate z h01 h02 h12))
  convert h using 1; dsimp [A]; ring

end Problem355.ConditionalBadTripleBound

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.PointLawBadTripleBound ===
section

namespace OAI


noncomputable section

namespace Problem355.IntegerPointLaw

open IntegerSampling ConditionalSamples ParameterSampling
open ConditionalBadTripleBound DigitColumnLaw OrbitSampling LiftingProbability
open scoped Classical

public def projectedDistinctTriples (N : ℕ) :
    Finset (Fin 3 → Box N 3 (samplingShift N)) := by
  classical
  exact Finset.univ.filter fun x =>
    project (x 0) ≠ project (x 1) ∧ project (x 0) ≠ project (x 2) ∧
      project (x 1) ≠ project (x 2)

theorem badDeterminantEvent_filter (N : ℕ) (τ : ℤ) :
    Finset.univ.filter (badDeterminantEvent (N := N) τ) =
      (projectedDistinctTriples N).filter
        (fun x => |(OrbitSampling.integralMatrix x).det| ≤ τ) := by
  classical
  ext x
  simp only [projectedDistinctTriples, Finset.mem_filter, Finset.mem_univ,
    true_and, badDeterminantEvent, and_assoc]

theorem ofSpecialLinear_tripleProbability_le_smallMass {Ω D : Type}
    [Fintype Ω] [Fintype D]
    (h q L s : ℕ) [NeZero h] [NeZero q]
    (hc : h.Coprime q) (hL : 0 < L) (hs : 0 < s)
    (w : Ω → ℝ) (p : D → ℝ) (c : D → Fin 3 → ZMod h)
    (V : Ω → Finset (Fin 3 → ZMod q))
    (hw : ∀ ω, 0 ≤ w ω) (hwsum : ∑ ω, w ω = 1)
    (hp : ∀ d, 0 ≤ p d) (hpsum : ∑ d, p d = 1)
    (hV : ∀ ω, (V ω).card = s) {τ : ℤ} (hτ : 0 ≤ τ) :
    (ofSpecialLinear h q L s hc hL hs w p c V hw hwsum hp hpsum hV).tripleProbability
      ((τ : ℝ) / (16 * ((L * (h * q) : ℕ) : ℝ) ^ 3)) ≤
      ∑ z : Fin 3 → D, productWeight p z *
        smallMass h q L s (samplingShift (L * (h * q))) (fun j => c (z j))
          w V (projectedDistinctTriples (L * (h * q))) τ := by
  classical
  have hbound := ofSpecialLinear_tripleProbability_le_badDeterminant
    h q L s hc hL hs w p c V hw hwsum hp hpsum hV hτ
  simpa only [badDeterminantEvent_filter, smallMass] using hbound

theorem ofSpecialLinear_tripleProbability_le
    {Λ X Ω : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ]
    [Fintype X] [Nonempty X] [Fintype Ω]
    {p k : ℕ} [NeZero (p ^ k)] (hp : p.Prime) (hk : 0 < k)
    (q L s : ℕ) [NeZero q] (hc : (p ^ k).Coprime q) (hq : 0 < q) (hL : 0 < L) (hs : 0 < s)
    (c : Latent Λ X k → Fin 3 → ZMod (p ^ k))
    (d : (z : Fin 3 → Latent Λ X k) →
      PrimePowerData p k (Matrix.transpose (fun j => c (z j))))
    (w : Ω → ℝ) (V : Ω → Finset (Fin 3 → ZMod q))
    (hw : ∀ ω, 0 ≤ w ω) (hwsum : ∑ ω, w ω = 1)
    (hV : ∀ ω, (V ω).card = s)
    {τ : ℤ} (hτ : 0 ≤ τ) (hwidth : 2 * τ < (p ^ k : ℕ))
    {K R : ℝ} (hK : 0 ≤ K)
    (hmoment : ∀ labels : Fin 3 → Λ,
      (∑ f : Array X k, uniformWeight (Array X k) f *
        ((p ^ (d (tripleEquiv.symm (labels, f))).b : ℕ) : ℝ)) ≤ 2)
    (hseparate : ∀ z : Fin 3 → Latent Λ X k,
      (z 0).1 ≠ (z 1).1 → (z 0).1 ≠ (z 2).1 → (z 1).1 ≠ (z 2).1 →
      ∀ x ∈ projectedDistinctTriples (L * (p ^ k * q)), (fun i => residue (p ^ k) (x i)) ∈
        orbitFinset (MainGroup (p ^ k)) (fun j => c (z j)) →
          τ < |(integralMatrix x).det|)
    (hcount : ∀ z : Fin 3 → Latent Λ X k, ∀ t : ℤ, |t| ≤ τ →
      (∑ x ∈ ((projectedDistinctTriples (L * (p ^ k * q))).filter (fun x => (fun i => residue (p ^ k) (x i)) ∈
        orbitFinset (MainGroup (p ^ k)) (fun j => c (z j)))).filter
          (fun x => (integralMatrix x).det = t),
        auxiliaryWeight q s w V (fun i => residue q (x i))) ≤
          K * R ^ 2 * ((L * (p ^ k * q) : ℕ) : ℝ) ^ 6 /
            (((p ^ (d z).b : ℕ) : ℝ) ^ 2 * ((p ^ (d z).e : ℕ) : ℝ) ^ 2)) :
    (ofSpecialLinear (p ^ k) q L s hc hL hs w
      (uniformWeight (Latent Λ X k)) c V hw hwsum
      (uniformWeight_nonneg _) (sum_uniformWeight _) hV).tripleProbability
      ((τ : ℝ) / (16 * ((L * (p ^ k * q) : ℕ) : ℝ) ^ 3)) ≤
      6 * (K / (21 / 64)) * R ^ 2 * ((p ^ k : ℕ) : ℝ) /
        (((L * (p ^ k * q) : ℕ) : ℝ) ^ 3 * (Fintype.card Λ : ℝ)) := by
  classical
  apply le_trans (ofSpecialLinear_tripleProbability_le_smallMass
    (p ^ k) q L s hc hL hs w (uniformWeight (Latent Λ X k)) c V
    hw hwsum (uniformWeight_nonneg _) (sum_uniformWeight _) hV hτ)
  exact averaged_small_mass_le hp hk q L s hq hL hs
    (samplingShift (L * (p ^ k * q))) c d w V hw
    (projectedDistinctTriples (L * (p ^ k * q))) hwidth hK
    hmoment hseparate hcount

end Problem355.IntegerPointLaw

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.ActualPointLawTriples ===
section

namespace OAI


noncomputable section


namespace Problem355.ActualPointLaw

open Parameters FiniteFieldLabels DigitColumnLaw OrbitSampling IntegerSampling
open scoped BigOperators

variable {r : ℕ} [Fact r.Prime]

public def latentSmith (D : PrimeParameterData heilbronnK r)
    (z : Fin 3 → MainDigitLaw.Latent r) :
    PrimePowerData D.B heilbronnK
      (Matrix.transpose (fun j => MainDigitLaw.column D (z j))) :=
  MainDigitLaw.smith D (tripleEquiv z).1 (tripleEquiv z).2

theorem latentSmith_moment (D : PrimeParameterData heilbronnK r)
    (labels : Fin 3 → Label r) :
    (∑ f : MainDigitLaw.Array r,
      uniformWeight (MainDigitLaw.Array r) f *
        ((D.B ^ (latentSmith D (tripleEquiv.symm (labels, f))).b : ℕ) : ℝ)) ≤ 2 := by
  change (∑ f : MainDigitLaw.Array r,
    uniformWeight (MainDigitLaw.Array r) f *
      ((D.B ^ (MainDigitLaw.smith D labels f).b : ℕ) : ℝ)) ≤ 2
  simpa only [Nat.cast_pow] using
    MainDigitLaw.conditional_moment D labels

theorem two_lt_label_prime {r : ℕ} [Fact r.Prime]
    (D : PrimeParameterData heilbronnK r) : 2 < r := by
  have hk := D.two_le_k
  have hr := D.large_r
  have hk2 : 4 ≤ heilbronnK ^ 2 := by nlinarith
  omega

theorem latent_separation (D : PrimeParameterData heilbronnK r)
    [NeZero (D.B ^ heilbronnK)] (z : Fin 3 → MainDigitLaw.Latent r)
    (h01 : (z 0).1 ≠ (z 1).1) (h02 : (z 0).1 ≠ (z 2).1)
    (h12 : (z 1).1 ≠ (z 2).1)
    {N : ℕ} {shift : Fin 3 → ℤ} (x : Fin 3 → Box N 3 shift)
    (hx : (fun i => residue (D.B ^ heilbronnK) (x i)) ∈
      orbitFinset (MainGroup (D.B ^ heilbronnK)) (fun j => MainDigitLaw.column D (z j))) :
    (D.tau : ℤ) < |(integralMatrix x).det| := by
  have hinj : Function.Injective (fun i => (z i).1) := by
    have hz : (![ (z 0).1, (z 1).1, (z 2).1 ] : Fin 3 → Label r) =
        (fun i => (z i).1) := by
      funext i
      fin_cases i <;> rfl
    rw [← hz]
    exact DigitBadTripleAverage.injective_labels h01 h02 h12
  exact MainDigitOrbitObstruction.det_abs_gt_of_injective_labels D
    (two_lt_label_prime D) (D.B ^ heilbronnK) rfl (tripleEquiv z).1 hinj
    (tripleEquiv z).2 (integralMatrix x) hx

public def WeightedFiberBound (D : PrimeParameterData heilbronnK r)
    [Fact D.q.Prime] (A : AuxiliarySampling.Law D.q (D.h ^ 2)) (K : ℝ) : Prop := by
  classical
  letI : NeZero (D.B ^ heilbronnK) := ⟨pow_ne_zero _ D.base_prime.ne_zero⟩
  exact ∀ z : Fin 3 → MainDigitLaw.Latent r, ∀ t : ℤ, |t| ≤ (D.tau : ℤ) →
    (∑ x ∈ ((IntegerPointLaw.projectedDistinctTriples D.N).filter
      (fun x => (fun i => residue (D.B ^ heilbronnK) (x i)) ∈
        orbitFinset (MainGroup (D.B ^ heilbronnK))
          (fun j => MainDigitLaw.column D (z j)))).filter
      (fun x => (integralMatrix x).det = t),
      LiftingProbability.auxiliaryWeight D.q A.size A.weight A.sets
        (fun i => residue D.q (x i))) ≤
      K * (Real.log (2 * (D.N : ℝ))) ^ 2 * (D.N : ℝ) ^ 6 /
        (((D.B ^ (latentSmith D z).b : ℕ) : ℝ) ^ 2 *
          ((D.B ^ (latentSmith D z).e : ℕ) : ℝ) ^ 2)

theorem withAuxiliary_tripleProbability_le_of_count
    [Fintype (Label r)] (D : PrimeParameterData heilbronnK r)
    [Fact D.q.Prime] (A : AuxiliarySampling.Law D.q (D.h ^ 2))
    {K : ℝ} (hK : 0 ≤ K) (hcount : WeightedFiberBound D A K) :
    (withAuxiliary D A).tripleProbability
      (D.tau / (16 * (D.N : ℝ) ^ 3)) ≤
      ((128 / 7 : ℝ) * K) * (Real.log (2 * (D.N : ℝ))) ^ 2 * D.h /
        ((D.N : ℝ) ^ 3 * (r : ℝ) ^ 41) := by
  classical
  let : NeZero (D.B ^ heilbronnK) := ⟨pow_ne_zero _ D.base_prime.ne_zero⟩
  let : NeZero (r ^ 9) := ⟨pow_ne_zero _ D.r_pos.ne'⟩
  let : NeZero D.q := ⟨D.auxiliary_prime.ne_zero⟩
  have hN : D.liftMultiplicity * (D.B ^ heilbronnK * D.q) = D.N :=
    D.liftMultiplicity_mul_moduli
  have hwidth : 2 * (D.tau : ℤ) < (D.B ^ heilbronnK : ℕ) := by
    exact_mod_cast D.twice_tau_lt_h
  have hcard : Fintype.card (Label r) = r ^ 41 := by
    rw [← Nat.card_eq_fintype_card, FiniteFieldLabels.card_label]
    rfl
  have hb := IntegerPointLaw.ofSpecialLinear_tripleProbability_le
    (R := Real.log (2 * (D.N : ℝ)))
    D.base_prime heilbronnK_pos D.q D.liftMultiplicity A.size
    D.coprime D.auxiliary_prime.pos D.liftMultiplicity_pos A.size_pos
    (MainDigitLaw.column D) (latentSmith D) A.weight A.sets
    A.weight_nonneg A.weight_sum A.sets_card
    (show (0 : ℤ) ≤ D.tau by positivity) hwidth hK
    (latentSmith_moment D)
    (fun z h01 h02 h12 x _ hx => latent_separation D z h01 h02 h12 x hx)
    (by
      unfold WeightedFiberBound at hcount
      rw [hN]
      exact hcount)
  have hcardreal : (Fintype.card (Label r) : ℝ) = (r : ℝ) ^ 41 := by
    rw [hcard, Nat.cast_pow]
  rw [hN, hcardreal, Int.cast_natCast] at hb
  change (withAuxiliary D A).tripleProbability
    (D.tau / (16 * (D.N : ℝ) ^ 3)) ≤
    6 * (K / (21 / 64)) * (Real.log (2 * (D.N : ℝ))) ^ 2 * D.h /
      ((D.N : ℝ) ^ 3 * (r : ℝ) ^ 41) at hb
  convert hb using 1; ring

theorem tripleProbability_le_of_count
    (D : PrimeParameterData heilbronnK r) {K : ℝ} (hK : 0 ≤ K)
    (hcount : ∀ A : @AuxiliarySampling.Law D.q (D.h ^ 2) ⟨D.auxiliary_prime⟩,
      @WeightedFiberBound r _ D ⟨D.auxiliary_prime⟩ A K) :
    (pointLaw D).tripleProbability (D.tau / (16 * (D.N : ℝ) ^ 3)) ≤
      ((128 / 7 : ℝ) * K) * (Real.log (2 * (D.N : ℝ))) ^ 2 * D.h /
        ((D.N : ℝ) ^ 3 * (r : ℝ) ^ 41) := by
  let : Fintype (Label r) := Fintype.ofFinite (Label r)
  let : Fact D.q.Prime := ⟨D.auxiliary_prime⟩
  unfold pointLaw
  exact withAuxiliary_tripleProbability_le_of_count D _ hK (hcount _)

end Problem355.ActualPointLaw

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.IntegralPlaneLattice ===
section

namespace OAI


noncomputable section

namespace Problem355.IntegralPlaneLattice

open Module Matrix

public abbrev Ambient := EuclideanSpace ℝ (Fin 3)

public def stdBasis : Basis (Fin 3) ℝ Ambient := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

public def standardLattice : Submodule ℤ Ambient := Submodule.span ℤ (Set.range stdBasis)

public instance : DiscreteTopology standardLattice := by
  unfold standardLattice
  infer_instance

public def castVec (x : Fin 3 → ℤ) : Ambient := WithLp.toLp 2 (fun i => (x i : ℝ))

@[simp] lemma castVec_apply (x : Fin 3 → ℤ) (i : Fin 3) : castVec x i = (x i : ℝ) := rfl

lemma stdBasis_repr (v : Ambient) (i : Fin 3) : stdBasis.repr v i = v i := rfl

lemma mem_standardLattice (v : Ambient) :
    v ∈ standardLattice ↔ ∀ i, ∃ z : ℤ, (z : ℝ) = v i := by
  change v ∈ Submodule.span ℤ (Set.range stdBasis) ↔ _
  rw [stdBasis.mem_span_iff_repr_mem ℤ v]
  simp [stdBasis_repr]

lemma castVec_mem (x : Fin 3 → ℤ) : castVec x ∈ standardLattice :=
  (mem_standardLattice _).mpr (fun i => ⟨x i, rfl⟩)

public def realDot (x : Fin 3 → ℤ) : Ambient →ₗ[ℝ] ℝ where
  toFun v := ∑ i, (x i : ℝ) * v i
  map_add' v w := by simp [Finset.sum_add_distrib, mul_add]
  map_smul' t v := by simp [Finset.mul_sum, mul_left_comm]

@[simp] lemma realDot_apply (x : Fin 3 → ℤ) (v : Ambient) :
    realDot x v = ∑ i, (x i : ℝ) * v i := rfl

@[simp] lemma realDot_castVec (x z : Fin 3 → ℤ) :
    realDot x (castVec z) = (x ⬝ᵥ z : ℤ) := by
  simp [realDot, castVec, dotProduct]

public def plane (x : Fin 3 → ℤ) : Submodule ℝ Ambient := (realDot x).ker

public def lattice (x : Fin 3 → ℤ) : Submodule ℤ (plane x) :=
  standardLattice.comap ((plane x).subtype.restrictScalars ℤ)

public instance lattice_discrete (x : Fin 3 → ℤ) : DiscreteTopology (lattice x) := by
  let : DiscreteTopology (standardLattice : Set Ambient) :=
    inferInstanceAs (DiscreteTopology standardLattice)
  exact DiscreteTopology.preimage_of_continuous_injective (standardLattice : Set Ambient)
    (LinearMap.continuous_of_finiteDimensional (plane x).subtype) (Submodule.injective_subtype _)

lemma realDot_stdBasis (x : Fin 3 → ℤ) (i : Fin 3) : realDot x (stdBasis i) = (x i : ℝ) := by
  simp [realDot, stdBasis, EuclideanSpace.basisFun_apply]

public def projection (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1) : Ambient →ₗ[ℝ] plane x :=
  (LinearMap.id - (realDot x).smulRight (castVec z)).codRestrict (plane x) (by
    intro v
    change realDot x (v - realDot x v • castVec z) = 0
    rw [map_sub, map_smul, realDot_castVec, hz]
    simp)

lemma projection_apply (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1) (v : Ambient) :
    (projection x z hz v : Ambient) = v - realDot x v • castVec z := rfl

lemma projection_on_plane (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1) (v : plane x) :
    projection x z hz v = v := by
  apply Subtype.ext
  change (v : Ambient) - realDot x v • castVec z = v
  have hv : realDot x v = 0 := v.property
  simp [hv]

lemma projection_basis_mem (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1) (i : Fin 3) :
    projection x z hz (stdBasis i) ∈ lattice x := by
  change stdBasis i - realDot x (stdBasis i) • castVec z ∈ standardLattice
  rw [realDot_stdBasis]
  apply standardLattice.sub_mem
  · exact Submodule.subset_span ⟨i, rfl⟩
  · rw [Int.cast_smul_eq_zsmul ℝ]
    exact standardLattice.smul_mem _ (castVec_mem z)

lemma lattice_spans (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1) :
    Submodule.span ℝ (lattice x : Set (plane x)) = ⊤ := by
  apply top_unique
  intro v hv
  rw [← projection_on_plane x z hz v, ← stdBasis.sum_repr (v : Ambient), map_sum]
  apply Submodule.sum_mem
  intro i hi
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (projection_basis_mem x z hz i))

lemma isZLattice (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1) : IsZLattice ℝ (lattice x) :=
  ⟨lattice_spans x z hz⟩

lemma plane_finrank (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1) :
    finrank ℝ (plane x) = 2 := by
  have hn : realDot x ≠ 0 := by
    intro h
    have he := LinearMap.congr_fun h (castVec z)
    change realDot x (castVec z) = 0 at he
    rw [realDot_castVec, hz] at he
    norm_num at he
  have h := Module.Dual.finrank_ker_add_one_of_ne_zero hn
  change finrank ℝ (plane x) + 1 = finrank ℝ Ambient at h
  norm_num [Ambient] at h
  omega

lemma lattice_finrank (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1) :
    finrank ℤ (lattice x) = 2 := by
  let := isZLattice x z hz
  rw [ZLattice.rank ℝ (lattice x), plane_finrank x z hz]

public def basis (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1) : Basis (Fin 2) ℤ (lattice x) := by
  letI := isZLattice x z hz
  exact (Module.finBasis ℤ (lattice x)).reindex (finCongr (lattice_finrank x z hz))

public def integerDot (x : Fin 3 → ℤ) : (Fin 3 → ℤ) →ₗ[ℤ] ℤ where
  toFun v := x ⬝ᵥ v
  map_add' v w := by simp [dotProduct, mul_add, Finset.sum_add_distrib]
  map_smul' t v := by simp [dotProduct, Finset.mul_sum, mul_left_comm]

public def integerPlane (x : Fin 3 → ℤ) : Submodule ℤ (Fin 3 → ℤ) := (integerDot x).ker

public def kernelMap (x : Fin 3 → ℤ) : integerPlane x →ₗ[ℤ] lattice x where
  toFun v := ⟨⟨castVec v, by
    change realDot x (castVec v) = 0
    rw [realDot_castVec]
    have hv : x ⬝ᵥ (v : Fin 3 → ℤ) = 0 := v.property
    exact_mod_cast hv⟩, castVec_mem v⟩
  map_add' v w := by
    apply Subtype.ext
    apply Subtype.ext
    ext i
    simp [castVec]
  map_smul' t v := by
    apply Subtype.ext
    apply Subtype.ext
    ext i
    simp [castVec]

lemma kernelMap_injective (x : Fin 3 → ℤ) : Function.Injective (kernelMap x) := by
  intro u v h
  apply Subtype.ext
  funext i
  have he := congrArg (fun w : lattice x => ((w : plane x) : Ambient) i) h
  change (u.val i : ℝ) = (v.val i : ℝ) at he
  exact_mod_cast he

lemma kernelMap_surjective (x : Fin 3 → ℤ) : Function.Surjective (kernelMap x) := by
  intro y
  have hy : ((y : plane x) : Ambient) ∈ standardLattice := y.property
  choose z hz using (mem_standardLattice _).mp hy
  have he : castVec z = ((y : plane x) : Ambient) := by
    ext i
    exact hz i
  have hzker : z ∈ integerPlane x := by
    have hyker : realDot x ((y : plane x) : Ambient) = 0 := (y : plane x).property
    rw [← he, realDot_castVec] at hyker
    change x ⬝ᵥ z = 0
    exact_mod_cast hyker
  refine ⟨⟨z, hzker⟩, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact he

public def kernelEquiv (x : Fin 3 → ℤ) : integerPlane x ≃ₗ[ℤ] lattice x :=
  LinearEquiv.ofBijective (kernelMap x) ⟨kernelMap_injective x, kernelMap_surjective x⟩

public def integerBasis (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1) :
    Basis (Fin 2) ℤ (integerPlane x) := (basis x z hz).map (kernelEquiv x).symm

public def castLinear : (Fin 3 → ℤ) →ₗ[ℤ] Ambient where
  toFun := castVec
  map_add' v w := by ext i; simp [castVec]
  map_smul' t v := by ext i; simp [castVec]

public def realLattice (L : Submodule ℤ (Fin 3 → ℤ)) : Submodule ℤ Ambient := L.map castLinear

lemma realLattice_le_standard (L : Submodule ℤ (Fin 3 → ℤ)) :
    realLattice L ≤ standardLattice := by
  rintro y ⟨v, hv, rfl⟩
  exact castVec_mem v

public instance realLattice_discrete (L : Submodule ℤ (Fin 3 → ℤ)) :
    DiscreteTopology (realLattice L) := by
  exact DiscreteTopology.of_subset (inferInstanceAs (DiscreteTopology standardLattice))
    (realLattice_le_standard L)

public def latticeIn (x : Fin 3 → ℤ) (L : Submodule ℤ (Fin 3 → ℤ)) :
    Submodule ℤ (plane x) := (realLattice L).comap ((plane x).subtype.restrictScalars ℤ)

public instance latticeIn_discrete (x : Fin 3 → ℤ) (L : Submodule ℤ (Fin 3 → ℤ)) :
    DiscreteTopology (latticeIn x L) := by
  let : DiscreteTopology (realLattice L : Set Ambient) :=
    inferInstanceAs (DiscreteTopology (realLattice L))
  exact DiscreteTopology.preimage_of_continuous_injective (realLattice L : Set Ambient)
    (LinearMap.continuous_of_finiteDimensional (plane x).subtype) (Submodule.injective_subtype _)

lemma latticeIn_spans (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1)
    (L : Submodule ℤ (Fin 3 → ℤ)) (E : ℤ) (hE : E ≠ 0)
    (hL : ∀ v : Fin 3 → ℤ, E • v ∈ L) :
    Submodule.span ℝ (latticeIn x L : Set (plane x)) = ⊤ := by
  apply top_unique
  rw [← lattice_spans x z hz]
  apply Submodule.span_le.mpr
  intro v hv
  obtain ⟨u, hu⟩ := kernelMap_surjective x ⟨v, hv⟩
  have hm : E • v ∈ latticeIn x L := by
    change (E • (v : Ambient)) ∈ realLattice L
    refine ⟨E • u.val, hL u.val, ?_⟩
    rw [map_smul]
    have he := congrArg (fun w : lattice x => ((w : plane x) : Ambient)) hu
    change castVec u.val = (v : Ambient) at he
    exact congrArg (fun a : Ambient => E • a) he
  have hs : (E : ℝ) • v ∈ Submodule.span ℝ (latticeIn x L : Set (plane x)) := by
    rw [Int.cast_smul_eq_zsmul ℝ]
    exact Submodule.subset_span hm
  exact (Submodule.smul_mem_iff _ (by exact_mod_cast hE : (E : ℝ) ≠ 0)).mp hs

lemma latticeIn_isZLattice (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1)
    (L : Submodule ℤ (Fin 3 → ℤ)) (E : ℤ) (hE : E ≠ 0)
    (hL : ∀ v : Fin 3 → ℤ, E • v ∈ L) : IsZLattice ℝ (latticeIn x L) :=
  ⟨latticeIn_spans x z hz L E hE hL⟩

lemma latticeIn_finrank (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1)
    (L : Submodule ℤ (Fin 3 → ℤ)) (E : ℤ) (hE : E ≠ 0)
    (hL : ∀ v : Fin 3 → ℤ, E • v ∈ L) : finrank ℤ (latticeIn x L) = 2 := by
  let := latticeIn_isZLattice x z hz L E hE hL
  rw [ZLattice.rank ℝ (latticeIn x L), plane_finrank x z hz]

public def basisIn (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1)
    (L : Submodule ℤ (Fin 3 → ℤ)) (E : ℤ) (hE : E ≠ 0)
    (hL : ∀ v : Fin 3 → ℤ, E • v ∈ L) : Basis (Fin 2) ℤ (latticeIn x L) := by
  letI := latticeIn_isZLattice x z hz L E hE hL
  exact (Module.finBasis ℤ (latticeIn x L)).reindex
    (finCongr (latticeIn_finrank x z hz L E hE hL))

public def integerPlaneIn (x : Fin 3 → ℤ) (L : Submodule ℤ (Fin 3 → ℤ)) :
    Submodule ℤ (Fin 3 → ℤ) := L ⊓ integerPlane x

public def kernelMapIn (x : Fin 3 → ℤ) (L : Submodule ℤ (Fin 3 → ℤ)) :
    integerPlaneIn x L →ₗ[ℤ] latticeIn x L where
  toFun v := ⟨⟨castVec v, by
    change realDot x (castVec v) = 0
    rw [realDot_castVec]
    have hv : x ⬝ᵥ (v : Fin 3 → ℤ) = 0 := v.property.2
    exact_mod_cast hv⟩, ⟨v.val, v.property.1, rfl⟩⟩
  map_add' v w := by
    apply Subtype.ext
    apply Subtype.ext
    ext i
    simp [castVec]
  map_smul' t v := by
    apply Subtype.ext
    apply Subtype.ext
    ext i
    simp [castVec]

lemma kernelMapIn_injective (x : Fin 3 → ℤ) (L : Submodule ℤ (Fin 3 → ℤ)) :
    Function.Injective (kernelMapIn x L) := by
  intro u v h
  apply Subtype.ext
  funext i
  have he := congrArg (fun w : latticeIn x L => ((w : plane x) : Ambient) i) h
  change (u.val i : ℝ) = (v.val i : ℝ) at he
  exact_mod_cast he

lemma kernelMapIn_surjective (x : Fin 3 → ℤ) (L : Submodule ℤ (Fin 3 → ℤ)) :
    Function.Surjective (kernelMapIn x L) := by
  intro y
  obtain ⟨v, hv, he⟩ := y.property
  have hvker : v ∈ integerPlane x := by
    have hyker : realDot x ((y : plane x) : Ambient) = 0 := (y : plane x).property
    change castVec v = ((y : plane x) : Ambient) at he
    rw [← he, realDot_castVec] at hyker
    change x ⬝ᵥ v = 0
    exact_mod_cast hyker
  refine ⟨⟨v, hv, hvker⟩, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact he

public def kernelEquivIn (x : Fin 3 → ℤ) (L : Submodule ℤ (Fin 3 → ℤ)) :
    integerPlaneIn x L ≃ₗ[ℤ] latticeIn x L :=
  LinearEquiv.ofBijective (kernelMapIn x L)
    ⟨kernelMapIn_injective x L, kernelMapIn_surjective x L⟩

public def integerBasisIn (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1)
    (L : Submodule ℤ (Fin 3 → ℤ)) (E : ℤ) (hE : E ≠ 0)
    (hL : ∀ v : Fin 3 → ℤ, E • v ∈ L) :
    Basis (Fin 2) ℤ (integerPlaneIn x L) :=
  (basisIn x z hz L E hE hL).map (kernelEquivIn x L).symm

lemma cast_integerBasisIn (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1)
    (L : Submodule ℤ (Fin 3 → ℤ)) (E : ℤ) (hE : E ≠ 0)
    (hL : ∀ v : Fin 3 → ℤ, E • v ∈ L) (i : Fin 2) :
    castVec (integerBasisIn x z hz L E hE hL i : Fin 3 → ℤ) =
      ((basisIn x z hz L E hE hL i : plane x) : Ambient) := by
  exact congrArg (fun w : latticeIn x L => ((w : plane x) : Ambient))
    ((kernelEquivIn x L).apply_symm_apply (basisIn x z hz L E hE hL i))

end Problem355.IntegralPlaneLattice

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.PlaneRowTransport ===
section

namespace OAI


noncomputable section

namespace Problem355.PlaneRowTransport

open Matrix IntegralPlaneLattice

public abbrev IntMatrix := Matrix (Fin 3) (Fin 3) ℤ

public abbrev PlaneMatrices (x : Fin 3 → ℤ) := {A : IntMatrix // A *ᵥ x = 0}

public def rows (x : Fin 3 → ℤ) (A : PlaneMatrices x) (i : Fin 3) : lattice x :=
  ⟨⟨castVec (A.val i), by
    change realDot x (castVec (A.val i)) = 0
    rw [realDot_castVec]
    have hi : A.val i ⬝ᵥ x = 0 := congrFun A.property i
    rw [dotProduct_comm] at hi
    exact_mod_cast hi⟩, castVec_mem _⟩

@[simp] theorem rows_coordinate (x : Fin 3 → ℤ) (A : PlaneMatrices x)
    (i j : Fin 3) : (((rows x A i : lattice x) : plane x) : Ambient) j =
      (A.val i j : ℝ) := rfl

theorem rows_injective (x : Fin 3 → ℤ) : Function.Injective (rows x) := by
  intro A B h
  apply Subtype.ext
  ext i j
  have hc := congrArg (fun f : Fin 3 → lattice x =>
    (((f i : lattice x) : plane x) : Ambient) j) h
  change (A.val i j : ℝ) = (B.val i j : ℝ) at hc
  exact_mod_cast hc

theorem linearIndependent_of_minor_ne_zero (u v : Ambient) (s t : Fin 3)
    (hminor : u s * v t - u t * v s ≠ 0) :
    LinearIndependent ℝ ![u, v] := by
  rw [linearIndependent_fin2]
  constructor
  · intro hv
    have hv' : v = 0 := hv
    apply hminor
    simp [hv']
  · intro a ha
    have ha' : a • v = u := ha
    have hs := congrArg (fun w : Ambient => w s) ha'
    have ht := congrArg (fun w : Ambient => w t) ha'
    change a * v s = u s at hs
    change a * v t = u t at ht
    apply hminor
    rw [← hs, ← ht]
    ring

theorem rows_pair_linearIndependent_of_minor
    (x : Fin 3 → ℤ) (A : PlaneMatrices x) (i j s t : Fin 3)
    (hminor : A.val i s * A.val j t - A.val i t * A.val j s ≠ 0) :
    LinearIndependent ℝ ![(rows x A i : plane x), (rows x A j : plane x)] := by
  have hm : castVec (A.val i) s * castVec (A.val j) t -
      castVec (A.val i) t * castVec (A.val j) s ≠ 0 := by
    simp only [castVec_apply]
    exact_mod_cast hminor
  apply LinearIndependent.of_comp (plane x).subtype
  convert linearIndependent_of_minor_ne_zero (castVec (A.val i))
    (castVec (A.val j)) s t hm using 1
  ext a
  fin_cases a <;> rfl

theorem rows_span_eq_top_of_minor
    (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1)
    (A : PlaneMatrices x) (i j s t : Fin 3)
    (hminor : A.val i s * A.val j t - A.val i t * A.val j s ≠ 0) :
    Submodule.span ℝ (Set.range (fun a => (rows x A a : plane x))) = ⊤ := by
  have hlin := rows_pair_linearIndependent_of_minor x A i j s t hminor
  have hspan := hlin.span_eq_top_of_card_eq_finrank
    (by simpa using (plane_finrank x z hz).symm)
  apply top_unique
  rw [← hspan]
  apply Submodule.span_mono
  rintro v ⟨a, rfl⟩
  fin_cases a
  · exact ⟨i, rfl⟩
  · exact ⟨j, rfl⟩

@[simp] theorem norm_rows (x : Fin 3 → ℤ) (A : PlaneMatrices x) (i : Fin 3) :
    ‖rows x A i‖ = ‖castVec (A.val i)‖ := rfl

theorem norm_rows_le_of_coordinate_bounds
    (x : Fin 3 → ℤ) (A : PlaneMatrices x) (i : Fin 3)
    {R : ℝ} (hR : 0 ≤ R) (hA : ∀ j, |(A.val i j : ℝ)| ≤ R) :
    ‖rows x A i‖ ≤ Real.sqrt 3 * R := by
  rw [norm_rows]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hR)).mp
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rw [EuclideanSpace.norm_sq_eq]
  calc
    ∑ j, ‖(castVec (A.val i)).ofLp j‖ ^ 2 ≤ ∑ _j : Fin 3, R ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      apply (sq_le_sq₀ (norm_nonneg _) hR).mpr
      simpa only [Real.norm_eq_abs, castVec, WithLp.ofLp_toLp] using hA j
    _ = 3 * R ^ 2 := by simp

theorem card_rows_image (x : Fin 3 → ℤ) (S : Finset (PlaneMatrices x)) :
    (S.image (rows x)).card = S.card := by
  classical
  exact Finset.card_image_of_injective S (rows_injective x)

public def projectedColumn (A : IntMatrix) (j : Fin 3) : ℝ × ℝ :=
  ((A 0 j : ℝ) / (A 2 j : ℝ), (A 1 j : ℝ) / (A 2 j : ℝ))

theorem exists_minor_of_projected_columns_ne
    (A : IntMatrix) (s t : Fin 3)
    (hs : A 2 s ≠ 0) (ht : A 2 t ≠ 0)
    (hne : projectedColumn A s ≠ projectedColumn A t) :
    ∃ i : Fin 3, i ≠ 2 ∧ A i s * A 2 t - A i t * A 2 s ≠ 0 := by
  by_contra h
  push Not at h
  have h₀ := sub_eq_zero.mp (h 0 (by decide))
  have h₁ := sub_eq_zero.mp (h 1 (by decide))
  have hsR : (A 2 s : ℝ) ≠ 0 := by exact_mod_cast hs
  have htR : (A 2 t : ℝ) ≠ 0 := by exact_mod_cast ht
  apply hne
  apply Prod.ext
  · apply (div_eq_div_iff hsR htR).mpr
    exact_mod_cast h₀
  · apply (div_eq_div_iff hsR htR).mpr
    exact_mod_cast h₁

theorem rows_span_eq_top_of_projected_columns_ne
    (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1)
    (A : PlaneMatrices x) (s t : Fin 3)
    (hs : A.val 2 s ≠ 0) (ht : A.val 2 t ≠ 0)
    (hne : projectedColumn A.val s ≠ projectedColumn A.val t) :
    Submodule.span ℝ (Set.range (fun a => (rows x A a : plane x))) = ⊤ := by
  obtain ⟨i, _, hi⟩ := exists_minor_of_projected_columns_ne A.val s t hs ht hne
  exact rows_span_eq_top_of_minor x z hz A i 2 s t hi

theorem norm_rows_le_four_mul
    (x : Fin 3 → ℤ) (A : PlaneMatrices x) (i : Fin 3)
    {N : ℝ} (hN : 0 ≤ N) (hA : ∀ j, |(A.val i j : ℝ)| ≤ 2 * N) :
    ‖rows x A i‖ ≤ 4 * N := by
  have hrow := norm_rows_le_of_coordinate_bounds x A i (by positivity) hA
  have hsqrt : Real.sqrt 3 ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  have hm := mul_le_mul_of_nonneg_right hsqrt (show 0 ≤ 2 * N by positivity)
  exact hrow.trans (by nlinarith)

public abbrev MatricesIn (x : Fin 3 → ℤ) (Γ : Submodule ℤ (plane x)) :=
  {A : PlaneMatrices x // ∀ i, (rows x A i : plane x) ∈ Γ}

public def rowsIn (x : Fin 3 → ℤ) (Γ : Submodule ℤ (plane x))
    (A : MatricesIn x Γ) (i : Fin 3) : Γ :=
  ⟨(rows x A.val i : plane x), A.property i⟩

@[simp] theorem rowsIn_coe (x : Fin 3 → ℤ) (Γ : Submodule ℤ (plane x))
    (A : MatricesIn x Γ) (i : Fin 3) :
    (rowsIn x Γ A i : plane x) = (rows x A.val i : plane x) := rfl

theorem rowsIn_injective (x : Fin 3 → ℤ) (Γ : Submodule ℤ (plane x)) :
    Function.Injective (rowsIn x Γ) := by
  intro A B h
  apply Subtype.ext
  apply rows_injective x
  funext i
  apply Subtype.ext
  exact congrArg (fun f : Fin 3 → Γ => (f i : plane x)) h

theorem card_rowsIn_image (x : Fin 3 → ℤ) (Γ : Submodule ℤ (plane x))
    (S : Finset (MatricesIn x Γ)) :
    (S.image (rowsIn x Γ)).card = S.card := by
  classical
  exact Finset.card_image_of_injective S (rowsIn_injective x Γ)

end Problem355.PlaneRowTransport

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.IntegerMatrixEvents ===
section

namespace OAI


noncomputable section

namespace Problem355.IntegerMatrixEvents
open scoped Classical

open Finset Matrix
open IntegerSampling OrbitSampling

public abbrev IntMatrix := Matrix (Fin 3) (Fin 3) ℤ

theorem integralMatrix_injective {N : ℕ} {shift : Fin 3 → ℤ} :
    Function.Injective (@integralMatrix N shift) := by
  intro x y h
  funext j i
  apply Subtype.ext
  exact congrFun (congrFun h i) j

public def InBox (N : ℕ) (shift : Fin 3 → ℤ) (A : IntMatrix) : Prop :=
  ∀ i j, shift i ≤ A i j ∧ A i j < shift i + N

public def integralMatrixEquiv (N : ℕ) (shift : Fin 3 → ℤ) :
    (Fin 3 → Box N 3 shift) ≃ {A : IntMatrix // InBox N shift A} where
  toFun x := ⟨integralMatrix x, fun i j => (x j i).property⟩
  invFun A := fun j i => ⟨A.val i j, A.property i j⟩
  left_inv _ := rfl
  right_inv _ := rfl

public def matrices (N : ℕ) (shift : Fin 3 → ℤ) : Finset IntMatrix := by
  classical
  exact Finset.univ.image (@integralMatrix N shift)

@[simp] theorem mem_matrices {N : ℕ} {shift : Fin 3 → ℤ} {A : IntMatrix} :
    A ∈ matrices N shift ↔ InBox N shift A := by
  classical
  constructor
  · intro h
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h
    exact fun i j => (x j i).property
  · intro h
    exact Finset.mem_image.mpr
      ⟨(integralMatrixEquiv N shift).symm ⟨A, h⟩, Finset.mem_univ _, rfl⟩

@[simp] theorem integralMatrix_residue {N : ℕ} {shift : Fin 3 → ℤ}
    (m : ℕ) (x : Fin 3 → Box N 3 shift) :
    (integralMatrix x).map (Int.cast : ℤ → ZMod m) =
      Matrix.transpose (fun j => residue m (x j)) := rfl

@[simp] theorem integralMatrix_project {N : ℕ}
    (x : Fin 3 → Box N 3 (samplingShift N)) (j : Fin 3) :
    Homogeneous.project (Homogeneous.integerColumn (integralMatrix x) j) =
      IntegerSampling.project (x j) := rfl

theorem sum_image_integralMatrix {N : ℕ} {shift : Fin 3 → ℤ}
    (S : Finset (Fin 3 → Box N 3 shift)) (W : IntMatrix → ℝ) :
    (∑ x ∈ S, W (integralMatrix x)) =
      ∑ A ∈ S.image integralMatrix, W A := by
  classical
  rw [Finset.sum_image]
  exact fun x _ y _ h => integralMatrix_injective h

theorem image_matrix_event {N : ℕ} {shift : Fin 3 → ℤ}
    (P : IntMatrix → Prop) :
    ((Finset.univ : Finset (Fin 3 → Box N 3 shift)).filter
      (fun x => P (integralMatrix x))).image integralMatrix =
      (matrices N shift).filter P := by
  classical
  ext A
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    matrices]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, rfl⟩, hx⟩
  · rintro ⟨⟨x, rfl⟩, hx⟩
    exact ⟨x, hx, rfl⟩

theorem sum_matrix_event {N : ℕ} {shift : Fin 3 → ℤ}
    (P : IntMatrix → Prop) (W : IntMatrix → ℝ) :
    (∑ x ∈ (Finset.univ : Finset (Fin 3 → Box N 3 shift)).filter
      (fun x => P (integralMatrix x)), W (integralMatrix x)) =
      ∑ A ∈ (matrices N shift).filter P, W A := by
  classical
  rw [sum_image_integralMatrix, image_matrix_event]

public def matrixWeight {Ω : Type*} [Fintype Ω] (q s : ℕ)
    (w : Ω → ℝ) (V : Ω → Finset (Fin 3 → ZMod q)) (A : IntMatrix) : ℝ :=
  LiftingProbability.auxiliaryWeight q s w V
    (fun j i => (A i j : ZMod q))

@[simp] theorem matrixWeight_integralMatrix {Ω : Type*} [Fintype Ω]
    {N : ℕ} {shift : Fin 3 → ℤ} (q s : ℕ)
    (w : Ω → ℝ) (V : Ω → Finset (Fin 3 → ZMod q))
    (x : Fin 3 → Box N 3 shift) :
    matrixWeight q s w V (integralMatrix x) =
      LiftingProbability.auxiliaryWeight q s w V
        (fun j => residue q (x j)) := rfl

theorem sum_auxiliaryWeight_event {Ω : Type*} [Fintype Ω]
    {N : ℕ} {shift : Fin 3 → ℤ} (q s : ℕ)
    (w : Ω → ℝ) (V : Ω → Finset (Fin 3 → ZMod q))
    (P : IntMatrix → Prop) :
    (∑ x ∈ (Finset.univ : Finset (Fin 3 → Box N 3 shift)).filter
      (fun x => P (integralMatrix x)),
      LiftingProbability.auxiliaryWeight q s w V (fun j => residue q (x j))) =
      ∑ A ∈ (matrices N shift).filter P, matrixWeight q s w V A := by
  exact sum_matrix_event P (matrixWeight q s w V)

theorem sampling_coord_bounds {N : ℕ} {A : IntMatrix}
    (hA : A ∈ matrices N (samplingShift N)) (i j : Fin 3) :
    0 ≤ A i j ∧ A i j < 2 * (N : ℤ) := by
  have h := (mem_matrices.mp hA) i j
  have hN : (0 : ℤ) ≤ N := Nat.cast_nonneg N
  fin_cases i <;> norm_num [samplingShift] at h ⊢ <;> omega

theorem sampling_coord_abs_le {N : ℕ} {A : IntMatrix}
    (hA : A ∈ matrices N (samplingShift N)) (i j : Fin 3) :
    |(A i j : ℝ)| ≤ 2 * (N : ℝ) := by
  obtain ⟨hzero, hupper⟩ := sampling_coord_bounds hA i j
  have h : |A i j| ≤ 2 * (N : ℤ) := by
    rw [abs_of_nonneg hzero]
    exact hupper.le
  exact_mod_cast h

theorem sampling_height_pos {N : ℕ} (hN : 0 < N) {A : IntMatrix}
    (hA : A ∈ matrices N (samplingShift N)) (j : Fin 3) : 0 < A 2 j := by
  have h := (mem_matrices.mp hA) 2 j
  have hNz : (0 : ℤ) < N := by exact_mod_cast hN
  exact hNz.trans_le h.1

end Problem355.IntegerMatrixEvents

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.IntegerMatrixFibers ===
section

namespace OAI


noncomputable section
namespace Problem355.IntegerMatrixEvents
open Finset Matrix IntegerSampling OrbitSampling
open scoped Classical

public def fixedDetProperty (h : ℕ) [NeZero h]
    (C : Fin 3 → Fin 3 → ZMod h) (t : ℤ) (A : IntMatrix) : Prop :=
  Homogeneous.projectedDistinct (Homogeneous.integerColumn A 0)
      (Homogeneous.integerColumn A 1) (Homogeneous.integerColumn A 2) ∧
    (fun j i => (A i j : ZMod h)) ∈ orbitFinset (MainGroup h) C ∧ A.det = t

public def fixedDetEvent (N h : ℕ) [NeZero h]
    (C : Fin 3 → Fin 3 → ZMod h) (t : ℤ) : Finset IntMatrix :=
  (matrices N (samplingShift N)).filter (fixedDetProperty h C t)

theorem sum_fixedDet_event {Ω : Type*} [Fintype Ω]
    (N h q s : ℕ) [NeZero h]
    (C : Fin 3 → Fin 3 → ZMod h) (t : ℤ)
    (w : Ω → ℝ) (V : Ω → Finset (Fin 3 → ZMod q)) :
    (∑ x ∈ (Finset.univ : Finset (Fin 3 → Box N 3 (samplingShift N))).filter
      (fun x => fixedDetProperty h C t (integralMatrix x)),
      LiftingProbability.auxiliaryWeight q s w V (fun j => residue q (x j))) =
      ∑ A ∈ fixedDetEvent N h C t, matrixWeight q s w V A := by
  exact sum_auxiliaryWeight_event q s w V (fixedDetProperty h C t)
theorem fixedDetProperty_integralMatrix {N h : ℕ} [NeZero h]
    (C : Fin 3 → Fin 3 → ZMod h) (t : ℤ)
    (x : Fin 3 → Box N 3 (samplingShift N)) :
    fixedDetProperty h C t (integralMatrix x) ↔
      Homogeneous.projectedDistinct (Homogeneous.integerColumn (integralMatrix x) 0)
        (Homogeneous.integerColumn (integralMatrix x) 1)
        (Homogeneous.integerColumn (integralMatrix x) 2) ∧
      (fun j => residue h (x j)) ∈ orbitFinset (MainGroup h) C ∧
      (integralMatrix x).det = t := by
  rfl

theorem fixedDetProperty_reduction {h : ℕ} [NeZero h]
    {C : Fin 3 → Fin 3 → ZMod h} {t : ℤ} {A : IntMatrix}
    (hA : fixedDetProperty h C t A) :
    A.map (Int.castRingHom (ZMod h)) ∈ Section04Orbit.slOrbit (Matrix.transpose C) := by
  obtain ⟨G, hG⟩ := (mem_orbitFinset C _).mp hA.2.1
  refine ⟨G, ?_⟩
  change G.val * Matrix.transpose C = A.map (Int.castRingHom (ZMod h))
  rw [← sl_action_transpose]
  exact congrArg Matrix.transpose hG

theorem fixedDetEvent_rows {N h : ℕ} [NeZero h]
    {C : Fin 3 → Fin 3 → ZMod h} {t : ℤ} {A : IntMatrix}
    (hA : A ∈ fixedDetEvent N h C t) (i : Fin 3) :
    A i ∈ RowLattice.integerRowLattice h (Matrix.transpose C) := by
  exact OrbitRowLattice.row_mem_integerRowLattice_of_reduction_mem_slOrbit
    h (Matrix.transpose C) A (fixedDetProperty_reduction (Finset.mem_filter.mp hA).2) i

theorem fixedDetEvent_det {N h : ℕ} [NeZero h]
    {C : Fin 3 → Fin 3 → ZMod h} {t : ℤ} {A : IntMatrix}
    (hA : A ∈ fixedDetEvent N h C t) : A.det = t :=
  (Finset.mem_filter.mp hA).2.2.2

theorem fixedDetEvent_coord {N h : ℕ} [NeZero h]
    {C : Fin 3 → Fin 3 → ZMod h} {t : ℤ} {A : IntMatrix}
    (hA : A ∈ fixedDetEvent N h C t) (i j : Fin 3) :
    |(A i j : ℝ)| ≤ 2 * (N : ℝ) :=
  sampling_coord_abs_le (Finset.mem_filter.mp hA).1 i j

theorem fixedDetEvent_height {N h : ℕ} [NeZero h] (hN : 0 < N)
    {C : Fin 3 → Fin 3 → ZMod h} {t : ℤ} {A : IntMatrix}
    (hA : A ∈ fixedDetEvent N h C t) (j : Fin 3) : A 2 j ≠ 0 :=
  (sampling_height_pos hN (Finset.mem_filter.mp hA).1 j).ne'

theorem fixedDetEvent_projections {N h : ℕ} [NeZero h]
    {C : Fin 3 → Fin 3 → ZMod h} {t : ℤ} {A : IntMatrix}
    (hA : A ∈ fixedDetEvent N h C t) (i j : Fin 3) (hij : i ≠ j) :
    Homogeneous.project (Homogeneous.integerColumn A i) ≠
      Homogeneous.project (Homogeneous.integerColumn A j) := by
  obtain ⟨h01, h02, h12⟩ := (Finset.mem_filter.mp hA).2.1
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact h01
  · exact h02
  · exact h01.symm
  · exact False.elim (hij rfl)
  · exact h12
  · exact h02.symm
  · exact h12.symm
  · exact False.elim (hij rfl)

theorem sum_fixedDet_nested_event {Ω : Type*} [Fintype Ω]
    (N h q s : ℕ) [NeZero h]
    (C : Fin 3 → Fin 3 → ZMod h) (t : ℤ)
    (w : Ω → ℝ) (V : Ω → Finset (Fin 3 → ZMod q)) :
    (∑ x ∈ (((Finset.univ : Finset (Fin 3 → Box N 3 (samplingShift N))).filter
      (fun x => project (x 0) ≠ project (x 1) ∧
        project (x 0) ≠ project (x 2) ∧ project (x 1) ≠ project (x 2))).filter
      (fun x => (fun j => residue h (x j)) ∈ orbitFinset (MainGroup h) C)).filter
      (fun x => (integralMatrix x).det = t),
      LiftingProbability.auxiliaryWeight q s w V (fun j => residue q (x j))) =
      ∑ A ∈ fixedDetEvent N h C t, matrixWeight q s w V A := by
  rw [← sum_fixedDet_event N h q s C t w V]
  apply Finset.sum_congr
  · ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      fixedDetProperty_integralMatrix, Homogeneous.projectedDistinct,
      integralMatrix_project]
    tauto
  · intro x hx
    rfl

end Problem355.IntegerMatrixEvents

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.AuxiliarySupport ===
section

namespace OAI


namespace Problem355.AuxiliarySet

open scoped BigOperators

theorem exists_outcome_of_inclusion_sum_pos
    {Θ : Type*} (T : Finset Θ) (μ : Θ → ℝ) (P : Θ → Prop)
    [DecidablePred P] (hpositive : 0 < ∑ θ ∈ T, if P θ then μ θ else 0) :
    ∃ θ ∈ T, P θ := by
  classical
  by_contra hnone
  push Not at hnone
  have hzero : (∑ θ ∈ T, if P θ then μ θ else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro θ hθ
    simp [hnone θ hθ]
  rw [hzero] at hpositive
  exact lt_irrefl 0 hpositive

theorem matrix_support_of_inclusion_sum_pos
    {q H w : ℕ} [Fact q.Prime] (hH : 1 ≤ H) (hHq : H < q)
    {S : Finset (Fin 3 → ZMod q)}
    (hS : AuxiliaryCap.IsCap (S : Set (Fin 3 → ZMod q)))
    (hbox : ∀ v ∈ S, (v 0).val < w)
    {Θ : Type*} (T : Finset Θ) (μ : Θ → ℝ)
    (a : Θ → Fin 3 → ZMod q)
    (G : Θ → ((Fin 3 → ZMod q) ≃ₗ[ZMod q] (Fin 3 → ZMod q)))
    (ha : ∀ θ ∈ T, ∀ n : ℕ, 1 ≤ n → n ≤ 3 * H →
      (n : ZMod q) * a θ 0 ∉ Auxiliary.integerWindow q (3 * H * w))
    (A : Matrix (Fin 3) (Fin 3) (ZMod q))
    [DecidablePred (fun θ => ∀ j, (fun i => A i j) ∈ transformed S (a θ) (G θ))]
    (hpositive : 0 < ∑ θ ∈ T,
      if ∀ j, (fun i => A i j) ∈ transformed S (a θ) (G θ) then μ θ else 0) :
    (∀ j, (fun i => A i j) ≠ 0) ∧
      (AffineIndependent (ZMod q) (fun j => fun i => A i j) ∨
        ∃ j k, j ≠ k ∧ (fun i => A i j) = (fun i => A i k)) ∧
      (AffineIndependent (ZMod q) (fun j => fun i => A i j) →
        ∀ x : Fin 3 → ℤ, (∀ i, |x i| ≤ (H : ℤ)) → x ≠ 0 →
          A.mulVec (fun i => (x i : ZMod q)) ≠ 0) := by
  classical
  obtain ⟨θ, hθ, hcols⟩ := exists_outcome_of_inclusion_sum_pos T μ _ hpositive
  have hcap := isCap_transformed hS (a θ) (G θ)
  have hzero := zero_not_mem_of_allowed hH hbox (a θ) (ha θ hθ) (G θ)
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    exact hzero (hj ▸ hcols j)
  · by_cases hinj : Function.Injective (fun j => fun i => A i j)
    · exact Or.inl (affineIndependent_of_mem_cap hcap hcols hinj)
    · right
      simp only [Function.Injective] at hinj
      push Not at hinj
      obtain ⟨j, k, heq, hne⟩ := hinj
      exact ⟨j, k, hne, heq⟩
  · intro hAI x hx hne hrel
    have hsum := short_relation_excluded hS hbox (a θ) (ha θ hθ) (G θ)
      hcols hAI.injective hx hHq hne
    apply hsum
    funext i
    have hi := congrFun hrel i
    simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using hi

end Problem355.AuxiliarySet

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.PrimitiveNormal ===
section

namespace OAI


namespace Problem355.PrimitiveNormal

open Matrix
open scoped Matrix

public abbrev Vector := Fin 3 → ℤ

public def coordGcd (v : Vector) : ℕ :=
  Int.gcd (Int.gcd (v 0) (v 1) : ℤ) (v 2)

public def IsPrimitive (v : Vector) : Prop := coordGcd v = 1

lemma coordGcd_eq_zero_iff (v : Vector) : coordGcd v = 0 ↔ v = 0 := by
  rw [coordGcd, Int.gcd_eq_zero_iff]
  constructor
  · rintro ⟨h01, h2⟩
    have h01' : Int.gcd (v 0) (v 1) = 0 := by exact_mod_cast h01
    obtain ⟨h0, h1⟩ := Int.gcd_eq_zero_iff.mp h01'
    ext i
    fin_cases i <;> simp_all
  · intro h
    subst v
    simp

lemma coordGcd_dvd (v : Vector) (i : Fin 3) : (coordGcd v : ℤ) ∣ v i := by
  have h01 := Int.gcd_dvd_left (Int.gcd (v 0) (v 1) : ℤ) (v 2)
  have h2 := Int.gcd_dvd_right (Int.gcd (v 0) (v 1) : ℤ) (v 2)
  fin_cases i
  · exact dvd_trans h01 (Int.gcd_dvd_left _ _)
  · exact dvd_trans h01 (Int.gcd_dvd_right _ _)
  · exact h2

lemma exists_dot_eq_coordGcd (v : Vector) :
    ∃ z : Vector, v ⬝ᵥ z = (coordGcd v : ℤ) := by
  let d : ℤ := Int.gcd (v 0) (v 1)
  refine ⟨![Int.gcdA (v 0) (v 1) * Int.gcdA d (v 2),
    Int.gcdB (v 0) (v 1) * Int.gcdA d (v 2), Int.gcdB d (v 2)], ?_⟩
  have h01 := Int.gcd_eq_gcd_ab (v 0) (v 1)
  have h2 := Int.gcd_eq_gcd_ab d (v 2)
  simp only [vec3_dotProduct]
  dsimp only [Matrix.cons_val]
  change _ = (Int.gcd d (v 2) : ℤ)
  rw [h2]
  change _ = (Int.gcd (v 0) (v 1) : ℤ) * _ + _
  rw [h01]
  ring

lemma isPrimitive_iff_exists_dot_eq_one (v : Vector) :
    IsPrimitive v ↔ ∃ z : Vector, v ⬝ᵥ z = 1 := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := exists_dot_eq_coordGcd v
    change coordGcd v = 1 at h
    exact ⟨z, by simpa [h] using hz⟩
  · rintro ⟨z, hz⟩
    have hd : (coordGcd v : ℤ) ∣ v ⬝ᵥ z := by
      rw [vec3_dotProduct]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_left (coordGcd_dvd v 0) _)
        (dvd_mul_of_dvd_left (coordGcd_dvd v 1) _))
        (dvd_mul_of_dvd_left (coordGcd_dvd v 2) _)
    rw [hz] at hd
    have hd' : coordGcd v ∣ 1 := by exact_mod_cast hd
    exact Nat.dvd_one.mp hd'

lemma IsPrimitive.ne_zero {v : Vector} (h : IsPrimitive v) : v ≠ 0 := by
  intro hv
  have hg := (coordGcd_eq_zero_iff v).mpr hv
  unfold IsPrimitive at h
  omega

theorem exists_primitive_factor (v : Vector) (hv : v ≠ 0) :
    ∃ g : ℤ, 0 < g ∧ ∃ w : Vector, IsPrimitive w ∧ v = g • w := by
  let g : ℤ := coordGcd v
  have hg : 0 < g := by
    have : coordGcd v ≠ 0 := by simpa [coordGcd_eq_zero_iff] using hv
    change (0 : ℤ) < (coordGcd v : ℤ)
    exact_mod_cast Nat.pos_of_ne_zero this
  let w : Vector := fun i => v i / g
  have hscale : v = g • w := by
    ext i
    exact (Int.mul_ediv_cancel' (coordGcd_dvd v i)).symm
  obtain ⟨z, hz⟩ := exists_dot_eq_coordGcd v
  have hw : w ⬝ᵥ z = 1 := by
    apply mul_left_cancel₀ (ne_of_gt hg)
    calc
      g * (w ⬝ᵥ z) = (g • w) ⬝ᵥ z := by rw [smul_dotProduct, smul_eq_mul]
      _ = v ⬝ᵥ z := by rw [← hscale]
      _ = g := hz
      _ = g * 1 := by ring
  exact ⟨g, hg, w, (isPrimitive_iff_exists_dot_eq_one w).mpr ⟨z, hw⟩, hscale⟩

lemma coordinate_abs_le_of_factor {v w : Vector} {g : ℤ}
    (hg : 0 < g) (hscale : v = g • w) (i : Fin 3) : |w i| ≤ |v i| := by
  have hg1 : 1 ≤ g := hg
  rw [hscale, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hg]
  nlinarith [abs_nonneg (w i)]

theorem exists_primitive_normal (u v : Vector) (huv : u ⨯₃ v ≠ 0) :
    ∃ w : Vector, IsPrimitive w ∧ w ≠ 0 ∧ u ⬝ᵥ w = 0 ∧ v ⬝ᵥ w = 0 ∧
      (∀ z : Vector, Matrix.det ![u, v, z] = 0 ↔ z ⬝ᵥ w = 0) ∧
      (∀ i : Fin 3, |w i| ≤ |(u ⨯₃ v) i|) := by
  obtain ⟨g, hg, w, hw, hscale⟩ := exists_primitive_factor (u ⨯₃ v) huv
  have hdot (z : Vector) : z ⬝ᵥ u ⨯₃ v = 0 ↔ z ⬝ᵥ w = 0 := by
    rw [hscale, dotProduct_smul, smul_eq_mul, mul_eq_zero]
    simp [ne_of_gt hg]
  refine ⟨w, hw, hw.ne_zero, (hdot u).mp (dot_self_cross u v),
    (hdot v).mp (dot_cross_self u v), ?_, ?_⟩
  · intro z
    rw [← triple_product_eq_det, ← triple_product_permutation z u v]
    exact hdot z
  · exact coordinate_abs_le_of_factor hg hscale

public def rowNormals (A : Matrix (Fin 3) (Fin 3) ℤ) : Fin 3 → Vector :=
  ![A 1 ⨯₃ A 2, A 2 ⨯₃ A 0, A 0 ⨯₃ A 1]

lemma mulVec_rowNormals (A : Matrix (Fin 3) (Fin 3) ℤ) (i j : Fin 3) :
    (A *ᵥ rowNormals A i) j = if j = i then A.det else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [rowNormals, mulVec, vecHead, vecTail, cross_apply, det_fin_three] <;> ring

lemma exists_rowNormal_ne_zero (A : Matrix (Fin 3) (Fin 3) ℤ)
    (h : (fun j => A j 0) ⨯₃ (fun j => A j 1) ≠ 0) :
    ∃ i : Fin 3, rowNormals A i ≠ 0 := by
  by_contra hn
  push Not at hn
  apply h
  ext i
  fin_cases i
  · simpa [rowNormals, cross_apply, mul_comm] using congrFun (hn 0) 2
  · simpa [rowNormals, cross_apply, mul_comm] using congrFun (hn 1) 2
  · simpa [rowNormals, cross_apply, mul_comm] using congrFun (hn 2) 2

lemma coefficients_zero_of_cross_ne_zero (u v : Vector) (h : u ⨯₃ v ≠ 0)
    (a b : ℤ) (hab : a • u + b • v = 0) : a = 0 ∧ b = 0 := by
  have ha : a • (u ⨯₃ v) = 0 := by
    calc
      a • (u ⨯₃ v) = (a • u + b • v) ⨯₃ v := by
        ext i
        fin_cases i <;> simp [cross_apply, Pi.smul_apply] <;> ring
      _ = 0 := by rw [hab]; simp
  have hb : b • (u ⨯₃ v) = 0 := by
    calc
      b • (u ⨯₃ v) = u ⨯₃ (a • u + b • v) := by
        ext i
        fin_cases i <;> simp [cross_apply, Pi.smul_apply] <;> ring
      _ = 0 := by rw [hab]; simp
  exact ⟨(smul_eq_zero.mp ha).resolve_right h, (smul_eq_zero.mp hb).resolve_right h⟩

lemma kernel_coordinates_ne_zero (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hpair : ∀ i j : Fin 3, i ≠ j → Aᵀ i ⨯₃ Aᵀ j ≠ 0)
    (w : Vector) (hw : w ≠ 0) (hk : A *ᵥ w = 0) :
    ∀ i : Fin 3, w i ≠ 0 := by
  have hrow (j : Fin 3) : A j 0 * w 0 + A j 1 * w 1 + A j 2 * w 2 = 0 := by
    simpa only [mulVec, vec3_dotProduct, Pi.zero_apply] using congrFun hk j
  intro i hi
  fin_cases i
  · change w 0 = 0 at hi
    have hrel : w 1 • Aᵀ 1 + w 2 • Aᵀ 2 = 0 := by
      ext j
      simpa [hi, mul_comm] using hrow j
    obtain ⟨h1, h2⟩ := coefficients_zero_of_cross_ne_zero _ _ (hpair 1 2 (by decide)) _ _ hrel
    apply hw
    ext j
    fin_cases j <;> simp [hi, h1, h2]
  · change w 1 = 0 at hi
    have hrel : w 0 • Aᵀ 0 + w 2 • Aᵀ 2 = 0 := by
      ext j
      simpa [hi, mul_comm] using hrow j
    obtain ⟨h0, h2⟩ := coefficients_zero_of_cross_ne_zero _ _ (hpair 0 2 (by decide)) _ _ hrel
    apply hw
    ext j
    fin_cases j <;> simp [hi, h0, h2]
  · change w 2 = 0 at hi
    have hrel : w 0 • Aᵀ 0 + w 1 • Aᵀ 1 = 0 := by
      ext j
      simpa [hi, mul_comm] using hrow j
    obtain ⟨h0, h1⟩ := coefficients_zero_of_cross_ne_zero _ _ (hpair 0 1 (by decide)) _ _ hrel
    apply hw
    ext j
    fin_cases j <;> simp [hi, h0, h1]

lemma abs_minor_le (a b c d X : ℤ) (hX : 0 ≤ X)
    (ha : |a| ≤ X) (hb : |b| ≤ X) (hc : |c| ≤ X) (hd : |d| ≤ X) :
    |a * b - c * d| ≤ 2 * X ^ 2 := by
  calc
    |a * b - c * d| ≤ |a * b| + |c * d| := by simpa using abs_sub_le (a * b) 0 (c * d)
    _ = |a| * |b| + |c| * |d| := by rw [abs_mul, abs_mul]
    _ ≤ X * X + X * X := add_le_add
      (mul_le_mul ha hb (abs_nonneg _) hX)
      (mul_le_mul hc hd (abs_nonneg _) hX)
    _ = 2 * X ^ 2 := by ring

lemma cross_coordinate_bound (u v : Vector) (X : ℤ) (hX : 0 ≤ X)
    (hu : ∀ i, |u i| ≤ X) (hv : ∀ i, |v i| ≤ X) (i : Fin 3) :
    |(u ⨯₃ v) i| ≤ 2 * X ^ 2 := by
  fin_cases i <;> simp only [cross_apply] <;>
    apply abs_minor_le _ _ _ _ X hX <;> first | apply hu | apply hv

theorem exists_primitive_right_null (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hdet : A.det = 0)
    (hpair : ∀ i j : Fin 3, i ≠ j → Aᵀ i ⨯₃ Aᵀ j ≠ 0)
    (X : ℤ) (hX : 0 ≤ X) (hbound : ∀ i j, |A i j| ≤ X) :
    ∃ w : Vector, IsPrimitive w ∧ A *ᵥ w = 0 ∧
      (∀ i, w i ≠ 0) ∧ (∀ i, |w i| ≤ 2 * X ^ 2) := by
  obtain ⟨i, hi⟩ := exists_rowNormal_ne_zero A (hpair 0 1 (by decide))
  obtain ⟨g, hg, w, hw, hscale⟩ := exists_primitive_factor (rowNormals A i) hi
  have hk : A *ᵥ w = 0 := by
    ext j
    have hj : A j ⬝ᵥ rowNormals A i = 0 := by
      simpa [hdet, mulVec] using mulVec_rowNormals A i j
    rw [hscale, dotProduct_smul, smul_eq_mul] at hj
    exact (mul_eq_zero.mp hj).resolve_left (ne_of_gt hg)
  refine ⟨w, hw, hk, kernel_coordinates_ne_zero A hpair w hw.ne_zero hk, ?_⟩
  intro j
  apply le_trans (coordinate_abs_le_of_factor hg hscale j)
  fin_cases i <;> simp only [rowNormals] <;>
    apply cross_coordinate_bound _ _ X hX <;> apply hbound

theorem primitive_eq_or_eq_neg_of_cross_eq_zero (u v : Vector)
    (hu : IsPrimitive u) (hv : IsPrimitive v) (hcross : u ⨯₃ v = 0) :
    v = u ∨ v = -u := by
  obtain ⟨z, hz⟩ := (isPrimitive_iff_exists_dot_eq_one u).mp hu
  have hz' : z ⬝ᵥ u = 1 := by rwa [dotProduct_comm]
  have hrel : v = (z ⬝ᵥ v) • u := by
    have h := cross_cross_eq_smul_sub_smul' z u v
    rw [hcross] at h
    have h' : (z ⬝ᵥ v) • u = v := by
      simpa [hz, hz', sub_eq_zero] using h.symm
    exact h'.symm
  obtain ⟨t, ht⟩ := (isPrimitive_iff_exists_dot_eq_one v).mp hv
  have hunit : IsUnit (z ⬝ᵥ v) := by
    apply isUnit_iff_exists_inv.mpr
    refine ⟨u ⬝ᵥ t, ?_⟩
    rw [hrel, smul_dotProduct, smul_eq_mul] at ht
    exact ht
  rcases Int.isUnit_iff.mp hunit with h | h
  · left
    simpa [h] using hrel
  · right
    simpa [h] using hrel

lemma cross_ne_zero_of_projective_ne (u v : Vector)
    (hu : u 2 ≠ 0) (hv : v 2 ≠ 0)
    (hproj : ((u 0 : ℝ) / u 2, (u 1 : ℝ) / u 2) ≠
      ((v 0 : ℝ) / v 2, (v 1 : ℝ) / v 2)) : u ⨯₃ v ≠ 0 := by
  intro hc
  have h0 : u 1 * v 2 - u 2 * v 1 = 0 := by
    simpa [cross_apply] using congrFun hc 0
  have h1 : u 2 * v 0 - u 0 * v 2 = 0 := by
    simpa [cross_apply] using congrFun hc 1
  have huR : (u 2 : ℝ) ≠ 0 := by exact_mod_cast hu
  have hvR : (v 2 : ℝ) ≠ 0 := by exact_mod_cast hv
  apply hproj
  apply Prod.ext
  · apply (div_eq_div_iff huR hvR).mpr
    have h1R : (u 2 : ℝ) * v 0 - (u 0 : ℝ) * v 2 = 0 := by exact_mod_cast h1
    nlinarith
  · apply (div_eq_div_iff huR hvR).mpr
    have h0R : (u 1 : ℝ) * v 2 - (u 2 : ℝ) * v 1 = 0 := by exact_mod_cast h0
    nlinarith

theorem exists_primitive_right_null_of_projections (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hdet : A.det = 0) (hheight : ∀ i, A 2 i ≠ 0)
    (hproj : ∀ i j : Fin 3, i ≠ j →
      ((A 0 i : ℝ) / A 2 i, (A 1 i : ℝ) / A 2 i) ≠
      ((A 0 j : ℝ) / A 2 j, (A 1 j : ℝ) / A 2 j))
    (X : ℤ) (hX : 0 ≤ X) (hbound : ∀ i j, |A i j| ≤ X) :
    ∃ w : Vector, IsPrimitive w ∧ A *ᵥ w = 0 ∧
      (∀ i, w i ≠ 0) ∧ (∀ i, |w i| ≤ 2 * X ^ 2) := by
  apply exists_primitive_right_null A hdet _ X hX hbound
  intro i j hij
  exact cross_ne_zero_of_projective_ne _ _ (hheight i) (hheight j) (hproj i j hij)

public def toEuclidean (v : Vector) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i => (v i : ℝ))

lemma norm_le_three_mul_of_coordinate_bound (v : Vector) (R : ℝ)
    (hR : 0 ≤ R) (h : ∀ i, |(v i : ℝ)| ≤ R) : ‖toEuclidean v‖ ≤ 3 * R := by
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have h0 := sq_le_sq₀ (abs_nonneg (v 0 : ℝ)) hR |>.mpr (h 0)
  have h1 := sq_le_sq₀ (abs_nonneg (v 1 : ℝ)) hR |>.mpr (h 1)
  have h2 := sq_le_sq₀ (abs_nonneg (v 2 : ℝ)) hR |>.mpr (h 2)
  simp only [sq_abs] at h0 h1 h2
  simp [toEuclidean, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg R]

theorem exists_bounded_primitive_right_null (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hdet : A.det = 0) (hheight : ∀ i, A 2 i ≠ 0)
    (hproj : ∀ i j : Fin 3, i ≠ j →
      ((A 0 i : ℝ) / A 2 i, (A 1 i : ℝ) / A 2 i) ≠
      ((A 0 j : ℝ) / A 2 j, (A 1 j : ℝ) / A 2 j))
    (X : ℤ) (hX : 0 ≤ X) (hbound : ∀ i j, |A i j| ≤ X) :
    ∃ w : Vector, IsPrimitive w ∧ A *ᵥ w = 0 ∧
      (∀ i, w i ≠ 0) ∧ ‖toEuclidean w‖ ≤ 6 * (X : ℝ) ^ 2 := by
  obtain ⟨w, hw, hk, hn, hb⟩ :=
    exists_primitive_right_null_of_projections A hdet hheight hproj X hX hbound
  refine ⟨w, hw, hk, hn, ?_⟩
  have h := norm_le_three_mul_of_coordinate_bound w (2 * (X : ℝ) ^ 2)
    (by positivity) (fun i => by exact_mod_cast hb i)
  nlinarith

lemma one_le_norm_of_ne_zero (v : Vector) (hv : v ≠ 0) : 1 ≤ ‖toEuclidean v‖ := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  have hi1 : (1 : ℤ) ≤ |v i| := abs_pos.mpr hi
  calc
    (1 : ℝ) ≤ |(v i : ℝ)| := by exact_mod_cast hi1
    _ = ‖(toEuclidean v).ofLp i‖ := by simp [toEuclidean]
    _ ≤ ‖toEuclidean v‖ := PiLp.norm_apply_le _ _

lemma modulus_le_norm_of_coordinate_zero (q : ℕ) (x : Vector) (k : Fin 3)
    (hk : x k ≠ 0) (hmod : (x k : ZMod q) = 0) :
    (q : ℝ) ≤ ‖toEuclidean x‖ := by
  have hd : (q : ℤ) ∣ x k := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmod
  have hab : (q : ℤ) ≤ |x k| :=
    Int.le_of_dvd (abs_pos.mpr hk) ((dvd_abs _ _).mpr hd)
  calc
    (q : ℝ) ≤ |(x k : ℝ)| := by exact_mod_cast hab
    _ = ‖(toEuclidean x).ofLp k‖ := by simp [toEuclidean]
    _ ≤ ‖toEuclidean x‖ := PiLp.norm_apply_le _ _

theorem modulus_le_norm_of_reduction_in_difference_line (q : ℕ) (x : Vector)
    (hx : ∀ k, x k ≠ 0) (i j : Fin 3)
    (hline : ∃ a : ZMod q, (fun k => (x k : ZMod q)) =
      a • (Pi.single i 1 - Pi.single j 1)) :
    (q : ℝ) ≤ ‖toEuclidean x‖ := by
  obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
    fin_cases i <;> fin_cases j <;> decide
  obtain ⟨a, ha⟩ := hline
  apply modulus_le_norm_of_coordinate_zero q x k (hx k)
  have hk := congrFun ha k
  simpa [Pi.single_apply, hki, hkj] using hk

lemma half_modulus_lt_shell_radius (q : ℕ) (x : Vector)
    (hx : ∀ k, x k ≠ 0) (i j : Fin 3)
    (hline : ∃ a : ZMod q, (fun k => (x k : ZMod q)) =
      a • (Pi.single i 1 - Pi.single j 1))
    (R : ℝ) (hR : ‖toEuclidean x‖ < 2 * R) : (q : ℝ) / 2 < R := by
  have h := modulus_le_norm_of_reduction_in_difference_line q x hx i j hline
  linarith

end Problem355.PrimitiveNormal

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.AuxiliaryIntegralSupport ===
section

namespace OAI


namespace Problem355.AuxiliarySet

open scoped BigOperators

theorem coordinate_abs_le_of_euclidean_norm_le
    {x : PrimitiveNormal.Vector} {H : ℕ}
    (hx : ‖PrimitiveNormal.toEuclidean x‖ ≤ (H : ℝ)) :
    ∀ i, |x i| ≤ (H : ℤ) := by
  intro i
  have hi := (PiLp.norm_apply_le (PrimitiveNormal.toEuclidean x) i).trans hx
  have hi' : |(x i : ℝ)| ≤ (H : ℝ) := by
    simpa [PrimitiveNormal.toEuclidean, Real.norm_eq_abs] using hi
  exact_mod_cast hi'

theorem cast_mulVec_eq_zero {q : ℕ}
    {A : Matrix (Fin 3) (Fin 3) ℤ} {x : Fin 3 → ℤ}
    (hx : A.mulVec x = 0) :
    (A.map (Int.castRingHom (ZMod q))).mulVec (fun i => (x i : ZMod q)) = 0 := by
  funext i
  have hi := congrArg (fun z : ℤ => (z : ZMod q)) (congrFun hx i)
  simpa [Matrix.mulVec, dotProduct, Matrix.map_apply] using hi

theorem kernel_norm_gt_of_positive_auxiliary_inclusion
    {q H w : ℕ} [Fact q.Prime] (hH : 1 ≤ H) (hHq : H < q)
    {S : Finset (Fin 3 → ZMod q)}
    (hS : AuxiliaryCap.IsCap (S : Set (Fin 3 → ZMod q)))
    (hbox : ∀ v ∈ S, (v 0).val < w)
    {Θ : Type*} (T : Finset Θ) (μ : Θ → ℝ)
    (a : Θ → Fin 3 → ZMod q)
    (G : Θ → ((Fin 3 → ZMod q) ≃ₗ[ZMod q] (Fin 3 → ZMod q)))
    (ha : ∀ θ ∈ T, ∀ n : ℕ, 1 ≤ n → n ≤ 3 * H →
      (n : ZMod q) * a θ 0 ∉ Auxiliary.integerWindow q (3 * H * w))
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    [DecidablePred (fun θ =>
      ∀ j, (fun i => (A i j : ZMod q)) ∈ transformed S (a θ) (G θ))]
    (hpositive : 0 < ∑ θ ∈ T,
      if ∀ j, (fun i => (A i j : ZMod q)) ∈ transformed S (a θ) (G θ)
        then μ θ else 0)
    (hAI : AffineIndependent (ZMod q) (fun j => fun i => (A i j : ZMod q)))
    {x : PrimitiveNormal.Vector} (hne : x ≠ 0) (hkernel : A.mulVec x = 0) :
    (H : ℝ) < ‖PrimitiveNormal.toEuclidean x‖ := by
  classical
  by_contra hnot
  have hnorm : ‖PrimitiveNormal.toEuclidean x‖ ≤ (H : ℝ) := le_of_not_gt hnot
  have hsupport := matrix_support_of_inclusion_sum_pos hH hHq hS hbox T μ a G ha
    (fun i j => (A i j : ZMod q)) hpositive
  have hno := hsupport.2.2 hAI x (coordinate_abs_le_of_euclidean_norm_le hnorm) hne
  exact hno (cast_mulVec_eq_zero hkernel)

end Problem355.AuxiliarySet

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.AuxiliarySamplingSupport ===
section

namespace OAI


noncomputable section

namespace Problem355.AuxiliarySampling

open scoped BigOperators
open LiftingProbability

namespace Law

variable {q H : ℕ} [Fact q.Prime]

theorem exists_outcome_of_weight_pos (L : Law q H) (p : Fin 3 → Fin 3 → ZMod q)
    (hpositive : 0 < auxiliaryWeight q L.size L.weight L.sets p) :
    ∃ ω : L.Outcome, ∀ i, p i ∈ L.sets ω := by
  classical
  have hinc : 0 < inclusionMass L.weight L.sets p := by
    by_contra hn
    have hn' : inclusionMass L.weight L.sets p ≤ 0 := le_of_not_gt hn
    have hbad : auxiliaryWeight q L.size L.weight L.sets p ≤ 0 := by
      unfold auxiliaryWeight
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hn'
    exact (not_le_of_gt hpositive) hbad
  by_contra hn
  have hnone : ∀ ω : L.Outcome, ¬ (∀ i, p i ∈ L.sets ω) := by
    intro ω hω
    exact hn ⟨ω, hω⟩
  have hz : inclusionMass L.weight L.sets p = 0 := by
    unfold inclusionMass
    apply Finset.sum_eq_zero
    intro ω hω
    exact if_neg (hnone ω)
  exact (ne_of_gt hinc) hz

theorem support_of_weight_pos (L : Law q H) (p : Fin 3 → Fin 3 → ZMod q)
    (hpositive : 0 < auxiliaryWeight q L.size L.weight L.sets p) :
    (∀ i, p i ≠ 0) ∧
      (AffineIndependent (ZMod q) p ∨ ∃ i j, i ≠ j ∧ p i = p j) ∧
      (AffineIndependent (ZMod q) p → ∀ x : Fin 3 → ℤ,
        (∀ i, |x i| ≤ (H : ℤ)) → x ≠ 0 →
          (∑ i, (x i : ZMod q) • p i) ≠ 0) := by
  classical
  obtain ⟨ω, hω⟩ := L.exists_outcome_of_weight_pos p hpositive
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    exact L.zero_not_mem ω (hi ▸ hω i)
  · by_cases hinj : Function.Injective p
    · exact Or.inl (AuxiliarySet.affineIndependent_of_mem_cap (L.isCap ω) hω hinj)
    · right
      simp only [Function.Injective] at hinj
      push Not at hinj
      obtain ⟨i, j, heq, hne⟩ := hinj
      exact ⟨i, j, hne, heq⟩
  · intro hAI x hx hne
    exact L.short_relation ω p hω hAI.injective x hx hne

theorem matrix_short_kernel_excluded (L : Law q H)
    (A : Matrix (Fin 3) (Fin 3) (ZMod q))
    (hpositive : 0 < auxiliaryWeight q L.size L.weight L.sets A.col)
    (hAI : AffineIndependent (ZMod q) A.col)
    (x : Fin 3 → ℤ) (hx : ∀ i, |x i| ≤ (H : ℤ)) (hne : x ≠ 0) :
    A.mulVec (fun i => (x i : ZMod q)) ≠ 0 := by
  intro hrel
  have hno := (L.support_of_weight_pos A.col hpositive).2.2 hAI x hx hne
  apply hno
  funext i
  have hi := congrFun hrel i
  simpa [Matrix.mulVec, Matrix.col, dotProduct, Finset.sum_apply, mul_comm] using hi

theorem kernel_norm_gt_of_weight_pos (L : Law q H)
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hpositive : 0 < auxiliaryWeight q L.size L.weight L.sets
      (A.map (Int.castRingHom (ZMod q))).col)
    (hAI : AffineIndependent (ZMod q) (A.map (Int.castRingHom (ZMod q))).col)
    {x : PrimitiveNormal.Vector} (hne : x ≠ 0) (hkernel : A.mulVec x = 0) :
    (H : ℝ) < ‖PrimitiveNormal.toEuclidean x‖ := by
  by_contra hn
  have hx := AuxiliarySet.coordinate_abs_le_of_euclidean_norm_le (le_of_not_gt hn)
  have hno := L.matrix_short_kernel_excluded (A.map (Int.castRingHom (ZMod q)))
    hpositive hAI x hx hne
  exact hno (AuxiliarySet.cast_mulVec_eq_zero hkernel)

theorem kernel_norm_gt_main_square {h : ℕ} (L : Law q (h ^ 2))
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hpositive : 0 < auxiliaryWeight q L.size L.weight L.sets
      (A.map (Int.castRingHom (ZMod q))).col)
    (hAI : AffineIndependent (ZMod q) (A.map (Int.castRingHom (ZMod q))).col)
    {x : PrimitiveNormal.Vector} (hne : x ≠ 0) (hkernel : A.mulVec x = 0) :
    (h : ℝ) ^ 2 < ‖PrimitiveNormal.toEuclidean x‖ := by
  simpa only [Nat.cast_pow] using L.kernel_norm_gt_of_weight_pos A hpositive hAI hne hkernel

end Law
end Problem355.AuxiliarySampling

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.WeightedZeroPartition ===
section

namespace OAI


noncomputable section

namespace Problem355.WeightedZeroPartition

open scoped BigOperators
open scoped Classical

public def columnPair : Fin 3 → Fin 3 × Fin 3 := ![(0, 1), (0, 2), (1, 2)]

public def EqualPair {F : Type*} (v : Fin 3 → (Fin 3 → F)) (p : Fin 3) : Prop :=
  v (columnPair p).1 = v (columnPair p).2

theorem affine_or_equalPair_of_cap {F : Type*} [Field F]
    (v : Fin 3 → (Fin 3 → F)) (T : Set (Fin 3 → F))
    (hT : AuxiliaryCap.IsCap T) (hv : ∀ i, v i ∈ T) :
    AffineIndependent F v ∨ ∃ p : Fin 3, EqualPair v p := by
  by_cases h01 : v 0 = v 1
  · exact Or.inr ⟨0, h01⟩
  by_cases h02 : v 0 = v 2
  · exact Or.inr ⟨1, h02⟩
  by_cases h12 : v 1 = v 2
  · exact Or.inr ⟨2, h12⟩
  left
  have h := (affineIndependent_iff_not_collinear_set).mpr
    (hT (v 0) (hv 0) (v 1) (hv 1) (v 2) (hv 2) h01 h02 h12)
  convert h using 1
  funext i
  fin_cases i <;> rfl

theorem sum_le_four_case_sums {α : Type*}
    (S : Finset α) (W : α → ℝ)
    (affine : α → Prop) (equalPair : Fin 3 → α → Prop)
    (exceptional : Fin 3 → Prop) (lowRank : α → Prop)
    (hW : ∀ a ∈ S, 0 ≤ W a)
    (hsupport : ∀ a ∈ S, 0 < W a → affine a ∨ ∃ p, equalPair p a) :
    (∑ a ∈ S, W a) ≤
      (∑ a ∈ S.filter affine, W a) +
      ∑ p : Fin 3,
        ((∑ a ∈ S.filter (fun a => equalPair p a ∧ ¬ exceptional p), W a) +
         (∑ a ∈ S.filter (fun a => equalPair p a ∧ exceptional p ∧ ¬ lowRank a), W a) +
         (∑ a ∈ S.filter (fun a => equalPair p a ∧ exceptional p ∧ lowRank a), W a)) := by
  classical
  have hpoint (a : α) (ha : a ∈ S) :
      W a ≤ (if affine a then W a else 0) +
        ∑ p : Fin 3, if equalPair p a then W a else 0 := by
    have hnonneg (p : Fin 3) : 0 ≤ if equalPair p a then W a else 0 := by
      split_ifs <;> first | exact hW a ha | rfl
    by_cases hw : 0 < W a
    · rcases hsupport a ha hw with haf | ⟨p, hp⟩
      · simp only [if_pos haf]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => hnonneg p)
      · have hs := Finset.single_le_sum
          (s := Finset.univ) (f := fun p => if equalPair p a then W a else 0)
          (fun p _ => hnonneg p) (Finset.mem_univ p)
        have hs' : W a ≤ ∑ p : Fin 3, if equalPair p a then W a else 0 := by
          simpa only [if_pos hp] using hs
        exact hs'.trans (le_add_of_nonneg_left (by split_ifs <;> positivity))
    · have hz : W a = 0 := le_antisymm (not_lt.mp hw) (hW a ha)
      simp [hz]
  have hsplit (p : Fin 3) (a : α) :
      (if equalPair p a then W a else 0) =
        (if equalPair p a ∧ ¬ exceptional p then W a else 0) +
        (if equalPair p a ∧ exceptional p ∧ ¬ lowRank a then W a else 0) +
        (if equalPair p a ∧ exceptional p ∧ lowRank a then W a else 0) := by
    by_cases he : equalPair p a <;> by_cases hx : exceptional p <;>
      by_cases hl : lowRank a <;> simp [he, hx, hl]
  calc
    (∑ a ∈ S, W a) ≤ ∑ a ∈ S,
        ((if affine a then W a else 0) +
          ∑ p : Fin 3, if equalPair p a then W a else 0) :=
      Finset.sum_le_sum hpoint
    _ = _ := by
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      simp only [Finset.sum_add_distrib, ← Finset.sum_filter]

theorem shell_sum_le_of_four_case_bounds {α β : Type*}
    (X : Finset β) (S : β → Finset α) (W : α → ℝ)
    (affine : α → Prop) (equalPair : Fin 3 → α → Prop)
    (exceptional : β → Fin 3 → Prop) (lowRank : α → Prop)
    (hW : ∀ x ∈ X, ∀ a ∈ S x, 0 ≤ W a)
    (hsupport : ∀ x ∈ X, ∀ a ∈ S x, 0 < W a →
      affine a ∨ ∃ p, equalPair p a)
    (Caff Cadd Chigh Clow : ℝ)
    (haff : (∑ x ∈ X, ∑ a ∈ (S x).filter affine, W a) ≤ Caff)
    (hadd : ∀ p : Fin 3,
      (∑ x ∈ X, ∑ a ∈ (S x).filter
        (fun a => equalPair p a ∧ ¬ exceptional x p), W a) ≤ Cadd)
    (hhigh : ∀ p : Fin 3,
      (∑ x ∈ X, ∑ a ∈ (S x).filter
        (fun a => equalPair p a ∧ exceptional x p ∧ ¬ lowRank a), W a) ≤ Chigh)
    (hlow : ∀ p : Fin 3,
      (∑ x ∈ X, ∑ a ∈ (S x).filter
        (fun a => equalPair p a ∧ exceptional x p ∧ lowRank a), W a) ≤ Clow) :
    (∑ x ∈ X, ∑ a ∈ S x, W a) ≤ Caff + 3 * (Cadd + Chigh + Clow) := by
  classical
  calc
    (∑ x ∈ X, ∑ a ∈ S x, W a) ≤
        ∑ x ∈ X, ((∑ a ∈ (S x).filter affine, W a) +
          ∑ p : Fin 3,
            ((∑ a ∈ (S x).filter (fun a => equalPair p a ∧ ¬ exceptional x p), W a) +
             (∑ a ∈ (S x).filter (fun a => equalPair p a ∧ exceptional x p ∧ ¬ lowRank a), W a) +
             (∑ a ∈ (S x).filter (fun a => equalPair p a ∧ exceptional x p ∧ lowRank a), W a))) := by
      exact Finset.sum_le_sum fun x hx =>
        sum_le_four_case_sums (S x) W affine equalPair (exceptional x) lowRank
          (hW x hx) (hsupport x hx)
    _ = (∑ x ∈ X, ∑ a ∈ (S x).filter affine, W a) +
        ∑ p : Fin 3,
          ((∑ x ∈ X, ∑ a ∈ (S x).filter (fun a => equalPair p a ∧ ¬ exceptional x p), W a) +
           (∑ x ∈ X, ∑ a ∈ (S x).filter (fun a => equalPair p a ∧ exceptional x p ∧ ¬ lowRank a), W a) +
           (∑ x ∈ X, ∑ a ∈ (S x).filter (fun a => equalPair p a ∧ exceptional x p ∧ lowRank a), W a)) := by
      rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      simp only [Finset.sum_add_distrib]
    _ ≤ Caff + ∑ _p : Fin 3, (Cadd + Chigh + Clow) := by
      apply add_le_add haff
      exact Finset.sum_le_sum fun p _ => add_le_add (add_le_add (hadd p) (hhigh p)) (hlow p)
    _ = Caff + 3 * (Cadd + Chigh + Clow) := by simp; ring

public abbrev IntMatrix := Matrix (Fin 3) (Fin 3) ℤ

public def residueColumns (q : ℕ) (A : IntMatrix) : Fin 3 → (Fin 3 → ZMod q) :=
  fun j i => (A i j : ZMod q)

public def Exceptional (q : ℕ) (x : Fin 3 → ℤ) (p : Fin 3) : Prop :=
  (fun i => (x i : ZMod q)) ∈ Submodule.span (ZMod q)
    {Pi.single (columnPair p).1 (1 : ZMod q) - Pi.single (columnPair p).2 1}

public def LowRowRank (q : ℕ) [Fact q.Prime] (A : IntMatrix) : Prop :=
  Module.finrank (ZMod q)
    (Submodule.span (ZMod q) (Set.range (A.map fun z : ℤ => (z : ZMod q)))) ≤ 1

theorem matrix_sum_le_four_case_sums
    (q : ℕ) [Fact q.Prime] (x : Fin 3 → ℤ)
    (S : Finset IntMatrix) (W : IntMatrix → ℝ)
    (hW : ∀ A ∈ S, 0 ≤ W A)
    (hcap : ∀ A ∈ S, 0 < W A → ∃ T : Set (Fin 3 → ZMod q),
      AuxiliaryCap.IsCap T ∧ ∀ i, residueColumns q A i ∈ T) :
    (∑ A ∈ S, W A) ≤
      (∑ A ∈ S.filter (fun A => AffineIndependent (ZMod q) (residueColumns q A)), W A) +
      ∑ p : Fin 3,
        ((∑ A ∈ S.filter (fun A => EqualPair (residueColumns q A) p ∧ ¬ Exceptional q x p), W A) +
         (∑ A ∈ S.filter (fun A => EqualPair (residueColumns q A) p ∧ Exceptional q x p ∧ ¬ LowRowRank q A), W A) +
         (∑ A ∈ S.filter (fun A => EqualPair (residueColumns q A) p ∧ Exceptional q x p ∧ LowRowRank q A), W A)) := by
  apply sum_le_four_case_sums S W
    (fun A => AffineIndependent (ZMod q) (residueColumns q A))
    (fun p A => EqualPair (residueColumns q A) p)
    (Exceptional q x) (LowRowRank q) hW
  intro A hA hpos
  obtain ⟨T, hT, hcols⟩ := hcap A hA hpos
  exact affine_or_equalPair_of_cap (residueColumns q A) T hT hcols

end Problem355.WeightedZeroPartition

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.AuxiliaryZeroWeights ===
section

namespace OAI


noncomputable section

namespace Problem355.AuxiliarySampling.Law

open scoped BigOperators
open LiftingProbability

variable {q h : ℕ} [Fact q.Prime]

theorem density_ratio_le_main_square (L : Law q (h ^ 2)) :
    (q : ℝ) ^ 3 / L.size ≤ 2000 ^ 3 * (q : ℝ) * (h : ℝ) ^ 12 := by
  have hs : (q : ℝ) ^ 2 ≤ 2000 ^ 3 * ((h : ℝ) ^ 2) ^ 6 * L.size := by
    exact_mod_cast L.size_lower
  have hsize : (0 : ℝ) < L.size := by exact_mod_cast L.size_pos
  apply (div_le_iff₀ hsize).mpr
  calc
    (q : ℝ) ^ 3 = (q : ℝ) * (q : ℝ) ^ 2 := by ring
    _ ≤ (q : ℝ) * (2000 ^ 3 * ((h : ℝ) ^ 2) ^ 6 * L.size) :=
      mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg q)
    _ = _ := by ring

theorem weight_le_two_main_square (L : Law q (h ^ 2))
    (p : Fin 3 → Fin 3 → ZMod q) :
    auxiliaryWeight q L.size L.weight L.sets p ≤
      (2 * 2000 ^ 6) * (q : ℝ) ^ 2 * (h : ℝ) ^ 24 := by
  calc
    _ ≤ 2 * ((q : ℝ) ^ 3 / L.size) ^ 2 := L.weight_le_two p
    _ ≤ 2 * (2000 ^ 3 * (q : ℝ) * (h : ℝ) ^ 12) ^ 2 := by
      gcongr
      exact L.density_ratio_le_main_square
    _ = _ := by ring

theorem weight_le_four_main_square (L : Law q (h ^ 2))
    (p : Fin 3 → Fin 3 → ZMod q) (hne : ∃ i j, p i ≠ p j) :
    auxiliaryWeight q L.size L.weight L.sets p ≤
      (4 * 2000 ^ 3) * (q : ℝ) * (h : ℝ) ^ 12 := by
  obtain ⟨i, j, hij⟩ := hne
  calc
    _ ≤ 4 * ((q : ℝ) ^ 3 / L.size) := L.weight_le_four p i j hij
    _ ≤ 4 * (2000 ^ 3 * (q : ℝ) * (h : ℝ) ^ 12) :=
      mul_le_mul_of_nonneg_left L.density_ratio_le_main_square (by norm_num)
    _ = _ := by ring

theorem affine_or_equalPair_of_weight_pos {H : ℕ} (L : Law q H)
    (p : Fin 3 → Fin 3 → ZMod q)
    (hpositive : 0 < auxiliaryWeight q L.size L.weight L.sets p) :
    AffineIndependent (ZMod q) p ∨
      ∃ i : Fin 3, WeightedZeroPartition.EqualPair p i := by
  obtain ⟨ω, hω⟩ := L.exists_outcome_of_weight_pos p hpositive
  exact WeightedZeroPartition.affine_or_equalPair_of_cap p (L.sets ω)
    (L.isCap ω) hω

end Problem355.AuxiliarySampling.Law

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.PlaneReduction ===
section

namespace OAI


namespace Problem355.PlaneReduction

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

lemma intCast_sum_mul (q : ℕ) (x y : ι → ℤ) :
    ((∑ i, x i * y i : ℤ) : ZMod q) =
      ∑ i, (x i : ZMod q) * (y i : ZMod q) := by
  simp

theorem lift_orthogonal (q : ℕ) (x z : ι → ℤ)
    (hz : ∑ i, x i * z i = 1) (v : ι → ZMod q)
    (hv : ∑ i, (x i : ZMod q) * v i = 0) :
    ∃ w : ι → ℤ, (∑ i, x i * w i = 0) ∧
      ∀ i, (w i : ZMod q) = v i := by
  classical
  choose a ha using fun i => ZMod.intCast_surjective (v i)
  let t : ℤ := ∑ i, x i * a i
  have ht : (t : ZMod q) = 0 := by
    simpa [t, ha] using hv
  refine ⟨fun i => a i - t * z i, ?_, ?_⟩
  · calc
      (∑ i, x i * (a i - t * z i)) =
          (∑ i, x i * a i) - t * (∑ i, x i * z i) := by
            simp only [mul_sub, Finset.sum_sub_distrib,
              Finset.mul_sum]
            congr 1
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = 0 := by rw [hz]; simp [t]
  · intro i
    simp [ht, ha]

theorem lift_orthogonal_scaled (q : ℕ) (x z : ι → ℤ)
    (hz : ∑ i, x i * z i = 1) (E : ℤ)
    (hE : IsUnit (E : ZMod q)) (v : ι → ZMod q)
    (hv : ∑ i, (x i : ZMod q) * v i = 0) :
    ∃ w : ι → ℤ, (∑ i, x i * w i = 0) ∧
      ∀ i, ((E * w i : ℤ) : ZMod q) = v i := by
  obtain ⟨u, hu⟩ := hE
  let v' : ι → ZMod q := fun i => (↑(u⁻¹) : ZMod q) * v i
  have hv' : ∑ i, (x i : ZMod q) * v' i = 0 := by
    calc
      (∑ i, (x i : ZMod q) * v' i) =
          (↑(u⁻¹) : ZMod q) * ∑ i, (x i : ZMod q) * v i := by
            simp only [v', Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = 0 := by rw [hv, mul_zero]
  obtain ⟨w, hw, hred⟩ := lift_orthogonal q x z hz v' hv'
  refine ⟨w, hw, ?_⟩
  intro i
  rw [Int.cast_mul, hred, ← hu]
  simp [v', ← mul_assoc]

theorem lift_orthogonal_mem (q : ℕ) (x z : ι → ℤ)
    (hz : ∑ i, x i * z i = 1) (E : ℤ)
    (hE : IsUnit (E : ZMod q)) (Λ : Submodule ℤ (ι → ℤ))
    (hΛ : ∀ w : ι → ℤ, E • w ∈ Λ) (v : ι → ZMod q)
    (hv : ∑ i, (x i : ZMod q) * v i = 0) :
    ∃ w : ι → ℤ, w ∈ Λ ∧ (∑ i, x i * w i = 0) ∧
      ∀ i, (w i : ZMod q) = v i := by
  obtain ⟨w, hw, hred⟩ := lift_orthogonal_scaled q x z hz E hE v hv
  refine ⟨E • w, hΛ w, ?_, ?_⟩
  · change (∑ i, x i * (E * w i)) = 0
    calc
      (∑ i, x i * (E * w i)) = E * ∑ i, x i * w i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = 0 := by rw [hw, mul_zero]
  · exact hred

theorem normal_reduction_ne_zero (q : ℕ) [Nontrivial (ZMod q)]
    (x z : ι → ℤ) (hz : ∑ i, x i * z i = 1) :
    (fun i => (x i : ZMod q)) ≠ 0 := by
  intro hx
  have hcast : (∑ i, (x i : ZMod q) * (z i : ZMod q)) = 1 := by
    simpa using congrArg (fun a : ℤ => (a : ZMod q)) hz
  have hxi : ∀ i, (x i : ZMod q) = 0 := fun i => congrFun hx i
  simp [hxi] at hcast

theorem annihilator_of_split_kernel {R : Type*} [CommRing R]
    (x z δ : ι → R) (hz : x ⬝ᵥ z = 1)
    (hδ : ∀ v : ι → R, x ⬝ᵥ v = 0 → δ ⬝ᵥ v = 0) :
    δ = (δ ⬝ᵥ z) • x := by
  apply dotProduct_eq
  intro v
  have hker : x ⬝ᵥ (v - (x ⬝ᵥ v) • z) = 0 := by
    simp [dotProduct_sub, dotProduct_smul, hz]
  have hd := hδ _ hker
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul] at hd
  rw [smul_dotProduct, smul_eq_mul]
  exact (sub_eq_zero.mp hd).trans (mul_comm _ _)

theorem exists_in_kernel_not_annihilated_of_split {R : Type*} [CommRing R]
    (x z δ : ι → R) (hz : x ⬝ᵥ z = 1)
    (hδ : ∀ a : R, δ ≠ a • x) :
    ∃ v : ι → R, x ⬝ᵥ v = 0 ∧ δ ⬝ᵥ v ≠ 0 := by
  by_contra! h
  exact hδ _ (annihilator_of_split_kernel x z δ hz h)

theorem exists_in_kernel_not_annihilated {F : Type*} [Field F]
    (x δ : ι → F) (hx : x ≠ 0) (hδ : ∀ a : F, δ ≠ a • x) :
    ∃ v : ι → F, x ⬝ᵥ v = 0 ∧ δ ⬝ᵥ v ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  apply exists_in_kernel_not_annihilated_of_split x
    (Pi.single i (x i)⁻¹) δ _ hδ
  simp [dotProduct_single, hi]

end Problem355.PlaneReduction

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.AuxiliaryThreeCase ===
section

namespace OAI


noncomputable section

namespace Problem355.AuxiliaryThreeCase

open WeightedZeroPartition
open scoped BigOperators
open scoped Classical

public def ExceptionalVector {F : Type*} [Field F] (x : Fin 3 → F) (p : Fin 3) : Prop :=
  x ∈ Submodule.span F
    {Pi.single (columnPair p).1 (1 : F) - Pi.single (columnPair p).2 1}

theorem not_exceptional_zero_one {F : Type*} [Field F]
    (x : Fin 3 → F) (hx : x ≠ 0) :
    ¬ (ExceptionalVector x 0 ∧ ExceptionalVector x 1) := by
  rintro ⟨h0, h1⟩
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h0
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp h1
  have ha2 := congrFun ha 2
  have hb2 := congrFun hb 2
  simp [columnPair] at ha2 hb2
  have hb0 : b = 0 := by simpa [← ha2] using hb2
  apply hx
  rw [← hb, hb0, zero_smul]

theorem exists_nonexceptional {F : Type*} [Field F]
    (x : Fin 3 → F) (hx : x ≠ 0) :
    ∃ p : Fin 3, ¬ ExceptionalVector x p := by
  by_cases h0 : ExceptionalVector x 0
  · exact ⟨1, fun h1 => not_exceptional_zero_one x hx ⟨h0, h1⟩⟩
  · exact ⟨0, h0⟩

theorem three_case_cover {F : Type*} [Field F]
    (x : Fin 3 → F) (hx : x ≠ 0) (v : Fin 3 → (Fin 3 → F))
    (hsupport : AffineIndependent F v ∨ ∃ p : Fin 3, EqualPair v p) :
    AffineIndependent F v ∨
      (∃ p : Fin 3, EqualPair v p ∧ ¬ ExceptionalVector x p) ∨
      (∃ p : Fin 3, EqualPair v p ∧ ExceptionalVector x p ∧
        ∃ i j : Fin 3, v i ≠ v j) := by
  rcases hsupport with ha | ⟨p, hp⟩
  · exact Or.inl ha
  right
  by_cases he : ExceptionalVector x p
  · by_cases hn : ∃ i j : Fin 3, v i ≠ v j
    · exact Or.inr ⟨p, hp, he, hn⟩
    · obtain ⟨p', hp'⟩ := exists_nonexceptional x hx
      left
      refine ⟨p', ?_, hp'⟩
      exact not_not.mp (fun h => hn ⟨(columnPair p').1, (columnPair p').2, h⟩)
  · exact Or.inl ⟨p, hp, he⟩

theorem three_case_cover_of_cap {F : Type*} [Field F]
    (x : Fin 3 → F) (hx : x ≠ 0) (v : Fin 3 → (Fin 3 → F))
    (T : Set (Fin 3 → F)) (hT : AuxiliaryCap.IsCap T) (hv : ∀ i, v i ∈ T) :
    AffineIndependent F v ∨
      (∃ p : Fin 3, EqualPair v p ∧ ¬ ExceptionalVector x p) ∨
      (∃ p : Fin 3, EqualPair v p ∧ ExceptionalVector x p ∧
        ∃ i j : Fin 3, v i ≠ v j) :=
  three_case_cover x hx v (affine_or_equalPair_of_cap v T hT hv)

theorem sum_le_three_case_sums {F α : Type*} [Field F]
    (x : Fin 3 → F) (hx : x ≠ 0) (S : Finset α) (W : α → ℝ)
    (v : α → Fin 3 → (Fin 3 → F))
    (hW : ∀ a ∈ S, 0 ≤ W a)
    (hsupport : ∀ a ∈ S, 0 < W a →
      AffineIndependent F (v a) ∨ ∃ p : Fin 3, EqualPair (v a) p) :
    (∑ a ∈ S, W a) ≤
      (∑ a ∈ S.filter (fun a => AffineIndependent F (v a)), W a) +
      ∑ p : Fin 3,
        ((∑ a ∈ S.filter (fun a => EqualPair (v a) p ∧
          ¬ ExceptionalVector x p), W a) +
         (∑ a ∈ S.filter (fun a => EqualPair (v a) p ∧
          ExceptionalVector x p ∧ ∃ i j : Fin 3, v a i ≠ v a j), W a)) := by
  classical
  let eq' := fun p a => EqualPair (v a) p ∧
    (¬ ExceptionalVector x p ∨ ∃ i j : Fin 3, v a i ≠ v a j)
  have hcover : ∀ a ∈ S, 0 < W a →
      AffineIndependent F (v a) ∨ ∃ p : Fin 3, eq' p a := by
    intro a ha hw
    rcases three_case_cover x hx (v a) (hsupport a ha hw) with
      h | ⟨p, he, hp⟩ | ⟨p, he, hp, hn⟩
    · exact Or.inl h
    · exact Or.inr ⟨p, he, Or.inl hp⟩
    · exact Or.inr ⟨p, he, Or.inr hn⟩
  have H := sum_le_four_case_sums S W
    (fun a => AffineIndependent F (v a)) eq' (ExceptionalVector x)
    (fun _ => False) hW hcover
  have heq (p : Fin 3) (a : α) :
      (eq' p a ∧ ¬ ExceptionalVector x p) ↔
        (EqualPair (v a) p ∧ ¬ ExceptionalVector x p) := by
    simp only [eq']
    tauto
  have hne (p : Fin 3) (a : α) :
      (eq' p a ∧ ExceptionalVector x p ∧ ¬ False) ↔
        (EqualPair (v a) p ∧ ExceptionalVector x p ∧
          ∃ i j : Fin 3, v a i ≠ v a j) := by
    simp only [eq']
    tauto
  simp_rw [heq, hne] at H
  simpa only [and_false, Finset.filter_false, Finset.sum_empty, add_zero] using H

theorem special_weight_le_four {F : Type*} [Field F] [Fintype F]
    [Fintype ((Fin 3 → F) ≃ᵃ[F] (Fin 3 → F))]
    (S : Finset (Fin 3 → F)) (hS : S.Nonempty)
    (T : Finset ((Fin 3 → F) ≃ᵃ[F] (Fin 3 → F))) (hT : T.Nonempty)
    (hsize : Fintype.card ((Fin 3 → F) ≃ᵃ[F] (Fin 3 → F)) ≤ 2 * T.card)
    (v : Fin 3 → (Fin 3 → F)) (hne : ∃ i j : Fin 3, v i ≠ v j) :
    AuxiliaryWeights.affineInclusionWeight S T v ≤
      4 * ((Fintype.card F : ℝ) ^ 3 / S.card) := by
  obtain ⟨i, j, hij⟩ := hne
  exact AuxiliaryWeights.affineInclusionWeight_le_four_of_ne S hS T hT hsize v i j hij

theorem shell_sum_le_of_three_case_bounds {F α β : Type*} [Field F]
    (X : Finset β) (normal : β → Fin 3 → F)
    (hnormal : ∀ x ∈ X, normal x ≠ 0)
    (S : β → Finset α) (W : α → ℝ) (v : α → Fin 3 → (Fin 3 → F))
    (hW : ∀ x ∈ X, ∀ a ∈ S x, 0 ≤ W a)
    (hsupport : ∀ x ∈ X, ∀ a ∈ S x, 0 < W a →
      AffineIndependent F (v a) ∨ ∃ p : Fin 3, EqualPair (v a) p)
    (Caff Cadd Cspecial : ℝ)
    (haff : (∑ x ∈ X, ∑ a ∈ (S x).filter
      (fun a => AffineIndependent F (v a)), W a) ≤ Caff)
    (hadd : ∀ p : Fin 3, (∑ x ∈ X, ∑ a ∈ (S x).filter
      (fun a => EqualPair (v a) p ∧ ¬ ExceptionalVector (normal x) p), W a) ≤ Cadd)
    (hspecial : ∀ p : Fin 3, (∑ x ∈ X, ∑ a ∈ (S x).filter
      (fun a => EqualPair (v a) p ∧ ExceptionalVector (normal x) p ∧
        ∃ i j : Fin 3, v a i ≠ v a j), W a) ≤ Cspecial) :
    (∑ x ∈ X, ∑ a ∈ S x, W a) ≤ Caff + 3 * (Cadd + Cspecial) := by
  classical
  calc
    (∑ x ∈ X, ∑ a ∈ S x, W a) ≤
        ∑ x ∈ X, ((∑ a ∈ (S x).filter
          (fun a => AffineIndependent F (v a)), W a) +
        ∑ p : Fin 3,
          ((∑ a ∈ (S x).filter (fun a => EqualPair (v a) p ∧
            ¬ ExceptionalVector (normal x) p), W a) +
           (∑ a ∈ (S x).filter (fun a => EqualPair (v a) p ∧
            ExceptionalVector (normal x) p ∧ ∃ i j : Fin 3, v a i ≠ v a j), W a))) := by
      exact Finset.sum_le_sum fun x hx =>
        sum_le_three_case_sums (normal x) (hnormal x hx) (S x) W v
          (hW x hx) (hsupport x hx)
    _ = (∑ x ∈ X, ∑ a ∈ (S x).filter
          (fun a => AffineIndependent F (v a)), W a) +
        ∑ p : Fin 3,
          ((∑ x ∈ X, ∑ a ∈ (S x).filter (fun a => EqualPair (v a) p ∧
            ¬ ExceptionalVector (normal x) p), W a) +
           (∑ x ∈ X, ∑ a ∈ (S x).filter (fun a => EqualPair (v a) p ∧
            ExceptionalVector (normal x) p ∧ ∃ i j : Fin 3, v a i ≠ v a j), W a)) := by
      rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      simp only [Finset.sum_add_distrib]
    _ ≤ Caff + ∑ _p : Fin 3, (Cadd + Cspecial) := by
      apply add_le_add haff
      exact Finset.sum_le_sum fun p _ => add_le_add (hadd p) (hspecial p)
    _ = Caff + 3 * (Cadd + Cspecial) := by simp; ring

@[simp] theorem exceptionalVector_reduction (q : ℕ) [Fact q.Prime]
    (x : Fin 3 → ℤ) (p : Fin 3) :
    ExceptionalVector (fun i => (x i : ZMod q)) p ↔ Exceptional q x p := Iff.rfl

theorem matrix_sum_le_three_case_sums
    (q : ℕ) [Fact q.Prime] (x : Fin 3 → ℤ) (hx : PrimitiveNormal.IsPrimitive x)
    (S : Finset IntMatrix) (W : IntMatrix → ℝ)
    (hW : ∀ A ∈ S, 0 ≤ W A)
    (hcap : ∀ A ∈ S, 0 < W A → ∃ T : Set (Fin 3 → ZMod q),
      AuxiliaryCap.IsCap T ∧ ∀ i, residueColumns q A i ∈ T) :
    (∑ A ∈ S, W A) ≤
      (∑ A ∈ S.filter (fun A => AffineIndependent (ZMod q) (residueColumns q A)), W A) +
      ∑ p : Fin 3,
        ((∑ A ∈ S.filter (fun A => EqualPair (residueColumns q A) p ∧
          ¬ Exceptional q x p), W A) +
         (∑ A ∈ S.filter (fun A => EqualPair (residueColumns q A) p ∧
          Exceptional q x p ∧ ∃ i j : Fin 3, residueColumns q A i ≠ residueColumns q A j), W A)) := by
  obtain ⟨z, hz⟩ := (PrimitiveNormal.isPrimitive_iff_exists_dot_eq_one x).mp hx
  have hnormal := PlaneReduction.normal_reduction_ne_zero q x z hz
  have hs : ∀ A ∈ S, 0 < W A → AffineIndependent (ZMod q) (residueColumns q A) ∨
      ∃ p : Fin 3, EqualPair (residueColumns q A) p := by
    intro A hA hp
    obtain ⟨T, hT, hcols⟩ := hcap A hA hp
    exact affine_or_equalPair_of_cap (residueColumns q A) T hT hcols
  have H := sum_le_three_case_sums (fun i => (x i : ZMod q)) hnormal S W
    (residueColumns q) hW hs
  simpa only [exceptionalVector_reduction] using H

end Problem355.AuxiliaryThreeCase

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.RowLatticeMatrices ===
section

namespace OAI


noncomputable section

namespace Problem355.RowLatticeMatrices

open Matrix IntegralPlaneLattice

public abbrev IntMatrix := Matrix (Fin 3) (Fin 3) ℤ

public abbrev RowMatrices (x : Fin 3 → ℤ) (L : Submodule ℤ (Fin 3 → ℤ)) :=
  {A : IntMatrix // A *ᵥ x = 0 ∧ ∀ i, A i ∈ L}

public def rowsEquiv (x : Fin 3 → ℤ) (L : Submodule ℤ (Fin 3 → ℤ)) :
    RowMatrices x L ≃ (Fin 3 → latticeIn x L) where
  toFun A i := kernelEquivIn x L ⟨A.val i, A.property.2 i, by
    change x ⬝ᵥ A.val i = 0
    rw [dotProduct_comm]
    exact congrFun A.property.1 i⟩
  invFun u := ⟨fun i => ((kernelEquivIn x L).symm (u i)).val, by
    constructor
    · funext i
      change (((kernelEquivIn x L).symm (u i)).val) ⬝ᵥ x = 0
      rw [dotProduct_comm]
      exact ((kernelEquivIn x L).symm (u i)).property.2
    · intro i
      exact ((kernelEquivIn x L).symm (u i)).property.1⟩
  left_inv A := by
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val ((kernelEquivIn x L).symm_apply_apply
      ⟨A.val i, A.property.2 i, by
        change x ⬝ᵥ A.val i = 0
        rw [dotProduct_comm]
        exact congrFun A.property.1 i⟩)
  right_inv u := by
    funext i
    exact (kernelEquivIn x L).apply_symm_apply (u i)

@[simp] theorem rowsEquiv_coordinate (x : Fin 3 → ℤ)
    (L : Submodule ℤ (Fin 3 → ℤ)) (A : RowMatrices x L) (i j : Fin 3) :
    (((rowsEquiv x L A i : plane x) : Ambient) j) = (A.val i j : ℝ) := rfl

@[simp] theorem rowsEquiv_norm (x : Fin 3 → ℤ)
    (L : Submodule ℤ (Fin 3 → ℤ)) (A : RowMatrices x L) (i : Fin 3) :
    ‖rowsEquiv x L A i‖ = ‖castVec (A.val i)‖ := rfl

theorem rowsEquiv_independent_of_minor (x : Fin 3 → ℤ)
    (L : Submodule ℤ (Fin 3 → ℤ)) (A : RowMatrices x L) (i j s t : Fin 3)
    (hm : A.val i s * A.val j t - A.val i t * A.val j s ≠ 0) :
    LinearIndependent ℝ ![(rowsEquiv x L A i : plane x),
      (rowsEquiv x L A j : plane x)] := by
  exact PlaneRowTransport.rows_pair_linearIndependent_of_minor x
    ⟨A.val, A.property.1⟩ i j s t hm

theorem rowsEquiv_independent_of_projections (x : Fin 3 → ℤ)
    (L : Submodule ℤ (Fin 3 → ℤ)) (A : RowMatrices x L) (s t : Fin 3)
    (hs : A.val 2 s ≠ 0) (ht : A.val 2 t ≠ 0)
    (hne : PlaneRowTransport.projectedColumn A.val s ≠
      PlaneRowTransport.projectedColumn A.val t) :
    ∃ i j : Fin 3, LinearIndependent ℝ ![(rowsEquiv x L A i : plane x),
      (rowsEquiv x L A j : plane x)] := by
  obtain ⟨i, _, hi⟩ := PlaneRowTransport.exists_minor_of_projected_columns_ne
    A.val s t hs ht hne
  exact ⟨i, 2, rowsEquiv_independent_of_minor x L A i 2 s t hi⟩

theorem rowsEquiv_norm_le_four_mul (x : Fin 3 → ℤ)
    (L : Submodule ℤ (Fin 3 → ℤ)) (A : RowMatrices x L) (i : Fin 3)
    {N : ℝ} (hN : 0 ≤ N) (hA : ∀ j, |(A.val i j : ℝ)| ≤ 2 * N) :
    ‖rowsEquiv x L A i‖ ≤ 4 * N := by
  exact PlaneRowTransport.norm_rows_le_four_mul x ⟨A.val, A.property.1⟩ i hN hA

public def rowFamily (x : Fin 3 → ℤ) (L : Submodule ℤ (Fin 3 → ℤ))
    (S : Finset IntMatrix) (hS : ∀ A ∈ S, A *ᵥ x = 0 ∧ ∀ i, A i ∈ L) :
    Finset (Fin 3 → latticeIn x L) := by
  classical
  exact S.attach.image (fun A => rowsEquiv x L ⟨A.val, hS A.val A.property⟩)

@[simp] theorem mem_rowFamily (x : Fin 3 → ℤ) (L : Submodule ℤ (Fin 3 → ℤ))
    (S : Finset IntMatrix) (hS : ∀ A ∈ S, A *ᵥ x = 0 ∧ ∀ i, A i ∈ L)
    (u : Fin 3 → latticeIn x L) :
    u ∈ rowFamily x L S hS ↔ ((rowsEquiv x L).symm u).val ∈ S := by
  classical
  constructor
  · intro hu
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hu
    simp
  · intro hu
    apply Finset.mem_image.mpr
    refine ⟨⟨((rowsEquiv x L).symm u).val, hu⟩, Finset.mem_attach _ _, ?_⟩
    change rowsEquiv x L ((rowsEquiv x L).symm u) = u
    exact (rowsEquiv x L).apply_symm_apply u

theorem card_rowFamily (x : Fin 3 → ℤ) (L : Submodule ℤ (Fin 3 → ℤ))
    (S : Finset IntMatrix) (hS : ∀ A ∈ S, A *ᵥ x = 0 ∧ ∀ i, A i ∈ L) :
    (rowFamily x L S hS).card = S.card := by
  classical
  rw [rowFamily, Finset.card_image_of_injective]
  · exact Finset.card_attach
  · intro A B h
    apply Subtype.ext
    exact congrArg (fun M : RowMatrices x L => M.val) ((rowsEquiv x L).injective h)

theorem sum_rowFamily (x : Fin 3 → ℤ) (L : Submodule ℤ (Fin 3 → ℤ))
    (S : Finset IntMatrix) (hS : ∀ A ∈ S, A *ᵥ x = 0 ∧ ∀ i, A i ∈ L)
    (W : IntMatrix → ℝ) :
    ∑ u ∈ rowFamily x L S hS, W ((rowsEquiv x L).symm u).val =
      ∑ A ∈ S, W A := by
  classical
  rw [rowFamily, Finset.sum_image]
  · simp only [Equiv.symm_apply_apply]
    exact Finset.sum_attach S W
  · intro A hA B hB h
    apply Subtype.ext
    exact congrArg (fun M : RowMatrices x L => M.val) ((rowsEquiv x L).injective h)

theorem rowFamily_norm_le_four_mul (x : Fin 3 → ℤ)
    (L : Submodule ℤ (Fin 3 → ℤ)) (S : Finset IntMatrix)
    (hS : ∀ A ∈ S, A *ᵥ x = 0 ∧ ∀ i, A i ∈ L)
    {N : ℝ} (hN : 0 ≤ N)
    (hbound : ∀ A ∈ S, ∀ i j, |(A i j : ℝ)| ≤ 2 * N) :
    ∀ u ∈ rowFamily x L S hS, ∀ i, ‖(u i : plane x)‖ ≤ 4 * N := by
  intro u hu i
  have hm := (mem_rowFamily x L S hS u).mp hu
  have h := rowsEquiv_norm_le_four_mul x L ((rowsEquiv x L).symm u) i hN
    (hbound _ hm i)
  change ‖u i‖ ≤ 4 * N
  simpa only [Equiv.apply_symm_apply] using h

theorem rowFamily_independent_of_projections (x : Fin 3 → ℤ)
    (L : Submodule ℤ (Fin 3 → ℤ)) (S : Finset IntMatrix)
    (hS : ∀ A ∈ S, A *ᵥ x = 0 ∧ ∀ i, A i ∈ L)
    (hproj : ∀ A ∈ S, ∃ s t : Fin 3, A 2 s ≠ 0 ∧ A 2 t ≠ 0 ∧
      PlaneRowTransport.projectedColumn A s ≠ PlaneRowTransport.projectedColumn A t) :
    ∀ u ∈ rowFamily x L S hS, ∃ i j : Fin 3,
      LinearIndependent ℝ ![(u i : plane x), (u j : plane x)] := by
  intro u hu
  have hm := (mem_rowFamily x L S hS u).mp hu
  obtain ⟨s, t, hs, ht, hne⟩ := hproj _ hm
  have h := rowsEquiv_independent_of_projections x L ((rowsEquiv x L).symm u)
    s t hs ht hne
  simpa only [Equiv.apply_symm_apply] using h

end Problem355.RowLatticeMatrices

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.AffineShellCount ===
section

namespace OAI


namespace Problem355.ZeroShell

open scoped BigOperators

theorem affine_shell_sum_le {α : Type*} (S : Finset α)
    (f g len J : α → ℝ) (R I A C : ℝ)
    (hR : 0 < R) (hI : 0 < I) (hA : 0 ≤ A)
    (hg : ∀ x ∈ S, 0 < g x) (hlen : ∀ x ∈ S, R ≤ len x)
    (hJ : ∀ x ∈ S, J x = I * len x / g x)
    (hf : ∀ x ∈ S, f x ≤ A / (J x) ^ 3)
    (hmoment : ∑ x ∈ S, (g x) ^ 3 ≤ C * R ^ 3 * I) :
    ∑ x ∈ S, f x ≤ A * C / I ^ 2 := by
  have hpoint : ∀ x ∈ S, f x ≤ (A / (I ^ 3 * R ^ 3)) * (g x) ^ 3 := by
    intro x hx
    have hgx := hg x hx
    have hlx : 0 < len x := lt_of_lt_of_le hR (hlen x hx)
    have hlen3 : R ^ 3 ≤ (len x) ^ 3 := pow_le_pow_left₀ hR.le (hlen x hx) 3
    have hden : I ^ 3 * R ^ 3 ≤ I ^ 3 * (len x) ^ 3 :=
      mul_le_mul_of_nonneg_left hlen3 (pow_nonneg hI.le 3)
    calc
      f x ≤ A / (J x) ^ 3 := hf x hx
      _ = (A * (g x) ^ 3) / (I ^ 3 * (len x) ^ 3) := by
        rw [hJ x hx]
        field_simp
      _ ≤ (A * (g x) ^ 3) / (I ^ 3 * R ^ 3) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = (A / (I ^ 3 * R ^ 3)) * (g x) ^ 3 := by ring
  calc
    (∑ x ∈ S, f x) ≤ ∑ x ∈ S, (A / (I ^ 3 * R ^ 3)) * (g x) ^ 3 :=
      Finset.sum_le_sum hpoint
    _ = (A / (I ^ 3 * R ^ 3)) * ∑ x ∈ S, (g x) ^ 3 := by rw [Finset.mul_sum]
    _ ≤ (A / (I ^ 3 * R ^ 3)) * (C * R ^ 3 * I) :=
      mul_le_mul_of_nonneg_left hmoment (by positivity)
    _ = A * C / I ^ 2 := by
      field_simp

theorem uniform_shell_sum_le {α : Type*} (S : Finset α)
    (f g len J : α → ℝ) (R I A C H : ℝ)
    (hR : 0 < R) (hI : 0 < I) (hA : 0 ≤ A) (hH : 0 ≤ H)
    (hg : ∀ x ∈ S, 0 < g x) (hlen : ∀ x ∈ S, R ≤ len x)
    (hJ : ∀ x ∈ S, J x = I * len x / g x)
    (hf : ∀ x ∈ S, f x ≤ A / (J x) ^ 3)
    (hdivisor : ∀ x ∈ S, (g x) ^ 3 ≤ H * I)
    (hcard : (S.card : ℝ) ≤ C * R ^ 3) :
    ∑ x ∈ S, f x ≤ A * (C * H) / I ^ 2 := by
  apply affine_shell_sum_le S f g len J R I A (C * H) hR hI hA hg hlen hJ hf
  calc
    (∑ x ∈ S, (g x) ^ 3) ≤ ∑ _x ∈ S, H * I := Finset.sum_le_sum hdivisor
    _ = (S.card : ℝ) * (H * I) := by simp [nsmul_eq_mul]
    _ ≤ (C * R ^ 3) * (H * I) := mul_le_mul_of_nonneg_right hcard (mul_nonneg hH hI.le)
    _ = C * H * R ^ 3 * I := by ring

end Problem355.ZeroShell

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.LatticeSplit ===
section

namespace OAI

namespace Problem355.LatticeSplit
open Module

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

public def kernelProdEquiv (f : M →ₗ[R] R) (u : M) (hu : f u = 1) :
    M ≃ₗ[R] (LinearMap.ker f) × R where
  toFun x := (⟨x - f x • u, by simp [LinearMap.mem_ker, hu]⟩, f x)
  invFun p := (p.1 : M) + p.2 • u
  left_inv x := sub_add_cancel x (f x • u)
  right_inv p := by
    rcases p with ⟨⟨w, hw⟩, t⟩
    have hw' : f w = 0 := hw
    ext <;> simp [hw', hu]
  map_add' x y := by
    apply Prod.ext
    · apply Subtype.ext
      change x + y - f (x + y) • u = (x - f x • u) + (y - f y • u)
      simp only [map_add, add_smul]
      abel
    · exact f.map_add x y
  map_smul' a x := by
    ext <;> simp [smul_sub, smul_smul]

@[simp] theorem kernelProdEquiv_snd (f : M →ₗ[R] R) (u : M) (hu : f u = 1)
    (x : M) : (kernelProdEquiv f u hu x).2 = f x := rfl

@[simp] theorem kernelProdEquiv_fst_coe (f : M →ₗ[R] R) (u : M) (hu : f u = 1)
    (x : M) : ((kernelProdEquiv f u hu x).1 : M) = x - f x • u := rfl

@[simp] theorem kernelProdEquiv_symm_apply (f : M →ₗ[R] R) (u : M)
    (hu : f u = 1) (p : LinearMap.ker f × R) :
    (kernelProdEquiv f u hu).symm p = (p.1 : M) + p.2 • u := rfl

theorem existsUnique_kernel_component (f : M →ₗ[R] R) (u : M) (hu : f u = 1)
    (x : M) : ∃! w : LinearMap.ker f, x = (w : M) + f x • u := by
  refine ⟨(kernelProdEquiv f u hu x).1, ?_, ?_⟩
  · simp
  · intro w hw
    apply Subtype.ext
    change (w : M) = x - f x • u
    exact eq_sub_iff_add_eq.mpr hw.symm

public noncomputable def extendKernelBasis {ι : Type*} (f : M →ₗ[R] R) (u : M) (hu : f u = 1)
    (b : Basis ι R (LinearMap.ker f)) : Basis (ι ⊕ Unit) R M :=
  (b.prod (Basis.singleton Unit R)).map (kernelProdEquiv f u hu).symm

@[simp] theorem extendKernelBasis_inl {ι : Type*} (f : M →ₗ[R] R)
    (u : M) (hu : f u = 1) (b : Basis ι R (LinearMap.ker f)) (i : ι) :
    extendKernelBasis f u hu b (Sum.inl i) = (b i : M) := by
  simp [extendKernelBasis]

@[simp] theorem extendKernelBasis_inr {ι : Type*} (f : M →ₗ[R] R)
    (u : M) (hu : f u = 1) (b : Basis ι R (LinearMap.ker f)) (i : Unit) :
    extendKernelBasis f u hu b (Sum.inr i) = u := by
  simp [extendKernelBasis]

@[simp] theorem extendKernelBasis_repr_inr {ι : Type*} (f : M →ₗ[R] R)
    (u : M) (hu : f u = 1) (b : Basis ι R (LinearMap.ker f))
    (x : M) (i : Unit) :
    (extendKernelBasis f u hu b).repr x (Sum.inr i) = f x := by
  simp [extendKernelBasis]

public def restrictedKernelEquiv (L : Submodule R M) (f : M →ₗ[R] R) :
    LinearMap.ker (f.comp L.subtype) ≃ₗ[R] ↥(L ⊓ LinearMap.ker f) where
  toFun x := ⟨x.1.1, x.1.2, x.2⟩
  invFun x := ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem restrictedKernelEquiv_apply_coe
    (L : Submodule R M) (f : M →ₗ[R] R)
    (x : LinearMap.ker (f.comp L.subtype)) :
    (restrictedKernelEquiv L f x : M) = x.1 := rfl

variable {A : Type*} [AddCommGroup A]

public def divideIntFunctional (f : A →ₗ[ℤ] ℤ) (g : ℤ) (hdiv : ∀ x, g ∣ f x) :
    A →ₗ[ℤ] ℤ where
  toFun x := f x / g
  map_add' x y := by
    simp only [map_add]
    exact Int.add_ediv_of_dvd_left (hdiv x)
  map_smul' a x := by
    simp only [map_smul, smul_eq_mul, RingHom.id_apply]
    exact Int.mul_ediv_assoc a (hdiv x)

@[simp] theorem divideIntFunctional_apply (f : A →ₗ[ℤ] ℤ) (g : ℤ)
    (hdiv : ∀ x, g ∣ f x) (x : A) :
    divideIntFunctional f g hdiv x = f x / g := rfl

theorem ker_divideIntFunctional (f : A →ₗ[ℤ] ℤ) (g : ℤ)
    (hdiv : ∀ x, g ∣ f x) :
    LinearMap.ker (divideIntFunctional f g hdiv) = LinearMap.ker f := by
  ext x
  simp only [LinearMap.mem_ker, divideIntFunctional_apply]
  constructor
  · intro hx
    have h := Int.ediv_mul_cancel (hdiv x)
    rw [hx, zero_mul] at h
    exact h.symm
  · intro hx
    simp [hx]

public def integerKernelProdEquiv (f : A →ₗ[ℤ] ℤ) (g : ℤ) (hg : g ≠ 0)
    (hdiv : ∀ x, g ∣ f x) (u : A) (hu : f u = g) :
    A ≃ₗ[ℤ] (LinearMap.ker f) × ℤ where
  toFun x := (⟨x - (f x / g) • u, by
    simp only [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, hu]
    exact sub_eq_zero.mpr (Int.ediv_mul_cancel (hdiv x)).symm⟩, f x / g)
  invFun p := (p.1 : A) + p.2 • u
  left_inv x := sub_add_cancel x ((f x / g) • u)
  right_inv p := by
    rcases p with ⟨⟨w, hw⟩, t⟩
    have hw' : f w = 0 := hw
    have ht : f (w + t • u) / g = t := by
      simp only [map_add, map_smul, hw', hu, smul_eq_mul, zero_add]
      rw [mul_comm, Int.mul_ediv_cancel_left _ hg]
    apply Prod.ext
    · apply Subtype.ext
      change w + t • u - (f (w + t • u) / g) • u = w
      rw [ht]
      abel
    · exact ht
  map_add' x y := by
    have h := (divideIntFunctional f g hdiv).map_add x y
    change (f (x + y) / g) = (f x / g) + (f y / g) at h
    apply Prod.ext
    · apply Subtype.ext
      change x + y - (f (x + y) / g) • u =
        (x - (f x / g) • u) + (y - (f y / g) • u)
      rw [h, add_smul]
      abel
    · exact h
  map_smul' a x := by
    have h := (divideIntFunctional f g hdiv).map_smul a x
    change (f (a • x) / g) = a * (f x / g) at h
    apply Prod.ext
    · apply Subtype.ext
      change a • x - (f (a • x) / g) • u = a • (x - (f x / g) • u)
      rw [h, smul_sub, smul_smul]
    · exact h

@[simp] theorem integerKernelProdEquiv_snd
    (f : A →ₗ[ℤ] ℤ) (g : ℤ) (hg : g ≠ 0) (hdiv : ∀ x, g ∣ f x)
    (u : A) (hu : f u = g) (x : A) :
    (integerKernelProdEquiv f g hg hdiv u hu x).2 = f x / g := rfl

@[simp] theorem integerKernelProdEquiv_fst_coe
    (f : A →ₗ[ℤ] ℤ) (g : ℤ) (hg : g ≠ 0) (hdiv : ∀ x, g ∣ f x)
    (u : A) (hu : f u = g) (x : A) :
    ((integerKernelProdEquiv f g hg hdiv u hu x).1 : A) = x - (f x / g) • u := rfl

@[simp] theorem integerKernelProdEquiv_symm_apply
    (f : A →ₗ[ℤ] ℤ) (g : ℤ) (hg : g ≠ 0) (hdiv : ∀ x, g ∣ f x)
    (u : A) (hu : f u = g) (p : LinearMap.ker f × ℤ) :
    (integerKernelProdEquiv f g hg hdiv u hu).symm p = (p.1 : A) + p.2 • u := rfl

public noncomputable def extendIntegerKernelBasis {ι : Type*}
    (f : A →ₗ[ℤ] ℤ) (g : ℤ) (hg : g ≠ 0) (hdiv : ∀ x, g ∣ f x)
    (u : A) (hu : f u = g) (b : Basis ι ℤ (LinearMap.ker f)) :
    Basis (ι ⊕ Unit) ℤ A :=
  (b.prod (Basis.singleton Unit ℤ)).map (integerKernelProdEquiv f g hg hdiv u hu).symm

@[simp] theorem extendIntegerKernelBasis_inl {ι : Type*}
    (f : A →ₗ[ℤ] ℤ) (g : ℤ) (hg : g ≠ 0) (hdiv : ∀ x, g ∣ f x)
    (u : A) (hu : f u = g) (b : Basis ι ℤ (LinearMap.ker f)) (i : ι) :
    extendIntegerKernelBasis f g hg hdiv u hu b (Sum.inl i) = (b i : A) := by
  simp [extendIntegerKernelBasis]

@[simp] theorem extendIntegerKernelBasis_inr {ι : Type*}
    (f : A →ₗ[ℤ] ℤ) (g : ℤ) (hg : g ≠ 0) (hdiv : ∀ x, g ∣ f x)
    (u : A) (hu : f u = g) (b : Basis ι ℤ (LinearMap.ker f)) (i : Unit) :
    extendIntegerKernelBasis f g hg hdiv u hu b (Sum.inr i) = u := by
  simp [extendIntegerKernelBasis]

@[simp] theorem extendIntegerKernelBasis_repr_inr {ι : Type*}
    (f : A →ₗ[ℤ] ℤ) (g : ℤ) (hg : g ≠ 0) (hdiv : ∀ x, g ∣ f x)
    (u : A) (hu : f u = g) (b : Basis ι ℤ (LinearMap.ker f))
    (x : A) (i : Unit) :
    (extendIntegerKernelBasis f g hg hdiv u hu b).repr x (Sum.inr i) = f x / g := by
  simp [extendIntegerKernelBasis]

theorem exists_positive_image_generator (f : A →ₗ[ℤ] ℤ) (hf : f ≠ 0) :
    ∃ g : ℤ, 0 < g ∧ (∀ x, g ∣ f x) ∧ ∃ u : A, f u = g := by
  let g := Submodule.IsPrincipal.generator (LinearMap.range f)
  have hdiv : ∀ x, g ∣ f x := fun x =>
    (Submodule.IsPrincipal.mem_iff_generator_dvd (LinearMap.range f)).mp ⟨x, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, f u = g := Submodule.IsPrincipal.generator_mem (LinearMap.range f)
  have hg : g ≠ 0 := by
    intro hg
    apply hf
    ext x
    have h := hdiv x
    simpa [hg] using h
  by_cases hpos : 0 < g
  · exact ⟨g, hpos, hdiv, u, hu⟩
  · refine ⟨-g, by omega, ?_, -u, ?_⟩
    · intro x
      simpa only [neg_dvd] using hdiv x
    · simp [hu]

theorem finrank_kernel_add_one [Module.Free ℤ A] [Module.Finite ℤ A]
    (f : A →ₗ[ℤ] ℤ) (g : ℤ) (hg : g ≠ 0) (hdiv : ∀ x, g ∣ f x)
    (u : A) (hu : f u = g) :
    Module.finrank ℤ (LinearMap.ker f) + 1 = Module.finrank ℤ A := by
  have h := (integerKernelProdEquiv f g hg hdiv u hu).finrank_eq
  simpa only [Module.finrank_prod, Module.finrank_self] using h.symm

public noncomputable def integerKernelBasisFin [Module.Free ℤ A] [Module.Finite ℤ A]
    (f : A →ₗ[ℤ] ℤ) (g : ℤ) (hg : g ≠ 0) (hdiv : ∀ x, g ∣ f x)
    (u : A) (hu : f u = g) (n : ℕ) (hdim : Module.finrank ℤ A = n + 1) :
    Basis (Fin n) ℤ (LinearMap.ker f) := by
  apply Module.finBasisOfFinrankEq
  have h := finrank_kernel_add_one f g hg hdiv u hu
  omega

theorem finrank_kernel_add_one_of_ne_zero [Module.Free ℤ A] [Module.Finite ℤ A]
    (f : A →ₗ[ℤ] ℤ) (hf : f ≠ 0) :
    Module.finrank ℤ (LinearMap.ker f) + 1 = Module.finrank ℤ A := by
  obtain ⟨g, hg, hdiv, u, hu⟩ := exists_positive_image_generator f hf
  exact finrank_kernel_add_one f g (ne_of_gt hg) hdiv u hu

theorem exists_plane_kernel_basis (f : (Fin 3 → ℤ) →ₗ[ℤ] ℤ) (hf : f ≠ 0) :
    Nonempty (Basis (Fin 2) ℤ (LinearMap.ker f)) := by
  obtain ⟨g, hg, hdiv, u, hu⟩ := exists_positive_image_generator f hf
  exact ⟨integerKernelBasisFin f g (ne_of_gt hg) hdiv u hu 2 (by simp)⟩

theorem finrank_eq_of_scalar_containment [Module.Free ℤ A] [Module.Finite ℤ A]
    (L : Submodule ℤ A) (E : ℤ) (hE : E ≠ 0) (hEL : ∀ x : A, E • x ∈ L) :
    Module.finrank ℤ L = Module.finrank ℤ A := by
  let j : A →ₗ[ℤ] L := (LinearMap.lsmul ℤ A E).codRestrict L hEL
  have hj : Function.Injective j := by
    intro x y h
    apply LinearMap.lsmul_injective hE
    exact congrArg Subtype.val h
  exact le_antisymm L.finrank_le (LinearMap.finrank_le_finrank_of_injective hj)

theorem index_ne_zero_of_scalar_containment [Module.Free ℤ A] [Module.Finite ℤ A]
    (L : Submodule ℤ A) (E : ℤ) (hE : E ≠ 0) (hEL : ∀ x : A, E • x ∈ L) :
    L.toAddSubgroup.index ≠ 0 := by
  let := L.finiteQuotientOfFreeOfRankEq (finrank_eq_of_scalar_containment L E hE hEL)
  change Nat.card (A ⧸ L) ≠ 0
  exact Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩

theorem exists_restricted_image_generator
    (L : Submodule ℤ A) (E : ℤ) (hE : E ≠ 0) (hEL : ∀ x : A, E • x ∈ L)
    (f : A →ₗ[ℤ] ℤ) (z : A) (hz : f z = 1) :
    ∃ g : ℤ, 0 < g ∧ g ∣ E ∧ (∀ v : L, g ∣ f v) ∧ ∃ u : L, f u = g := by
  let fr : L →ₗ[ℤ] ℤ := f.comp L.subtype
  let w : L := ⟨E • z, hEL z⟩
  have hw : fr w = E := by
    change f (E • z) = E
    simp [hz]
  have hf : fr ≠ 0 := by
    intro h
    apply hE
    simpa only [hw, LinearMap.zero_apply] using LinearMap.congr_fun h w
  obtain ⟨g, hg, hdiv, u, hu⟩ := exists_positive_image_generator fr hf
  refine ⟨g, hg, ?_, hdiv, u, hu⟩
  simpa only [hw] using hdiv w

theorem exists_restricted_kernel_basis [Module.Free ℤ A] [Module.Finite ℤ A]
    (L : Submodule ℤ A) (E : ℤ) (hE : E ≠ 0) (hEL : ∀ x : A, E • x ∈ L)
    (f : A →ₗ[ℤ] ℤ) (z : A) (hz : f z = 1)
    (n : ℕ) (hdim : Module.finrank ℤ A = n + 1) :
    Nonempty (Basis (Fin n) ℤ (LinearMap.ker (f.comp L.subtype))) := by
  obtain ⟨g, hg, _, hdiv, u, hu⟩ := exists_restricted_image_generator L E hE hEL f z hz
  exact ⟨integerKernelBasisFin (f.comp L.subtype) g (ne_of_gt hg) hdiv u hu n
    ((finrank_eq_of_scalar_containment L E hE hEL).trans hdim)⟩

end Problem355.LatticeSplit

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.PlaneCovolume ===
section

namespace OAI


noncomputable section

namespace Problem355.Lattice

open Module MeasureTheory
open scoped BigOperators Matrix

theorem covolume_sq_eq_det_gram
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] [DecidableEq ι]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) (o : OrthonormalBasis ι ℝ E) :
    ZLattice.covolume L ^ 2 = (Matrix.gram ℝ (fun i => (b i : E))).det := by
  have hvol : volume.real (ZSpan.fundamentalDomain o.toBasis) = 1 := by
    rw [measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped o.toBasis volume)]
    simp [Measure.real, o.volume_parallelepiped]
  have hcov := ZLattice.covolume_eq_det_mul_measureReal L volume b o.toBasis
  rw [hvol, mul_one] at hcov
  rw [hcov, sq_abs, Matrix.gram_eq_conjTranspose_mul o,
    Matrix.det_mul, Matrix.det_conjTranspose]
  simp only [Basis.det_apply, pow_two, star_trivial]
  rfl

theorem covolume_eq_sqrt_det_gram
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] [DecidableEq ι]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) (o : OrthonormalBasis ι ℝ E) :
    ZLattice.covolume L = Real.sqrt (Matrix.gram ℝ (fun i => (b i : E))).det := by
  rw [← covolume_sq_eq_det_gram L b o, Real.sqrt_sq (ZLattice.covolume_pos L volume).le]

theorem normal_smul_cross_eq_det_smul
    (u v w y : Fin 3 → ℝ)
    (hu : u ⬝ᵥ y = 0) (hv : v ⬝ᵥ y = 0) :
    (y ⬝ᵥ w) • (u ⨯₃ v) = (Matrix.det ![u, v, w]) • y := by
  have hz : (u ⨯₃ v) ⨯₃ y = 0 := by
    rw [cross_cross_eq_smul_sub_smul, hu, hv, zero_smul, zero_smul, sub_self]
  have h := cross_cross_eq_smul_sub_smul (u ⨯₃ v) y w
  rw [hz] at h
  have ht : (u ⨯₃ v) ⬝ᵥ w = Matrix.det ![u, v, w] := by
    rw [dotProduct_comm, triple_product_permutation, triple_product_eq_det]
  have hzero : (Matrix.det ![u, v, w]) • y - (y ⬝ᵥ w) • (u ⨯₃ v) = 0 := by
    simpa only [map_zero, LinearMap.zero_apply, ht] using h.symm
  exact (sub_eq_zero.mp hzero).symm

theorem cross_norm_eq_abs_det_mul_norm_div
    (u v w y : Fin 3 → ℝ)
    (hu : u ⬝ᵥ y = 0) (hv : v ⬝ᵥ y = 0) (hg : y ⬝ᵥ w ≠ 0) :
    ‖WithLp.toLp 2 (u ⨯₃ v)‖ =
      |Matrix.det ![u, v, w]| * ‖WithLp.toLp 2 y‖ / |y ⬝ᵥ w| := by
  have hn := congrArg (fun z : Fin 3 → ℝ => ‖WithLp.toLp 2 z‖)
    (normal_smul_cross_eq_det_smul u v w y hu hv)
  have hnorm : |y ⬝ᵥ w| * ‖WithLp.toLp 2 (u ⨯₃ v)‖ =
      |Matrix.det ![u, v, w]| * ‖WithLp.toLp 2 y‖ := by
    simpa only [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs] using hn
  apply (eq_div_iff (abs_ne_zero.mpr hg)).2
  simpa only [mul_comm] using hnorm

theorem det_gram_pair_eq_cross_norm_sq
    (u v : EuclideanSpace ℝ (Fin 3)) :
    (Matrix.gram ℝ ![u, v]).det =
      ‖WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp)‖ ^ 2 := by
  rw [Matrix.det_fin_two, ← real_inner_self_eq_norm_sq]
  simp only [Matrix.gram_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [cross_dot_cross]
  rw [dotProduct_comm v.ofLp u.ofLp]

theorem covolume_eq_cross_norm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis (Fin 2) ℤ L) (o : OrthonormalBasis (Fin 2) ℝ E)
    (f : E →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    ZLattice.covolume L =
      ‖WithLp.toLp 2 ((f (b 0)).ofLp ⨯₃ (f (b 1)).ofLp)‖ := by
  apply (sq_eq_sq₀ (ZLattice.covolume_pos L volume).le (norm_nonneg _)).mp
  rw [covolume_sq_eq_det_gram L b o, ← det_gram_pair_eq_cross_norm_sq]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.gram_apply, f.inner_map_map]

theorem covolume_eq_abs_det_mul_norm_div
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis (Fin 2) ℤ L)
    (f : E →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (w y : Fin 3 → ℝ)
    (h0 : (f (b 0)).ofLp ⬝ᵥ y = 0)
    (h1 : (f (b 1)).ofLp ⬝ᵥ y = 0) (hg : y ⬝ᵥ w ≠ 0) :
    ZLattice.covolume L =
      |Matrix.det ![(f (b 0)).ofLp, (f (b 1)).ofLp, w]| *
        ‖WithLp.toLp 2 y‖ / |y ⬝ᵥ w| := by
  have hdim : finrank ℝ E = 2 := by
    simpa using finrank_eq_card_basis (b.ofZLatticeBasis ℝ)
  let o := (stdOrthonormalBasis ℝ E).reindex (finCongr hdim)
  rw [covolume_eq_cross_norm L b o f]
  exact cross_norm_eq_abs_det_mul_norm_div _ _ w y h0 h1 hg

theorem covolume_eq_index_mul_norm_div
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis (Fin 2) ℤ L)
    (f : E →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (w y : Fin 3 → ℝ) (I g : ℝ)
    (h0 : (f (b 0)).ofLp ⬝ᵥ y = 0)
    (h1 : (f (b 1)).ofLp ⬝ᵥ y = 0)
    (hI : |Matrix.det ![(f (b 0)).ofLp, (f (b 1)).ofLp, w]| = I)
    (hg : y ⬝ᵥ w = g) (hgpos : 0 < g) :
    ZLattice.covolume L = I * ‖WithLp.toLp 2 y‖ / g := by
  rw [covolume_eq_abs_det_mul_norm_div L b f w y h0 h1
    (by rw [hg]; exact ne_of_gt hgpos), hI, hg, abs_of_pos hgpos]

theorem abs_det_int_basis_eq_index
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Submodule ℤ (ι → ℤ)) (b : Basis ι ℤ L) :
    |(Matrix.of (fun i j => ((b i : ι → ℤ) j : ℝ))).det| =
      (L.toAddSubgroup.index : ℝ) := by
  have h : L.toAddSubgroup.index =
      (Matrix.of (fun i => (b i : ι → ℤ))).det.natAbs := by
    simpa only [Pi.basisFun_det_apply] using
      AddSubgroup.index_eq_natAbs_det (Pi.basisFun ℤ ι) L.toAddSubgroup b
  rw [h, Nat.cast_natAbs, Int.cast_abs, Int.cast_det]
  rfl

theorem abs_det_sum_basis_eq_index
    (L : Submodule ℤ (Fin 3 → ℤ)) (b : Basis (Fin 2 ⊕ Unit) ℤ L) :
    |(Matrix.det ![(fun j => ((b (Sum.inl 0) : Fin 3 → ℤ) j : ℝ)),
      (fun j => ((b (Sum.inl 1) : Fin 3 → ℤ) j : ℝ)),
      (fun j => ((b (Sum.inr ()) : Fin 3 → ℤ) j : ℝ))])| =
        (L.toAddSubgroup.index : ℝ) := by
  let e : Fin 2 ⊕ Unit ≃ Fin 3 :=
    (Equiv.sumCongr (Equiv.refl (Fin 2)) (Equiv.ofUnique Unit (Fin 1))).trans finSumFinEquiv
  have h := abs_det_int_basis_eq_index L (b.reindex e)
  convert h using 1
  congr 2
  ext i j
  fin_cases i <;> simp [e, Basis.reindex_apply, finSumFinEquiv, Fin.addCases]

theorem euclidean_covolume_eq_det
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Submodule ℤ (EuclideanSpace ℝ ι)) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) :
    ZLattice.covolume L = |(Matrix.of (fun i => (b i : EuclideanSpace ℝ ι).ofLp)).det| := by
  let o := EuclideanSpace.basisFun ι ℝ
  have hvol : volume.real (ZSpan.fundamentalDomain o.toBasis) = 1 := by
    rw [measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped o.toBasis volume)]
    simp [Measure.real, o.volume_parallelepiped]
  rw [ZLattice.covolume_eq_det_mul_measureReal L volume b o.toBasis, hvol, mul_one]
  congr 1
  rw [Basis.det_apply]
  change (Matrix.of (fun i j => (b j : EuclideanSpace ℝ ι).ofLp i)).det = _
  exact Matrix.det_transpose _

end Problem355.Lattice

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.IntegralPlaneDeterminant ===
section

namespace OAI


noncomputable section

namespace Problem355.Lattice

open Module
open scoped Matrix

theorem abs_det_kernel_basis_extension
    (L : Submodule ℤ (Fin 3 → ℤ)) (f : L →ₗ[ℤ] ℤ)
    (g : ℤ) (hg : g ≠ 0) (hdiv : ∀ x, g ∣ f x)
    (u : L) (hu : f u = g) (b : Basis (Fin 2) ℤ (LinearMap.ker f)) :
    |Matrix.det ![(fun j => (((b 0 : L) : Fin 3 → ℤ) j : ℝ)),
      (fun j => (((b 1 : L) : Fin 3 → ℤ) j : ℝ)),
      (fun j => ((u : Fin 3 → ℤ) j : ℝ))]| = (L.toAddSubgroup.index : ℝ) := by
  simpa only [LatticeSplit.extendIntegerKernelBasis_inl,
    LatticeSplit.extendIntegerKernelBasis_inr] using
    abs_det_sum_basis_eq_index L
      (LatticeSplit.extendIntegerKernelBasis f g hg hdiv u hu b)

theorem abs_det_sum_basis_eq_one
    (b : Basis (Fin 2 ⊕ Unit) ℤ (Fin 3 → ℤ)) :
    |Matrix.det ![(fun j => (b (Sum.inl 0) j : ℝ)),
      (fun j => (b (Sum.inl 1) j : ℝ)),
      (fun j => (b (Sum.inr ()) j : ℝ))]| = 1 := by
  let bt : Basis (Fin 2 ⊕ Unit) ℤ (⊤ : Submodule ℤ (Fin 3 → ℤ)) :=
    b.map Submodule.topEquiv.symm
  simpa [bt] using abs_det_sum_basis_eq_index (⊤ : Submodule ℤ (Fin 3 → ℤ)) bt

theorem abs_det_primitive_kernel_basis_extension
    (f : (Fin 3 → ℤ) →ₗ[ℤ] ℤ) (u : Fin 3 → ℤ) (hu : f u = 1)
    (b : Basis (Fin 2) ℤ (LinearMap.ker f)) :
    |Matrix.det ![(fun j => ((b 0 : Fin 3 → ℤ) j : ℝ)),
      (fun j => ((b 1 : Fin 3 → ℤ) j : ℝ)), (fun j => (u j : ℝ))]| = 1 := by
  simpa only [LatticeSplit.extendKernelBasis_inl,
    LatticeSplit.extendKernelBasis_inr] using
    abs_det_sum_basis_eq_one (LatticeSplit.extendKernelBasis f u hu b)

end Problem355.Lattice

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.ExactPlaneCovolume ===
section

namespace OAI


noncomputable section

namespace Problem355.IntegralPlaneLattice

open Module
open scoped BigOperators Matrix

theorem lattice_covolume_of_equiv
    (y z : Fin 3 → ℤ) (hyz : ∑ i, y i * z i = 1)
    (e : integerPlane y ≃ₗ[ℤ] lattice y)
    (he : ∀ v, (((e v : lattice y) : plane y) :
      EuclideanSpace ℝ (Fin 3)) = castVec (v : Fin 3 → ℤ)) :
    ZLattice.covolume (lattice y) = ‖castVec y‖ := by
  let := isZLattice y z hyz
  let f : (Fin 3 → ℤ) →ₗ[ℤ] ℤ := integerDot y
  have hfz : f z = 1 := hyz
  have hf : f ≠ 0 := by
    intro h
    have hh := hfz
    rw [h] at hh
    norm_num at hh
  let bZ : Basis (Fin 2) ℤ f.ker :=
    Classical.choice (LatticeSplit.exists_plane_kernel_basis f hf)
  let b : Basis (Fin 2) ℤ (lattice y) := bZ.map e
  let emb := (plane y).subtypeₗᵢ
  have hb (i : Fin 2) : emb (b i) = castVec (bZ i : Fin 3 → ℤ) := by
    exact he (bZ i)
  have hdet : |Matrix.det ![(emb (b 0)).ofLp, (emb (b 1)).ofLp,
      (castVec z).ofLp]| = 1 := by
    rw [hb 0, hb 1]
    exact Lattice.abs_det_primitive_kernel_basis_extension f z hfz bZ
  have hzero (i : Fin 2) : (emb (b i)).ofLp ⬝ᵥ (castVec y).ofLp = 0 := by
    rw [dotProduct_comm]
    exact (b i : plane y).property
  have hheight : (castVec y).ofLp ⬝ᵥ (castVec z).ofLp = (1 : ℝ) := by
    change (∑ i, (y i : ℝ) * (z i : ℝ)) = 1
    exact_mod_cast hyz
  have h := Lattice.covolume_eq_index_mul_norm_div
    (lattice y) b emb (castVec z).ofLp (castVec y).ofLp
    1 1 (hzero 0) (hzero 1) hdet hheight (by norm_num)
  simpa only [one_mul, div_one, WithLp.toLp_ofLp] using h

theorem lattice_covolume (y z : Fin 3 → ℤ) (hyz : y ⬝ᵥ z = 1) :
    ZLattice.covolume (lattice y) = ‖castVec y‖ := by
  apply lattice_covolume_of_equiv y z hyz (kernelEquiv y)
  intro v
  rfl

theorem latticeIn_covolume
    (y z : Fin 3 → ℤ) (hyz : y ⬝ᵥ z = 1)
    (L : Submodule ℤ (Fin 3 → ℤ)) (E : ℤ) (hE : E ≠ 0)
    (hL : ∀ v : Fin 3 → ℤ, E • v ∈ L)
    (g : ℤ) (hg : 0 < g)
    (hdiv : ∀ v : L, g ∣ y ⬝ᵥ (v : Fin 3 → ℤ))
    (u : L) (hu : y ⬝ᵥ (u : Fin 3 → ℤ) = g) :
    ZLattice.covolume (latticeIn y L) =
      (L.toAddSubgroup.index : ℝ) * ‖castVec y‖ / (g : ℝ) := by
  let := latticeIn_isZLattice y z hyz L E hE hL
  let f := (integerDot y).comp L.subtype
  let e : f.ker ≃ₗ[ℤ] latticeIn y L :=
    (LatticeSplit.restrictedKernelEquiv L (integerDot y)).trans (kernelEquivIn y L)
  let bZ : Basis (Fin 2) ℤ f.ker :=
    (integerBasisIn y z hyz L E hE hL).map
      (LatticeSplit.restrictedKernelEquiv L (integerDot y)).symm
  let b : Basis (Fin 2) ℤ (latticeIn y L) := bZ.map e
  let emb := (plane y).subtypeₗᵢ
  have hb (i : Fin 2) : emb (b i) = castVec ((bZ i : L) : Fin 3 → ℤ) := by
    rfl
  have hdet : |Matrix.det ![(emb (b 0)).ofLp, (emb (b 1)).ofLp,
      (castVec (u : Fin 3 → ℤ)).ofLp]| = (L.toAddSubgroup.index : ℝ) := by
    rw [hb 0, hb 1]
    exact Lattice.abs_det_kernel_basis_extension L f g (ne_of_gt hg) hdiv u hu bZ
  have hzero (i : Fin 2) : (emb (b i)).ofLp ⬝ᵥ (castVec y).ofLp = 0 := by
    rw [dotProduct_comm]
    exact (b i : plane y).property
  have hheight : (castVec y).ofLp ⬝ᵥ (castVec (u : Fin 3 → ℤ)).ofLp = (g : ℝ) := by
    change (∑ i, (y i : ℝ) * ((u : Fin 3 → ℤ) i : ℝ)) = (g : ℝ)
    exact_mod_cast hu
  have h := Lattice.covolume_eq_index_mul_norm_div
    (latticeIn y L) b emb (castVec (u : Fin 3 → ℤ)).ofLp (castVec y).ofLp
    (L.toAddSubgroup.index : ℝ) (g : ℝ) (hzero 0) (hzero 1) hdet hheight
    (by exact_mod_cast hg)
  simpa only [WithLp.toLp_ofLp] using h

theorem exists_generator_covolume
    (y z : Fin 3 → ℤ) (hyz : y ⬝ᵥ z = 1)
    (L : Submodule ℤ (Fin 3 → ℤ)) (E : ℤ) (hE : E ≠ 0)
    (hL : ∀ v : Fin 3 → ℤ, E • v ∈ L) :
    ∃ g : ℤ, 0 < g ∧ g ∣ E ∧
      (∀ v : L, g ∣ y ⬝ᵥ (v : Fin 3 → ℤ)) ∧
      (∃ u : L, y ⬝ᵥ (u : Fin 3 → ℤ) = g) ∧
      ZLattice.covolume (latticeIn y L) =
        (L.toAddSubgroup.index : ℝ) * ‖castVec y‖ / (g : ℝ) := by
  let f := (integerDot y).comp L.subtype
  have hf : f ≠ 0 := by
    intro hf
    have he := LinearMap.congr_fun hf (⟨E • z, hL z⟩ : L)
    change integerDot y (E • z) = 0 at he
    rw [map_smul] at he
    change E * (y ⬝ᵥ z) = 0 at he
    rw [hyz, mul_one] at he
    exact hE he
  obtain ⟨g, hg, hdiv, u, hu⟩ := LatticeSplit.exists_positive_image_generator f hf
  have hgd : g ∣ E := by
    have h := hdiv (⟨E • z, hL z⟩ : L)
    change g ∣ integerDot y (E • z) at h
    rw [map_smul] at h
    change g ∣ E * (y ⬝ᵥ z) at h
    simpa only [hyz, mul_one] using h
  exact ⟨g, hg, hgd, hdiv, ⟨u, hu⟩,
    latticeIn_covolume y z hyz L E hE hL g hg hdiv u hu⟩

theorem latticeIn_covolume_of_index_ne_zero
    (y z : Fin 3 → ℤ) (hyz : y ⬝ᵥ z = 1)
    (L : Submodule ℤ (Fin 3 → ℤ)) (hindex : L.toAddSubgroup.index ≠ 0)
    (g : ℤ) (hg : 0 < g)
    (hdiv : ∀ v : L, g ∣ y ⬝ᵥ (v : Fin 3 → ℤ))
    (u : L) (hu : y ⬝ᵥ (u : Fin 3 → ℤ) = g) :
    ZLattice.covolume (latticeIn y L) =
      (L.toAddSubgroup.index : ℝ) * ‖castVec y‖ / (g : ℝ) := by
  apply latticeIn_covolume y z hyz L (L.toAddSubgroup.index : ℤ)
    (by exact_mod_cast hindex) _ g hg hdiv u hu
  intro v
  simpa using L.toAddSubgroup.nsmul_index_mem v

end Problem355.IntegralPlaneLattice

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.LatticePacking ===
section

namespace OAI


open MeasureTheory MeasureTheory.Measure Set
open scoped Pointwise ENNReal

namespace Problem355.LatticePacking

theorem card_mul_measure_le {G E : Type*} [AddGroup G]
    [MeasurableSpace G] [MeasurableSpace E] [AddAction G E]
    [MeasurableVAdd G E] (μ : Measure E) [VAddInvariantMeasure G E μ]
    {F T : Set E} (hF : IsAddFundamentalDomain G F μ)
    (A : Finset G) (hAT : ∀ a ∈ A, a +ᵥ F ⊆ T) :
    (A.card : ℝ≥0∞) * μ F ≤ μ T := by
  calc
    (A.card : ℝ≥0∞) * μ F = ∑ a ∈ A, μ (a +ᵥ F) := by
      simp [measure_vadd, nsmul_eq_mul]
    _ = μ (⋃ a ∈ A, a +ᵥ F) := by
      symm
      exact measure_biUnion_finset₀
        (fun a _ b _ hab => hF.aedisjoint hab)
        (fun a _ => hF.nullMeasurableSet.vadd a)
    _ ≤ μ T := measure_mono (iUnion_subset fun a => iUnion_subset (hAT a))

theorem card_mul_measure_le_closedBall {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsAddHaarMeasure μ]
    (L : AddSubgroup E) {F : Set E} (hF : IsAddFundamentalDomain L F μ)
    (A : Finset L) (c : E) (R D : ℝ)
    (hA : ∀ a ∈ A, (a : E) ∈ Metric.closedBall c R)
    (hFD : F ⊆ Metric.closedBall 0 D) :
    (A.card : ℝ≥0∞) * μ F ≤ μ (Metric.closedBall c (R + D)) := by
  apply card_mul_measure_le μ hF A
  intro a ha y hy
  obtain ⟨x, hx, rfl⟩ := hy
  have ha' : ‖(a : E) - c‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hA a ha
  have hx' : ‖x‖ ≤ D := by
    simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hFD hx
  change dist ((a : E) + x) c ≤ R + D
  rw [dist_eq_norm, show (a : E) + x - c = ((a : E) - c) + x by abel]
  exact (norm_add_le _ _).trans (add_le_add ha' hx')

theorem fundamentalDomain_subset_closedBall {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (b : Module.Basis ι ℝ E) :
    ZSpan.fundamentalDomain b ⊆ Metric.closedBall 0 (∑ i, ‖b i‖) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
  calc
    ‖x‖ = ‖∑ i, b.repr x i • b i‖ := congrArg norm (b.sum_repr x).symm
    _ ≤ ∑ i, ‖b.repr x i • b i‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖b i‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hx i).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hx i).2.le

theorem card_mul_measure_le_basis {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] (μ : Measure E) [IsAddHaarMeasure μ]
    (b : Module.Basis ι ℝ E)
    (A : Finset (Submodule.span ℤ (Set.range b))) (c : E) (R : ℝ)
    (hA : ∀ a ∈ A, (a : E) ∈ Metric.closedBall c R) :
    (A.card : ℝ≥0∞) * μ (ZSpan.fundamentalDomain b) ≤
      μ (Metric.closedBall c (R + ∑ i, ‖b i‖)) := by
  exact card_mul_measure_le_closedBall μ
    (Submodule.span ℤ (Set.range b)).toAddSubgroup
    (ZSpan.isAddFundamentalDomain' b μ) A c R _ hA
    (fundamentalDomain_subset_closedBall b)

theorem plane_card_mul_area_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (b : Module.Basis (Fin 2) ℝ E)
    (A : Finset (Submodule.span ℤ (Set.range b)))
    (c : E) (R : ℝ) (hR : 0 ≤ R)
    (hA : ∀ a ∈ A, (a : E) ∈ Metric.closedBall c R)
    (hb : ∀ i, ‖b i‖ ≤ R) :
    (A.card : ℝ) * volume.real (ZSpan.fundamentalDomain b) ≤
      9 * Real.pi * R ^ 2 := by
  have hFD : ZSpan.fundamentalDomain b ⊆ Metric.closedBall 0 (2 * R) := by
    refine (fundamentalDomain_subset_closedBall b).trans (Metric.closedBall_subset_closedBall ?_)
    simpa [Fin.sum_univ_two, two_mul] using add_le_add (hb 0) (hb 1)
  have h := card_mul_measure_le_closedBall volume
    (Submodule.span ℤ (Set.range b)).toAddSubgroup
    (ZSpan.isAddFundamentalDomain' b volume) A c R (2 * R) hA hFD
  have hdim : Module.finrank ℝ E = 2 := by
    rw [Module.finrank_eq_card_basis b]
    simp
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hvol : volume (Metric.closedBall c (R + 2 * R)) =
      ENNReal.ofReal (R + 2 * R) ^ 2 * ENNReal.ofReal Real.pi := by
    simpa [hdim] using InnerProductSpace.volume_closedBall_of_dim_even
      (k := 1) (by simpa using hdim) c (R + 2 * R)
  rw [hvol] at h
  have h' := ENNReal.toReal_mono (by finiteness) h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ R + 2 * R),
    ENNReal.toReal_ofReal Real.pi_pos.le] at h'
  change (A.card : ℝ) * (volume (ZSpan.fundamentalDomain b)).toReal ≤ _
  nlinarith [h']

theorem card_le_relIndex_mul {E : Type*} [NormedAddCommGroup E]
    (H L : AddSubgroup E) [Finite (L ⧸ H.addSubgroupOf L)]
    (A : Finset L) (c : E) (R C : ℝ)
    (hA : ∀ a ∈ A, (a : E) ∈ Metric.closedBall c R)
    (hH : ∀ (B : Finset H) (d : E),
      (∀ b ∈ B, (b : E) ∈ Metric.closedBall d R) → (B.card : ℝ) ≤ C) :
    (A.card : ℝ) ≤ (H.relIndex L : ℝ) * C := by
  classical
  let Q := L ⧸ H.addSubgroupOf L
  let : Fintype Q := Fintype.ofFinite Q
  let f : L → Q := QuotientAddGroup.mk
  have hfiber (q : Q) : ((A.filter fun a => f a = q).card : ℝ) ≤ C := by
    let S := A.filter fun a => f a = q
    have hmem (a : L) (ha : a ∈ S) : (a - q.out : L) ∈ H.addSubgroupOf L := by
      apply QuotientAddGroup.eq_iff_sub_mem.mp
      exact (Finset.mem_filter.mp ha).2.trans (Quotient.out_eq q).symm
    let shift : {a // a ∈ S} → H := fun a =>
      ⟨(a.1 : E) - (q.out : E), hmem a.1 a.2⟩
    have hinj : Function.Injective shift := by
      intro a b hab
      apply Subtype.ext
      apply Subtype.ext
      simpa only [shift, sub_left_inj] using (congrArg Subtype.val hab)
    let B := S.attach.image shift
    have hcard : B.card = S.card :=
      (Finset.card_image_of_injective _ hinj).trans Finset.card_attach
    rw [← hcard]
    apply hH B (c - (q.out : E))
    intro b hb
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hb
    change dist ((a.1 : E) - (q.out : E)) (c - (q.out : E)) ≤ R
    simpa only [dist_sub_right, Metric.mem_closedBall] using hA a.1 (Finset.mem_filter.mp a.2).1
  have hdecomp : A.card = ∑ q : Q, (A.filter fun a => f a = q).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  calc
    (A.card : ℝ) = ∑ q : Q, ((A.filter fun a => f a = q).card : ℝ) := by
      rw [hdecomp, Nat.cast_sum]
    _ ≤ ∑ _q : Q, C := Finset.sum_le_sum (fun q _ => hfiber q)
    _ = (H.relIndex L : ℝ) * C := by
      simp [AddSubgroup.relIndex, AddSubgroup.index, Q, Nat.card_eq_fintype_card,
        nsmul_eq_mul]

theorem plane_card_le_of_short_basis {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis (Fin 2) ℝ E)
    (hbL : ∀ i, b i ∈ L)
    (A : Finset L) (c : E) (R : ℝ) (hR : 0 ≤ R)
    (hA : ∀ a ∈ A, (a : E) ∈ Metric.closedBall c R)
    (hb : ∀ i, ‖b i‖ ≤ R) :
    (A.card : ℝ) ≤ 9 * Real.pi * R ^ 2 / ZLattice.covolume L := by
  let H := Submodule.span ℤ (Set.range b)
  have hHL : H ≤ L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hbL i
  have hHpos : 0 < ZLattice.covolume H := ZLattice.covolume_pos H volume
  have hLpos : 0 < ZLattice.covolume L := ZLattice.covolume_pos L volume
  have hratio := ZLattice.covolume_div_covolume_eq_relIndex' H L hHL
  have hindex : H.toAddSubgroup.relIndex L.toAddSubgroup ≠ 0 := by
    intro hz
    rw [hz, Nat.cast_zero] at hratio
    exact (ne_of_gt (div_pos hHpos hLpos)) hratio
  let : Finite (L.toAddSubgroup ⧸ H.toAddSubgroup.addSubgroupOf L.toAddSubgroup) :=
    AddSubgroup.index_ne_zero_iff_finite.mp hindex
  have hbound : (A.card : ℝ) ≤
      (H.toAddSubgroup.relIndex L.toAddSubgroup : ℝ) *
        (9 * Real.pi * R ^ 2 / ZLattice.covolume H) := by
    apply card_le_relIndex_mul H.toAddSubgroup L.toAddSubgroup A c R _ hA
    intro B d hB
    apply (le_div_iff₀ hHpos).mpr
    have h := plane_card_mul_area_le b B d R hR hB hb
    have hvol : ZLattice.covolume H = volume.real (ZSpan.fundamentalDomain b) :=
      ZLattice.covolume_eq_measure_fundamentalDomain H volume
        (ZSpan.isAddFundamentalDomain b volume)
    rwa [hvol]
  exact calc
    (A.card : ℝ) ≤ (H.toAddSubgroup.relIndex L.toAddSubgroup : ℝ) *
        (9 * Real.pi * R ^ 2 / ZLattice.covolume H) := hbound
    _ = 9 * Real.pi * R ^ 2 / ZLattice.covolume L := by
      rw [← hratio]
      field_simp

theorem plane_card_le_of_short_independent {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hdim : Module.finrank ℝ E = 2)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (v : Fin 2 → E) (hv : LinearIndependent ℝ v) (hvL : ∀ i, v i ∈ L)
    (A : Finset L) (c : E) (R : ℝ) (hR : 0 ≤ R)
    (hA : ∀ a ∈ A, (a : E) ∈ Metric.closedBall c R)
    (hvn : ∀ i, ‖v i‖ ≤ R) :
    (A.card : ℝ) ≤ 9 * Real.pi * R ^ 2 / ZLattice.covolume L := by
  let b := basisOfLinearIndependentOfCardEqFinrank hv (by simpa using hdim.symm)
  apply plane_card_le_of_short_basis L b (by simpa [b] using hvL) A c R hR hA
  simpa [b] using hvn

theorem card_tuples_le_pow {α : Type*} [DecidableEq α] {m : ℕ}
    (A : Finset (Fin m → α)) (C : ℝ)
    (hA : ∀ i, ((A.image (fun a => a i)).card : ℝ) ≤ C) :
    (A.card : ℝ) ≤ C ^ m := by
  classical
  let B : Fin m → Finset α := fun i => A.image (fun a => a i)
  have hsub : A ⊆ Fintype.piFinset B := by
    intro a ha
    exact Fintype.mem_piFinset.mpr (fun i => Finset.mem_image.mpr ⟨a, ha, rfl⟩)
  have hcard : A.card ≤ ∏ i, (B i).card := by
    simpa only [Fintype.card_piFinset] using Finset.card_le_card hsub
  exact calc
    (A.card : ℝ) ≤ ∏ i, ((B i).card : ℝ) := by
      simpa only [Nat.cast_prod] using (Nat.cast_le (α := ℝ)).mpr hcard
    _ ≤ ∏ _i : Fin m, C :=
      Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun i _ => hA i)
    _ = C ^ m := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem plane_spanning_triples_card_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hdim : Module.finrank ℝ E = 2)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (A : Finset (Fin 3 → L)) (R : ℝ) (hR : 0 ≤ R)
    (hA : ∀ a ∈ A, ∀ i, ‖(a i : E)‖ ≤ R)
    (hpair : ∀ a ∈ A, ∃ i j : Fin 3,
      LinearIndependent ℝ ![(a i : E), (a j : E)]) :
    (A.card : ℝ) ≤ (9 * Real.pi * R ^ 2 / ZLattice.covolume L) ^ 3 := by
  classical
  by_cases hne : A.Nonempty
  · obtain ⟨a, ha⟩ := hne
    obtain ⟨i, j, hij⟩ := hpair a ha
    let v : Fin 2 → E := ![(a i : E), (a j : E)]
    have hvL : ∀ k, v k ∈ L := by
      intro k
      fin_cases k <;> exact Subtype.coe_prop _
    have hvn : ∀ k, ‖v k‖ ≤ R := by
      intro k
      fin_cases k
      · exact hA a ha i
      · exact hA a ha j
    let B : Fin 3 → Finset L := fun k => A.image (fun t => t k)
    have hB (k : Fin 3) : ((B k).card : ℝ) ≤
        9 * Real.pi * R ^ 2 / ZLattice.covolume L := by
      apply plane_card_le_of_short_independent hdim L v hij hvL (B k) 0 R hR _ hvn
      intro u hu
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
      simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hA t ht k
    exact card_tuples_le_pow A _ hB
  · have hzero : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst A
    simp only [Finset.card_empty, Nat.cast_zero]
    exact pow_nonneg (div_nonneg (by positivity) (ZLattice.covolume_pos L volume).le) 3

theorem affine_plane_card_le {P E : Type*}
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
    [MeasurableSpace P] [BorelSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : P →ₗᵢ[ℝ] E) (hdim : Module.finrank ℝ P = 2)
    (L : Submodule ℤ P) [DiscreteTopology L] [IsZLattice ℝ L]
    (v : Fin 2 → P) (hv : LinearIndependent ℝ v) (hvL : ∀ i, v i ∈ L)
    (A : Finset E) (R : ℝ) (hR : 0 ≤ R)
    (hA : ∀ a ∈ A, ‖a‖ ≤ R) (hvn : ∀ i, ‖v i‖ ≤ R)
    (hdiff : ∀ a ∈ A, ∀ b ∈ A, ∃ u : L, e (u : P) = a - b) :
    (A.card : ℝ) ≤ 36 * Real.pi * R ^ 2 / ZLattice.covolume L := by
  classical
  rcases A.eq_empty_or_nonempty with hzero | ⟨a0, ha0⟩
  · subst A
    simp only [Finset.card_empty, Nat.cast_zero]
    exact div_nonneg (by positivity) (ZLattice.covolume_pos L volume).le
  choose u hu using fun a : {a // a ∈ A} => hdiff a.1 a.2 a0 ha0
  have hinj : Function.Injective u := by
    intro a b hab
    have h := congrArg (fun w : L => e (w : P)) hab
    rw [hu a, hu b] at h
    exact Subtype.ext (sub_left_inj.mp h)
  let B : Finset L := A.attach.image u
  have hcard : B.card = A.card :=
    (Finset.card_image_of_injective _ hinj).trans Finset.card_attach
  have hB : ∀ b ∈ B, (b : P) ∈ Metric.closedBall 0 (2 * R) := by
    intro b hb
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hb
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero, ← e.norm_map (u a : P), hu a]
    exact (norm_sub_le _ _).trans (by linarith [hA a.1 a.2, hA a0 ha0])
  have hvn' : ∀ i, ‖v i‖ ≤ 2 * R := fun i => (hvn i).trans (by linarith)
  have hbound := plane_card_le_of_short_independent hdim L v hv hvL B 0 (2 * R)
    (by positivity) hB hvn'
  exact calc
    (A.card : ℝ) = (B.card : ℝ) := by rw [hcard]
    _ ≤ 9 * Real.pi * (2 * R) ^ 2 / ZLattice.covolume L := hbound
    _ = 36 * Real.pi * R ^ 2 / ZLattice.covolume L := by ring

theorem kernel_fiber_card_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ)
    (hdim : Module.finrank ℝ f.ker = 2)
    [DiscreteTopology (ZLattice.comap ℝ Λ f.ker.subtype)]
    [IsZLattice ℝ (ZLattice.comap ℝ Λ f.ker.subtype)]
    (v : Fin 2 → f.ker) (hv : LinearIndependent ℝ v)
    (hvΛ : ∀ i, (v i : E) ∈ Λ)
    (A : Finset E) (R c : ℝ) (hR : 0 ≤ R)
    (hA : ∀ a ∈ A, ‖a‖ ≤ R) (hvn : ∀ i, ‖v i‖ ≤ R)
    (hΛ : ∀ a ∈ A, a ∈ Λ) (hf : ∀ a ∈ A, f a = c) :
    (A.card : ℝ) ≤ 36 * Real.pi * R ^ 2 /
      ZLattice.covolume (ZLattice.comap ℝ Λ f.ker.subtype) := by
  apply affine_plane_card_le f.ker.subtypeₗᵢ hdim
    (ZLattice.comap ℝ Λ f.ker.subtype) v hv hvΛ A R hR hA hvn
  intro a ha b hb
  have hab : a - b ∈ f.ker := by
    rw [LinearMap.mem_ker, map_sub, hf a ha, hf b hb, sub_self]
  exact ⟨⟨⟨a - b, hab⟩, Λ.sub_mem (hΛ a ha) (hΛ b hb)⟩, rfl⟩

end Problem355.LatticePacking

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.DiagonalKernel ===
section

namespace OAI


namespace Problem355.DiagonalKernel

open scoped BigOperators Matrix

variable {R ι : Type*} [Semiring R] [Fintype ι] [DecidableEq ι]

public abbrev Kernel (A : Matrix ι ι R) := {x : ι → R // A.mulVec x = 0}

public def diagonalKernelEquiv (d : ι → R) :
    Kernel (Matrix.diagonal d) ≃ (∀ i, {x : R // d i * x = 0}) where
  toFun x i := ⟨x.1 i, by
    have h := congrFun x.2 i
    simpa only [Matrix.mulVec_diagonal, Pi.zero_apply] using h⟩
  invFun x := ⟨fun i => (x i).1, by
    funext i
    simpa only [Matrix.mulVec_diagonal, Pi.zero_apply] using (x i).2⟩
  left_inv x := by rfl
  right_inv x := by rfl

public def unitMulVecEquiv (Q : (Matrix ι ι R)ˣ) : (ι → R) ≃ (ι → R) where
  toFun := (Q : Matrix ι ι R).mulVec
  invFun := ((Q⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R).mulVec
  left_inv x := by
    rw [Matrix.mulVec_mulVec]
    simp
  right_inv x := by
    rw [Matrix.mulVec_mulVec]
    simp

public def changeKernelEquiv (A : Matrix ι ι R) (P Q : (Matrix ι ι R)ˣ) :
    Kernel ((P : Matrix ι ι R) * A * (Q : Matrix ι ι R)) ≃ Kernel A := by
  apply Equiv.subtypeEquiv (unitMulVecEquiv Q)
  intro x
  change (((P : Matrix ι ι R) * A * (Q : Matrix ι ι R)).mulVec x = 0) ↔
    A.mulVec ((Q : Matrix ι ι R).mulVec x) = 0
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact (Matrix.mulVec_injective_of_isUnit P.isUnit).eq_iff' (by simp)

theorem natCard_kernel_change (A : Matrix ι ι R) (P Q : (Matrix ι ι R)ˣ) :
    Nat.card (Kernel ((P : Matrix ι ι R) * A * (Q : Matrix ι ι R))) =
      Nat.card (Kernel A) :=
  Nat.card_congr (changeKernelEquiv A P Q)

section Cardinality

variable [Fintype R] [DecidableEq R]

theorem card_kernel_diagonal (d : ι → R) :
    Fintype.card (Kernel (Matrix.diagonal d)) =
      ∏ i, Fintype.card {x : R // d i * x = 0} := by
  classical
  rw [Fintype.card_congr (diagonalKernelEquiv d), Fintype.card_pi]

theorem card_kernel_change (A : Matrix ι ι R) (P Q : (Matrix ι ι R)ˣ) :
    Fintype.card (Kernel ((P : Matrix ι ι R) * A * (Q : Matrix ι ι R))) =
      Fintype.card (Kernel A) :=
  Fintype.card_congr (changeKernelEquiv A P Q)

theorem card_kernel_diagonal_three (D E : R) :
    Fintype.card (Kernel (Matrix.diagonal ![1, D, E])) =
      Fintype.card {x : R // D * x = 0} *
        Fintype.card {x : R // E * x = 0} := by
  rw [card_kernel_diagonal]
  simp [Fin.prod_univ_succ]
  exact Or.inl rfl

end Cardinality

theorem card_pow_annihilator (B j b : ℕ) [NeZero B] :
    Nat.card {x : ZMod (B ^ j) // (B : ZMod (B ^ j)) ^ b * x = 0} =
      B ^ min b j := by
  rcases le_total b j with h | h
  · simpa only [Nat.min_eq_left h] using zmod_card_pow_mul_eq_zero B j b h
  · simpa only [Nat.cast_pow, Nat.gcd_eq_left (pow_dvd_pow B h),
      Nat.min_eq_right h] using zmod_card_mul_eq_zero (B ^ j) (B ^ b)

theorem card_kernel_diagonal_prime_power (B j b e : ℕ) [NeZero B]
    (hje : j ≤ e) :
    Nat.card (Kernel (Matrix.diagonal
      ![1, (B : ZMod (B ^ j)) ^ b, (B : ZMod (B ^ j)) ^ e])) =
        B ^ (j + min b j) := by
  classical
  rw [Nat.card_eq_fintype_card, card_kernel_diagonal_three,
    ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    card_pow_annihilator, card_pow_annihilator,
    Nat.min_eq_right hje, pow_add]
  exact Nat.mul_comm _ _

theorem card_kernel_diagonal_prime_power_density (B j b e : ℕ) [NeZero B]
    (hje : j ≤ e) :
    Nat.card (Kernel (Matrix.diagonal
      ![1, (B : ZMod (B ^ j)) ^ b, (B : ZMod (B ^ j)) ^ e])) *
          B ^ (j + (j - b)) = (B ^ j) ^ 3 := by
  rw [card_kernel_diagonal_prime_power B j b e hje, ← pow_add, ← pow_mul]
  congr 1
  omega

theorem card_kernel_prime_power_density (B j b e : ℕ) [NeZero B]
    (hje : j ≤ e) (C : Matrix (Fin 3) (Fin 3) (ZMod (B ^ j)))
    (P Q : (Matrix (Fin 3) (Fin 3) (ZMod (B ^ j)))ˣ)
    (hC : C = (P : Matrix _ _ _) *
      Matrix.diagonal ![1, (B : ZMod (B ^ j)) ^ b, (B : ZMod (B ^ j)) ^ e] *
        (Q : Matrix _ _ _)) :
    Nat.card (Kernel C) * B ^ (j + (j - b)) = (B ^ j) ^ 3 := by
  rw [hC, natCard_kernel_change]
  exact card_kernel_diagonal_prime_power_density B j b e hje

theorem card_kernel_reduction_density (B k j b e : ℕ) [NeZero B]
    (hjk : j ≤ k) (hje : j ≤ e)
    (C : Matrix (Fin 3) (Fin 3) (ZMod (B ^ k)))
    (P Q : (Matrix (Fin 3) (Fin 3) (ZMod (B ^ k)))ˣ)
    (hC : C = (P : Matrix _ _ _) *
      Matrix.diagonal ![1, (B : ZMod (B ^ k)) ^ b, (B : ZMod (B ^ k)) ^ e] *
        (Q : Matrix _ _ _)) :
    Nat.card (Kernel (C.map
      (ZMod.castHom (pow_dvd_pow B hjk) (ZMod (B ^ j))))) *
        B ^ (j + (j - b)) = (B ^ j) ^ 3 := by
  let f : ZMod (B ^ k) →+* ZMod (B ^ j) :=
    ZMod.castHom (pow_dvd_pow B hjk) (ZMod (B ^ j))
  have hd : (Matrix.diagonal
      ![1, (B : ZMod (B ^ k)) ^ b, (B : ZMod (B ^ k)) ^ e]).map f =
      Matrix.diagonal ![1, (B : ZMod (B ^ j)) ^ b, (B : ZMod (B ^ j)) ^ e] := by
    ext i l
    by_cases h : i = l
    · subst l
      fin_cases i <;> simp
    · simp [h]
  apply card_kernel_prime_power_density B j b e hje (C.map f)
    (Units.map f.mapMatrix.toMonoidHom P) (Units.map f.mapMatrix.toMonoidHom Q)
  change C.map f = (P : Matrix _ _ _).map f *
    Matrix.diagonal ![1, (B : ZMod (B ^ j)) ^ b, (B : ZMod (B ^ j)) ^ e] *
      (Q : Matrix _ _ _).map f
  simpa only [Matrix.map_mul, hd] using congrArg (fun A => A.map f) hC

end Problem355.DiagonalKernel

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.LatticeShell ===
section

namespace OAI


namespace Problem355.LatticeShell

open Finset

theorem sum_powers_le_twice_last (B : ℝ) (hB : 2 ≤ B)
    (f : ℕ → ℕ) (hf : ∀ j, f j + 1 ≤ f (j + 1)) (e : ℕ) :
    ∑ j ∈ range (e + 1), B ^ f j ≤ 2 * B ^ f e := by
  have hB0 : 0 ≤ B := by linarith
  induction e with
  | zero =>
    simp only [zero_add, sum_range_one]
    linarith [pow_nonneg hB0 (f 0)]
  | succ e ih =>
    rw [sum_range_succ]
    have hstep : 2 * B ^ f e ≤ B ^ f (e + 1) := by
      calc
        2 * B ^ f e ≤ B * B ^ f e :=
          mul_le_mul_of_nonneg_right hB (pow_nonneg hB0 _)
        _ = B ^ (f e + 1) := by rw [pow_succ]; ring
        _ ≤ B ^ f (e + 1) := pow_le_pow_right₀ (by linarith) (hf e)
    linarith

theorem sum_divisor_exponents_le (B : ℝ) (hB : 2 ≤ B)
    (b e : ℕ) (hbe : b ≤ e) :
    ∑ j ∈ range (e + 1), B ^ (2 * j - (j - b)) ≤ 2 * B ^ (b + e) := by
  have hstep : ∀ j : ℕ,
      (2 * j - (j - b)) + 1 ≤ 2 * (j + 1) - (j + 1 - b) := by
    intro j
    omega
  have hlast : 2 * e - (e - b) = b + e := by omega
  simpa only [hlast] using
    sum_powers_le_twice_last B hB (fun j => 2 * j - (j - b)) hstep e

theorem card_box_residue_le {d : ℕ} (s : Finset (Fin d → ℤ))
    (lo hi q : ℤ) (hq : 0 < q) (r : Fin d → ℤ)
    (hbox : ∀ x ∈ s, ∀ i, lo ≤ x i ∧ x i ≤ hi)
    (hres : ∀ x ∈ s, ∀ i, x i % q = r i) :
    s.card ≤ (hi / q + 1 - lo / q).toNat ^ d := by
  classical
  let F : ↥s → (Fin d → ↥(Icc (lo / q) (hi / q))) := fun x i =>
    ⟨x.val i / q, mem_Icc.mpr
      ⟨Int.ediv_le_ediv hq (hbox x.val x.property i).1,
       Int.ediv_le_ediv hq (hbox x.val x.property i).2⟩⟩
  have hF : Function.Injective F := by
    intro x y hxy
    apply Subtype.ext
    funext i
    have hdiv : x.val i / q = y.val i / q :=
      congrArg Subtype.val (congrFun hxy i)
    calc
      x.val i = x.val i % q + q * (x.val i / q) :=
        (Int.emod_add_mul_ediv _ _).symm
      _ = y.val i % q + q * (y.val i / q) := by
        rw [hdiv, hres x.val x.property i, hres y.val y.property i]
      _ = y.val i := Int.emod_add_mul_ediv _ _
  have hc := Fintype.card_le_of_injective F hF
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin,
    Int.card_Icc] using hc

theorem symmetric_quotient_length_le (R q : ℕ) (hq : 0 < q) :
    ((R : ℤ) / q + 1 - (-(R : ℤ)) / q).toNat ≤ 2 * (R / q) + 2 := by
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  apply Int.toNat_le.mpr
  rw [Int.neg_ediv]
  have hs : (q : ℤ).sign = 1 := Int.sign_eq_one_of_pos hqz
  rw [hs]
  push_cast
  rw [← Int.natCast_ediv]
  split_ifs <;> omega

theorem card_symmetric_box_residue_le {d : ℕ} (s : Finset (Fin d → ℤ))
    (R q : ℕ) (hq : 0 < q) (r : Fin d → ℤ)
    (hbox : ∀ x ∈ s, ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ R)
    (hres : ∀ x ∈ s, ∀ i, x i % (q : ℤ) = r i) :
    s.card ≤ (2 * (R / q) + 2) ^ d := by
  calc
    s.card ≤ ((R : ℤ) / q + 1 - (-(R : ℤ)) / q).toNat ^ d :=
      card_box_residue_le s (-(R : ℤ)) R q (by exact_mod_cast hq) r hbox hres
    _ ≤ (2 * (R / q) + 2) ^ d :=
      Nat.pow_le_pow_left (symmetric_quotient_length_le R q hq) d

theorem card_symmetric_box_zmod_residue_le {d : ℕ}
    (s : Finset (Fin d → ℤ)) (R q : ℕ) (hq : 0 < q)
    (r : Fin d → ZMod q)
    (hbox : ∀ x ∈ s, ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ R)
    (hres : ∀ x ∈ s, ∀ i, (x i : ZMod q) = r i) :
    s.card ≤ (2 * (R / q) + 2) ^ d := by
  let : NeZero q := ⟨by omega⟩
  apply card_symmetric_box_residue_le s R q hq (fun i => ((r i).val : ℤ)) hbox
  intro x hx i
  rw [← ZMod.val_intCast, hres x hx i]

theorem card_symmetric_box_residues_le {d : ℕ}
    (s : Finset (Fin d → ℤ)) (R q : ℕ) (hq : 0 < q)
    (T : Finset (Fin d → ZMod q))
    (hbox : ∀ x ∈ s, ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ R)
    (hres : ∀ x ∈ s, (fun i => (x i : ZMod q)) ∈ T) :
    s.card ≤ (2 * (R / q) + 2) ^ d * T.card := by
  classical
  apply card_le_mul_card_image_of_maps_to hres
  intro r hr
  apply card_symmetric_box_zmod_residue_le _ R q hq r
  · intro x hx i
    exact hbox x (mem_filter.mp hx).1 i
  · intro x hx i
    exact congrFun (mem_filter.mp hx).2 i

theorem card_symmetric_box_residues_le_real {d : ℕ}
    (s : Finset (Fin d → ℤ)) (R q : ℕ) (hq : 0 < q) (hqR : q ≤ R)
    (T : Finset (Fin d → ZMod q))
    (hbox : ∀ x ∈ s, ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ R)
    (hres : ∀ x ∈ s, (fun i => (x i : ZMod q)) ∈ T) :
    (s.card : ℝ) ≤ (4 * (R : ℝ) / (q : ℝ)) ^ d * (T.card : ℝ) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hratio : 1 ≤ (R : ℝ) / (q : ℝ) := by
    apply (le_div_iff₀ hq0).mpr
    simpa using (show (q : ℝ) ≤ R by exact_mod_cast hqR)
  have hdiv : ((R / q : ℕ) : ℝ) ≤ (R : ℝ) / (q : ℝ) := Nat.cast_div_le
  have hfactor : ((2 * (R / q) + 2 : ℕ) : ℝ) ≤ 4 * (R : ℝ) / (q : ℝ) := by
    push_cast
    rw [mul_div_assoc]
    linarith
  have hcount : (s.card : ℝ) ≤
      ((2 * (R / q) + 2 : ℕ) : ℝ) ^ d * (T.card : ℝ) := by
    exact_mod_cast card_symmetric_box_residues_le s R q hq T hbox hres
  exact hcount.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hfactor d) (by positivity))

theorem card_symmetric_box_of_residue_density_le {d : ℕ}
    (s : Finset (Fin d → ℤ)) (R q : ℕ) (hq : 0 < q) (hqR : q ≤ R)
    (T : Finset (Fin d → ZMod q)) (D : ℝ) (hD : 0 < D)
    (hbox : ∀ x ∈ s, ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ R)
    (hres : ∀ x ∈ s, (fun i => (x i : ZMod q)) ∈ T)
    (hT : (T.card : ℝ) ≤ (q : ℝ) ^ d / D) :
    (s.card : ℝ) ≤ 4 ^ d * (R : ℝ) ^ d / D := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  calc
    (s.card : ℝ) ≤ (4 * (R : ℝ) / (q : ℝ)) ^ d * (T.card : ℝ) :=
      card_symmetric_box_residues_le_real s R q hq hqR T hbox hres
    _ ≤ (4 * (R : ℝ) / (q : ℝ)) ^ d * ((q : ℝ) ^ d / D) :=
      mul_le_mul_of_nonneg_left hT (by positivity)
    _ = 4 ^ d * (R : ℝ) ^ d / D := by
      rw [div_pow, mul_pow]
      field_simp

end Problem355.LatticeShell

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.ZeroMomentSum ===
section

namespace OAI


noncomputable section

open scoped BigOperators

namespace Problem355.ZeroMoment

theorem geometric_sum_le {B : ℝ} (hB : 2 ≤ B) (e : ℕ) :
    ∑ j ∈ Finset.range (e + 1), B ^ j ≤ 2 * B ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have hp : 0 ≤ B ^ e := pow_nonneg (by linarith) _
      nlinarith

theorem diagonal_sum_le {B : ℝ} (hB : 2 ≤ B) (b e : ℕ) :
    ∑ j ∈ Finset.range (e + 1), B ^ (2 * j - (j - b)) ≤
      2 * B ^ (b + e) := by
  have hB1 : 1 ≤ B := by linarith
  calc
    ∑ j ∈ Finset.range (e + 1), B ^ (2 * j - (j - b)) ≤
        ∑ j ∈ Finset.range (e + 1), B ^ (b + j) := by
      apply Finset.sum_le_sum
      intro j hj
      exact pow_le_pow_right₀ hB1 (by omega)
    _ = B ^ b * ∑ j ∈ Finset.range (e + 1), B ^ j := by
      simp_rw [pow_add]
      rw [Finset.mul_sum]
    _ ≤ B ^ b * (2 * B ^ e) :=
      mul_le_mul_of_nonneg_left (geometric_sum_le hB e) (by positivity)
    _ = 2 * B ^ (b + e) := by rw [pow_add]; ring

theorem cubic_moment_of_tail {α : Type*} [DecidableEq α]
    (S : Finset α) (v : α → ℕ) {B A : ℝ} (b e : ℕ)
    (hB : 2 ≤ B) (hA : 0 ≤ A)
    (hv : ∀ x ∈ S, v x ≤ e)
    (htail : ∀ j ≤ e,
      ((S.filter fun x => j ≤ v x).card : ℝ) ≤ A / B ^ (j + (j - b))) :
    ∑ x ∈ S, B ^ (3 * v x) ≤ 2 * A * B ^ (b + e) := by
  have hB0 : 0 < B := by linarith
  have hterm (x : α) (hx : x ∈ S) :
      B ^ (3 * v x) ≤ ∑ j ∈ Finset.range (e + 1),
        if j ≤ v x then B ^ (3 * j) else 0 := by
    have hmem : v x ∈ Finset.range (e + 1) := by
      simpa using Nat.lt_succ_of_le (hv x hx)
    simpa using Finset.single_le_sum
      (f := fun j => if j ≤ v x then B ^ (3 * j) else 0)
      (fun j hj => by split_ifs <;> positivity) hmem
  calc
    ∑ x ∈ S, B ^ (3 * v x) ≤
        ∑ x ∈ S, ∑ j ∈ Finset.range (e + 1),
          if j ≤ v x then B ^ (3 * j) else 0 :=
      Finset.sum_le_sum hterm
    _ = ∑ j ∈ Finset.range (e + 1),
        B ^ (3 * j) * ((S.filter fun x => j ≤ v x).card : ℝ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      rw [← Finset.sum_filter]
      simp [mul_comm]
    _ ≤ ∑ j ∈ Finset.range (e + 1),
        B ^ (3 * j) * (A / B ^ (j + (j - b))) := by
      apply Finset.sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_left (htail j (by simpa using hj))
      positivity
    _ = A * ∑ j ∈ Finset.range (e + 1), B ^ (2 * j - (j - b)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have he : 3 * j - (j + (j - b)) = 2 * j - (j - b) := by omega
      rw [← he, pow_sub₀ B hB0.ne' (by omega)]
      simp only [div_eq_mul_inv]
      ring
    _ ≤ A * (2 * B ^ (b + e)) :=
      mul_le_mul_of_nonneg_left (diagonal_sum_le hB b e) hA
    _ = 2 * A * B ^ (b + e) := by ring

end Problem355.ZeroMoment

end

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.LatticeMoment ===
section

namespace OAI


namespace Problem355.LatticeMoment

open Finset

theorem cubic_moment_of_residue_counts
    (S : Finset (Fin 3 → ℤ)) (v : (Fin 3 → ℤ) → ℕ)
    (B R b e : ℕ) (hB : 2 ≤ B) (hR : B ^ e ≤ R)
    (T : ∀ j : ℕ, Finset (Fin 3 → ZMod (B ^ j)))
    (hbox : ∀ x ∈ S, ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ R)
    (hv : ∀ x ∈ S, v x ≤ e)
    (hres : ∀ j ≤ e, ∀ x ∈ S, j ≤ v x →
      (fun i => (x i : ZMod (B ^ j))) ∈ T j)
    (hT : ∀ j ≤ e, ((T j).card : ℝ) ≤
      (B : ℝ) ^ (3 * j) / (B : ℝ) ^ (j + (j - b))) :
    ∑ x ∈ S, (B : ℝ) ^ (3 * v x) ≤
      128 * (R : ℝ) ^ 3 * (B : ℝ) ^ (b + e) := by
  classical
  have hB0 : 0 < B := by omega
  have hBR : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have htail : ∀ j ≤ e,
      ((S.filter fun x => j ≤ v x).card : ℝ) ≤
        (64 * (R : ℝ) ^ 3) / (B : ℝ) ^ (j + (j - b)) := by
    intro j hj
    have hq : 0 < B ^ j := pow_pos hB0 _
    have hqR : B ^ j ≤ R :=
      (Nat.pow_le_pow_right (by omega : 1 ≤ B) hj).trans hR
    have hdensity : ((T j).card : ℝ) ≤
        ((B ^ j : ℕ) : ℝ) ^ 3 / (B : ℝ) ^ (j + (j - b)) := by
      simpa only [Nat.cast_pow, ← pow_mul, Nat.mul_comm j 3] using hT j hj
    have hc := LatticeShell.card_symmetric_box_of_residue_density_le
      (S.filter fun x => j ≤ v x) R (B ^ j) hq hqR (T j)
      ((B : ℝ) ^ (j + (j - b))) (by positivity)
      (fun x hx i => hbox x (mem_filter.mp hx).1 i)
      (fun x hx => hres j hj x (mem_filter.mp hx).1 (mem_filter.mp hx).2)
      hdensity
    norm_num only [show (4 : ℝ) ^ 3 = 64 by norm_num] at hc
    exact hc
  calc
    ∑ x ∈ S, (B : ℝ) ^ (3 * v x) ≤
        2 * (64 * (R : ℝ) ^ 3) * (B : ℝ) ^ (b + e) :=
      ZeroMoment.cubic_moment_of_tail S v b e hBR (by positivity) hv htail
    _ = 128 * (R : ℝ) ^ 3 * (B : ℝ) ^ (b + e) := by ring

theorem cubic_divisor_moment_of_residue_counts
    (S : Finset (Fin 3 → ℤ)) (g : (Fin 3 → ℤ) → ℕ)
    (B R b e : ℕ) (hB : B.Prime) (hR : B ^ e ≤ R)
    (T : ∀ j : ℕ, Finset (Fin 3 → ZMod (B ^ j)))
    (hbox : ∀ x ∈ S, ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ R)
    (hg : ∀ x ∈ S, g x ∣ B ^ e)
    (hres : ∀ j ≤ e, ∀ x ∈ S, B ^ j ∣ g x →
      (fun i => (x i : ZMod (B ^ j))) ∈ T j)
    (hT : ∀ j ≤ e, ((T j).card : ℝ) ≤
      (B : ℝ) ^ (3 * j) / (B : ℝ) ^ (j + (j - b))) :
    ∑ x ∈ S, (g x : ℝ) ^ 3 ≤
      128 * (R : ℝ) ^ 3 * (B : ℝ) ^ (b + e) := by
  classical
  have hex : ∀ x : Fin 3 → ℤ, ∃ a ≤ e, x ∈ S → g x = B ^ a := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨a, ha, hga⟩ := (Nat.dvd_prime_pow hB).mp (hg x hx)
      exact ⟨a, ha, fun _ => hga⟩
    · exact ⟨0, Nat.zero_le _, fun h => (hx h).elim⟩
  choose v hv hgv using hex
  have hm := cubic_moment_of_residue_counts S v B R b e hB.two_le hR T hbox
    (fun x _ => hv x) (fun j hj x hx hjv => hres j hj x hx (by
      rw [hgv x hx]
      exact Nat.pow_dvd_pow B hjv)) hT
  calc
    ∑ x ∈ S, (g x : ℝ) ^ 3 = ∑ x ∈ S, (B : ℝ) ^ (3 * v x) := by
      apply sum_congr rfl
      intro x hx
      rw [hgv x hx, Nat.cast_pow, ← pow_mul, Nat.mul_comm (v x) 3]
    _ ≤ 128 * (R : ℝ) ^ 3 * (B : ℝ) ^ (b + e) := hm

end Problem355.LatticeMoment

end OAI
end


-- === MOD: OAI.Geometry.HeilbronnTriangle.IntegralKernelMoment (part 1) ===
section

namespace OAI


namespace Problem355.LatticeMoment

theorem cast_mulVec_eq_zero_of_dvd_rows {m d : ℕ}
    (C : Matrix (Fin m) (Fin d) ℤ) (x : Fin d → ℤ) (g q : ℕ)
    (hqg : q ∣ g) (hrows : ∀ i, (g : ℤ) ∣ (C.mulVec x) i) :
    (C.map (Int.castRingHom (ZMod q))).mulVec (fun i => (x i : ZMod q)) = 0 := by
  ext i
  have hqgz : (q : ℤ) ∣ (g : ℤ) := by exact_mod_cast hqg
  have hz : ((C.mulVec x) i : ZMod q) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr (hqgz.trans (hrows i))
  simpa [Matrix.mulVec, dotProduct] using hz

theorem cubic_divisor_moment_of_diagonal_reductions
    (S : Finset (Fin 3 → ℤ)) (g : (Fin 3 → ℤ) → ℕ)
    (C : Matrix (Fin 3) (Fin 3) ℤ)
    (B R b e : ℕ) (hB : B.Prime) (hR : B ^ e ≤ R)
    (hbox : ∀ x ∈ S, ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ R)
    (hg : ∀ x ∈ S, g x ∣ B ^ e)
    (hrows : ∀ x ∈ S, ∀ i, (g x : ℤ) ∣ (C.mulVec x) i)
    (hdiag : ∀ j ≤ e,
      ∃ P Q : (Matrix (Fin 3) (Fin 3) (ZMod (B ^ j)))ˣ,
        C.map (Int.castRingHom (ZMod (B ^ j))) =
          (P : Matrix _ _ _) * Matrix.diagonal
            ![1, (B : ZMod (B ^ j)) ^ b, (B : ZMod (B ^ j)) ^ e] *
              (Q : Matrix _ _ _)) :
    ∑ x ∈ S, (g x : ℝ) ^ 3 ≤
      128 * (R : ℝ) ^ 3 * (B : ℝ) ^ (b + e) := by
  classical
  let : NeZero B := ⟨hB.ne_zero⟩
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB.pos
  let T : ∀ j : ℕ, Finset (Fin 3 → ZMod (B ^ j)) := fun j =>
    Finset.univ.filter fun x => (C.map (Int.castRingHom (ZMod (B ^ j)))).mulVec x = 0
  apply cubic_divisor_moment_of_residue_counts S g B R b e hB hR T hbox hg
  · intro j hj x hx hjg
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      cast_mulVec_eq_zero_of_dvd_rows C x (g x) (B ^ j) hjg (hrows x hx)⟩
  · intro j hj
    obtain ⟨P, Q, hC⟩ := hdiag j hj
    have hc := DiagonalKernel.card_kernel_prime_power_density B j b e hj
      (C.map (Int.castRingHom (ZMod (B ^ j)))) P Q hC
    have htc : (T j).card = Nat.card
        (DiagonalKernel.Kernel (C.map (Int.castRingHom (ZMod (B ^ j))))) := by
      simp [T, DiagonalKernel.Kernel, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hc' : (T j).card * B ^ (j + (j - b)) = B ^ (3 * j) := by
      rw [htc]
      simpa only [← pow_mul, Nat.mul_comm j 3] using hc
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < (B : ℝ) ^ (j + (j - b)))).mpr
    exact_mod_cast hc'.le

theorem divisor_cube_le_index_mul_modulus_sq
    (B b e k g : ℕ) (hB : 0 < B) (hek : e ≤ k) (hg : g ∣ B ^ e) :
    g ^ 3 ≤ (B ^ b * B ^ e) * (B ^ k) ^ 2 := by
  have hgE : g ≤ B ^ e := Nat.le_of_dvd (pow_pos hB _) hg
  have hEH : B ^ e ≤ B ^ k := Nat.pow_le_pow_right hB hek
  have hD : 1 ≤ B ^ b := pow_pos hB _
  calc
    g ^ 3 ≤ (B ^ e) ^ 3 := Nat.pow_le_pow_left hgE 3
    _ = B ^ e * (B ^ e) ^ 2 := by ring
    _ ≤ B ^ e * (B ^ k) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hEH 2)
    _ ≤ (B ^ b * B ^ e) * (B ^ k) ^ 2 := by
      apply Nat.mul_le_mul_right
      simpa using Nat.mul_le_mul_right (B ^ e) hD

theorem divisor_cube_div_index_le_modulus_sq
    (B b e k g : ℕ) (hB : 0 < B) (hek : e ≤ k) (hg : g ∣ B ^ e) :
    (g : ℝ) ^ 3 / ((B : ℝ) ^ b * (B : ℝ) ^ e) ≤ ((B : ℝ) ^ k) ^ 2 := by
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
  apply (div_le_iff₀ (by positivity)).mpr
  have h := divisor_cube_le_index_mul_modulus_sq B b e k g hB hek hg
  have h' : (g : ℝ) ^ 3 ≤
      ((B : ℝ) ^ b * (B : ℝ) ^ e) * ((B : ℝ) ^ k) ^ 2 := by exact_mod_cast h
  simpa only [mul_comm] using h'


end Problem355.LatticeMoment

end OAI
end


namespace OAI.Problem355.LatticeMoment

public def _milestoneProp_2 : Prop :=
  ∀ (S : Finset (Fin 3 → ℤ)) (g : (Fin 3 → ℤ) → ℕ)
    (C : Matrix (Fin 3) (Fin 3) ℤ)
    (B R b e k : ℕ) (hB : B.Prime) (hR : B ^ e ≤ R) (hek : e ≤ k)
    (P Q : (Matrix (Fin 3) (Fin 3) (ZMod (B ^ k)))ˣ)
    (hC : C.map (Int.castRingHom (ZMod (B ^ k))) =
      (P : Matrix _ _ _) * Matrix.diagonal
        ![1, (B : ZMod (B ^ k)) ^ b, (B : ZMod (B ^ k)) ^ e] *
          (Q : Matrix _ _ _))
    (hbox : ∀ x ∈ S, ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ R)
    (hg : ∀ x ∈ S, g x ∣ B ^ e)
    (hrows : ∀ x ∈ S, ∀ i, (g x : ℤ) ∣ (C.mulVec x) i), ∑ x ∈ S, (g x : ℝ) ^ 3 ≤
      128 * (R : ℝ) ^ 3 * (B : ℝ) ^ (b + e)
end OAI.Problem355.LatticeMoment

namespace OMA.R_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem_R1_H1_R2_H2_R1

def H1 : Prop := OAI.Problem355.LatticeMoment._milestoneProp_2

def H2 : Prop := OAI.Problem355.LatticeMoment._milestoneProp_2 → ∃ r0 : ℕ, ∀ r : ℕ, r0 ≤ r → r.Prime → Odd r →
    ∀ D : OAI.Problem355.Parameters.PrimeParameterData OAI.Problem355.heilbronnK r,
      ∃ P : Finset OAI.Problem355.Point,
        P.card = D.sampleCard ∧ OAI.Problem355.pointsInUnitSquare P ∧
        OAI.Problem355.triangleAreasAtLeast P (D.tau / (16 * (D.N : ℝ) ^ 3))

theorem main : H1 → H2 → OMA.R_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem_R1_H1_R2.H2 := by
  intro h1 h2 _
  exact h2 h1

end OMA.R_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem_R1_H1_R2_H2_R1
