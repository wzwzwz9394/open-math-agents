import OMAReductions.R_mo_501564_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Residue coverage is equivalent to coverage by comparisons of least first
coordinates and by residues of those coordinates. The near-square obstruction
requires a positive gap and more than two available multipliers.
-/

namespace OMA.R_mo_501564_R1_H1_R1_H1_R1

open Pell Pell.Solution₁

/-- The first coordinates of integer Pell solutions with first coordinate greater than one. -/
private def firstCoordinates (d : ℤ) : Set ℤ :=
  {x | 1 < x ∧ ∃ y : ℤ, x ^ 2 - d * y ^ 2 = 1}

private noncomputable def leastX (d : ℤ) : ℤ :=
  sInf (firstCoordinates d)

theorem leastX_eq {d : ℤ} {f : Solution₁ d} (hf : IsFundamental f) :
    leastX d = f.x := by
  apply IsLeast.csInf_eq
  refine ⟨⟨hf.1, f.y, f.prop⟩, ?_⟩
  rintro x ⟨hx, y, heq⟩
  exact hf.x_le_x (show 1 < (Solution₁.mk x y heq).x from hx)

theorem scaledNotSquare {d m : ℤ} (hd : ¬ IsSquare d) (hm : m ≠ 0) :
    ¬ IsSquare (d * m ^ 2) := by
  rintro ⟨r, hr⟩
  apply hd
  apply Rat.isSquare_intCast_iff.mp
  refine ⟨(r : ℚ) / (m : ℚ), ?_⟩
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  have hr' : (d : ℚ) * (m : ℚ)^2 = (r : ℚ) * (r : ℚ) := by exact_mod_cast hr
  field_simp
  simpa [pow_two] using hr'

private def scalarSubgroup (d k : ℤ) : Subgroup (Solution₁ d) where
  carrier := { a | Int.ModEq k a.y 0 ∧ (Int.ModEq k a.x 1 ∨ Int.ModEq k a.x (-1)) }
  one_mem' := by simp
  mul_mem' := by
    rintro a b ⟨hay, hax | hax⟩ ⟨hby, hbx | hbx⟩
    all_goals
      refine ⟨by simpa using (hax.mul hby).add (hay.mul hbx), ?_⟩
      have hx := (hax.mul hbx).add ((hay.mul hby).mul_left d)
      norm_num at hx
      first
      | exact Or.inl (by simpa only [x_mul] using hx)
      | exact Or.inr (by simpa only [x_mul] using hx)
  inv_mem' := by
    rintro a ⟨hay, hax⟩
    exact ⟨by simpa using hay.neg, hax⟩

private theorem allTrivial {d k : ℤ} {f : Solution₁ d} (hf : IsFundamental f)
    (h : Int.ModEq k f.y 0 ∧ (Int.ModEq k f.x 1 ∨ Int.ModEq k f.x (-1)))
    (a : Solution₁ d) :
    Int.ModEq k a.y 0 ∧ (Int.ModEq k a.x 1 ∨ Int.ModEq k a.x (-1)) := by
  obtain ⟨m, ha | ha⟩ := hf.eq_zpow_or_neg_zpow a
  · rw [ha]
    exact (scalarSubgroup d k).zpow_mem (show f ∈ scalarSubgroup d k from h) m
  · have hm := (scalarSubgroup d k).zpow_mem (show f ∈ scalarSubgroup d k from h) m
    change Int.ModEq k (f ^ m).y 0 ∧
      (Int.ModEq k (f ^ m).x 1 ∨ Int.ModEq k (f ^ m).x (-1)) at hm
    rw [ha]
    refine ⟨by simpa using hm.1.neg, ?_⟩
    rcases hm.2 with hpos | hneg
    · exact Or.inr (by simpa using hpos.neg)
    · exact Or.inl (by simpa using hneg.neg)

/-- An explicit fundamental solution for a discriminant just above a square. -/
private theorem closeSquare {j r : ℤ} (hj : 0 < j) (hr : 0 < r) :
    ∃ f : Solution₁ ((j * r) ^ 2 + j), IsFundamental f ∧
      f.x = 1 + 2 * j * r ^ 2 ∧ f.y = 2 * r := by
  let f : Solution₁ ((j*r)^2+j) := Solution₁.mk (1+2*j*r^2) (2*r) (by ring)
  refine ⟨f, ⟨?_, ?_, ?_⟩, rfl, rfl⟩
  · change 1 < 1 + 2 * j * r ^ 2
    have : 0 < 2 * j * r ^ 2 := by positivity
    omega
  · change 0 < 2 * r
    omega
  · intro b hb
    let y := |b.y|
    have hy : 0 < y := abs_pos.mpr (y_ne_zero_of_one_lt_x hb)
    have heq : b.x ^ 2 - ((j * r) ^ 2 + j) * y ^ 2 = 1 := by
      simpa only [y, sq_abs] using b.prop
    have hn : 0 ≤ j * r * y := by positivity
    have hb₀ : 0 ≤ b.x := by omega
    have hxy : j * r * y + 1 ≤ b.x := by
      have hpos := mul_pos hj (sq_pos_of_ne_zero hy.ne')
      have hlt : (j * r * y) ^ 2 < b.x ^ 2 := by
        nlinarith only [heq, hpos]
      have := (sq_lt_sq₀ hn hb₀).mp hlt
      omega
    have hsq := (sq_le_sq₀ (show 0 ≤ j * r * y + 1 by omega) hb₀).mpr hxy
    have hbound : 0 ≤ j * y * (y - 2 * r) := by
      nlinarith only [hsq, heq]
    have hlarge : 2 * r ≤ y := by
      have hdiff : 0 ≤ y - 2 * r := nonneg_of_mul_nonneg_right hbound (mul_pos hj hy)
      omega
    have hsq' := (sq_le_sq₀ (show 0 ≤ 2 * r by omega) hy.le).mpr hlarge
    have hm := mul_nonneg (show 0 ≤ (j*r)^2+j by positivity)
      (sub_nonneg.mpr hsq')
    change 1 + 2*j*r^2 ≤ b.x
    apply (sq_le_sq₀ (by positivity) hb₀).mp
    nlinarith only [hm, heq]

private theorem closeSquareTrivial {j r k : ℤ} (hj : 0 < j) (hr : 0 < r)
    (hdvd : k ∣ r) (a : Solution₁ ((j*r)^2+j)) :
    Int.ModEq k a.y 0 ∧ (Int.ModEq k a.x 1 ∨ Int.ModEq k a.x (-1)) := by
  obtain ⟨f, hf, hx, hy⟩ := closeSquare hj hr
  obtain ⟨s, hs⟩ := hdvd
  apply allTrivial hf _ a
  constructor
  · rw [hy, Int.modEq_zero_iff_dvd]
    exact ⟨2 * s, by rw [hs]; ring⟩
  · left
    rw [hx, Int.modEq_iff_dvd]
    exact ⟨-2 * j * k * s^2, by rw [hs]; ring⟩

private theorem squareTrivial {k s : ℤ} (hs : s ≠ 0) (x y : ℤ)
    (heq : x^2 - s^2*y^2 = 1) :
    Int.ModEq k y 0 ∧ (Int.ModEq k x 1 ∨ Int.ModEq k x (-1)) := by
  have hprod : (x - s*y)*(x + s*y) = 1 := by linear_combination heq
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hprod with h | h
  · have hsy : s*y = 0 := by omega
    have hy := (mul_eq_zero.mp hsy).resolve_left hs
    have hx : x = 1 := by omega
    simp [hy, hx]
  · have hsy : s*y = 0 := by omega
    have hy := (mul_eq_zero.mp hsy).resolve_left hs
    have hx : x = -1 := by omega
    simp [hy, hx]

/-- Multipliers drawn from two square classes leave uncovered windows of every length. -/
theorem twoSquareClassesFail {a b k : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hab : ¬ IsSquare (a*b)) (hk : 0 < k) (bound gap : ℕ) :
    ∃ t : ℤ, 2 ≤ t ∧
      ∀ (i s : ℕ), i ≤ gap → 0 < s → s ≤ bound →
        ∀ (c : ℤ), (c = a ∨ c = b) → ∀ x y : ℤ,
          x^2 - c * (s : ℤ)^2 * (t + i) * y^2 = 1 →
          Int.ModEq k y 0 ∧ (Int.ModEq k x 1 ∨ Int.ModEq k x (-1)) := by
  classical
  let F : ℤ := bound.factorial
  let G : ℤ := gap.factorial
  have hF : 0 < F := by dsimp [F]; positivity
  have hG : 0 < G := by dsimp [G]; positivity
  let h : ℤ := 2*k*F*G
  have hh : 0 < h := by dsimp [h]; positivity
  let P : ℤ := ∏ i ∈ Finset.range (gap+1), (a*h^2 + (i : ℤ))
  have hP : 0 < P := by
    apply Finset.prod_pos
    intro i hi
    positivity
  let M : ℤ := k*F*P
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨w, hwu, hwv⟩ := exists_pos_of_not_isSquare
    (d := (a*b)*M^2) (by positivity) (scaledNotSquare hab hM.ne')
  let n := h*w.x
  let t := a*n^2
  have hn : 0 < n := mul_pos hh (by omega)
  have h2n : 2 ≤ n := by
    have := mul_le_mul_of_nonneg_left (show 2 ≤ w.x by omega) (le_of_lt hh)
    dsimp [n]
    linarith
  have ht : 2 ≤ t := by
    have := mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) (sq_nonneg n)
    dsimp [t]
    nlinarith
  refine ⟨t, ht, ?_⟩
  intro i s hi hs hsb c hc x y heq
  have hs' : 0 < (s : ℤ) := by positivity
  obtain ⟨S, hS⟩ := Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial hs hsb)
  change F = (s : ℤ)*S at hS
  have hSpos : 0 < S := pos_of_mul_pos_right (hS ▸ hF) hs'.le
  rcases hc with hc | hc
  · subst c
    rcases i with _ | i
    · apply squareTrivial (s := a*(s : ℤ)*n) (by positivity : 0 < a*(s : ℤ)*n).ne'
      simp only [Nat.cast_zero, add_zero] at heq
      dsimp [t] at heq
      linear_combination heq
    · obtain ⟨I, hI⟩ :=
        Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial (Nat.succ_pos i) hi)
      change G = ((i+1 : ℕ) : ℤ)*I at hI
      have hIpos : 0 < I := pos_of_mul_pos_right (hI ▸ hG) (by positivity)
      let j : ℤ := a*(s : ℤ)^2*((i+1 : ℕ) : ℤ)
      let r : ℤ := k*(2*S*I*w.x)
      have hwpos : 0 < w.x := by omega
      have hd : (j*r)^2+j = a*(s : ℤ)^2*(t + ((i+1 : ℕ) : ℤ)) := by
        dsimp [j, r, t, n, h]
        rw [hS, hI]
        simp only [Nat.cast_add, Nat.cast_one]
        ring
      exact closeSquareTrivial (j := j) (r := r) (by dsimp [j]; positivity) (by dsimp [r]; positivity)
        ⟨_, rfl⟩ (Solution₁.mk x y (by rwa [hd]))
  · subst c
    obtain ⟨Q, hQ⟩ : a*h^2 + (i : ℤ) ∣ P :=
      Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    have hQpos : 0 < Q := pos_of_mul_pos_right (hQ ▸ hP) (by positivity)
    let j : ℤ := b*(s : ℤ)^2*(a*h^2+(i : ℤ))
    let r : ℤ := k*(a*h*S*Q*w.y)
    have hm : s * M = (s : ℤ)^2 * (a*h^2 + (i : ℤ)) * (k*S*Q) := by
      dsimp [M]
      rw [hS, hQ]
      ring
    have hjr : j*r = (s : ℤ)*(a*b)*h*M*w.y := by
      dsimp [j, r]
      linear_combination -(a*b*h*w.y)*hm
    have hd : (j*r)^2+j = b*(s : ℤ)^2*(t+(i : ℤ)) := by
      rw [hjr]
      dsimp [j, t, n]
      linear_combination -(a*b*(s : ℤ)^2*h^2)*w.prop
    exact closeSquareTrivial (j := j) (r := r) (by dsimp [j]; positivity) (by dsimp [r]; positivity)
      ⟨_, rfl⟩ (Solution₁.mk x y (by rwa [hd]))


/-- The first two multipliers fail for every positive modulus and every gap. -/
theorem firstTwoFail (k gap : ℕ) (hk : 0 < k) :
    ∃ t : ℤ, 2 ≤ t ∧
      ∀ i ∈ Finset.range (gap + 1), ∀ a : Fin 2, ∀ x y : ℤ,
        x^2 - ((a.val : ℤ) + 1) * (t + (i : ℤ)) * y^2 = 1 →
        Int.ModEq (k : ℤ) y 0 ∧
          (Int.ModEq (k : ℤ) x 1 ∨ Int.ModEq (k : ℤ) x (-1)) := by
  have hn : ¬ IsSquare ((1 : ℤ)*2) :=
    d_nonsquare_of_one_lt_x (show 1 < (Solution₁.mk (d := 1*2) 3 2 (by norm_num)).x by
      norm_num)
  obtain ⟨t, ht, hwindow⟩ := twoSquareClassesFail (by norm_num) (by norm_num) hn
    (show 0 < (k : ℤ) by exact_mod_cast hk) 1 gap
  refine ⟨t, ht, ?_⟩
  intro i hi a x y h
  have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hc : ((a.val : ℤ) + 1) = 1 ∨ ((a.val : ℤ) + 1) = 2 := by
    have := a.isLt
    omega
  exact hwindow i 1 hi' (by decide) (by decide) _ hc x y (by simpa using h)

private theorem scaleTrivial {d k : ℤ} (hd : 0 < d) (hk : 0 < k) :
    ∃ m : ℤ, 0 < m ∧ Int.ModEq k m 1 ∧
      ∀ x y : ℤ, x^2 - d*m^2*y^2 = 1 →
        Int.ModEq k y 0 ∧ (Int.ModEq k x 1 ∨ Int.ModEq k x (-1)) := by
  by_cases hs : IsSquare d
  · obtain ⟨s, rfl⟩ := hs
    refine ⟨1, by norm_num, Int.ModEq.refl _, ?_⟩
    intro x y heq
    have hs : s ≠ 0 := by
      intro hz
      simp [hz] at hd
    exact squareTrivial hs x y (by simpa [sq] using heq)
  · obtain ⟨g, hgx, hgy⟩ := exists_pos_of_not_isSquare (d := d*k^2)
      (by positivity) (scaledNotSquare hs hk.ne')
    let m := 1+2*d*(k*g.y)^2
    let r := 2*g.x*k*g.y
    have hgx' : 0 < g.x := by omega
    have hnorm : m^2 - d*r^2 = 1 := by
      dsimp [m, r]
      linear_combination -(4*d*k^2*g.y^2)*g.prop
    refine ⟨m, by dsimp [m]; positivity, ?_, ?_⟩
    · apply Int.modEq_iff_dvd.mpr
      exact ⟨-2*d*k*g.y^2, by dsimp [m]; ring⟩
    · intro x y heq
      have hscale : (d*r)^2+d = d*m^2 := by linear_combination -d*hnorm
      exact closeSquareTrivial (j := d) (r := r) hd (by dsimp [r]; positivity)
        ⟨2*g.x*g.y, by dsimp [r]; ring⟩ (Solution₁.mk x y (by rwa [hscale]))

/-- For each finite multiplier bound and positive modulus, a single entry
can fail at every multiplier. -/
theorem zeroGapFails (bound k : ℕ) (hk : 0 < k) :
    ∃ t : ℤ, 2 ≤ t ∧ ∀ a : Fin bound, ∀ x y : ℤ,
      x^2 - ((a.val : ℤ) + 1) * t * y^2 = 1 →
        Int.ModEq (k : ℤ) y 0 ∧
          (Int.ModEq (k : ℤ) x 1 ∨ Int.ModEq (k : ℤ) x (-1)) := by
  classical
  let d (a : Fin bound) : ℤ := (a.val : ℤ) + 1
  have hex (a : Fin bound) := scaleTrivial (d := d a) (k := (k : ℤ))
    (by dsimp [d]; positivity) (by exact_mod_cast hk)
  choose m hm hmod hgood using hex
  let M := ∏ a, m a
  have hM : 0 < M := Finset.prod_pos (fun a _ => hm a)
  have hMmod : Int.ModEq (k : ℤ) M 1 := by
    dsimp [M]
    generalize (Finset.univ : Finset (Fin bound)) = s
    induction s using Finset.induction_on with
    | empty => simp
    | insert b s hb ih =>
      rw [Finset.prod_insert hb]
      simpa using (hmod b).mul ih
  let N := ((k : ℤ)+1)*M
  have hN : 2 ≤ N := by
    have h := mul_le_mul_of_nonneg_left (show 1 ≤ M by omega)
      (show 0 ≤ (k : ℤ)+1 by positivity)
    dsimp [N]
    simp only [mul_one] at h
    omega
  have hNmod : Int.ModEq (k : ℤ) N 1 := by
    have hk1 : Int.ModEq (k : ℤ) ((k : ℤ)+1) 1 := by
      apply Int.modEq_iff_dvd.mpr
      exact ⟨-1, by ring⟩
    simpa [N] using hk1.mul hMmod
  refine ⟨N^2, by nlinarith, ?_⟩
  intro a x y heq
  obtain ⟨q, hq⟩ : m a ∣ N := (Finset.dvd_prod_of_mem m (Finset.mem_univ a)).mul_left _
  have hqy : Int.ModEq (k : ℤ) (q*y) 0 ∧
      (Int.ModEq (k : ℤ) x 1 ∨ Int.ModEq (k : ℤ) x (-1)) := hgood a x (q*y) (by
    change x^2 - d a * N^2*y^2 = 1 at heq
    rw [hq] at heq
    linear_combination heq)
  have hqmod : Int.ModEq (k : ℤ) q 1 := by
    have h := (hmod a).mul_right q
    rw [← hq, one_mul] at h
    exact h.symm.trans hNmod
  have hyq : Int.ModEq (k : ℤ) y (q*y) := by simpa using (hqmod.mul_right y).symm
  exact ⟨hyq.trans hqy.1,
    hqy.2⟩
/-- Every sufficiently late window of a uniform length contains an entry whose
discriminant has a larger least first coordinate after scaling, or whose least
first coordinate avoids both sign residues. -/
def H1 : Prop :=
  ∃ (bound k gap start : ℕ), 3 ≤ bound ∧ 0 < k ∧ 0 < gap ∧
    ∀ t : ℤ, (start : ℤ) ≤ t → 2 ≤ t →
      ∃ i ∈ Finset.range (gap + 1), ∃ a : Fin bound,
        let d : ℤ := ((a.val : ℤ) + 1) * (t + (i : ℤ))
        ¬ IsSquare d ∧
          (leastX d < leastX (d * (k : ℤ) ^ 2) ∨
            ¬ (Int.ModEq (k : ℤ) (leastX d) 1 ∨
              Int.ModEq (k : ℤ) (leastX d) (-1)))

/-- The least first coordinate increases exactly when the modulus fails to
divide the fundamental second coordinate. -/
def H2 : Prop :=
  ∀ (d k : ℤ), 0 < d → 0 < k → ¬ IsSquare d →
    (leastX d < leastX (d*k^2) ↔
      ∃ f : Solution₁ d, IsFundamental f ∧ ¬ k ∣ f.y)

theorem main : H1 → H2 → OMA.R_mo_501564_R1_H1_R1.H1 := by
  rintro ⟨bound, k, gap, start, _, hk, _, hcover⟩ htrace
  refine ⟨bound, k, gap + start, hk, ?_⟩
  intro t ht
  let t' : ℤ := max t (start : ℤ)
  have hle : t ≤ t' := le_max_left ..
  have ht' : 2 ≤ t' := ht.trans hle
  obtain ⟨i, hi, a, hns, hgood⟩ := hcover t' (le_max_right ..) ht'
  let shift := (t' - t).toNat
  have hshift : (shift : ℤ) = t' - t := Int.toNat_of_nonneg (sub_nonneg.mpr hle)
  have hupper : t' ≤ t + (start : ℤ) := max_le (by omega) (by omega)
  have hshift_le : shift ≤ start := by omega
  have hmem : i + shift ∈ Finset.range (gap + start + 1) := by
    have := Finset.mem_range.mp hi
    exact Finset.mem_range.mpr (by omega)
  have hentry : t + ((i + shift : ℕ) : ℤ) = t' + (i : ℤ) := by omega
  let d := ((a.val : ℤ) + 1) * (t' + (i : ℤ))
  have hd : 0 < d := by
    dsimp [d]
    exact mul_pos (by positivity) (by omega)
  rcases hgood with hlt | hx
  · obtain ⟨f, _, hf⟩ := (htrace d k hd (by exact_mod_cast hk) hns).mp hlt
    refine ⟨i + shift, hmem, a, f.x, f.y, ?_, fun h => hf (Int.modEq_zero_iff_dvd.mp h.1)⟩
    simpa only [hentry, d] using f.prop
  · obtain ⟨f, hf⟩ := IsFundamental.exists_of_not_isSquare hd hns
    refine ⟨i + shift, hmem, a, f.x, f.y, ?_, fun h => ?_⟩
    · simpa only [hentry, d] using f.prop
    · apply hx
      rw [leastX_eq hf]
      exact h.2

/-- Residue coverage implies the condition on least first coordinates. -/
theorem leastXCondition_of_cover (htrace : H2) (h : OMA.R_mo_501564_R1_H1_R1.H1) :
    H1 := by
  obtain ⟨bound, k, gap, hk, hcover⟩ := h
  have hbound : 3 ≤ bound := by
    by_contra! hb
    obtain ⟨t, ht, htwo⟩ := firstTwoFail k gap hk
    obtain ⟨i, hi, a, u, v, heq, hav⟩ := hcover t ht
    let a' : Fin 2 := ⟨a.val, by have := a.isLt; omega⟩
    exact hav (htwo i hi a' u v heq)
  refine ⟨bound, k, gap, 2, hbound, hk, ?_, ?_⟩
  · by_contra! hzero
    have hz : gap = 0 := by omega
    subst gap
    obtain ⟨t, ht, hbad⟩ := zeroGapFails bound k hk
    obtain ⟨i, hi, a, u, v, heq, hav⟩ := hcover t ht
    have hi0 : i = 0 := by have := Finset.mem_range.mp hi; omega
    subst i
    apply hav
    exact hbad a u v (by simpa using heq)
  · intro t _ ht
    obtain ⟨i, hi, a, u, v, heq, hav⟩ := hcover t ht
    let d : ℤ := ((a.val : ℤ) + 1) * (t + (i : ℤ))
    have hd : 0 < d := by dsimp [d]; exact mul_pos (by positivity) (by omega)
    have hns : ¬ IsSquare d := by
      rintro ⟨s, hs⟩
      have hs₀ : s ≠ 0 := by
        intro hzero
        simp [hzero] at hs
        omega
      apply hav
      exact squareTrivial hs₀ u v (by change u^2 - d*v^2 = 1 at heq; rwa [hs, ← sq] at heq)
    obtain ⟨f, hf⟩ := IsFundamental.exists_of_not_isSquare hd hns
    have hgood : ¬ (Int.ModEq (k : ℤ) f.y 0 ∧
        (Int.ModEq (k : ℤ) f.x 1 ∨ Int.ModEq (k : ℤ) f.x (-1))) :=
      fun hh => hav (allTrivial hf hh (Solution₁.mk u v heq))
    refine ⟨i, hi, a, hns, ?_⟩
    by_cases hy : Int.ModEq (k : ℤ) f.y 0
    · right
      rw [leastX_eq hf]
      exact fun hx => hgood ⟨hy, hx⟩
    · left
      apply (htrace d k hd (by exact_mod_cast hk) hns).mpr
      exact ⟨f, hf, fun hdiv => hy (Int.modEq_zero_iff_dvd.mpr hdiv)⟩

end OMA.R_mo_501564_R1_H1_R1_H1_R1
