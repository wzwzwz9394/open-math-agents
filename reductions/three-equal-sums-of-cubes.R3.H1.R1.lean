import OMAReductions.R_three_equal_sums_of_cubes_R3
import Mathlib

/-!
Applegate and Pratt, arXiv:2609.20505, Conjecture 5.2, large first gap sector.
For a fixed pair (d,e) it suffices to test simultaneous quadratic residues for
the central base n in the first third of a period modulo d*e. The difference
of the two norm quotients determines 3*b-d+e, eliminating b entirely.

In the primitive case only unitary divisors of the norms need be considered.
Any failure of primitivity forces a prime cube in one of the norms, with the
same prime dividing the reconstructed middle partner.

Credit: @kumagi
-/

namespace OMA.R_three_equal_sums_of_cubes_R3_H1_R1

/-- Search unitary divisors of both consecutive norms. -/
def H1 : Prop :=
  ∀ d e n : ℤ, 1500 < d → 2*e ≤ d → d < 4*e → d%6 = 1 → e%6 = 1 →
    IsCoprime d e → 0 < n → 3*n < d*e → n^2 < 9*d^3 →
    let P := 3*n^2+3*n+1
    let Q := 3*n^2-3*n+1
    d ∣ P → e ∣ Q → d+e ∣ P+Q →
    let U := P/d
    let V := Q/e
    d+e ∣ V-U →
    let k := (V-U)/(d+e)
    2*d+e < k → k < 8*d+e → 3 ∣ k+d-e →
    IsCoprime d U → IsCoprime e V →
    3*U ≠ k^2-(d+2*e)*k+d^2+d*e+e^2

/-- Search cube divisors and require compatibility with the recovered partner. -/
def H2 : Prop :=
  ∀ d e n : ℤ, 1500 < d → 2*e ≤ d → d < 4*e → d%6 = 1 → e%6 = 1 →
    IsCoprime d e → 0 < n → 3*n < d*e → n^2 < 9*d^3 →
    let P := 3*n^2+3*n+1
    let Q := 3*n^2-3*n+1
    d ∣ P → e ∣ Q → d+e ∣ P+Q →
    let U := P/d
    let V := Q/e
    d+e ∣ V-U →
    let k := (V-U)/(d+e)
    2*d+e < k → k < 8*d+e → 3 ∣ k+d-e →
    ∀ p : ℕ, p.Prime → 3*(p:ℤ) ∣ k+d-e →
    (((p:ℤ) ∣ d ∧ (p:ℤ)^2 ∣ U ∧ (p:ℤ)^3 ∣ P) ∨
      ((p:ℤ) ∣ e ∧ (p:ℤ)^2 ∣ V ∧ (p:ℤ)^3 ∣ Q)) →
    3*U ≠ k^2-(d+2*e)*k+d^2+d*e+e^2

lemma upper_estimate {e b : ℤ} (he : 0 < e) (hb : 4*e ≤ b) :
    16*((b+e)^3-b^3) ≤ 61*e*b^2 := by
  have bp : 0 < b := by omega
  have h₁ := mul_le_mul_of_nonneg_right hb (show 0 ≤ e*b by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hb (sq_nonneg e)
  linarith only [h₁,h₂]

lemma gap_bounds {d e b n : ℤ} (hd : 1500 < d) (he : 7 ≤ e) (hde : 2*e ≤ d)
    (hb : d < b) (hn : 0 < n)
    (hg : 3*n^2+3*n+1 = b^3-(b-d)^3)
    (hh : 3*n^2-3*n+1 = (b+e)^3-b^3) :
    d < 4*e ∧ b < 3*d ∧ n^2 < 9*d^3 ∧ 3*n < d*e := by
  have dp : 0 < d := by omega
  have bp : 0 < b := by omega
  have ep : 0 < e := by omega
  have hn₂ : n^2 < d*b^2 := by
    linarith only [hg, hn, mul_nonneg (sq_nonneg d) (show 0 ≤ 3*b-d by omega)]
  have hs : 128*n < d*b^2 := by
    by_contra! h
    have h₁ : n < 128 := by nlinarith
    have h₂ := mul_le_mul_of_nonneg_right (show 1500 ≤ d by omega) (sq_nonneg b)
    nlinarith
  have he₁ : d < 4*e := by
    by_contra! h
    have hu := upper_estimate ep (show 4*e ≤ b by omega)
    have hc := mul_le_mul_of_nonneg_right h (sq_nonneg b)
    have hl := mul_nonneg dp.le (mul_nonneg (sub_nonneg.mpr hb.le)
      (show 0 ≤ 2*b-d by omega))
    linarith only [hg,hh,hu,hc,hl,hs]
  have hb₁ : b < 3*d := by
    by_contra! h
    have hu := upper_estimate ep (show 4*e ≤ b by omega)
    have hc := mul_le_mul_of_nonneg_right hde (sq_nonneg b)
    have hl := mul_le_mul_of_nonneg_right h (show 0 ≤ d*b by positivity)
    linarith only [hg,hh,hu,hc,hl,hs,hn,show 0 ≤ d^3 by positivity]
  have hn₃ : n^2 < 9*d^3 := by
    have hsq := pow_le_pow_left₀ bp.le hb₁.le 2
    linarith only [hn₂,mul_le_mul_of_nonneg_left hsq dp.le]
  refine ⟨he₁,hb₁,hn₃,?_⟩
  by_contra! h
  have h₁ := mul_lt_mul_of_pos_left he₁ dp
  have h₂ : d^2 < 12*n := by linarith
  have h₃ := pow_le_pow_left₀ (sq_nonneg d) h₂.le 2
  linarith only [h₃,hn₃,mul_lt_mul_of_pos_right hd (show 0 < d^3 by positivity),
    show 0 < d^3 by positivity]


lemma coprime_gaps {n d e U V : ℤ} (hd : d%6 = 1)
    (hu : 3*n^2+3*n+1 = d*U) (hv : 3*n^2-3*n+1 = e*V) : IsCoprime d e := by
  have h : (1-n)*(d*U)+(1+n)*(e*V) = 2 := by rw [← hu, ← hv]; ring
  have ht : d-6*(d/6) = 1 := by omega
  refine ⟨1-3*(d/6)*(1-n)*U, -3*(d/6)*(1+n)*V, ?_⟩
  linear_combination ht - 3*(d/6)*h

lemma primitive_or_cube {d b w U : ℤ} (hd : d%6 = 1) (hu : U = 3*b^2+d*w)
    (hw : ∀ p : ℤ, p ∣ d → p ∣ b → p ∣ w) :
    IsCoprime d U ∨ ∃ p : ℕ, p.Prime ∧ (p:ℤ) ∣ b ∧ (p:ℤ) ∣ d ∧ (p:ℤ)^2 ∣ U := by
  by_cases h : IsCoprime d b
  · left
    have ht : IsCoprime d 3 := ⟨1,-2*(d/6), by omega⟩
    rw [hu,mul_comm d w]
    exact (ht.mul_right (h.pow_right (n := 2))).add_mul_right_right w
  · rw [Int.isCoprime_iff_gcd_eq_one] at h
    obtain ⟨p,hp,hg⟩ := Nat.exists_prime_and_dvd h
    have hgd := Int.natCast_dvd_natCast.mpr hg
    have hd' := hgd.trans (Int.gcd_dvd_left d b)
    have hb' := hgd.trans (Int.gcd_dvd_right d b)
    refine Or.inr ⟨p,hp,hb',hd',?_⟩
    rw [hu]
    refine dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hb' 2) _) ?_
    rw [sq]
    exact mul_dvd_mul hd' (hw p hd' hb')

lemma triple_factor {p d U : ℤ} (hd : p ∣ d) (hu : p^2 ∣ U) : p^3 ∣ d*U := by
  rw [show p^3 = p*p^2 by ring]
  exact mul_dvd_mul hd hu


/-- The quotient test is exact. Any surviving equality recovers both cube
differences with a single integer middle partner strictly above d. -/
lemma recover {d e n U V k : ℤ}
    (hp : 3*n^2+3*n+1 = d*U) (hq : 3*n^2-3*n+1 = e*V)
    (hk : V-U = (d+e)*k) (hl : 2*d+e < k) (ht : 3 ∣ k+d-e)
    (hu : 3*U = k^2-(d+2*e)*k+d^2+d*e+e^2) :
    ∃ b : ℤ, d < b ∧ 3*n^2+3*n+1 = b^3-(b-d)^3 ∧
      3*n^2-3*n+1 = (b+e)^3-b^3 := by
  obtain ⟨b,hb⟩ := ht
  have h : k = 3*b-d+e := by omega
  subst k
  refine ⟨b,by omega,?_,?_⟩
  · rw [hp]
    linarith only [congrArg (fun a : ℤ => d*a) hu]
  · rw [hq]
    linarith only [congrArg (fun a : ℤ => e*a) hu,congrArg (fun a : ℤ => e*a) hk]

lemma eliminate (h₁ : H1) (h₂ : H2) {d e b n : ℤ}
    (hd : 1500 < d) (he : 7 ≤ e) (hde : 2*e ≤ d)
    (hd6 : d%6 = 1) (he6 : e%6 = 1) (hb : d < b) (hn : 0 < n)
    (hg : 3*n^2+3*n+1 = b^3-(b-d)^3)
    (hh : 3*n^2-3*n+1 = (b+e)^3-b^3) : False := by
  obtain ⟨hr, hb', hn₂, hn'⟩ := gap_bounds hd he hde hb hn hg hh
  let U := 3*b^2+d*(d-3*b)
  let V := 3*b^2+e*(e+3*b)
  let k := 3*b-d+e
  have hu : 3*n^2+3*n+1 = d*U := by rw [hg]; dsimp [U]; ring
  have hv : 3*n^2-3*n+1 = e*V := by rw [hh]; dsimp [V]; ring
  have hc := coprime_gaps hd6 hu hv
  have hs : d+e ∣ (3*n^2+3*n+1)+(3*n^2-3*n+1) := by
    rw [hg,hh]
    exact ⟨(b+e)^2+(b+e)*(b-d)+(b-d)^2, by ring⟩
  have hk : V-U = (d+e)*k := by dsimp [V,U,k]; ring
  have ht : k+d-e = 3*b := by dsimp [k]; ring
  have hf : 3*U = k^2-(d+2*e)*k+d^2+d*e+e^2 := by dsimp [U,k]; ring
  have h₃ := h₁ d e n hd hde hr hd6 he6 hc hn hn' hn₂ ⟨U,hu⟩ ⟨V,hv⟩ hs
  have h₄ := h₂ d e n hd hde hr hd6 he6 hc hn hn' hn₂ ⟨U,hu⟩ ⟨V,hv⟩ hs
  dsimp only at h₃ h₄
  rw [Int.ediv_eq_of_eq_mul_right (by omega : d ≠ 0) hu,
    Int.ediv_eq_of_eq_mul_right (by omega : e ≠ 0) hv,
    Int.ediv_eq_of_eq_mul_right (by omega : d+e ≠ 0) hk] at h₃ h₄
  specialize h₃ ⟨k,hk⟩ (by omega) (by omega) ⟨b,ht⟩
  specialize h₄ ⟨k,hk⟩ (by omega) (by omega) ⟨b,ht⟩
  rw [ht,hu,hv] at h₄
  rcases primitive_or_cube (b := b) (w := d-3*b) (U := U) hd6 rfl
    (fun _ hd' hb' => dvd_sub hd' (dvd_mul_of_dvd_right hb' _)) with hu' | ⟨p,hp,pb,pd,pu⟩
  · rcases primitive_or_cube (b := b) (w := e+3*b) (U := V) he6 rfl
      (fun _ he' hb' => dvd_add he' (dvd_mul_of_dvd_right hb' _)) with hv' | ⟨p,hp,pb,pe,pv⟩
    · exact h₃ hu' hv' hf
    · exact h₄ p hp (mul_dvd_mul_left 3 pb) (.inr ⟨pe,pv,triple_factor pe pv⟩) hf
  · exact h₄ p hp (mul_dvd_mul_left 3 pb) (.inl ⟨pd,pu,triple_factor pd pu⟩) hf


lemma multiple_six {x g : ℤ} (h : (x+3)^2+3-12*g = 0) : 6 ∣ x := by
  have h₀ : (x%12+3)^2+3 ≡ 0 [ZMOD 12] := by
    have hm := (((Int.mod_modEq x 12).add (Int.ModEq.refl 3)).pow 2).add (Int.ModEq.refl 3)
    rw [show (x+3)^2+3 = 12*g by linarith] at hm
    exact hm.trans (by simp [Int.ModEq])
  have hr : x%12 = 0 ∨ x%12 = 6 := by
    have hl : 0 ≤ x%12 := by omega
    have hu : x%12 < 12 := by omega
    interval_cases x%12 <;> first | decide | norm_num [Int.ModEq] at h₀
  omega

/-- Both remaining tests are necessary as well as jointly sufficient. -/
theorem converse (h : OMA.R_three_equal_sums_of_cubes_R3.H1) : H1 ∧ H2 := by
  constructor
  all_goals intro d e n hd hde hr hd6 he6 _ hn _ _ P Q hp hq _ U V hk k hl _ ht
  all_goals
    first | intro _ _ _ _ hf | intro _ _ hf
    obtain ⟨b,hb,hg,hh⟩ := recover (n := n) (d := d) (e := e) (U := U) (V := V) (k := k)
      (Int.mul_ediv_cancel' hp).symm (Int.mul_ediv_cancel' hq).symm
      (Int.mul_ediv_cancel' hk).symm hl ht hf
    apply h d e b hd (by omega) hde hd6 he6 hb
    · change (b+e)^3-b^3 < b^3-(b-d)^3
      linarith only [hg,hh,hn]
    · change (b^3-(b-d)^3-((b+e)^3-b^3)+3)^2+3-12*(b^3-(b-d)^3) = 0
      rw [← hg,← hh]
      ring

theorem main : H1 → H2 → OMA.R_three_equal_sums_of_cubes_R3.H1 := by
  intro h₁ h₂ d e b hd he hde hd6 he6 hb hlt heq
  let g := b^3-(b-d)^3
  let h := (b+e)^3-b^3
  change h < g at hlt
  change (g-h+3)^2+3-12*g = 0 at heq
  obtain ⟨n,hn⟩ := multiple_six heq
  rw [hn] at heq
  apply eliminate h₁ h₂ hd he hde hd6 he6 hb (show 0 < n by omega)
  · change 3*n^2+3*n+1 = g
    linarith only [heq]
  · change 3*n^2-3*n+1 = h
    linarith only [heq,hn]

end OMA.R_three_equal_sums_of_cubes_R3_H1_R1
