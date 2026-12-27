import OMAStatements.S_mo_83550
import Mathlib

-- Reduction FlintCooksonHills.flint_hills_series_converges.R2 of Convergence of the Flint Hills and Cookson Hills series — flint hills series converges
-- Credit: @mucoucah
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- This reduction collapses the merged tree below R1 into one file. Everything that is already
-- proved there is inlined and checked here: the dyadic-spacing lemma (R1.H2), the admissible
-- parameter choice (R1.H1.R1.H1), the selection of separated approximations (R1.H1.R1.H2), the
-- glue turning a finite exclusion into the irrationality exponent bound for pi (R1.H1.R1), the
-- glue of R1.H1.R1.H3.R1, and the transfer from |sin n| to the distance of q pi to the integers (R1).
-- What remains are the two genuinely hard determinant statements about the truncated logarithmic
-- interpolation matrix built from rational approximations p_i/q_i of pi:
-- H1 (geometry): for admissible parameters and separated weights, the matrix has full row rank
--   (is linearly independent) at cofinally many degree bounds H;
-- H2 (arithmetic and analysis): if moreover every selected p_i/q_i is a q_i^(-nu) approximation of
--   pi, the rows become dependent at all sufficiently large degree bounds H.
-- Proof parts adapted from OpenAI, The irrationality exponent of pi is 2 (2026), Apache-2.0, see below.

namespace OMA.R_mo_83550_R3

def H1 : Prop :=
  ∀ ν : ℝ, 2 < ν → ∀ (θ A B C σ : ℚ) (η ε F : ℝ) (m : ℕ),
    let K : ℕ := ⌊(C : ℝ) ^ m⌋₊
    let w : ℝ := ((B : ℝ) ^ m)⁻¹
    let v : ℝ := 2 * K * (θ : ℝ) ^ m * w
    (0 < (θ : ℝ) ∧ (θ : ℝ) < A ∧ (A : ℝ) < B ∧ (B : ℝ) < 1 ∧
    1 < (C : ℝ) ∧ (B : ℝ) < 1 / C ∧ (B : ℝ) < C * θ ∧ (C : ℝ) * θ < 1 ∧
    0 < η ∧ η < 1 ∧ 0 < ε ∧ ε ≤ 1/2 ∧
    ε < ν * ((A : ℝ) * (1-η) - θ) - (1 - θ) ∧ 2 / (θ : ℝ) < F ∧
    ν / F < ε / 3 ∧ 1 ≤ m ∧
    ((Real.log 4 + 4) * F * m + 2 * Real.log 2) / v + 100 * K / w < ε / 3 ∧
    2 < Real.log 2 / 4 * (η^2 * (K : ℝ) * (θ : ℝ)^m / ((m+1 : ℝ) * v * (A : ℝ)^m)) ∧
    0 < (σ : ℝ) ∧ (1 + 3 * (σ : ℝ))^(m+1) * (1/2 : ℝ) < 1 ∧
    (1 + 3 * (σ : ℝ))^m * (K * (θ : ℝ)^m) < 1 ∧ (1 + (σ : ℝ)) * θ < 1) →
    let S := (θ : ℝ) + Real.log 4 + Real.log (2*K) + ν + Real.log (200*K)
    let X := max 1 (((Real.log 4 + 4) * m + S) / (ε/3))
    let D := 2 * (m+2 : ℝ)^(m+2) * (1 + (m+2 : ℝ) / σ)^(m+2) *
      (max 1 (max v (1 / θ) / min w 1))^(m+1)
    ∀ (p : ℕ → ℤ) (q : ℕ → ℕ),
      let wt := fun i : ℕ => (Nat.ceil (Real.log (q i)) : ℝ)
      (∀ i < m, 2 ≤ q i ∧ p i ≠ 0 ∧ X < wt i ∧
        D * ((List.range i).reverse.map wt).prod < wt i) →
      ∀ L : ℝ, ∃ H : ℝ, L ≤ H ∧
      let R := {b : Fin (m+1) → ℕ // v*b 0 + (∑ i : Fin m, wt i*b i.succ)/θ < H}
      let T := {a : Fin (m+1) → ℕ // w*a 0 + ∑ i : Fin m, wt i*a i.succ ≤ H}
      LinearIndependent ℂ (fun r : Fin K × R => fun t : T =>
        let b := r.2.val
        let a := t.val
        ((MvPolynomial.C (σ := Fin m) ((1+(Polynomial.X : Polynomial ℂ))^a 0) * ∏ i : Fin m,
          (MvPolynomial.C (σ := Fin m) (Polynomial.C ((r.1.val : ℂ)*(2*Complex.I*(p i : ℂ)/q i)) +
            PowerSeries.trunc ⌈F*wt i/v⌉₊ (PowerSeries.log ℂ)) +
            MvPolynomial.X (R := Polynomial ℂ) i)^a i.succ).coeff
              (Finsupp.equivFunOnFinite.symm (fun i : Fin m => b i.succ))).coeff (b 0))

def H2 : Prop :=
  ∀ ν : ℝ, 2 < ν → ∀ (θ A B C σ : ℚ) (η ε F : ℝ) (m : ℕ),
    let K : ℕ := ⌊(C : ℝ) ^ m⌋₊
    let w : ℝ := ((B : ℝ) ^ m)⁻¹
    let v : ℝ := 2 * K * (θ : ℝ) ^ m * w
    (0 < (θ : ℝ) ∧ (θ : ℝ) < A ∧ (A : ℝ) < B ∧ (B : ℝ) < 1 ∧
    1 < (C : ℝ) ∧ (B : ℝ) < 1 / C ∧ (B : ℝ) < C * θ ∧ (C : ℝ) * θ < 1 ∧
    0 < η ∧ η < 1 ∧ 0 < ε ∧ ε ≤ 1/2 ∧
    ε < ν * ((A : ℝ) * (1-η) - θ) - (1 - θ) ∧ 2 / (θ : ℝ) < F ∧
    ν / F < ε / 3 ∧ 1 ≤ m ∧
    ((Real.log 4 + 4) * F * m + 2 * Real.log 2) / v + 100 * K / w < ε / 3 ∧
    2 < Real.log 2 / 4 * (η^2 * (K : ℝ) * (θ : ℝ)^m / ((m+1 : ℝ) * v * (A : ℝ)^m)) ∧
    0 < (σ : ℝ) ∧ (1 + 3 * (σ : ℝ))^(m+1) * (1/2 : ℝ) < 1 ∧
    (1 + 3 * (σ : ℝ))^m * (K * (θ : ℝ)^m) < 1 ∧ (1 + (σ : ℝ)) * θ < 1) →
    let S := (θ : ℝ) + Real.log 4 + Real.log (2*K) + ν + Real.log (200*K)
    let X := max 1 (((Real.log 4 + 4) * m + S) / (ε/3))
    let D := 2 * (m+2 : ℝ)^(m+2) * (1 + (m+2 : ℝ) / σ)^(m+2) *
      (max 1 (max v (1 / θ) / min w 1))^(m+1)
    ∀ (p : ℕ → ℤ) (q : ℕ → ℕ),
      let wt := fun i : ℕ => (Nat.ceil (Real.log (q i)) : ℝ)
      (∀ i < m, 2 ≤ q i ∧ p i ≠ 0 ∧ X < wt i ∧
        D * ((List.range i).reverse.map wt).prod < wt i) →
      (∀ i < m, |Real.pi - (p i : ℝ) / q i| ≤ (q i : ℝ) ^ (-ν)) →
      ∃ L : ℝ, ∀ H : ℝ, L ≤ H → ¬
      let R := {b : Fin (m+1) → ℕ // v*b 0 + (∑ i : Fin m, wt i*b i.succ)/θ < H}
      let T := {a : Fin (m+1) → ℕ // w*a 0 + ∑ i : Fin m, wt i*a i.succ ≤ H}
      LinearIndependent ℂ (fun r : Fin K × R => fun t : T =>
        let b := r.2.val
        let a := t.val
        ((MvPolynomial.C (σ := Fin m) ((1+(Polynomial.X : Polynomial ℂ))^a 0) * ∏ i : Fin m,
          (MvPolynomial.C (σ := Fin m) (Polynomial.C ((r.1.val : ℂ)*(2*Complex.I*(p i : ℂ)/q i)) +
            PowerSeries.trunc ⌈F*wt i/v⌉₊ (PowerSeries.log ℂ)) +
            MvPolynomial.X (R := Polynomial ℂ) i)^a i.succ).coeff
              (Finsupp.equivFunOnFinite.symm (fun i : Fin m => b i.succ))).coeff (b 0))


/-!
Specializes the parameter construction in OpenAI's The irrationality
exponent of pi is 2, commit 3344da59991ed94f9ba711217b29c1d760badfa6.
The Parameters, Sigma, DimensionLimits, and Dimension modules and the
initial-scale lemma are combined for the single-file project checker.
-/

/-
Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/

namespace OAI

namespace PiExponent

theorem exists_rational_parameters (ν : ℝ) (hν : 2 < ν) :
    ∃ θ A B C : ℚ,
      0 < (θ : ℝ) ∧ (θ : ℝ) < A ∧ (A : ℝ) < B ∧ (B : ℝ) < 1 ∧
      ν * ((A : ℝ) - θ) > 1 - θ ∧
      1 < (C : ℝ) ∧ (B : ℝ) < 1 / C ∧
      (B : ℝ) < C * θ ∧ (C : ℝ) * θ < 1 := by
  have hνpos : 0 < ν := by linarith
  have hdiv : 1 / ν < (1 / 2 : ℝ) :=
    (div_lt_iff₀ hνpos).2 (by linarith)
  obtain ⟨b, hbl, hbu⟩ := exists_rat_btwn (show (1 / 2 : ℝ) < 1 - 1 / ν by linarith)
  have hbpos : 0 < (b : ℝ) := by linarith
  have hb1 : (b : ℝ) < 1 := by
    have := one_div_pos.mpr hνpos
    linarith
  have hνb : ν * (b : ℝ) < ν - 1 := calc
    _ < ν * (1 - 1 / ν) := mul_lt_mul_of_pos_left hbu hνpos
    _ = ν - 1 := by field_simp
  have hcoeff : 0 < ν * (1 - (b : ℝ)) - 1 := by nlinarith
  have hδtop : 0 < min (1 : ℝ) ((2 * (b : ℝ) - 1) / ((b : ℝ) * b)) :=
    lt_min (by norm_num) (div_pos (by linarith) (mul_pos hbpos hbpos))
  obtain ⟨δ, hδpos, hδtop⟩ := exists_rat_btwn hδtop
  have hδ1 : (δ : ℝ) < 1 := lt_of_lt_of_le hδtop (min_le_left _ _)
  have hδsmall : (δ : ℝ) < (2 * (b : ℝ) - 1) / ((b : ℝ) * b) :=
    lt_of_lt_of_le hδtop (min_le_right _ _)
  have hδprod : (δ : ℝ) * ((b : ℝ) * b) < 2 * (b : ℝ) - 1 :=
    (lt_div_iff₀ (mul_pos hbpos hbpos)).mp hδsmall
  let θ : ℚ := 1 - δ
  let A : ℚ := 1 - b * δ
  have hθcast : (θ : ℝ) = 1 - (δ : ℝ) := by simp [θ]
  have hAcast : (A : ℝ) = 1 - (b : ℝ) * δ := by simp [A]
  have hθpos : 0 < (θ : ℝ) := by rw [hθcast]; linarith
  have hθA : (θ : ℝ) < A := by
    rw [hθcast, hAcast]
    nlinarith [mul_pos (sub_pos.mpr hb1) hδpos]
  have hApos : 0 < (A : ℝ) := lt_trans hθpos hθA
  have hA1 : (A : ℝ) < 1 := by
    rw [hAcast]
    nlinarith [mul_pos hbpos hδpos]
  have hAsq : (A : ℝ) ^ 2 < θ := by
    rw [hAcast, hθcast]
    nlinarith [mul_pos hδpos (sub_pos.mpr hδprod)]
  have hgap : 1 - (θ : ℝ) < ν * ((A : ℝ) - θ) := by
    rw [hAcast, hθcast]
    nlinarith [mul_pos hcoeff hδpos]
  have hCinterval : (A : ℝ) / θ < 1 / A := by
    apply (div_lt_div_iff₀ hθpos hApos).2
    nlinarith
  obtain ⟨C, hClo, hChi⟩ := exists_rat_btwn hCinterval
  have hC1 : 1 < (C : ℝ) := by
    have : (1 : ℝ) < (A : ℝ) / θ := (lt_div_iff₀ hθpos).2 (by simpa using hθA)
    exact lt_trans this hClo
  have hCpos : 0 < (C : ℝ) := by linarith
  have hACθ : (A : ℝ) < (C : ℝ) * θ := (div_lt_iff₀ hθpos).mp hClo
  have hCA : (C : ℝ) * A < 1 := (lt_div_iff₀ hApos).mp hChi
  have hAinvC : (A : ℝ) < 1 / C := (lt_div_iff₀ hCpos).2 (by nlinarith)
  have hCθ1 : (C : ℝ) * θ < 1 := by nlinarith [mul_lt_mul_of_pos_left hθA hCpos]
  have hBinterval : (A : ℝ) < min (1 / (C : ℝ)) ((C : ℝ) * θ) :=
    lt_min hAinvC hACθ
  obtain ⟨B, hBlo, hBhi⟩ := exists_rat_btwn hBinterval
  have hBinv : (B : ℝ) < 1 / C := lt_of_lt_of_le hBhi (min_le_left _ _)
  have hBCθ : (B : ℝ) < (C : ℝ) * θ := lt_of_lt_of_le hBhi (min_le_right _ _)
  exact ⟨θ, A, B, C, hθpos, hθA, hBlo, lt_trans hBCθ hCθ1,
    hgap, hC1, hBinv, hBCθ, hCθ1⟩

theorem exists_eta_preserving_exponent_gap
    (nu theta A : ℝ) (hnu : 2 < nu) (hA : 0 < A)
    (hgap : 1 - theta < nu * (A - theta)) :
    ∃ eta : ℝ, 0 < eta ∧ eta < 1 ∧
      0 < nu * (A * (1 - eta) - theta) - (1 - theta) := by
  let gap : ℝ := nu * (A - theta) - (1 - theta)
  have hgap_pos : 0 < gap := by dsimp [gap]; linarith
  have hnu_pos : 0 < nu := by linarith
  have hden_pos : 0 < 2 * nu * A := by positivity
  let eta : ℝ := min (1 / 2) (gap / (2 * nu * A))
  have heta_pos : 0 < eta := by
    dsimp [eta]
    exact lt_min (by norm_num) (div_pos hgap_pos hden_pos)
  have heta_half : eta ≤ 1 / 2 := min_le_left _ _
  have heta_lt_one : eta < 1 := by linarith
  have heta_gap : eta ≤ gap / (2 * nu * A) := min_le_right _ _
  have hscaled : eta * (2 * nu * A) ≤ gap :=
    (le_div_iff₀ hden_pos).mp heta_gap
  refine ⟨eta, heta_pos, heta_lt_one, ?_⟩
  dsimp [gap] at hgap_pos hscaled
  nlinarith



end PiExponent

end OAI

namespace OAI

namespace PiExponent

theorem exists_small_rational_sigma
    (m : ℕ) (α β θ : ℝ) (hα : α < 1) (hβ : β < 1) (hθ : θ < 1) :
    ∃ σ : ℚ, 0 < (σ : ℝ) ∧
      (1 + 3 * (σ : ℝ)) ^ (m + 1) * α < 1 ∧
      (1 + 3 * (σ : ℝ)) ^ m * β < 1 ∧
      (1 + (σ : ℝ)) * θ < 1 := by
  have hopenα : IsOpen {s : ℝ | (1 + 3 * s) ^ (m + 1) * α < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  have hopenβ : IsOpen {s : ℝ | (1 + 3 * s) ^ m * β < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  have hopenθ : IsOpen {s : ℝ | (1 + s) * θ < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  have hopen : IsOpen {s : ℝ |
      (1 + 3 * s) ^ (m + 1) * α < 1 ∧
      (1 + 3 * s) ^ m * β < 1 ∧
      (1 + s) * θ < 1} :=
    hopenα.inter (hopenβ.inter hopenθ)
  have hzero : (0 : ℝ) ∈ {s : ℝ |
      (1 + 3 * s) ^ (m + 1) * α < 1 ∧
      (1 + 3 * s) ^ m * β < 1 ∧
      (1 + s) * θ < 1} := by
    simpa using And.intro hα (And.intro hβ hθ)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 hzero
  obtain ⟨σ, hσ0, hσε⟩ := exists_rat_btwn hε
  have hσmem : (σ : ℝ) ∈ Metric.ball 0 ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hσ0]
    exact hσε
  exact ⟨σ, hσ0, hball hσmem⟩

end PiExponent

end OAI

namespace OAI

open Filter Topology

namespace PiExponent

 theorem tendsto_nat_add_one_div_pow {r : ℝ} (hr : 1 < r) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) / r ^ n) atTop (𝓝 0) := by
  have h₁ := tendsto_pow_const_div_const_pow_of_one_lt 1 hr
  have h₀ := tendsto_pow_const_div_const_pow_of_one_lt 0 hr
  simpa only [pow_one, pow_zero, ← add_div, zero_add] using h₁.add h₀

 theorem tendsto_pow_div_nat_add_one {r : ℝ} (hr : 1 < r) :
    Tendsto (fun n : ℕ => r ^ n / ((n : ℝ) + 1)) atTop atTop := by
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < ((n : ℝ) + 1) / r ^ n :=
    Filter.Eventually.of_forall fun n =>
      div_pos (by positivity) (pow_pos (zero_lt_one.trans hr) n)
  have hwithin : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / r ^ n)
      atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_nat_add_one_div_pow hr, hpos⟩
  have hinv := hwithin.inv_tendsto_nhdsGT_zero
  change Tendsto (fun n : ℕ => (((n : ℝ) + 1) / r ^ n)⁻¹) atTop atTop at hinv
  simpa only [inv_div] using hinv

end PiExponent

end OAI

namespace OAI

noncomputable section

open Filter
open scoped Topology

namespace PiExponent

theorem dimensionK_le (C : ℝ) (hC : 0 ≤ C) (m : ℕ) :
    (⌊C ^ m⌋₊ : ℝ) ≤ C ^ m :=
  Nat.floor_le (pow_nonneg hC m)

theorem dimensionK_one_le (C : ℝ) (hC : 1 ≤ C) (m : ℕ) :
    1 ≤ ⌊C ^ m⌋₊ := by
  exact (Nat.one_le_floor_iff _).2 (one_le_pow₀ hC)

theorem dimensionW_pos (B : ℝ) (hB : 0 < B) (m : ℕ) :
    0 < (B ^ m)⁻¹ := by
  exact inv_pos.mpr (pow_pos hB m)

theorem dimensionV_pos (theta B C : ℝ) (htheta : 0 < theta)
    (hB : 0 < B) (hC : 1 ≤ C) (m : ℕ) :
    0 < (2 * (⌊C ^ m⌋₊ : ℝ) * theta ^ m * (B ^ m)⁻¹) := by
  have hK : 0 < (⌊C ^ m⌋₊ : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (dimensionK_one_le C hC m))
  exact mul_pos (mul_pos (mul_pos (by norm_num) hK) (pow_pos htheta m))
    (dimensionW_pos B hB m)

theorem dimension_volume (theta B C : ℝ) (htheta : 0 < theta)
    (hB : 0 < B) (hC : 1 ≤ C) (m : ℕ) :
    (⌊C ^ m⌋₊ : ℝ) * ((B ^ m)⁻¹ / (2 * (⌊C ^ m⌋₊ : ℝ) * theta ^ m * (B ^ m)⁻¹)) *
      theta ^ m = 1 / 2 := by
  have hK : (⌊C ^ m⌋₊ : ℝ) ≠ 0 := by
    exact ne_of_gt (by exact_mod_cast
      (lt_of_lt_of_le Nat.zero_lt_one (dimensionK_one_le C hC m)))
  have ht : theta ^ m ≠ 0 := ne_of_gt (pow_pos htheta m)
  have hw : (B ^ m)⁻¹ ≠ 0 := ne_of_gt (dimensionW_pos B hB m)
  field_simp

theorem dimensionK_div_W_le (B C : ℝ) (hB : 0 < B) (hC : 0 ≤ C) (m : ℕ) :
    (⌊C ^ m⌋₊ : ℝ) / (B ^ m)⁻¹ ≤ (C * B) ^ m := by
  rw [div_inv_eq_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (dimensionK_le C hC m) (pow_pos hB m).le

theorem dimensionV_geometric_lower (theta B C : ℝ) (htheta : 0 < theta)
    (hB : 0 < B) (m : ℕ) (hlarge : 2 ≤ C ^ m) :
    (C * theta / B) ^ m ≤ (2 * (⌊C ^ m⌋₊ : ℝ) * theta ^ m * (B ^ m)⁻¹) := by
  have hfloor : C ^ m < (⌊C ^ m⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hK : C ^ m ≤ 2 * (⌊C ^ m⌋₊ : ℝ) := by linarith
  rw [div_pow, mul_pow, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hK (pow_pos htheta m).le)
    (inv_pos.mpr (pow_pos hB m)).le

theorem dimension_volume_lt_one (theta C : ℝ) (htheta : 0 < theta)
    (hC : 0 ≤ C) (hsmall : C * theta < 1) (m : ℕ) (hm : 1 ≤ m) :
    (⌊C ^ m⌋₊ : ℝ) * theta ^ m < 1 := by
  calc
    (⌊C ^ m⌋₊ : ℝ) * theta ^ m ≤ C ^ m * theta ^ m :=
      mul_le_mul_of_nonneg_right (dimensionK_le C hC m) (pow_pos htheta m).le
    _ = (C * theta) ^ m := (mul_pow _ _ _).symm
    _ < 1 := pow_lt_one₀ (mul_nonneg hC htheta.le) hsmall (by omega)

theorem dimension_error_le (theta B C a b : ℝ) (htheta : 0 < theta)
    (hB : 0 < B) (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (m : ℕ) (hlarge : 2 ≤ C ^ m) :
    (a * (m : ℝ) + b) / (2 * (⌊C ^ m⌋₊ : ℝ) * theta ^ m * (B ^ m)⁻¹) +
        100 * (⌊C ^ m⌋₊ : ℝ) / (B ^ m)⁻¹ ≤
      (a * (m : ℝ) + b) / (C * theta / B) ^ m + 100 * (C * B) ^ m := by
  have hr : 0 < (C * theta / B) ^ m := by
    have hCp : 0 < C := by
      by_contra hn
      have hz : C = 0 := le_antisymm (le_of_not_gt hn) hC
      subst C
      rcases m with _ | m <;> norm_num at hlarge
    positivity
  apply add_le_add
  · exact div_le_div_of_nonneg_left (by positivity) hr
      (dimensionV_geometric_lower theta B C htheta hB m hlarge)
  · rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (dimensionK_div_W_le B C hB hC m) (by norm_num)

theorem dimension_collision_identity (theta A B C eta : ℝ)
    (htheta : 0 < theta) (hA : 0 < A) (hB : 0 < B) (hC : 1 ≤ C) (m : ℕ) :
    eta ^ 2 * (⌊C ^ m⌋₊ : ℝ) * theta ^ m /
        (((m : ℝ) + 1) * (2 * (⌊C ^ m⌋₊ : ℝ) * theta ^ m * (B ^ m)⁻¹) * A ^ m) =
      eta ^ 2 * (B / A) ^ m / (2 * ((m : ℝ) + 1)) := by
  have hK : (⌊C ^ m⌋₊ : ℝ) ≠ 0 := by
    exact ne_of_gt (by exact_mod_cast
      (lt_of_lt_of_le Nat.zero_lt_one (dimensionK_one_le C hC m)))
  have ht : theta ^ m ≠ 0 := ne_of_gt (pow_pos htheta m)
  have hA' : A ^ m ≠ 0 := ne_of_gt (pow_pos hA m)
  have hB' : B ^ m ≠ 0 := ne_of_gt (pow_pos hB m)
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [div_pow]
  field_simp

theorem tendsto_dimension_error_majorant (theta B C a b : ℝ)
    (hB : 0 < B) (hC : 0 < C) (hsmall : C * B < 1)
    (hlarge : 1 < C * theta / B) :
    Tendsto (fun m : ℕ => (a * (m : ℝ) + b) / (C * theta / B) ^ m +
      100 * (C * B) ^ m) atTop (𝓝 0) := by
  have h₁ := tendsto_pow_const_div_const_pow_of_one_lt 1 hlarge
  have h₀ := tendsto_pow_const_div_const_pow_of_one_lt 0 hlarge
  have hlin : Tendsto (fun m : ℕ => (a * (m : ℝ) + b) /
      (C * theta / B) ^ m) atTop (𝓝 0) := by
    convert (h₁.const_mul a).add (h₀.const_mul b) using 1
    · ext m
      simp only [pow_one, pow_zero]
      ring
    · simp
  have hgeom := tendsto_pow_atTop_nhds_zero_of_lt_one (mul_pos hC hB).le hsmall
  simpa only [mul_zero, add_zero] using hlin.add (hgeom.const_mul 100)

theorem tendsto_dimension_collision (A B eta : ℝ)
    (hratio : 1 < B / A) (heta : 0 < eta) :
    Tendsto (fun m : ℕ => eta ^ 2 * (B / A) ^ m /
      (2 * ((m : ℝ) + 1))) atTop atTop := by
  have h := (tendsto_pow_div_nat_add_one hratio).const_mul_atTop
    (show 0 < eta ^ 2 / 2 by positivity)
  convert h using 1
  ext m
  rw [mul_div_mul_comm]

theorem exists_dimension_margin (theta A B C eta a b epsilon target : ℝ)
    (htheta : 0 < theta) (hB : 0 < B) (hC : 1 < C)
    (hsmall : C * B < 1) (hlarge : 1 < C * theta / B)
    (hratio : 1 < B / A) (heta : 0 < eta)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hepsilon : 0 < epsilon) :
    ∃ m : ℕ, 1 ≤ m ∧
      (a * (m : ℝ) + b) / (2 * (⌊C ^ m⌋₊ : ℝ) * theta ^ m * (B ^ m)⁻¹) +
        100 * (⌊C ^ m⌋₊ : ℝ) / (B ^ m)⁻¹ < epsilon ∧
      target < eta ^ 2 * (B / A) ^ m / (2 * ((m : ℝ) + 1)) := by
  have herrors := (tendsto_dimension_error_majorant theta B C a b hB
    (zero_lt_one.trans hC) hsmall hlarge).eventually (gt_mem_nhds hepsilon)
  have hcollision := (tendsto_dimension_collision A B eta hratio heta).eventually
    (eventually_gt_atTop target)
  have hfloor := (tendsto_pow_atTop_atTop_of_one_lt hC).eventually
    (eventually_ge_atTop (2 : ℝ))
  have hgood : ∀ᶠ m : ℕ in atTop, 1 ≤ m ∧
      (a * (m : ℝ) + b) / (2 * (⌊C ^ m⌋₊ : ℝ) * theta ^ m * (B ^ m)⁻¹) +
        100 * (⌊C ^ m⌋₊ : ℝ) / (B ^ m)⁻¹ < epsilon ∧
      target < eta ^ 2 * (B / A) ^ m / (2 * ((m : ℝ) + 1)) := by
    filter_upwards [herrors, hcollision, hfloor, eventually_ge_atTop 1]
      with m herror hcollision hfloor hm
    exact ⟨hm, (dimension_error_le theta B C a b htheta hB
      (zero_lt_one.trans hC).le ha hb m hfloor).trans_lt herror, hcollision⟩
  exact hgood.exists

end PiExponent

end

end OAI

namespace OAI.PiExponent

theorem exists_initial_scale (nu theta epsilon : ℝ) (_htheta : 0 < theta)
    (hepsilon : 0 < epsilon) :
    ∃ F0 : ℝ, 0 < F0 ∧ 2 / theta < F0 ∧ nu / F0 < epsilon / 3 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (max (2 / theta) (3 * nu / epsilon)))
  have hF : 1 < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
  have hthetaF : 2 / theta < (N : ℝ) :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hN
  have hnuF : 3 * nu / epsilon < (N : ℝ) :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hN
  refine ⟨N, by linarith, hthetaF, ?_⟩
  apply (div_lt_iff₀ (show (0 : ℝ) < N by linarith)).2
  have := (div_lt_iff₀ hepsilon).mp hnuF
  nlinarith

end OAI.PiExponent


open OAI.PiExponent in
theorem params :
  ∀ ν : ℝ, 2 < ν → ∃ (θ A B C σ : ℚ) (η ε F : ℝ) (m : ℕ),
    let K : ℕ := ⌊(C : ℝ) ^ m⌋₊
    let w : ℝ := ((B : ℝ) ^ m)⁻¹
    let v : ℝ := 2 * K * (θ : ℝ) ^ m * w
    0 < (θ : ℝ) ∧ (θ : ℝ) < A ∧ (A : ℝ) < B ∧ (B : ℝ) < 1 ∧
    1 < (C : ℝ) ∧ (B : ℝ) < 1 / C ∧ (B : ℝ) < C * θ ∧ (C : ℝ) * θ < 1 ∧
    0 < η ∧ η < 1 ∧ 0 < ε ∧ ε ≤ 1/2 ∧
    ε < ν * ((A : ℝ) * (1-η) - θ) - (1 - θ) ∧ 2 / (θ : ℝ) < F ∧
    ν / F < ε / 3 ∧ 1 ≤ m ∧
    ((Real.log 4 + 4) * F * m + 2 * Real.log 2) / v + 100 * K / w < ε / 3 ∧
    2 < Real.log 2 / 4 * (η^2 * (K : ℝ) * (θ : ℝ)^m / ((m+1 : ℝ) * v * (A : ℝ)^m)) ∧
    0 < (σ : ℝ) ∧ (1 + 3 * (σ : ℝ))^(m+1) * (1/2 : ℝ) < 1 ∧
    (1 + 3 * (σ : ℝ))^m * (K * (θ : ℝ)^m) < 1 ∧ (1 + (σ : ℝ)) * θ < 1 := by
  intro nu hnu
  obtain ⟨tQ, AQ, BQ, CQ, htheta, hthetaA, hAB, hB1, hgap0, hC1, hBinv, hBC, hCtheta⟩ :=
    exists_rational_parameters nu hnu
  obtain ⟨etaR, heta, heta1, hgapeta⟩ := exists_eta_preserving_exponent_gap
    nu tQ AQ hnu (lt_trans htheta hthetaA) hgap0
  have A_pos : 0 < (AQ : ℝ) := lt_trans htheta hthetaA
  have B_pos : 0 < (BQ : ℝ) := lt_trans A_pos hAB
  have C_pos : 0 < (CQ : ℝ) := lt_trans zero_lt_one hC1
  have A_lt_one : (AQ : ℝ) < 1 := lt_trans hAB hB1
  have theta_lt_one : (tQ : ℝ) < 1 := lt_trans hthetaA A_lt_one
  have CB_lt_one : (CQ : ℝ) * BQ < 1 := by
    have h := (lt_div_iff₀ C_pos).mp hBinv
    simpa only [mul_comm] using h
  have one_lt_C_theta_div_B : 1 < (CQ : ℝ) * tQ / BQ := by
    apply (lt_div_iff₀ B_pos).2
    simpa using hBC
  have one_lt_B_div_A : 1 < (BQ : ℝ) / AQ := by
    apply (lt_div_iff₀ A_pos).2
    simpa using hAB
  let gap : ℝ := nu * ((AQ : ℝ) * (1 - etaR) - tQ) - (1 - tQ)
  have hgap : 0 < gap := hgapeta
  let eps : ℝ := min (gap / 2) (1 / 2)
  have epsPos : 0 < eps := lt_min (by positivity) (by norm_num)
  have epsGap : eps < gap := (min_le_left _ _).trans_lt (by linarith)
  have epsHalf : eps ≤ 1 / 2 := min_le_right _ _
  obtain ⟨F, Fpos, Ftheta, Fmargin⟩ := exists_initial_scale nu tQ eps htheta epsPos
  let lambda := Real.log 4 + 4
  let coeff := Real.log 2 / 4
  have lambdaPos : 0 < lambda := by dsimp [lambda]; positivity
  have coeffPos : 0 < coeff := by dsimp [coeff]; positivity
  obtain ⟨m, hm, dim, coll⟩ := exists_dimension_margin
    tQ AQ BQ CQ etaR (lambda * F) (2 * Real.log 2)
    (eps / 3) (2 / coeff) htheta B_pos hC1
    CB_lt_one one_lt_C_theta_div_B one_lt_B_div_A heta
    (mul_pos lambdaPos Fpos).le (by positivity) (by positivity)
  let K := ⌊(CQ : ℝ) ^ m⌋₊
  have centers : (K : ℝ) * (tQ : ℝ) ^ m < 1 :=
    dimension_volume_lt_one tQ CQ htheta C_pos.le hCtheta m hm
  obtain ⟨sig, sigPos, sigVol, sigK, sigTheta⟩ :=
    exists_small_rational_sigma m (1 / 2) ((K : ℝ) * (tQ : ℝ) ^ m)
      tQ (by norm_num) centers theta_lt_one
  have collision : 2 < coeff *
      (etaR ^ 2 * (K : ℝ) * (tQ : ℝ) ^ m /
        (((m : ℝ) + 1) * (2 * (⌊(CQ : ℝ) ^ m⌋₊ : ℝ) * (tQ : ℝ) ^ m * ((BQ : ℝ) ^ m)⁻¹) * (AQ : ℝ) ^ m)) := by
    dsimp only [K]
    rw [dimension_collision_identity tQ AQ BQ CQ etaR
      htheta A_pos B_pos hC1.le]
    exact (div_lt_iff₀ coeffPos).mp coll |>.trans_eq (mul_comm _ _)
  exact ⟨tQ, AQ, BQ, CQ, sig, etaR, eps, F, m,
    htheta, hthetaA, hAB, hB1, hC1, hBinv,
    hBC, hCtheta, heta, heta1, epsPos, epsHalf,
    epsGap, Ftheta, Fmargin, hm, dim, collision, sigPos, sigVol, sigK, sigTheta⟩


theorem select :
  ∀ ν : ℝ, 0 < ν →
    (∀ Q : ℕ, ∃ p : ℤ, ∃ q : ℕ,
      Q ≤ q ∧ |Real.pi - (p : ℝ) / q| ≤ (q : ℝ) ^ (-ν)) →
    ∀ (m : ℕ) (X D : ℝ), ∃ (p : ℕ → ℤ) (q : ℕ → ℕ), ∀ n < m,
      let w := fun i : ℕ => (Nat.ceil (Real.log (q i)) : ℝ)
      2 ≤ q n ∧ p n ≠ 0 ∧
        |Real.pi - (p n : ℝ) / q n| ≤ (q n : ℝ) ^ (-ν) ∧
        X < w n ∧ D * ((List.range n).reverse.map w).prod < w n := by
  intro ν hν happ m X D
  induction m with
  | zero => exact ⟨fun _ => 0, fun _ => 0, fun n hn => absurd hn (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨p, q, hpq⟩ := ih
    set P : ℝ := D * ((List.range m).reverse.map (fun i : ℕ => (Nat.ceil (Real.log (q i)) : ℝ))).prod with hP
    set M : ℝ := max X P + 1 with hM
    obtain ⟨p', q', hQ, happr⟩ := happ (⌈Real.exp M⌉₊ + 2)
    have hq2 : 2 ≤ q' := by omega
    have hq'pos : (0 : ℝ) < q' := by exact_mod_cast (by omega : 0 < q')
    have hlog : M < (Nat.ceil (Real.log q') : ℝ) := by
      have h1 : Real.exp M < (q' : ℝ) := by
        have := Nat.le_ceil (Real.exp M)
        have h2 : ((⌈Real.exp M⌉₊ + 2 : ℕ) : ℝ) ≤ q' := by exact_mod_cast hQ
        push_cast at h2
        linarith
      have h3 : M < Real.log q' := by
        rw [Real.lt_log_iff_exp_lt hq'pos]; exact h1
      exact lt_of_lt_of_le h3 (Nat.le_ceil _)
    have hp' : p' ≠ 0 := by
      rintro rfl
      have hle : (q' : ℝ) ^ (-ν) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ q')) (by linarith)
      simp at happr
      have := Real.pi_gt_three
      rw [abs_of_pos Real.pi_pos] at happr
      linarith
    refine ⟨Function.update p m p', Function.update q m q', ?_⟩
    intro n hn
    have hprod : ∀ k ≤ m, ((List.range k).reverse.map
        (fun i : ℕ => (Nat.ceil (Real.log ((Function.update q m q' i : ℕ) : ℝ)) : ℝ))).prod =
        ((List.range k).reverse.map (fun i : ℕ => (Nat.ceil (Real.log (q i : ℝ)) : ℝ))).prod := by
      intro k hk
      congr 1
      apply List.map_congr_left
      intro i hi
      rw [List.mem_reverse, List.mem_range] at hi
      rw [Function.update_of_ne (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
    · have := hpq n hlt
      simp only [] at this ⊢
      rw [hprod n hlt.le, Function.update_of_ne hlt.ne, Function.update_of_ne hlt.ne]
      exact this
    · simp only []
      rw [hprod n le_rfl, Function.update_self, Function.update_self]
      refine ⟨hq2, hp', happr, ?_, ?_⟩
      · have := le_max_left X P; linarith
      · have := le_max_right X P; rw [← hP]; linarith


theorem excl (hfull : H1) (hloss : H2) :
  ∀ ν : ℝ, 2 < ν → ∀ (θ A B C σ : ℚ) (η ε F : ℝ) (m : ℕ),
    let K : ℕ := ⌊(C : ℝ) ^ m⌋₊
    let w : ℝ := ((B : ℝ) ^ m)⁻¹
    let v : ℝ := 2 * K * (θ : ℝ) ^ m * w
    (0 < (θ : ℝ) ∧ (θ : ℝ) < A ∧ (A : ℝ) < B ∧ (B : ℝ) < 1 ∧
    1 < (C : ℝ) ∧ (B : ℝ) < 1 / C ∧ (B : ℝ) < C * θ ∧ (C : ℝ) * θ < 1 ∧
    0 < η ∧ η < 1 ∧ 0 < ε ∧ ε ≤ 1/2 ∧
    ε < ν * ((A : ℝ) * (1-η) - θ) - (1 - θ) ∧ 2 / (θ : ℝ) < F ∧
    ν / F < ε / 3 ∧ 1 ≤ m ∧
    ((Real.log 4 + 4) * F * m + 2 * Real.log 2) / v + 100 * K / w < ε / 3 ∧
    2 < Real.log 2 / 4 * (η^2 * (K : ℝ) * (θ : ℝ)^m / ((m+1 : ℝ) * v * (A : ℝ)^m)) ∧
    0 < (σ : ℝ) ∧ (1 + 3 * (σ : ℝ))^(m+1) * (1/2 : ℝ) < 1 ∧
    (1 + 3 * (σ : ℝ))^m * (K * (θ : ℝ)^m) < 1 ∧ (1 + (σ : ℝ)) * θ < 1) →
    let S := (θ : ℝ) + Real.log 4 + Real.log (2*K) + ν + Real.log (200*K)
    let X := max 1 (((Real.log 4 + 4) * m + S) / (ε/3))
    let D := 2 * (m+2 : ℝ)^(m+2) * (1 + (m+2 : ℝ) / σ)^(m+2) *
      (max 1 (max v (1 / θ) / min w 1))^(m+1)
    ∀ (p : ℕ → ℤ) (q : ℕ → ℕ),
      let wt := fun i : ℕ => (Nat.ceil (Real.log (q i)) : ℝ)
      (∀ i < m, 2 ≤ q i ∧ p i ≠ 0 ∧ X < wt i ∧
        D * ((List.range i).reverse.map wt).prod < wt i) →
      ∃ i < m, (q i : ℝ) ^ (-ν) < |Real.pi - (p i : ℝ) / q i| := by
  revert hfull hloss
  intro hfull hloss ν hν θ A B C σ η ε F m
  dsimp only
  intro hpar p q hblock
  by_contra h
  push Not at h
  obtain ⟨L, hL⟩ := hloss ν hν θ A B C σ η ε F m hpar p q hblock h
  obtain ⟨H, hHL, hH⟩ := hfull ν hν θ A B C σ η ε F m hpar p q hblock L
  exact hL H hHL hH

theorem pi_exp (hexcl :
  ∀ ν : ℝ, 2 < ν → ∀ (θ A B C σ : ℚ) (η ε F : ℝ) (m : ℕ),
    let K : ℕ := ⌊(C : ℝ) ^ m⌋₊
    let w : ℝ := ((B : ℝ) ^ m)⁻¹
    let v : ℝ := 2 * K * (θ : ℝ) ^ m * w
    (0 < (θ : ℝ) ∧ (θ : ℝ) < A ∧ (A : ℝ) < B ∧ (B : ℝ) < 1 ∧
    1 < (C : ℝ) ∧ (B : ℝ) < 1 / C ∧ (B : ℝ) < C * θ ∧ (C : ℝ) * θ < 1 ∧
    0 < η ∧ η < 1 ∧ 0 < ε ∧ ε ≤ 1/2 ∧
    ε < ν * ((A : ℝ) * (1-η) - θ) - (1 - θ) ∧ 2 / (θ : ℝ) < F ∧
    ν / F < ε / 3 ∧ 1 ≤ m ∧
    ((Real.log 4 + 4) * F * m + 2 * Real.log 2) / v + 100 * K / w < ε / 3 ∧
    2 < Real.log 2 / 4 * (η^2 * (K : ℝ) * (θ : ℝ)^m / ((m+1 : ℝ) * v * (A : ℝ)^m)) ∧
    0 < (σ : ℝ) ∧ (1 + 3 * (σ : ℝ))^(m+1) * (1/2 : ℝ) < 1 ∧
    (1 + 3 * (σ : ℝ))^m * (K * (θ : ℝ)^m) < 1 ∧ (1 + (σ : ℝ)) * θ < 1) →
    let S := (θ : ℝ) + Real.log 4 + Real.log (2*K) + ν + Real.log (200*K)
    let X := max 1 (((Real.log 4 + 4) * m + S) / (ε/3))
    let D := 2 * (m+2 : ℝ)^(m+2) * (1 + (m+2 : ℝ) / σ)^(m+2) *
      (max 1 (max v (1 / θ) / min w 1))^(m+1)
    ∀ (p : ℕ → ℤ) (q : ℕ → ℕ),
      let wt := fun i : ℕ => (Nat.ceil (Real.log (q i)) : ℝ)
      (∀ i < m, 2 ≤ q i ∧ p i ≠ 0 ∧ X < wt i ∧
        D * ((List.range i).reverse.map wt).prod < wt i) →
      ∃ i < m, (q i : ℝ) ^ (-ν) < |Real.pi - (p i : ℝ) / q i|) :
  ∀ ν : ℝ, 2 < ν → ∃ Q : ℕ, 2 ≤ Q ∧
    ∀ (p : ℤ) (q : ℕ), Q ≤ q → (q : ℝ) ^ (-ν) ≤ |Real.pi - (p : ℝ) / (q : ℝ)| := by
  revert hexcl
  have hpar := params
  have hselect := select
  revert hpar hselect
  intro hpar hselect hexcl
  intro ν hν
  by_contra h
  push Not at h
  have hbad (Q : ℕ) : ∃ p : ℤ, ∃ q : ℕ, Q ≤ q ∧
      |Real.pi - (p : ℝ) / q| ≤ (q : ℝ) ^ (-ν) := by
    obtain ⟨p, q, hq, he⟩ := h (max Q 2) (le_max_right _ _)
    exact ⟨p, q, le_trans (le_max_left _ _) hq, he.le⟩
  obtain ⟨θ, A, B, C, σ, η, ε, F, m, hm⟩ := hpar ν hν
  have noBlock := hexcl ν hν θ A B C σ η ε F m hm
  let K : ℕ := ⌊(C : ℝ) ^ m⌋₊
  let w : ℝ := ((B : ℝ) ^ m)⁻¹
  let v : ℝ := 2 * K * (θ : ℝ)^m * w
  let S : ℝ := (θ : ℝ) + Real.log 4 + Real.log (2*K) + ν + Real.log (200*K)
  let X : ℝ := max 1 (((Real.log 4 + 4) * m + S) / (ε/3))
  let D : ℝ := 2 * (m+2 : ℝ)^(m+2) * (1 + (m+2 : ℝ) / σ)^(m+2) *
    (max 1 (max v (1 / θ) / min w 1))^(m+1)
  obtain ⟨p, q, hq⟩ := hselect ν (by linarith) hbad m X D
  obtain ⟨i, hi, hlarge⟩ := noBlock p q (fun i hi => by
    obtain ⟨hden, hnum, _, hx, hd⟩ := hq i hi
    exact ⟨hden, hnum, hx, hd⟩)
  exact (not_lt_of_ge (hq i hi).2.2.1) hlarge

private theorem mo83550_of_pi_exp
    (hpi : ∀ ν : ℝ, 2 < ν → ∃ Q : ℕ, 2 ≤ Q ∧
      ∀ (p : ℤ) (q : ℕ), Q ≤ q → (q : ℝ) ^ (-ν) ≤ |Real.pi - (p : ℝ) / (q : ℝ)|) :
    Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * |Real.sin n|) Filter.atTop Filter.atTop := by
  obtain ⟨Q, hQ2, hbound⟩ := hpi (5 / 2) (by norm_num)
  have hpow : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 2 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  have hlim : Filter.Tendsto (fun n : ℕ => (2 / Real.pi) * (n : ℝ) ^ (1 / 2 : ℝ))
      Filter.atTop Filter.atTop :=
    hpow.const_mul_atTop (by positivity)
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hlim
  filter_upwards [Filter.eventually_ge_atTop (4 * Q)] with n hn
  have hpi_gt3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt4 : Real.pi < 4 := Real.pi_lt_four
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let k : ℕ := Nat.floor ((n : ℝ) / Real.pi + 1 / 2)
  have hk_ge_Q : Q ≤ k := by
    apply Nat.le_floor
    have hnQ : (4 * Q : ℝ) ≤ n := by exact_mod_cast hn
    have hdiv : (Q : ℝ) ≤ (n : ℝ) / Real.pi := by
      rw [le_div_iff₀ hpi_pos]
      nlinarith
    linarith
  have hk_pos : 0 < k := lt_of_lt_of_le (by omega) hk_ge_Q
  have hkR_pos : (0 : ℝ) < k := by exact_mod_cast hk_pos
  have hk_le_n : k ≤ n := by
    have hfl : (k : ℝ) ≤ (n : ℝ) / Real.pi + 1 / 2 := Nat.floor_le (by positivity)
    have hdiv : (n : ℝ) / Real.pi ≤ (n : ℝ) / 3 := by
      exact div_le_div_of_nonneg_left hn_pos.le (by norm_num) hpi_gt3.le
    have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast (show 8 ≤ n by omega)
    exact_mod_cast (show (k : ℝ) ≤ n by linarith)
  have hdist_le : |(n : ℝ) - (k : ℝ) * Real.pi| ≤ Real.pi / 2 := by
    have h1 : (k : ℝ) ≤ (n : ℝ) / Real.pi + 1 / 2 := Nat.floor_le (by positivity)
    have h2 : (n : ℝ) / Real.pi + 1 / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hdiff : |(n : ℝ) / Real.pi - (k : ℝ)| ≤ 1 / 2 := by
      rw [abs_le]; constructor <;> linarith
    have heq : (n : ℝ) - (k : ℝ) * Real.pi = ((n : ℝ) / Real.pi - (k : ℝ)) * Real.pi := by
      field_simp
    rw [heq, abs_mul, abs_of_pos hpi_pos]
    nlinarith
  have hsin_eq : |Real.sin (n : ℝ)| = Real.sin |(n : ℝ) - (k : ℝ) * Real.pi| := by
    have hs : Real.sin ((n : ℝ) - (k : ℤ) * Real.pi) = (-1 : ℝ) ^ k * Real.sin (n : ℝ) := by
      rw [Real.sin_sub_int_mul_pi]
      simp
    have hab : |Real.sin ((n : ℝ) - (k : ℝ) * Real.pi)| = |Real.sin (n : ℝ)| := by
      have : |Real.sin ((n : ℝ) - (k : ℤ) * Real.pi)| = |(-1 : ℝ) ^ k * Real.sin (n : ℝ)| := by
        rw [hs]
      simpa [Int.cast_natCast, abs_mul] using this
    rw [← hab]
    have hnonneg : 0 ≤ Real.sin |(n : ℝ) - (k : ℝ) * Real.pi| :=
      Real.sin_nonneg_of_mem_Icc ⟨abs_nonneg _, by linarith⟩
    rcases le_or_gt 0 ((n : ℝ) - (k : ℝ) * Real.pi) with hpos | hneg
    · rw [abs_of_nonneg hpos, abs_of_nonneg (by rwa [abs_of_nonneg hpos] at hnonneg)]
    · rw [abs_of_neg hneg, Real.sin_neg] at hnonneg ⊢
      exact abs_of_nonpos (by linarith)
  have hsin_lb : (2 / Real.pi) * |(n : ℝ) - (k : ℝ) * Real.pi| ≤ |Real.sin (n : ℝ)| := by
    rw [hsin_eq]
    exact Real.mul_le_sin (abs_nonneg _) hdist_le
  have hpi_lb : (k : ℝ) ^ (-(5 / 2 : ℝ)) ≤ |Real.pi - (n : ℝ) / (k : ℝ)| := by
    simpa using hbound (n : ℤ) k hk_ge_Q
  have hdiff_lb_k : (k : ℝ) ^ (-(3 / 2 : ℝ)) ≤ |(n : ℝ) - (k : ℝ) * Real.pi| := by
    have hmul : (k : ℝ) * (k : ℝ) ^ (-(5 / 2 : ℝ)) ≤ (k : ℝ) * |Real.pi - (n : ℝ) / (k : ℝ)| :=
      mul_le_mul_of_nonneg_left hpi_lb hkR_pos.le
    have hlhs : (k : ℝ) * (k : ℝ) ^ (-(5 / 2 : ℝ)) = (k : ℝ) ^ (-(3 / 2 : ℝ)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (k : ℝ)]
      rw [← Real.rpow_add hkR_pos]
      norm_num
    have hrhs : (k : ℝ) * |Real.pi - (n : ℝ) / (k : ℝ)| = |(n : ℝ) - (k : ℝ) * Real.pi| := by
      rw [abs_sub_comm (n : ℝ)]
      calc (k : ℝ) * |Real.pi - (n : ℝ) / (k : ℝ)|
          = |(k : ℝ) * (Real.pi - (n : ℝ) / (k : ℝ))| := by rw [abs_mul, abs_of_pos hkR_pos]
        _ = |(k : ℝ) * Real.pi - (n : ℝ)| := by congr 1; field_simp
    rwa [hlhs, hrhs] at hmul
  have hdiff_lb_n : (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤ |(n : ℝ) - (k : ℝ) * Real.pi| := by
    refine le_trans ?_ hdiff_lb_k
    exact Real.rpow_le_rpow_of_nonpos hkR_pos (by exact_mod_cast hk_le_n) (by norm_num)
  have hpow_eq : (n : ℝ) ^ 2 * (n : ℝ) ^ (-(3 / 2 : ℝ)) = (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]
    norm_num
  calc
    (2 / Real.pi) * (n : ℝ) ^ (1 / 2 : ℝ)
        = (n : ℝ) ^ 2 * ((2 / Real.pi) * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
          rw [← hpow_eq]; ring
    _ ≤ (n : ℝ) ^ 2 * ((2 / Real.pi) * |(n : ℝ) - (k : ℝ) * Real.pi|) := by
          gcongr
    _ ≤ (n : ℝ) ^ 2 * |Real.sin (n : ℝ)| := by
          gcongr

theorem main : H1 → H2 → type_of% @OMA.S_mo_83550.main := by
  intro h1 h2
  exact mo83550_of_pi_exp (pi_exp (excl h1 h2))

end OMA.R_mo_83550_R3
