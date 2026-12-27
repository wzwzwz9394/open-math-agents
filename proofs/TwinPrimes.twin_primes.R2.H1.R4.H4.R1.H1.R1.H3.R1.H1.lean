import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H3_R1
import Mathlib

/-!
Odd-density limit for a signed single-mark sieve.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/
section
open Filter Finset Real Asymptotics Topology

noncomputable def twinFactor (p : ℕ) : ℝ := if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1

theorem twinFactor_mem (p : ℕ) : twinFactor p ∈ Set.Icc 0 1 := by
  unfold twinFactor
  split_ifs with h
  · have : (2:ℝ) < p := by exact_mod_cast h.2
    exact ⟨sub_nonneg.2 (div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (sq_nonneg _)),
      sub_le_self _ (by positivity)⟩
  · simp

theorem odd_linear_product_factorization (S : Finset ℕ) (hS : ∀ p ∈ S, 2 < p) :
    ∏ p ∈ S, (1 - 1/((p:ℝ)-1)) = (∏ p ∈ S, (1 - 1/(p:ℝ))) * ∏ p ∈ S, (1 - 1/((p:ℝ)-1)^2) := by
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  have : (2:ℝ) < p := by exact_mod_cast hS p hp
  field_simp [show (p:ℝ) ≠ 0 by linarith, show (p:ℝ) - 1 ≠ 0 by linarith]
  ring

theorem odd_primes (n : ℕ) :
    ((range n).filter Nat.Prime).erase 2 = (range n).filter fun p => Nat.Prime p ∧ 2 < p := by
  ext p
  simp only [mem_erase, mem_filter]
  exact ⟨fun ⟨a, b, c⟩ => ⟨b, c, c.two_le.lt_of_ne' a⟩, fun ⟨a, b, c⟩ => ⟨c.ne', a, b⟩⟩

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H3_R1.H1 := by
  rintro ⟨M, K, -, hb⟩ Z B
  refine ⟨⟨M, K, fun n hn => TailPrimeProduct.same_primes n ▸ (hb n hn).1⟩, ?_⟩
  have h0 := (tendsto_const_nhds (x := K)).div_atTop
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  -- Mertens' product, from the explicit error term
  have hA : Tendsto (fun n:ℕ => (∏ p ∈ (Ioc 0 n).filter Nat.Prime, (1-(1:ℝ)/p)) * log n) atTop
      (𝓝 (exp (-eulerMascheroniConstant))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using h0.neg.rexp.const_mul (exp (-eulerMascheroniConstant)))
      (by simpa using h0.rexp.const_mul (exp (-eulerMascheroniConstant))) ?_ ?_ <;>
    filter_upwards [eventually_ge_atTop 2] with n hn <;>
    obtain ⟨E, hE, he⟩ := (hb n hn).2 <;>
    rw [he, div_mul_cancel₀ _ (log_pos (Nat.one_lt_cast.2 hn)).ne'] <;>
    gcongr <;> linarith [le_abs_self E, neg_abs_le E]
  -- the same limit for the primes below n
  have hA' : Tendsto (fun n:ℕ => (∏ p ∈ (range n).filter Nat.Prime, (1-(1:ℝ)/p)) * log n) atTop
      (𝓝 (exp (-eulerMascheroniConstant))) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    simp only [← TailPrimeProduct.same_primes, Nat.cast_add_one]
    have e : (fun n:ℕ => log (n:ℝ)) ~[atTop] fun n => log ((n:ℝ) + 1) :=
      IsEquivalent.log (isEquivalent_of_tendsto_one (tendsto_natCast_div_add_atTop 1))
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact (IsEquivalent.refl.mul e).tendsto_nhds hA
  -- the sieve set is the set of odd primes below ⌈z⌉₊
  have hB : ∀ z, B z = (range ⌈z⌉₊).filter fun p => Nat.Prime p ∧ 2 < p := fun z => by
    ext p
    simp only [B, mem_filter, mem_range, Nat.lt_ceil]
    exact ⟨fun h => ⟨h.2.2.2, h.2.1, h.2.2.1⟩,
      fun h => ⟨Nat.lt_succ_of_le (Nat.le_floor h.1.le), h.2.1, h.2.2, h.1⟩⟩
  -- the twin-prime constant as a limit of partial products
  have hT : HasProd twinFactor _ := tendsto_atTop_ciInf
    (fun _ _ h => prod_le_prod_of_subset_of_le_one h (fun p _ => (twinFactor_mem p).1)
      fun p _ _ => (twinFactor_mem p).2)
    ⟨0, Set.forall_mem_range.2 fun _ => prod_nonneg fun p _ => (twinFactor_mem p).1⟩
  have hG := ((hA'.mul hT.multipliable.tendsto_prod_tprod_nat).const_mul 2).comp
    (tendsto_nat_ceil_atTop (α := ℝ))
  refine (IsEquivalent.refl.mul (isEquivalent_nat_ceil.log tendsto_id)).tendsto_nhds (hG.congr' ?_)
  filter_upwards [(tendsto_nat_ceil_atTop (α := ℝ)).eventually_gt_atTop 2] with z hz
  simp only [Pi.mul_apply, Function.comp_apply, twinFactor]
  rw [odd_linear_product_factorization (B z) fun p hp => (mem_filter.1 hp).2.2.1, hB, ← prod_filter,
    ← mul_prod_erase _ _ ((mem_filter (p := Nat.Prime)).2 ⟨mem_range.2 hz, Nat.prime_two⟩),
    odd_primes]
  ring
end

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
