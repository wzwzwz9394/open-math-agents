import OMAReductions.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_50022 Polynomial Encodable Primrec

namespace OMA.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1

private def lead (a : List ℤ) : ℤ :=
  a.foldr (fun x l => if l = 0 then x else l) 0

private def unitSign (x : ℤ) : Prop := x = 1 ∨ x = -1

private def eligible (a : List ℤ) : Prop :=
  (unitSign (a.getD 0 0) ∧ unitSign (lead a)) ∧ a.sum ≠ 0 ∧ ¬ a.sum * lead a < 0

private def czero (a : List ℤ) (z : ℂ) : Prop :=
  (polynomialOfCoefficients a).eval₂ (Int.castRingHom ℂ) z = 0

private def rzero (a : List ℤ) (r : ℝ) : Prop :=
  (polynomialOfCoefficients a).eval₂ (Int.castRingHom ℝ) r = 0

private def hasBoundedUnitRoot (a : List ℤ) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ czero a z ∧
    z ^ (2 * (polynomialOfCoefficients a).natDegree + 1).factorial ≠ 1

private def radialFailure (a : List ℤ) : Prop :=
  ∃ z : ℂ, czero a z ∧ (‖z‖ ≤ 1 / 2 ∨ 2 ≤ ‖z‖)

private def positiveFailure (a : List ℤ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ rzero a r ∧ (1 < r ∨ ∃ z : ℂ, czero a z ∧ ‖z‖ < r)

private def violates (a : List ℤ) (k : ℕ) (t : List ℕ) : Prop :=
  ∃ z : ℂ, czero a z ∧ ‖z‖ < 1 ∧
    ‖z‖ ^ (k + 1) < ‖1 - (t.map (fun i => z ^ i)).sum‖ * (1 - ‖z‖)

def H1 : Prop := REPred hasBoundedUnitRoot

def H2 : Prop := REPred positiveFailure

def H3 : Prop := REPred (fun x : (List ℤ × ℕ) × List ℕ =>
  violates x.1.1 x.1.2 x.2)

section
-- SEARCH LEMMAS
private theorem assert_dom (p : Prop) :
    (Part.assert p (fun _ => Part.some ())).Dom ↔ p :=
  ⟨fun h => h.1, fun h => ⟨h, Part.some_dom _⟩⟩

private theorem re_and {α : Type} [Primcodable α] {p q : α → Prop}
    (hp : REPred p) (hq : REPred q) : REPred (fun a => p a ∧ q a) := by
  unfold REPred at hp hq
  have hstep := hq.comp (Computable.fst : Computable (Prod.fst : α × Unit → α))
  refine (hp.bind hstep.to₂).dom_re.of_eq fun a => ?_
  rw [Part.bind_dom]
  simp only [assert_dom, exists_prop]

private theorem re_or {α : Type} [Primcodable α] {p q : α → Prop}
    (hp : REPred p) (hq : REPred q) : REPred (fun a => p a ∨ q a) := by
  unfold REPred at hp hq
  obtain ⟨_, hf, h⟩ := Partrec.merge' hp hq
  exact hf.dom_re.of_eq fun a => by rw [(h a).2, assert_dom, assert_dom]

private theorem re_all_list {α β : Type} [Primcodable α] [Primcodable β]
    [Inhabited β] {p : α × β → Prop} (hp : REPred p) :
    REPred (fun x : α × List β => ∀ b ∈ x.2, p (x.1, b)) := by
  unfold REPred at hp
  let test (x : α × List β) (i : ℕ) : Part Unit :=
    Part.assert (p (x.1, x.2.getD i default)) fun _ => Part.some ()
  have htest : Partrec₂ (fun x (step : ℕ × Unit) => test x step.1) :=
    (hp.comp (fst.comp fst |>.pair
      ((list_getD (default : β)).comp (snd.comp fst) (fst.comp snd))).to_comp).to₂
  have hrun := Partrec.nat_rec (list_length.comp snd).to_comp
    (Decidable.Partrec.const' (Part.some ())) htest
  let run (x : α × List β) (n : ℕ) : Part Unit :=
    Nat.rec (motive := fun _ => Part Unit) (Part.some ())
      (fun i prev => prev.bind fun _ => test x i) n
  refine hrun.dom_re.of_eq fun x => ?_
  change (run x x.2.length).Dom ↔ _
  have h (n : ℕ) :
      (run x n).Dom ↔ ∀ i < n, p (x.1, x.2.getD i default) := by
    induction n with
    | zero => simp [run]
    | succ n ih =>
      change ((run x n).bind fun _ => test x n).Dom ↔ _
      rw [Part.bind_dom]
      simp only [test, assert_dom, exists_prop, ih]
      constructor
      · rintro ⟨hprev, hn⟩ i hi
        by_cases e : i = n
        · simpa [e] using hn
        · exact hprev i (by omega)
      · intro h
        exact ⟨fun i hi => h i (by omega), h n (by omega)⟩
  rw [h]
  constructor
  · intro h b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
    simpa [List.getD_eq_getElem, hi] using h i hi
  · intro h i hi
    exact h _ (by simpa [List.getD_eq_getElem, hi] using List.getElem_mem hi)

private theorem re_exists_nat {α : Type} [Primcodable α] {p : α × ℕ → Prop}
    (hp : REPred p) : REPred (fun a => ∃ n, p (a, n)) := by
  unfold REPred at hp
  have hnat : Nat.Partrec (fun n =>
      (decode (α := α × ℕ) n : Part (α × ℕ)).bind
        fun x => (Part.assert (p x) (fun _ => Part.some ())).map encode) := hp
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hnat
  have hspec (a : α) (n : ℕ) :
      (Nat.Partrec.Code.eval c (encode (a, n))).Dom ↔ p (a, n) := by
    rw [hc]
    simp [encodek, assert_dom]
  let find (a : α) (i : ℕ) :=
    Nat.Partrec.Code.evaln i.unpair.2 c (encode (a, i.unpair.1))
  have hfind : Primrec₂ find :=
    Nat.Partrec.Code.primrec_evaln.comp
      (((snd.comp (unpair.comp snd)).pair (Primrec.const c)).pair
        (Primrec.encode.comp (fst.pair (fst.comp (unpair.comp snd)))))
  refine (Partrec.rfindOpt hfind.to_comp).dom_re.of_eq fun a => ?_
  rw [Nat.rfindOpt_dom]
  constructor
  · rintro ⟨i, v, hv⟩
    exact ⟨i.unpair.1, (hspec _ _).mp
      (Part.dom_iff_mem.mpr ⟨v, Nat.Partrec.Code.evaln_sound hv⟩)⟩
  · rintro ⟨n, hn⟩
    obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp ((hspec _ _).mpr hn)
    obtain ⟨fuel, hfuel⟩ := Nat.Partrec.Code.evaln_complete.mp hv
    exact ⟨Nat.pair n fuel, v, by simpa [find] using hfuel⟩


-- PREFIX LEMMAS
private def prefixes : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => prefixes n ++ (prefixes n).map (List.cons (n + 1))

private theorem primrec_prefixes : Primrec prefixes := by
  have hmap : Primrec (fun x : ℕ × List (List ℕ) => x.2.map (List.cons (x.1 + 1))) :=
    list_map snd (list_cons.comp (Primrec.succ.comp (fst.comp fst)) snd).to₂
  refine (nat_rec₁ [[]] (list_append.comp snd hmap).to₂).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [prefixes, ih]

private theorem prefix_sound (k : ℕ) : ∀ t ∈ prefixes k,
    t.toFinset ⊆ Finset.range (k + 1) ∧ 0 ∉ t.toFinset := by
  induction k with
  | zero =>
    intro t ht
    simp [prefixes] at ht
    simp [ht]
  | succ k ih =>
    intro t ht
    rw [prefixes, List.mem_append, List.mem_map] at ht
    rcases ht with ht | ⟨t, ht, rfl⟩
    · obtain ⟨hs, h0⟩ := ih t ht
      exact ⟨hs.trans (Finset.range_mono (by omega)), h0⟩
    · obtain ⟨hs, h0⟩ := ih t ht
      rw [List.toFinset_cons]
      exact ⟨Finset.insert_subset (Finset.mem_range.mpr (by omega))
        (hs.trans (Finset.range_mono (by omega))), by simp [h0]⟩

private theorem prefix_complete (k : ℕ) : ∀ t : Finset ℕ,
    t ⊆ Finset.range (k + 1) → 0 ∉ t →
    ∃ l ∈ prefixes k, l.toFinset = t := by
  induction k with
  | zero =>
    intro t ht h0
    refine ⟨[], by simp [prefixes], ?_⟩
    suffices t = ∅ by simp [this]
    refine Finset.eq_empty_iff_forall_notMem.mpr fun i hi => ?_
    have h := Finset.mem_range.mp (ht hi)
    exact h0 ((show i = 0 by omega) ▸ hi)
  | succ k ih =>
    intro t ht h0
    have hsub : t.erase (k + 1) ⊆ Finset.range (k + 1) := by
      intro i hi
      obtain ⟨hne, him⟩ := Finset.mem_erase.mp hi
      have hbound := Finset.mem_range.mp (ht him)
      exact Finset.mem_range.mpr (by omega)
    have hzero : 0 ∉ t.erase (k + 1) := fun h => h0 (Finset.mem_of_mem_erase h)
    obtain ⟨l, hl, hlt⟩ := ih _ hsub hzero
    by_cases hk : k + 1 ∈ t
    · refine ⟨(k + 1) :: l, ?_, ?_⟩
      · rw [prefixes, List.mem_append, List.mem_map]
        exact Or.inr ⟨l, hl, rfl⟩
      · rw [List.toFinset_cons, hlt, Finset.insert_erase hk]
    · refine ⟨l, ?_, hlt.trans (Finset.erase_eq_of_notMem hk)⟩
      rw [prefixes, List.mem_append]
      exact Or.inl hl

private theorem prefix_nodup (k : ℕ) : ∀ t ∈ prefixes k, t.Nodup := by
  induction k with
  | zero =>
    intro t ht
    simp [prefixes] at ht
    simp [ht]
  | succ k ih =>
    intro t ht
    rw [prefixes, List.mem_append, List.mem_map] at ht
    rcases ht with ht | ⟨t, ht, rfl⟩
    · exact ih t ht
    · refine List.nodup_cons.mpr ⟨?_, ih t ht⟩
      intro hmem
      have h := (prefix_sound k t ht).1 (List.mem_toFinset.mpr hmem)
      simpa using h


private theorem re_prefix_failure (h : H3) :
    REPred (fun a : List ℤ => ∃ k, ∀ t ∈ prefixes k, violates a k t) := by
  have hlist := re_all_list h
  unfold REPred at hlist
  apply re_exists_nat (p := fun x : List ℤ × ℕ => ∀ t ∈ prefixes x.2, violates x.1 x.2 t)
  exact (hlist.comp (Computable.id.pair (primrec_prefixes.to_comp.comp Computable.snd))).dom_re.of_eq
    (fun x => assert_dom _)

private theorem encode_ofNat (n : ℕ) : encode (Int.ofNat n) = 2 * n := by
  change Equiv.intEquivNat (Int.ofNat n) = _
  change Equiv.natSumNatEquivNat (Sum.inl n) = _
  simp

private theorem encode_negSucc (n : ℕ) : encode (Int.negSucc n) = 2 * n + 1 := by
  change Equiv.intEquivNat (Int.negSucc n) = _
  change Equiv.natSumNatEquivNat (Sum.inr n) = _
  simp

private theorem ppred_neg : PrimrecPred (fun i : ℤ => i < 0) := by
  refine (Primrec.eq.comp (nat_mod.comp Primrec.encode (Primrec.const 2))
    (Primrec.const 1)).of_eq ?_
  intro i
  cases i with
  | ofNat n => rw [encode_ofNat]; change (2 * n) % 2 = 1 ↔ (n : ℤ) < 0; omega
  | negSucc n => rw [encode_negSucc]; omega

private theorem primrec_eligible : PrimrecPred eligible := by
  open OMA.R_mo_50022_R1_H2_R1 in
  have hsum := primrec_list_sum primrec_int_add
  have hzero : PrimrecPred (fun a : List ℤ => a.sum ≠ 0) :=
    (Primrec.eq.comp hsum (Primrec.const 0)).not
  have hlead : Primrec lead := by
    exact list_foldr Primrec.id (Primrec.const 0)
      (Primrec.ite (Primrec.eq.comp (snd.comp snd) (Primrec.const 0))
        (fst.comp snd) (snd.comp snd)).to₂
  have hmul := primrec_int_mul.comp hsum hlead
  have hs : PrimrecPred (fun a : List ℤ => ¬ a.sum * lead a < 0) :=
    (ppred_neg.comp hmul).not
  exact primrec_unit.and (hzero.and hs)

-- RADIAL LEMMAS
private def degreeList (a : List ℤ) : ℕ :=
  Nat.findGreatest (fun i => a.getD i 0 ≠ 0) a.length

private theorem degreeList_eq (a : List ℤ) :
    degreeList a = (polynomialOfCoefficients a).natDegree := by
  open OMA.R_mo_50022_R1_H2_R1 in
  let p := polynomialOfCoefficients a
  have hd : p.natDegree ≤ a.length := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [coeff_list, List.getD_eq_default _ _ hi.le]
  unfold degreeList
  apply le_antisymm
  · by_contra! h
    have hne := Nat.findGreatest_of_ne_zero (P := fun i => a.getD i 0 ≠ 0) rfl (Nat.ne_of_gt (Nat.zero_le _ |>.trans_lt h))
    exact hne (by rw [← coeff_list]; exact coeff_eq_zero_of_natDegree_lt h)
  · by_cases hp : p = 0
    · change p.natDegree ≤ _
      rw [hp, natDegree_zero]
      exact Nat.zero_le _
    · apply Nat.le_findGreatest hd
      rw [← coeff_list, ← leadingCoeff]
      exact leadingCoeff_ne_zero.mpr hp

private def reverseList (a : List ℤ) : List ℤ :=
  (List.range (degreeList a + 1)).map (fun i => a.getD (degreeList a - i) 0)

private theorem primrec_reverseList : Primrec reverseList := by
  have hcoeff := list_getD (0 : ℤ)
  have hp : PrimrecRel (fun (a : List ℤ) (i : ℕ) => a.getD i 0 ≠ 0) :=
    (Primrec.eq.comp hcoeff (Primrec.const 0)).not
  have hd : Primrec degreeList := nat_findGreatest list_length hp
  exact list_map (list_range.comp (Primrec.succ.comp hd))
    (hcoeff.comp fst (nat_sub.comp (hd.comp fst) snd)).to₂

private theorem reverseList_polynomial (a : List ℤ) :
    polynomialOfCoefficients (reverseList a) = (polynomialOfCoefficients a).reverse := by
  open OMA.R_mo_50022_R1_H2_R1 in
  ext i
  rw [coeff_list, coeff_reverse]
  by_cases h : i ≤ (polynomialOfCoefficients a).natDegree
  · rw [revAt_le h, coeff_list, reverseList, degreeList_eq]
    simp [List.getD_eq_getElem, Nat.lt_succ_of_le h]
  · have hi := Nat.lt_of_not_ge h
    rw [reverseList, degreeList_eq, List.getD_eq_default _ _ (by simpa using Nat.succ_le_of_lt hi)]
    rw [← coeff_reverse]
    exact (coeff_eq_zero_of_natDegree_lt
      ((reverse_natDegree_le (polynomialOfCoefficients a)).trans_lt hi)).symm

private theorem no_norm_half_of_integral {z : ℂ} (hz : IsIntegral ℤ z) : ‖z‖ ≠ 1 / 2 := by
  intro he
  have hconj : IsIntegral ℤ (star z) :=
    IsIntegral.map (Complex.conjAe.restrictScalars ℤ) hz
  have hm := hz.mul hconj
  have hnorm : z * star z = algebraMap ℚ ℂ (1 / 4) := by
    change z * (starRingEnd ℂ) z = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, he]
    norm_num
  rw [hnorm] at hm
  have hrat : IsIntegral ℤ (1 / 4 : ℚ) :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ ℂ) (algebraMap ℚ ℂ).injective).1 hm
  obtain ⟨i, hi⟩ := IsIntegrallyClosed.isIntegral_iff.mp hrat
  change (i : ℚ) = 1 / 4 at hi
  have hh : (i : ℚ) * 4 = 1 := by linarith
  have : i * 4 = 1 := by exact_mod_cast hh
  omega

private theorem integral_of_root {p : Polynomial ℤ} {z : ℂ}
    (h : p.leadingCoeff = 1 ∨ p.leadingCoeff = -1)
    (hz : p.eval₂ (Int.castRingHom ℂ) z = 0) : IsIntegral ℤ z := by
  rcases h with h | h
  · exact ⟨p, h, hz⟩
  · exact ⟨-p, by simp [Monic, h], by simp [hz]⟩

private theorem small_iff_empty_violation (a : List ℤ) :
    (∃ z : ℂ, czero a z ∧ ‖z‖ < 1 / 2) ↔ violates a 0 [] := by
  unfold violates
  constructor
  · rintro ⟨z, hz, hn⟩
    refine ⟨z, hz, by linarith, ?_⟩
    simp
    linarith
  · rintro ⟨z, hz, _, hn⟩
    refine ⟨z, hz, ?_⟩
    simp at hn
    linarith

private theorem radial_iff (a : List ℤ) (ha : eligible a) :
    radialFailure a ↔ violates a 0 [] ∨ violates (reverseList a) 0 [] := by
  let p := polynomialOfCoefficients a
  have hf : p.coeff 0 = 1 ∨ p.coeff 0 = -1 := by
    rw [OMA.R_mo_50022_R1_H2_R1.coeff_list]
    exact ha.1.1
  have hl : p.leadingCoeff = 1 ∨ p.leadingCoeff = -1 := by
    rw [OMA.R_mo_50022_R1_H2_R1.leading_coeff_list]
    exact ha.1.2
  have hnon : p.coeff 0 ≠ 0 := by rcases hf with h | h <;> rw [h] <;> norm_num
  have hlr : p.reverse.leadingCoeff = 1 ∨ p.reverse.leadingCoeff = -1 := by
    rwa [reverse_leadingCoeff, trailingCoeff_eq_coeff_zero hnon]
  have hinv (z : ℂ) (hz : z ≠ 0) :
      czero (reverseList a) z⁻¹ ↔ czero a z := by
    unfold czero
    rw [reverseList_polynomial]
    letI := invertibleOfNonzero hz
    simpa only [invOf_eq_inv] using eval₂_reverse_eq_zero_iff (Int.castRingHom ℂ) z p
  have hzero : ¬ czero (reverseList a) 0 := by
    unfold czero
    rw [reverseList_polynomial, eval₂_at_zero, coeff_zero_reverse]
    rcases hl with h | h <;> rw [h] <;> norm_num
  rw [← small_iff_empty_violation, ← small_iff_empty_violation]
  constructor
  · rintro ⟨z, hz, hr | hr⟩
    · exact Or.inl ⟨z, hz, lt_of_le_of_ne hr
        (no_norm_half_of_integral (integral_of_root hl hz))⟩
    · have hz0 : z ≠ 0 := by rintro rfl; norm_num at hr
      have ht := (hinv z hz0).mpr hz
      have hi : IsIntegral ℤ z⁻¹ := by
        apply integral_of_root hlr
        simpa only [czero, reverseList_polynomial] using ht
      refine Or.inr ⟨z⁻¹, ht, lt_of_le_of_ne ?_ (no_norm_half_of_integral hi)⟩
      rw [norm_inv, ← one_div]
      apply (div_le_iff₀ (by linarith : 0 < ‖z‖)).2
      linarith
  · rintro (⟨z, hz, hr⟩ | ⟨z, hz, hr⟩)
    · exact ⟨z, hz, Or.inl hr.le⟩
    · have hz0 : z ≠ 0 := fun h => hzero (h ▸ hz)
      have he := (hinv z⁻¹ (inv_ne_zero hz0)).mp (by simpa using hz)
      refine ⟨z⁻¹, he, Or.inr ?_⟩
      rw [norm_inv, ← one_div]
      apply (le_div_iff₀ (norm_pos_iff.mpr hz0)).2
      linarith

private theorem re_small_root (h : REPred (fun x : (List ℤ × ℕ) × List ℕ =>
    violates x.1.1 x.1.2 x.2)) :
    REPred (fun a : List ℤ => violates a 0 []) := by
  unfold REPred at h
  exact (h.comp ((Computable.id.pair (Computable.const (0 : ℕ))).pair
    (Computable.const ([] : List ℕ)))).dom_re.of_eq (fun _ => assert_dom _)

private theorem re_eligible_radial (h : REPred (fun x : (List ℤ × ℕ) × List ℕ =>
    violates x.1.1 x.1.2 x.2)) :
    REPred (fun a : List ℤ => eligible a ∧ radialFailure a) := by
  have hp := re_small_root h
  have hr : REPred (fun a : List ℤ => violates (reverseList a) 0 []) := by
    unfold REPred at hp
    exact (hp.comp primrec_reverseList.to_comp).dom_re.of_eq (fun _ => assert_dom _)
  exact (re_and primrec_eligible.computablePred.to_re (re_or hp hr)).of_eq
    fun a => and_congr_right (fun ha => (radial_iff a ha).symm)

end
theorem main : H1 → H2 → H3 → OMA.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro hunit hpos hprefix
  have hr := re_eligible_radial hprefix
  have hrest := re_and primrec_eligible.computablePred.to_re
    (re_or hpos (re_prefix_failure hprefix))
  have h : REPred (fun a : List ℤ => eligible a ∧ hasBoundedUnitRoot a ∧
      (radialFailure a ∨ positiveFailure a ∨
        ∃ k, ∀ t ∈ prefixes k, violates a k t)) :=
    (re_and hunit (re_or hr hrest)).of_eq fun _ => by tauto
  refine h.of_eq fun a => ?_
  change (eligible a ∧ hasBoundedUnitRoot a ∧
      (radialFailure a ∨ positiveFailure a ∨
        ∃ k, ∀ t ∈ prefixes k, violates a k t)) ↔
    eligible a ∧ hasBoundedUnitRoot a ∧
      ¬ ((∀ z : ℂ, czero a z → 1 / 2 < ‖z‖ ∧ ‖z‖ < 2) ∧
        (∀ r : ℝ, 0 < r → rzero a r → r ≤ 1 ∧
          ∀ z : ℂ, czero a z → r ≤ ‖z‖) ∧
        ∀ k : ℕ, ∃ t : Finset ℕ, t ⊆ Finset.range (k + 1) ∧ 0 ∉ t ∧
          ∀ z : ℂ, czero a z → ‖z‖ < 1 →
            ‖1 - ∑ i ∈ t, z ^ i‖ * (1 - ‖z‖) ≤ ‖z‖ ^ (k + 1))
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  classical
  rw [not_and_or, not_and_or]
  apply or_congr ?_ (or_congr ?_ ?_)
  · unfold radialFailure
    push +distrib Not
    rfl
  · unfold positiveFailure
    push +distrib Not
    rfl
  · push Not
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, fun t hs hz => ?_⟩
      obtain ⟨l, hl, rfl⟩ := prefix_complete k t hs hz
      simpa only [violates, List.sum_toFinset _ (prefix_nodup k l hl)] using hk l hl
    · rintro ⟨k, hk⟩
      refine ⟨k, fun t ht => ?_⟩
      simpa only [violates, List.sum_toFinset _ (prefix_nodup k t ht)] using
        hk t.toFinset (prefix_sound k t ht).1 (prefix_sound k t ht).2

end OMA.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
