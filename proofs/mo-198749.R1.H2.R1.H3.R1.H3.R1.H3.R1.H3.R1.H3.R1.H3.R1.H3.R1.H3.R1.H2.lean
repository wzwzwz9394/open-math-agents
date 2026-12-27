import OMAReductions.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2

private lemma fb_props {n k3 : ℕ} (hk : 3 * k3 ≤ n) :
    let fb : ℕ → ℕ := fun i => if i < 3 * k3 then (if i % 3 = 2 then i - 2 else i + 1) else i
    let fb2 : ℕ → ℕ := fun i => if i < 3 * k3 then (if i % 3 = 0 then i + 2 else i - 1) else i
    ∀ i < n, fb i < n ∧ fb2 i < n ∧ fb (fb2 i) = i ∧ fb2 (fb i) = i ∧ fb (fb i) = fb2 i := by
  intro fb fb2 i hi
  by_cases h1 : i < 3 * k3
  · have hm : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    rcases hm with h0 | h0 | h0 <;>
    · simp only [fb, fb2]
      split_ifs <;> omega
  · simp only [fb, fb2, h1, ↓reduceIte]
    exact ⟨hi, hi, trivial, trivial, trivial⟩

private lemma tc_props {n k : ℕ} (hk : 7 * k ≤ n) :
    let tc : ℕ → ℕ := fun i => if i < 7 * k then (if i % 7 = 6 then i - 6 else i + 1) else i
    let tc3 : ℕ → ℕ := fun i => if i < 7 * k then i - i % 7 + (i % 7 + 3) % 7 else i
    ∀ i < n, tc i < n ∧ tc (tc (tc i)) = tc3 i := by
  intro tc tc3 i hi
  by_cases h1 : i < 7 * k
  · have hm : i % 7 = 0 ∨ i % 7 = 1 ∨ i % 7 = 2 ∨ i % 7 = 3 ∨
        i % 7 = 4 ∨ i % 7 = 5 ∨ i % 7 = 6 := by omega
    rcases hm with h0 | h0 | h0 | h0 | h0 | h0 | h0 <;>
    · simp only [tc, tc3]
      split_ifs <;> omega
  · simp only [tc, tc3, h1, ↓reduceIte]
    exact ⟨hi, trivial⟩

private lemma alg_ac3_pow10 {G : Type*} [Group G] {a b : G}
    (ha2 : a * a = 1) (hb3 : b ^ 3 = 1) (hcomm10 : (a * b⁻¹ * a * b) ^ 10 = 1) :
    (a * (a * b) ^ 3) ^ 10 = 1 := by
  have hbinv : b⁻¹ = b ^ 2 := inv_eq_of_mul_eq_one_left (by rw [← pow_succ]; exact hb3)
  have hconj : (a * b) * (a * (a * b) ^ 3) * (a * b)⁻¹ = a * b⁻¹ * a * b := by
    have h1 : (a * b) * (a * (a * b) ^ 3) * (a * b)⁻¹ = (a * b) * a * (a * b) ^ 2 := by
      have hpow : (a * b) ^ 3 = (a * b) ^ 2 * (a * b) := pow_succ (a * b) 2
      rw [hpow, ← mul_assoc, ← mul_assoc, mul_assoc ((a * b) * a * (a * b) ^ 2),
        mul_inv_cancel, mul_one]
    rw [h1, hbinv, sq, sq]
    calc
      (a * b) * a * (a * b * (a * b))
          = a * b * (a * a) * b * a * b := by simp only [mul_assoc]
      _ = a * b * 1 * b * a * b := by rw [ha2]
      _ = a * (b * b) * a * b := by simp only [mul_one, mul_assoc]
  have h10 : (a * b) * (a * (a * b) ^ 3) ^ 10 * (a * b)⁻¹ = 1 := by
    rw [← conj_pow, hconj, hcomm10]
  calc
    (a * (a * b) ^ 3) ^ 10
        = (a * b)⁻¹ * ((a * b) * (a * (a * b) ^ 3) ^ 10 * (a * b)⁻¹) * (a * b) := by group
    _ = (a * b)⁻¹ * 1 * (a * b) := by rw [h10]
    _ = 1 := by group

private lemma pow_apply_eq_iterate {n : ℕ} (g : Equiv.Perm (Fin n)) (m : ℕ) (x : Fin n) :
    (g ^ m) x = g^[m] x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, Function.iterate_succ_apply']

private lemma iterate_val_eq {n : ℕ} (g : Equiv.Perm (Fin n)) (f : ℕ → ℕ)
    (hgf : ∀ i : Fin n, (g i).val = f i.val) (m : ℕ) :
    ∀ x : Fin n, (g^[m] x).val = f^[m] x.val := by
  induction m with
  | zero => intro x; rfl
  | succ m ih =>
    intro x
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hgf, ih x]

private lemma orbit7_injective {n : ℕ} {c : Equiv.Perm (Fin n)} (hc7 : c ^ 7 = 1)
    {x : Fin n} (hx : c x ≠ x) :
    ∀ i j : ℕ, i < 7 → j < 7 → (c ^ i) x = (c ^ j) x → i = j := by
  have hstep : ∀ d : ℕ, 1 ≤ d → d < 7 → (c ^ d) x ≠ x := by
    intro d hd1 hd7 hdx
    have hmul : ∀ m : ℕ, (c ^ (d * m)) x = x := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hdx, ih]
    have hmod7 : ∀ q : ℕ, (c ^ (7 * q + 1)) x = c x := by
      intro q
      rw [pow_add, pow_mul, hc7, one_pow, one_mul, pow_one]
    interval_cases d
    · exact hx (by simpa using hdx)
    · have h := hmul 4; rw [show 2 * 4 = 7 * 1 + 1 by decide, hmod7 1] at h; exact hx h
    · have h := hmul 5; rw [show 3 * 5 = 7 * 2 + 1 by decide, hmod7 2] at h; exact hx h
    · have h := hmul 2; rw [show 4 * 2 = 7 * 1 + 1 by decide, hmod7 1] at h; exact hx h
    · have h := hmul 3; rw [show 5 * 3 = 7 * 2 + 1 by decide, hmod7 2] at h; exact hx h
    · have h := hmul 6; rw [show 6 * 6 = 7 * 5 + 1 by decide, hmod7 5] at h; exact hx h
  intro i j hi hj hij
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hd : (c ^ (j - i)) x = x := by
      have h1 : (c ^ i) ((c ^ (j - i)) x) = (c ^ i) x := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt), ← hij]
      exact (c ^ i).injective h1
    exact hstep (j - i) (by omega) (by omega) hd
  · have hd : (c ^ (i - j)) x = x := by
      have h1 : (c ^ j) ((c ^ (i - j)) x) = (c ^ j) x := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hgt), hij]
      exact (c ^ j).injective h1
    exact hstep (i - j) (by omega) (by omega) hd

private lemma orbit7_mem_closed {n : ℕ} {c : Equiv.Perm (Fin n)} (s : Finset (Fin n))
    (hs : ∀ y ∈ s, c y ∈ s) {x : Fin n} (hx : x ∈ s) :
    ∀ t : ℕ, (c ^ t) x ∈ s := by
  intro t
  induction t with
  | zero => simpa using hx
  | succ t ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact hs _ ih

private lemma decomp_c_aux {n : ℕ} (c : Equiv.Perm (Fin n)) (hc7 : c ^ 7 = 1) :
    ∀ (m : ℕ) (s : Finset (Fin n)), s.card = m → (∀ y ∈ s, c y ∈ s) →
      ∃ (k : ℕ) (L : List (Fin n)),
        L.Nodup ∧ (∀ y, y ∈ L ↔ y ∈ s) ∧ 7 * k ≤ L.length ∧
        ∀ (i : ℕ) (hi : i < L.length),
          let j := if i < 7 * k then (if i % 7 = 6 then i - 6 else i + 1) else i
          ∃ hj : j < L.length, c (L[i]'hi) = L[j]'hj := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro s hcard hs
    by_cases hfix : ∀ x ∈ s, c x = x
    · refine ⟨0, s.toList, s.nodup_toList, fun y => Finset.mem_toList, by simp, ?_⟩
      intro i hi
      simp only [Nat.mul_zero, Nat.not_lt_zero, ↓reduceIte]
      refine ⟨hi, hfix _ (Finset.mem_toList.mp (List.getElem_mem hi))⟩
    · push Not at hfix
      rcases hfix with ⟨x, hxs, hcx⟩
      let orb : List (Fin n) := (List.range 7).map (fun t => (c ^ t) x)
      have horb_len : orb.length = 7 := by simp [orb]
      have horb_nodup : orb.Nodup := by
        rw [List.nodup_map_iff_inj_on (List.nodup_range)]
        intro i hi j hj hij
        rw [List.mem_range] at hi hj
        exact orbit7_injective hc7 hcx i j hi hj hij
      have horb_sub : ∀ y ∈ orb, y ∈ s := by
        intro y hy
        rw [List.mem_map] at hy
        rcases hy with ⟨t, _, rfl⟩
        exact orbit7_mem_closed s hs hxs t
      have horb_closed : ∀ y, y ∈ orb ↔ c y ∈ orb := by
        intro y
        constructor
        · intro hy
          rw [List.mem_map] at hy
          rcases hy with ⟨t, ht, rfl⟩
          rw [List.mem_range] at ht
          rw [List.mem_map]
          by_cases ht6 : t = 6
          · refine ⟨0, by simp, ?_⟩
            subst ht6
            rw [pow_zero, Equiv.Perm.one_apply, ← Equiv.Perm.mul_apply, ← pow_succ', hc7,
              Equiv.Perm.one_apply]
          · refine ⟨t + 1, by rw [List.mem_range]; omega, ?_⟩
            rw [pow_succ', Equiv.Perm.mul_apply]
        · intro hcy
          rw [List.mem_map] at hcy
          rcases hcy with ⟨t, ht, hteq⟩
          rw [List.mem_range] at ht
          rw [List.mem_map]
          by_cases ht0 : t = 0
          · refine ⟨6, by simp, ?_⟩
            subst ht0
            apply c.injective
            rw [← Equiv.Perm.mul_apply, ← pow_succ', hc7, Equiv.Perm.one_apply]
            simpa using hteq
          · refine ⟨t - 1, by rw [List.mem_range]; omega, ?_⟩
            apply c.injective
            rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega)]
            exact hteq
      let s' : Finset (Fin n) := s \ orb.toFinset
      have hs'_closed : ∀ y ∈ s', c y ∈ s' := by
        intro y hy
        rw [Finset.mem_sdiff, List.mem_toFinset] at hy ⊢
        exact ⟨hs y hy.1, fun hcy => hy.2 ((horb_closed y).mpr hcy)⟩
      have hs'_lt : s'.card < m := by
        rw [← hcard]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.sdiff_subset, ?_⟩
        intro heq
        have hx_in : x ∈ orb := by
          rw [List.mem_map]
          exact ⟨0, by simp, by simp⟩
        have hx_s' : x ∈ s' := heq ▸ hxs
        rw [Finset.mem_sdiff, List.mem_toFinset] at hx_s'
        exact hx_s'.2 hx_in
      obtain ⟨k', L', hL'_nodup, hL'_mem, h7k', hL'_step⟩ := ih s'.card hs'_lt s' rfl hs'_closed
      refine ⟨k' + 1, orb ++ L', ?_, ?_, ?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨horb_nodup, hL'_nodup, ?_⟩
        intro a ha b hb hab
        subst hab
        have hbs' : a ∈ s' := (hL'_mem a).mp hb
        rw [Finset.mem_sdiff, List.mem_toFinset] at hbs'
        exact hbs'.2 ha
      · intro y
        rw [List.mem_append, hL'_mem]
        simp only [s', Finset.mem_sdiff, List.mem_toFinset]
        constructor
        · rintro (hy | ⟨hy, _⟩)
          · exact horb_sub y hy
          · exact hy
        · intro hy
          by_cases h : y ∈ orb
          · left; exact h
          · right; exact ⟨hy, h⟩
      · rw [List.length_append, horb_len]; omega
      · intro i hi
        have hlen_app : (orb ++ L').length = 7 + L'.length := by rw [List.length_append, horb_len]
        by_cases hi7 : i < 7
        · have hi_lt : i < 7 * (k' + 1) := by omega
          have hj_lt : (if i % 7 = 6 then i - 6 else i + 1) < (orb ++ L').length := by
            rw [hlen_app]; split_ifs <;> omega
          refine ⟨by simpa [hi_lt] using hj_lt, ?_⟩
          have hL_i : (orb ++ L')[i]'hi = (c ^ i) x := by
            rw [List.getElem_append_left (by omega : i < orb.length)]
            simp [orb]
          rw [hL_i]
          by_cases hi6 : i = 6
          · subst hi6
            simp only [hi_lt, ↓reduceIte]
            have h0 : (orb ++ L')[6 - 6]'(by omega) = x := by
              rw [List.getElem_append_left (by omega : 6 - 6 < orb.length)]
              simp [orb]
            rw [h0, ← Equiv.Perm.mul_apply, ← pow_succ', hc7, Equiv.Perm.one_apply]
          · have hmod : i % 7 ≠ 6 := by omega
            simp only [hi_lt, hmod, ↓reduceIte]
            have hnext : (orb ++ L')[i + 1]'(by omega) = (c ^ (i + 1)) x := by
              rw [List.getElem_append_left (by omega : i + 1 < orb.length)]
              simp [orb]
            rw [hnext, pow_succ', Equiv.Perm.mul_apply]
        · have hi' : i - 7 < L'.length := by omega
          obtain ⟨hj', hstep'⟩ := hL'_step (i - 7) hi'
          have hL_i : (orb ++ L')[i]'hi = L'[i - 7]'hi' := by
            rw [List.getElem_append_right (by omega : orb.length ≤ i)]
            simp [horb_len]
          have hcond_eq : (i < 7 * (k' + 1)) ↔ (i - 7 < 7 * k') := by omega
          have hmod_eq : (i % 7 = 6) ↔ ((i - 7) % 7 = 6) := by omega
          by_cases hk_i : i < 7 * (k' + 1)
          · have hk_i' : i - 7 < 7 * k' := hcond_eq.mp hk_i
            by_cases hm6 : i % 7 = 6
            · have hm6' : (i - 7) % 7 = 6 := hmod_eq.mp hm6
              simp only [hk_i, hm6, ↓reduceIte]
              simp only [hk_i', hm6', ↓reduceIte] at hj' hstep'
              refine ⟨by omega, ?_⟩
              rw [hL_i, hstep']
              rw [List.getElem_append_right (by omega : orb.length ≤ i - 6)]
              have hidx : i - 7 - 6 = i - 6 - orb.length := by rw [horb_len]; omega
              simp only [hidx]
            · have hm6' : (i - 7) % 7 ≠ 6 := fun h => hm6 (hmod_eq.mpr h)
              simp only [hk_i, hm6, ↓reduceIte]
              simp only [hk_i', hm6', ↓reduceIte] at hj' hstep'
              refine ⟨by omega, ?_⟩
              rw [hL_i, hstep']
              rw [List.getElem_append_right (by omega : orb.length ≤ i + 1)]
              have hidx : i - 7 + 1 = i + 1 - orb.length := by rw [horb_len]; omega
              simp only [hidx]
          · have hk_i' : ¬ (i - 7 < 7 * k') := fun h => hk_i (hcond_eq.mpr h)
            simp only [hk_i, ↓reduceIte]
            simp only [hk_i', ↓reduceIte] at hj' hstep'
            refine ⟨hi, ?_⟩
            rw [hL_i, hstep']

private def trWord : List Bool → List Bool
  | [] => []
  | false :: tl => false :: trWord tl
  | true :: tl => false :: true :: trWord tl

private def invWord : List Bool → List Bool
  | [] => []
  | false :: tl => invWord tl ++ [false]
  | true :: tl => invWord tl ++ [true, true]

private lemma foldr_append {α : Type*} (f0 f1 : α → α) (w1 w2 : List Bool) (x : α) :
    (w1 ++ w2).foldr (fun bit acc => if bit then f1 acc else f0 acc) x =
    w1.foldr (fun bit acc => if bit then f1 acc else f0 acc)
      (w2.foldr (fun bit acc => if bit then f1 acc else f0 acc) x) := by
  induction w1 with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.cons_append, List.foldr]
    rw [ih]

private lemma foldr_invWord {n : ℕ} {fa fb : ℕ → ℕ}
    (hfa_lt : ∀ i < n, fa i < n) (hfb_lt : ∀ i < n, fb i < n)
    (hfa2 : ∀ i < n, fa (fa i) = i) (hfb3 : ∀ i < n, fb (fb (fb i)) = i)
    (w : List Bool) :
    ∀ x < n,
      (invWord w).foldr (fun bit acc => if bit then fb acc else fa acc)
        (w.foldr (fun bit acc => if bit then fb acc else fa acc) x) = x := by
  induction w with
  | nil => intro x _; rfl
  | cons hd tl ih =>
    intro x hx
    have htl_lt : tl.foldr (fun bit acc => if bit then fb acc else fa acc) x < n := by
      clear ih
      induction tl with
      | nil => exact hx
      | cons b t iht =>
        cases b <;> simp only [List.foldr, Bool.false_eq_true, ↓reduceIte]
        · exact hfa_lt _ iht
        · exact hfb_lt _ iht
    cases hd with
    | false =>
      simp only [invWord, List.foldr, Bool.false_eq_true, ↓reduceIte]
      rw [foldr_append]
      simp only [List.foldr, Bool.false_eq_true, ↓reduceIte]
      rw [hfa2 _ htl_lt]
      exact ih x hx
    | true =>
      simp only [invWord, List.foldr, ↓reduceIte]
      rw [foldr_append]
      simp only [List.foldr, ↓reduceIte]
      rw [hfb3 _ htl_lt]
      exact ih x hx

private lemma foldr_trWord {n : ℕ} {fa fb ta tc σ : ℕ → ℕ}
    (hfa_lt : ∀ i < n, fa i < n) (hfb_lt : ∀ i < n, fb i < n)
    (ha_conj : ∀ i < n, ta (σ i) = σ (fa i))
    (hb_conj : ∀ i < n, ta (tc (σ i)) = σ (fb i))
    (word : List Bool) :
    ∀ i < n,
      (trWord word).foldr (fun bit acc => if bit then tc acc else ta acc) (σ i) =
      σ (word.foldr (fun bit acc => if bit then fb acc else fa acc) i) := by
  induction word with
  | nil => intro i _; rfl
  | cons hd tl ih =>
    intro i hi
    have htl_lt : tl.foldr (fun bit acc => if bit then fb acc else fa acc) i < n := by
      clear ih
      induction tl with
      | nil => exact hi
      | cons b t iht =>
        cases b <;> simp only [List.foldr, Bool.false_eq_true, ↓reduceIte]
        · exact hfa_lt _ iht
        · exact hfb_lt _ iht
    cases hd with
    | false =>
      simp only [trWord, List.foldr, Bool.false_eq_true, ↓reduceIte]
      rw [ih i hi, ha_conj _ htl_lt]
    | true =>
      simp only [trWord, List.foldr, Bool.false_eq_true, ↓reduceIte]
      rw [ih i hi, hb_conj _ htl_lt]

end OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2

theorem OMA.solution :
    OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  classical
  intro n k3 fa hn hk3 fb fb2 hfa_lt hfa2 hfab7 hcomm10 hreach
  have hfbp := OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.fb_props hk3
  have hfb_lt : ∀ i < n, fb i < n := fun i hi => (hfbp i hi).1
  have hfb2_lt : ∀ i < n, fb2 i < n := fun i hi => (hfbp i hi).2.1
  have hfb3 : ∀ i < n, fb (fb (fb i)) = i := by
    intro i hi
    have h1 : fb (fb i) = fb2 i := (hfbp i hi).2.2.2.2
    have h2 : fb (fb2 i) = i := (hfbp i hi).2.2.1
    rw [h1, h2]
  let a : Equiv.Perm (Fin n) :=
    { toFun := fun i => ⟨fa i.val, hfa_lt i.val i.isLt⟩
      invFun := fun i => ⟨fa i.val, hfa_lt i.val i.isLt⟩
      left_inv := fun i => Fin.ext (hfa2 i.val i.isLt)
      right_inv := fun i => Fin.ext (hfa2 i.val i.isLt) }
  let b : Equiv.Perm (Fin n) :=
    { toFun := fun i => ⟨fb i.val, hfb_lt i.val i.isLt⟩
      invFun := fun i => ⟨fb2 i.val, hfb2_lt i.val i.isLt⟩
      left_inv := fun i => Fin.ext ((hfbp i.val i.isLt).2.2.2.1)
      right_inv := fun i => Fin.ext ((hfbp i.val i.isLt).2.2.1) }
  have ha_mul : a * a = 1 := by
    ext i; exact hfa2 i.val i.isLt
  have hb3 : b ^ 3 = 1 := by
    ext i
    change ((b * (b * b)) i).val = i.val
    exact hfb3 i.val i.isLt
  let c : Equiv.Perm (Fin n) := a * b
  have hc_val : ∀ i : Fin n, (c i).val = fa (fb i.val) := fun _ => rfl
  have hc7 : c ^ 7 = 1 := by
    ext i
    rw [OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.pow_apply_eq_iterate]
    rw [OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.iterate_val_eq c (fun y => fa (fb y)) hc_val]
    exact hfab7 i.val i.isLt
  have hcomm_perm : (a * b⁻¹ * a * b) ^ 10 = 1 := by
    ext i
    rw [OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.pow_apply_eq_iterate]
    have hval : ∀ j : Fin n, ((a * b⁻¹ * a * b) j).val = fa (fb2 (fa (fb j.val))) := fun _ => rfl
    rw [OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.iterate_val_eq (a * b⁻¹ * a * b) (fun y => fa (fb2 (fa (fb y)))) hval]
    exact hcomm10 i.val i.isLt
  have hac3_10 : (a * c ^ 3) ^ 10 = 1 :=
    OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.alg_ac3_pow10 ha_mul hb3 hcomm_perm
  obtain ⟨k, L, hL_nodup, hL_mem, h7kL, hL_step⟩ :=
    OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.decomp_c_aux
      c hc7 n Finset.univ (by simp) (fun _ _ => Finset.mem_univ _)
  have hL_len : L.length = n := by
    have hto : L.toFinset = Finset.univ := by
      ext y; simp [hL_mem]
    rw [← List.toFinset_card_of_nodup hL_nodup, hto, Finset.card_univ, Fintype.card_fin]
  have h7k : 7 * k ≤ n := by omega
  let e : Fin n ≃ Fin n :=
    Equiv.ofBijective (fun i : Fin n => L[i.val]'(by omega)) (by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨?_, rfl⟩
      intro i j hij
      apply Fin.ext
      exact (List.Nodup.getElem_inj_iff hL_nodup).mp hij)
  let tc : ℕ → ℕ := fun i => if i < 7 * k then (if i % 7 = 6 then i - 6 else i + 1) else i
  let tc3 : ℕ → ℕ := fun i => if i < 7 * k then i - i % 7 + (i % 7 + 3) % 7 else i
  have htcp := OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.tc_props h7k
  have htc_lt : ∀ i < n, tc i < n := fun i hi => (htcp i hi).1
  let σ : ℕ → ℕ := fun i => if h : i < n then (e.symm ⟨i, h⟩).val else i
  let σinv : ℕ → ℕ := fun i => if h : i < n then (e ⟨i, h⟩).val else i
  let ta : ℕ → ℕ := fun i => if h : i < n then (e.symm (a (e ⟨i, h⟩))).val else i
  have hσ_props : ∀ i < n, σ i < n ∧ σinv i < n ∧ σ (σinv i) = i ∧ σinv (σ i) = i := by
    intro i hi
    simp only [σ, σinv, hi, ↓reduceDIte]
    refine ⟨(e.symm ⟨i, hi⟩).isLt, (e ⟨i, hi⟩).isLt, ?_, ?_⟩
    · simp only [(e ⟨i, hi⟩).isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
    · simp only [(e.symm ⟨i, hi⟩).isLt, ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply]
  have he_c : ∀ i : Fin n, e.symm (c (e i)) = ⟨tc i.val, htc_lt i.val i.isLt⟩ := by
    intro i
    apply e.injective
    rw [Equiv.apply_symm_apply]
    have hiL : i.val < L.length := by omega
    obtain ⟨hjL, hstep⟩ := hL_step i.val hiL
    exact hstep
  have hta_lt : ∀ i < n, ta i < n := by
    intro i hi; simp only [ta, hi, ↓reduceDIte]; exact (e.symm _).isLt
  have hta2 : ∀ i < n, ta (ta i) = i := by
    intro i hi
    simp only [ta, hi, ↓reduceDIte]
    have h1 : (e.symm (a (e ⟨i, hi⟩))).val < n := (e.symm _).isLt
    simp only [h1, ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply]
    have h2 : a (a (e ⟨i, hi⟩)) = e ⟨i, hi⟩ := by
      rw [← Equiv.Perm.mul_apply, ha_mul, Equiv.Perm.one_apply]
    rw [h2, Equiv.symm_apply_apply]
  have htac_perm : ∀ i : Fin n,
      ((e.trans (b.trans e.symm)) i).val = ta (tc i.val) := by
    intro i
    have hi_tc : tc i.val < n := htc_lt i.val i.isLt
    simp only [ta, hi_tc, ↓reduceDIte, Equiv.trans_apply]
    have h1 : e ⟨tc i.val, hi_tc⟩ = c (e i) := by
      rw [← he_c i, Equiv.apply_symm_apply]
    rw [h1]
    have h2 : a (c (e i)) = b (e i) := by
      simp only [c, ← Equiv.Perm.mul_apply, ← mul_assoc, ha_mul, one_mul]
    rw [h2]
  have htac3 : ∀ i < n, (fun y => ta (tc y))^[3] i = i := by
    intro i hi
    let g : Equiv.Perm (Fin n) := e.trans (b.trans e.symm)
    have hg3 : g ^ 3 = 1 := by
      ext j
      change (e.symm (b (e (e.symm (b (e (e.symm (b (e j))))))))).val = j.val
      simp only [Equiv.apply_symm_apply]
      have h3 : b (b (b (e j))) = e j := by
        have := congrArg (fun p : Equiv.Perm (Fin n) => p (e j)) hb3
        simpa [pow_succ, Equiv.Perm.mul_apply] using this
      rw [h3, Equiv.symm_apply_apply]
    have hval := OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.iterate_val_eq
      g (fun y => ta (tc y)) (fun j => htac_perm j) 3 ⟨i, hi⟩
    rw [← OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.pow_apply_eq_iterate,
      hg3, Equiv.Perm.one_apply] at hval
    exact hval.symm
  have htac3_perm : ∀ i : Fin n,
      ((e.trans ((a * c ^ 3).trans e.symm)) i).val = ta (tc3 i.val) := by
    intro i
    have htc3_eq : tc (tc (tc i.val)) = tc3 i.val := (htcp i.val i.isLt).2
    have hi_tc3 : tc3 i.val < n := by
      rw [← htc3_eq]; exact htc_lt _ (htc_lt _ (htc_lt i.val i.isLt))
    simp only [ta, hi_tc3, ↓reduceDIte, Equiv.trans_apply]
    have h3 : e ⟨tc3 i.val, hi_tc3⟩ = (c ^ 3) (e i) := by
      have hc1 : e ⟨tc i.val, htc_lt i.val i.isLt⟩ = c (e i) := by
        rw [← he_c i, Equiv.apply_symm_apply]
      have hc2 : e ⟨tc (tc i.val), htc_lt _ (htc_lt i.val i.isLt)⟩ = c (c (e i)) := by
        have := he_c ⟨tc i.val, htc_lt i.val i.isLt⟩
        have h' := congrArg e this
        rw [Equiv.apply_symm_apply, hc1] at h'
        exact h'.symm
      have hc3 : e ⟨tc (tc (tc i.val)), htc_lt _ (htc_lt _ (htc_lt i.val i.isLt))⟩ = c (c (c (e i))) := by
        have := he_c ⟨tc (tc i.val), htc_lt _ (htc_lt i.val i.isLt)⟩
        have h' := congrArg e this
        rw [Equiv.apply_symm_apply, hc2] at h'
        exact h'.symm
      have hfin : (⟨tc3 i.val, hi_tc3⟩ : Fin n) = ⟨tc (tc (tc i.val)), htc_lt _ (htc_lt _ (htc_lt i.val i.isLt))⟩ :=
        Fin.ext htc3_eq.symm
      rw [hfin, hc3]
      simp [pow_succ, Equiv.Perm.mul_apply]
    rw [h3]
    rfl
  have htac3_10 : ∀ i < n, (fun y => ta (tc3 y))^[10] i = i := by
    intro i hi
    let g : Equiv.Perm (Fin n) := e.trans ((a * c ^ 3).trans e.symm)
    have hg10 : g ^ 10 = 1 := by
      have hconj : ∀ m : ℕ, (g ^ m) = e.trans (((a * c ^ 3) ^ m).trans e.symm) := by
        intro m
        induction m with
        | zero => ext j; simp [Equiv.trans_apply]
        | succ m ih =>
          rw [pow_succ', ih]
          ext j
          simp [g, pow_succ', Equiv.Perm.mul_apply, Equiv.trans_apply]
      rw [hconj 10, hac3_10]
      ext j; simp [Equiv.trans_apply]
    have hval := OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.iterate_val_eq
      g (fun y => ta (tc3 y)) (fun j => htac3_perm j) 10 ⟨i, hi⟩
    rw [← OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.pow_apply_eq_iterate,
      hg10, Equiv.Perm.one_apply] at hval
    exact hval.symm
  have ha_conj : ∀ i < n, ta (σ i) = σ (fa i) := by
    intro i hi
    have hfai : fa i < n := hfa_lt i hi
    simp only [ta, σ, hi, hfai, ↓reduceDIte, (e.symm ⟨i, hi⟩).isLt]
    have h1 : e ⟨(e.symm ⟨i, hi⟩).val, (e.symm ⟨i, hi⟩).isLt⟩ = ⟨i, hi⟩ := by
      simp [Fin.eta]
    rw [h1]; rfl
  have hb_conj : ∀ i < n, ta (tc (σ i)) = σ (fb i) := by
    intro i hi
    have hσi : σ i < n := (hσ_props i hi).1
    have hfbi : fb i < n := hfb_lt i hi
    have h1 := htac_perm ⟨σ i, hσi⟩
    rw [← h1]
    simp only [σ, hi, hfbi, ↓reduceDIte, Equiv.trans_apply]
    have h2 : e ⟨(e.symm ⟨i, hi⟩).val, (e.symm ⟨i, hi⟩).isLt⟩ = ⟨i, hi⟩ := by
      simp [Fin.eta]
    rw [h2]; rfl
  have hword_tr : ∀ word : List Bool, ∃ word' : List Bool,
      ∀ i < n,
        word'.foldr (fun bit acc => if bit then tc acc else ta acc) (σ i) =
        σ (word.foldr (fun bit acc => if bit then fb acc else fa acc) i) := by
    intro word
    exact ⟨OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.trWord word,
      OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.foldr_trWord
        hfa_lt hfb_lt ha_conj hb_conj word⟩
  have hreach_c : ∀ i < n, ∃ w : List Bool,
      w.foldr (fun bit acc => if bit then tc acc else ta acc) 0 = i := by
    intro i hi
    have h0inv : σinv 0 < n := (hσ_props 0 hn).2.1
    have hiinv : σinv i < n := (hσ_props i hi).2.1
    obtain ⟨w0, hw0⟩ := hreach (σinv 0) h0inv
    obtain ⟨wi, hwi⟩ := hreach (σinv i) hiinv
    let w_ab := wi ++ OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.invWord w0
    have hw_ab : w_ab.foldr (fun bit acc => if bit then fb acc else fa acc) (σinv 0) = σinv i := by
      simp only [w_ab]
      rw [OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.foldr_append]
      rw [← hw0,
        OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.foldr_invWord
          hfa_lt hfb_lt hfa2 hfb3 w0 0 hn, hwi]
    obtain ⟨w', hw'⟩ := hword_tr w_ab
    refine ⟨w', ?_⟩
    have h0eq : σ (σinv 0) = 0 := (hσ_props 0 hn).2.2.1
    have hieq : σ (σinv i) = i := (hσ_props i hi).2.2.1
    have h := hw' (σinv 0) h0inv
    rw [h0eq, hw_ab, hieq] at h
    exact h
  exact ⟨k, ta, σ, σinv, h7k, hσ_props, hta_lt, hta2, htac3, htac3_10, hreach_c, hword_tr⟩
