import OMAReductions.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Coxeter exchange and parabolic lemmas adapted from proofs/mo-310619.lean.
-- The left and right Hecke operators and their commutation are adapted from arxiv-2510.05817.

namespace OMA.SphericalShared
open scoped BigOperators Classical
section
variable {S W : Type*} [Group W] {M : CoxeterMatrix S}
variable (cs : CoxeterSystem M W)

private def signedSimple [DecidableEq W] (i : S) : Equiv.Perm (W × ZMod 2) where
  toFun x := (cs.simple i * x.1 * cs.simple i, x.2 + if x.1 = cs.simple i then 1 else 0)
  invFun x := (cs.simple i * x.1 * cs.simple i, x.2 + if x.1 = cs.simple i then 1 else 0)
  left_inv x := by
    have h : cs.simple i * x.1 * cs.simple i = cs.simple i ↔ x.1 = cs.simple i := by
      constructor
      · intro he
        have h₁ := congrArg (· * cs.simple i) he
        simp only [cs.simple_mul_simple_cancel_right, cs.simple_mul_simple_self] at h₁
        have h₂ := congrArg (cs.simple i * ·) h₁
        simpa only [cs.simple_mul_simple_cancel_left, mul_one] using h₂
      · intro he
        rw [he, cs.simple_mul_simple_cancel_right]
    ext <;> dsimp
    · simp [mul_assoc]
    · rw [if_congr h rfl rfl]
      split_ifs <;> simp [add_assoc, show (1 : ZMod 2) + 1 = 0 by decide +kernel]
  right_inv x := by
    have h : cs.simple i * x.1 * cs.simple i = cs.simple i ↔ x.1 = cs.simple i := by
      constructor
      · intro he
        have h₁ := congrArg (· * cs.simple i) he
        simp only [cs.simple_mul_simple_cancel_right, cs.simple_mul_simple_self] at h₁
        have h₂ := congrArg (cs.simple i * ·) h₁
        simpa only [cs.simple_mul_simple_cancel_left, mul_one] using h₂
      · intro he
        rw [he, cs.simple_mul_simple_cancel_right]
    ext <;> dsimp
    · simp [mul_assoc]
    · rw [if_congr h rfl rfl]
      split_ifs <;> simp [add_assoc, show (1 : ZMod 2) + 1 = 0 by decide +kernel]

private def signedWord [DecidableEq W] : List S → Equiv.Perm (W × ZMod 2)
  | [] => 1
  | i :: a => signedSimple cs i * signedWord a

private theorem signedWord_fst [DecidableEq W] (a : List S) (x : W × ZMod 2) :
    (signedWord cs a x).1 = cs.wordProd a * x.1 * (cs.wordProd a)⁻¹ := by
  induction a with
  | nil => simp [signedWord]
  | cons i a ih =>
    change cs.simple i * (signedWord cs a x).1 * cs.simple i = _
    rw [ih, cs.wordProd_cons, mul_inv_rev, cs.inv_simple]
    group

private theorem signedWord_snd [DecidableEq W] (a : List S) (x : W × ZMod 2) :
    (signedWord cs a x).2 =
      x.2 + ((cs.leftInvSeq a).count (signedWord cs a x).1 : ZMod 2) := by
  induction a with
  | nil => simp [signedWord]
  | cons i a ih =>
    let z := signedWord cs a x
    have hz : (signedWord cs (i :: a) x).1 = MulAut.conj (cs.simple i) z.1 := by
      change cs.simple i * z.1 * cs.simple i = _
      simp [MulAut.conj_apply]
    have he : MulAut.conj (cs.simple i) z.1 = cs.simple i ↔ z.1 = cs.simple i := by
      have hf : MulAut.conj (cs.simple i) (cs.simple i) = cs.simple i := by
        simp [MulAut.conj_apply]
      conv_lhs => rhs; rw [← hf]
      exact (MulAut.conj (cs.simple i)).injective.eq_iff
    change z.2 + (if z.1 = cs.simple i then 1 else 0) = _
    rw [ih, hz]
    change _ = x.2 + (((cs.simple i :: (cs.leftInvSeq a).map
      (MulAut.conj (cs.simple i))).count (MulAut.conj (cs.simple i) z.1) : ℕ) : ZMod 2)
    simp only [List.count_cons, List.count_map_of_injective _ _
      (MulAut.conj (cs.simple i)).injective, beq_iff_eq, (show cs.simple i = MulAut.conj (cs.simple i) z.1 ↔
        MulAut.conj (cs.simple i) z.1 = cs.simple i from eq_comm), he, Nat.cast_add]
    change x.2 + ((cs.leftInvSeq a).count z.1 : ZMod 2) + _ = _
    split_ifs <;> push_cast <;> abel

private theorem signedWord_even [DecidableEq W] (i j : S) (n : ℕ) :
    signedWord cs (CoxeterSystem.alternatingWord i j (2 * n)) =
      (signedSimple cs i * signedSimple cs j) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
      CoxeterSystem.alternatingWord_succ', CoxeterSystem.alternatingWord_succ']
    simp [signedWord, ih, pow_succ', mul_assoc]

private theorem leftInvSeq_relation (i j : S) :
    cs.leftInvSeq (CoxeterSystem.alternatingWord i j (2 * M i j)) =
      (cs.leftInvSeq (CoxeterSystem.alternatingWord i j (2 * M i j))).take (M i j) ++
      (cs.leftInvSeq (CoxeterSystem.alternatingWord i j (2 * M i j))).take (M i j) := by
  let a := cs.leftInvSeq (CoxeterSystem.alternatingWord i j (2 * M i j))
  have ha : a.length = 2 * M i j := by simp [a]
  have ht : (a.take (M i j)).length = M i j := by simp [ha]; omega
  change a = a.take (M i j) ++ a.take (M i j)
  apply List.ext_getElem (by simp [ha, ht]; omega)
  intro k hk hk'
  by_cases h : k < M i j
  · rw [List.getElem_append_left (by simpa [ht] using h), List.getElem_take]
  · rw [List.getElem_append_right (by simpa [ht] using Nat.le_of_not_gt h),
      List.getElem_take]
    simp only [ht]
    have hk₁ : k < 2 * M i j := ha ▸ hk
    have hk₂ : k - M i j < 2 * M i j := by omega
    change (cs.leftInvSeq (CoxeterSystem.alternatingWord i j (2 * M i j)))[k] =
      (cs.leftInvSeq (CoxeterSystem.alternatingWord i j (2 * M i j)))[k - M i j]
    rw [cs.getElem_leftInvSeq_alternatingWord i j (M i j) k hk₁,
      cs.getElem_leftInvSeq_alternatingWord i j (M i j) (k - M i j) hk₂]
    simp only [cs.prod_alternatingWord_eq_mul_pow]
    have he (a : ℕ) : ¬ Even (2 * a + 1) := by
      rintro ⟨b, hb⟩
      omega
    simp only [he, if_false, show ∀ a : ℕ, (2 * a + 1) / 2 = a by omega]
    congr 1
    calc
      (cs.simple j * cs.simple i) ^ k =
          (cs.simple j * cs.simple i) ^ (k - M i j + M i j) := by congr 1; omega
      _ = (cs.simple j * cs.simple i) ^ (k - M i j) := by
        rw [pow_add, M.symmetric i j, cs.simple_mul_simple_pow, mul_one]

private theorem signedLiftable [DecidableEq W] :
    M.IsLiftable (signedSimple cs) := by
  intro i j
  rw [← signedWord_even]
  apply Equiv.ext
  intro x
  apply Prod.ext
  · rw [signedWord_fst, cs.prod_alternatingWord_eq_mul_pow]
    simp [cs.simple_mul_simple_pow]
  · rw [signedWord_snd, leftInvSeq_relation, List.count_append, Nat.cast_add]
    rw [← two_mul]
    simp only [show (2 : ZMod 2) = 0 by decide, zero_mul, add_zero]
    rfl

private def signedAct [DecidableEq W] : W →* Equiv.Perm (W × ZMod 2) :=
  cs.lift ⟨signedSimple cs, signedLiftable cs⟩

private theorem signedAct_word [DecidableEq W] (a : List S) :
    signedAct cs (cs.wordProd a) = signedWord cs a := by
  induction a with
  | nil => simp [signedWord]
  | cons i a ih =>
    rw [cs.wordProd_cons, map_mul, ih]
    simp [signedAct, signedWord]

private theorem signedAct_simple [DecidableEq W] (i : S) :
    signedAct cs (cs.simple i) = signedSimple cs i := cs.lift_apply_simple _ _

private theorem signedAct_fst [DecidableEq W] (w : W) (x : W × ZMod 2) :
    (signedAct cs w x).1 = w * x.1 * w⁻¹ := by
  obtain ⟨a, rfl⟩ := cs.wordProd_surjective w
  rw [signedAct_word, signedWord_fst]

private theorem reflect_sign [DecidableEq W] {t : W} (ht : cs.IsReflection t) (b : ZMod 2) :
    signedAct cs t (t, b) = (t, b + 1) := by
  obtain ⟨w, i, rfl⟩ := ht
  set t := w * cs.simple i * w⁻¹
  let x := signedAct cs w⁻¹ (t, b)
  have hx : x.1 = cs.simple i := by
    dsimp [x]
    rw [signedAct_fst]
    dsimp [t]
    group
  have hflip : signedAct cs (cs.simple i) x = (x.1, x.2 + 1) := by
    rw [signedAct_simple]
    apply Prod.ext
    · change cs.simple i * x.1 * cs.simple i = x.1
      simp [hx]
    · change x.2 + (if x.1 = cs.simple i then 1 else 0) = x.2 + 1
      rw [if_pos hx]
  have hadd (v : W) (a : W × ZMod 2) :
      signedAct cs v (a.1, a.2 + 1) = ((signedAct cs v a).1, (signedAct cs v a).2 + 1) := by
    obtain ⟨l, rfl⟩ := cs.wordProd_surjective v
    rw [signedAct_word]
    apply Prod.ext
    · simp only [signedWord_fst]
    · simp only [signedWord_snd, signedWord_fst]
      abel
  have hback : signedAct cs w x = (t, b) := by
    change (signedAct cs w * signedAct cs w⁻¹) (t, b) = _
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  change signedAct cs (w * cs.simple i * w⁻¹) (t, b) = _
  simp only [map_mul, Equiv.Perm.mul_apply]
  change signedAct cs w (signedAct cs (cs.simple i) x) = _
  rw [hflip, hadd, hback]

private theorem signedAct_inv_snd [DecidableEq W] (a : List S) (t : W) (b : ZMod 2) :
    (signedAct cs (cs.wordProd a)⁻¹ (t, b)).2 = b + ((cs.leftInvSeq a).count t : ZMod 2) := by
  let x := signedAct cs (cs.wordProd a)⁻¹ (t, b)
  have hx : signedAct cs (cs.wordProd a) x = (t, b) := by
    change (signedAct cs (cs.wordProd a) * signedAct cs (cs.wordProd a)⁻¹) (t, b) = _
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  have h := signedWord_snd cs a x
  rw [← signedAct_word, hx] at h
  change x.2 = _
  change b = x.2 + _ at h
  rw [h, add_assoc, ← two_mul]
  simp only [show (2 : ZMod 2) = 0 by decide, zero_mul, add_zero]

private theorem sign_shortens [DecidableEq W] {w t : W}
    (h : (signedAct cs w⁻¹ (t, 0)).2 ≠ 0) :
    cs.length (t * w) < cs.length w := by
  obtain ⟨a, ha, rfl⟩ := cs.exists_isReduced w
  rw [signedAct_inv_snd, zero_add] at h
  have hm : t ∈ cs.leftInvSeq a := by
    by_contra hn
    rw [List.count_eq_zero.mpr hn, Nat.cast_zero] at h
    exact h rfl
  obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp hm
  rw [← List.getD_eq_getElem _ 1 hk] at he
  rw [← he, cs.getD_leftInvSeq_mul_wordProd, ha.eq]
  have hka : k < a.length := by simpa using hk
  have hl := cs.length_wordProd_le (a.eraseIdx k)
  rw [List.length_eraseIdx, if_pos hka] at hl
  omega

private theorem exchange_left {a : List S} {t : W} (ht : cs.IsReflection t)
    (h : cs.length (t * cs.wordProd a) < cs.length (cs.wordProd a)) :
    ∃ k < a.length, t * cs.wordProd a = cs.wordProd (a.eraseIdx k) := by
  classical
  have hn : (signedAct cs (cs.wordProd a)⁻¹ (t, 0)).2 ≠ 0 := by
    intro hzero
    have hone : (signedAct cs (t * cs.wordProd a)⁻¹ (t, 1)).2 = 0 := by
      rw [mul_inv_rev, ht.inv, map_mul, Equiv.Perm.mul_apply, reflect_sign cs ht]
      simpa only [show (1 : ZMod 2) + 1 = 0 by decide +kernel] using hzero
    obtain ⟨b, _, hb⟩ := cs.exists_isReduced (t * cs.wordProd a)
    rw [hb, signedAct_inv_snd] at hone
    have hne : (signedAct cs (t * cs.wordProd a)⁻¹ (t, 0)).2 ≠ 0 := by
      rw [hb, signedAct_inv_snd, zero_add]
      intro hz
      rw [hz, add_zero] at hone
      exact one_ne_zero hone
    have hh := sign_shortens cs hne
    rw [← mul_assoc, ht.mul_self, one_mul] at hh
    omega
  rw [signedAct_inv_snd, zero_add] at hn
  have hm : t ∈ cs.leftInvSeq a := by
    by_contra ha
    rw [List.count_eq_zero.mpr ha, Nat.cast_zero] at hn
    exact hn rfl
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hm
  rw [← List.getD_eq_getElem _ 1 hk] at hget
  exact ⟨k, by simpa using hk, by rw [← hget, cs.getD_leftInvSeq_mul_wordProd]⟩


private theorem reduced_cons_iff (i : S) (a : List S) :
    cs.IsReduced (i :: a) ↔ cs.IsReduced a ∧ ¬ cs.IsLeftDescent (cs.wordProd a) i := by
  constructor
  · intro h
    have ha := h.drop 1
    change cs.IsReduced a at ha
    refine ⟨ha, (cs.not_isLeftDescent_iff).mpr ?_⟩
    simpa only [CoxeterSystem.IsReduced, cs.wordProd_cons, List.length_cons, ha.eq] using h
  · rintro ⟨ha, hi⟩
    change cs.length (cs.simple i * cs.wordProd a) = a.length + 1
    rw [(cs.not_isLeftDescent_iff).mp hi, ha.eq]

private theorem reduced_concat_iff (a : List S) (i : S) :
    cs.IsReduced (a.concat i) ↔ cs.IsReduced a ∧ ¬ cs.IsRightDescent (cs.wordProd a) i := by
  constructor
  · intro h
    have ha := h.take a.length
    rw [List.concat_eq_append, List.take_left] at ha
    refine ⟨ha, (cs.not_isRightDescent_iff).mpr ?_⟩
    simpa only [CoxeterSystem.IsReduced, cs.wordProd_concat, List.length_concat, ha.eq] using h
  · rintro ⟨ha, hi⟩
    change cs.length (cs.wordProd (a.concat i)) = (a.concat i).length
    rw [cs.wordProd_concat, (cs.not_isRightDescent_iff).mp hi, ha.eq, List.length_concat]

private theorem reduced_subword (a : List S) :
    ∃ b : List S, b.Sublist a ∧ cs.IsReduced b ∧ cs.wordProd b = cs.wordProd a := by
  induction a with
  | nil => exact ⟨[], List.Sublist.refl _, by simp [CoxeterSystem.IsReduced], rfl⟩
  | cons i a ih =>
    obtain ⟨b, hsub, hb, hprod⟩ := ih
    by_cases h : cs.IsLeftDescent (cs.wordProd b) i
    · obtain ⟨k, hk, he⟩ := exchange_left cs (cs.isReflection_simple i) h
      refine ⟨b.eraseIdx k, ((List.eraseIdx_sublist _ _).trans hsub).cons _, ?_, ?_⟩
      · have hlen := (cs.isLeftDescent_iff.mp h)
        rw [he, hb.eq] at hlen
        unfold CoxeterSystem.IsReduced
        rw [List.length_eraseIdx, if_pos hk]
        omega
      · rw [← he, hprod, cs.wordProd_cons]
    · exact ⟨i :: b, hsub.cons₂ _, (reduced_cons_iff cs i b).2 ⟨hb, h⟩,
        by rw [cs.wordProd_cons, cs.wordProd_cons, hprod]⟩

private def reflectionStep (x y : W) : Prop :=
  ∃ t, cs.IsReflection t ∧ x = t * y ∧ cs.length x < cs.length y

private theorem step_simple {x : W} {i : S} (h : ¬ cs.IsLeftDescent x i) :
    reflectionStep cs x (cs.simple i * x) :=
  ⟨cs.simple i, cs.isReflection_simple i, (cs.simple_mul_simple_cancel_left i).symm,
    by rw [cs.not_isLeftDescent_iff.mp h]; omega⟩

private theorem cross_left {x y t : W} {i : S} (ht : cs.IsReflection t)
    (he : x = t * y) (hly : cs.length x + 1 = cs.length y)
    (hx : ¬ cs.IsLeftDescent x i) (hy : cs.IsLeftDescent y i) :
    x = cs.simple i * y := by
  obtain ⟨b, hb, hp⟩ := cs.exists_isReduced (cs.simple i * y)
  have hp' : cs.wordProd (i :: b) = y := by
    rw [cs.wordProd_cons, ← hp, cs.simple_mul_simple_cancel_left]
  have hl := cs.isLeftDescent_iff.mp hy
  rw [hp, hb.eq] at hl
  obtain ⟨k, hk, hdel⟩ := exchange_left cs (a := i :: b) ht (by rw [hp', ← he]; omega)
  rw [hp', ← he] at hdel
  cases k with
  | zero => simpa [← hp] using hdel
  | succ k =>
    have hkb : k < b.length := by simpa using hk
    have hprod : x = cs.simple i * cs.wordProd (b.eraseIdx k) := by
      simpa only [List.eraseIdx_cons_succ, cs.wordProd_cons] using hdel
    have hshort := cs.length_wordProd_le (b.eraseIdx k)
    rw [List.length_eraseIdx, if_pos hkb] at hshort
    have hcancel : cs.simple i * x = cs.wordProd (b.eraseIdx k) := by
      rw [hprod, cs.simple_mul_simple_cancel_left]
    have hh := cs.not_isLeftDescent_iff.mp hx
    rw [hcancel] at hh
    omega

private noncomputable def leftUp (i : S) (x : W) : W := by
  classical
  exact if cs.IsLeftDescent x i then x else cs.simple i * x

private theorem step_leftUp (i : S) {x y : W} (h : reflectionStep cs x y) :
    Relation.ReflTransGen (reflectionStep cs) (leftUp cs i x) (leftUp cs i y) := by
  classical
  obtain ⟨t, ht, he, hlen⟩ := h
  have hconj := ht.conj (cs.simple i)
  have he' : cs.simple i * x = (cs.simple i * t * (cs.simple i)⁻¹) * (cs.simple i * y) := by
    rw [he]
    group
  by_cases hx : cs.IsLeftDescent x i <;> by_cases hy : cs.IsLeftDescent y i
  · simpa [leftUp, hx, hy] using Relation.ReflTransGen.single (show reflectionStep cs x y from
      ⟨t, ht, he, hlen⟩)
  · simpa [leftUp, hx, hy] using
      (Relation.ReflTransGen.single (show reflectionStep cs x y from ⟨t, ht, he, hlen⟩)).tail
        (step_simple cs hy)
  · rw [leftUp, if_neg hx, leftUp, if_pos hy]
    have hx' := cs.not_isLeftDescent_iff.mp hx
    have hy' := cs.isLeftDescent_iff.mp hy
    by_cases hshort : cs.length (cs.simple i * x) < cs.length (cs.simple i * y)
    · exact (Relation.ReflTransGen.single ⟨_, hconj, he', hshort⟩).tail
        (by
          have hy'' := cs.isLeftDescent_iff_not_isLeftDescent_mul.mp hy
          simpa using step_simple cs hy'')
    · have hne := hconj.length_mul_right_ne (cs.simple i * y)
      rw [← he'] at hne
      have hcross := cross_left cs ht he (by omega) hx hy
      rw [hcross, cs.simple_mul_simple_cancel_left]
  · rw [leftUp, if_neg hx, leftUp, if_neg hy]
    have hx' := cs.not_isLeftDescent_iff.mp hx
    have hy' := cs.not_isLeftDescent_iff.mp hy
    exact Relation.ReflTransGen.single ⟨_, hconj, he', by omega⟩

private theorem chain_leftUp (i : S) {x y : W}
    (h : Relation.ReflTransGen (reflectionStep cs) x y) :
    Relation.ReflTransGen (reflectionStep cs) (leftUp cs i x) (leftUp cs i y) := by
  induction h with
  | refl => exact .refl
  | tail _ hab ih => exact ih.trans (step_leftUp cs i hab)

private theorem subword_chain {a b : List S} (ha : cs.IsReduced a) (hb : cs.IsReduced b)
    (h : a.Sublist b) : Relation.ReflTransGen (reflectionStep cs) (cs.wordProd a) (cs.wordProd b) := by
  induction b generalizing a with
  | nil =>
    have : a = [] := List.sublist_nil.mp h
    subst a
    exact .refl
  | cons i b ih =>
    obtain ⟨hb, hbi⟩ := (reduced_cons_iff cs i b).mp hb
    rw [cs.wordProd_cons]
    rcases List.sublist_cons_iff.mp h with hh | ⟨a, rfl, hh⟩
    · exact (ih ha hb hh).tail (step_simple cs hbi)
    · obtain ⟨ha, hai⟩ := (reduced_cons_iff cs i a).mp ha
      simpa only [leftUp, if_neg hai, if_neg hbi, cs.wordProd_cons] using
        chain_leftUp cs i (ih ha hb hh)

private theorem chain_subword {x y : W} (h : Relation.ReflTransGen (reflectionStep cs) x y)
    (b : List S) (hb : cs.IsReduced b) (hp : cs.wordProd b = y) :
    ∃ a : List S, cs.IsReduced a ∧ cs.wordProd a = x ∧ a.Sublist b := by
  induction h generalizing b with
  | refl => exact ⟨b, hb, hp, List.Sublist.refl _⟩
  | tail hxy hyz ih =>
    obtain ⟨t, ht, he, hlen⟩ := hyz
    obtain ⟨k, _, hd⟩ := exchange_left cs (a := b) ht (by rw [hp, ← he]; exact hlen)
    obtain ⟨c, hcb, hc, hpc⟩ := reduced_subword cs (b.eraseIdx k)
    rw [← hd, hp, ← he] at hpc
    obtain ⟨a, ha, hpa, hac⟩ := ih c hc hpc
    exact ⟨a, ha, hpa, hac.trans (hcb.trans (List.eraseIdx_sublist _ _))⟩


private def parabolicSubgroup (cs : CoxeterSystem M W) (I : Set S) : Subgroup W :=
  Subgroup.closure (cs.simple '' I)

private def IsMinimalRep (cs : CoxeterSystem M W) (I : Set S) (w : W) : Prop :=
  ∀ i ∈ I, cs.length w < cs.length (cs.simple i * w)

variable {I : Set S}

private theorem simple_mem_parabolic {i : S} (hi : i ∈ I) :
    cs.simple i ∈ parabolicSubgroup cs I :=
  Subgroup.subset_closure ⟨i, hi, rfl⟩

private theorem word_mem_parabolic {a : List S} (ha : ∀ i ∈ a, i ∈ I) :
    cs.wordProd a ∈ parabolicSubgroup cs I := by
  induction a with
  | nil => simp
  | cons i a ih =>
    rw [cs.wordProd_cons]
    exact (parabolicSubgroup cs I).mul_mem (simple_mem_parabolic cs (ha i (by simp)))
      (ih (fun j hj => ha j (by simp [hj])))

private theorem parabolic_word {r : W} (hr : r ∈ parabolicSubgroup cs I) :
    ∃ a : List S, cs.wordProd a = r ∧ ∀ i ∈ a, i ∈ I := by
  apply Subgroup.closure_induction (p := fun x _ => ∃ a : List S,
    cs.wordProd a = x ∧ ∀ i ∈ a, i ∈ I) _ _ _ _ hr
  · rintro x ⟨i, hi, rfl⟩
    exact ⟨[i], by simp, by simpa using hi⟩
  · exact ⟨[], by simp, by simp⟩
  · rintro x y _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
    exact ⟨a ++ b, cs.wordProd_append _ _, fun i hi => (List.mem_append.mp hi).elim (ha i) (hb i)⟩
  · rintro x _ ⟨a, rfl, ha⟩
    exact ⟨a.reverse, by simp, by simpa using ha⟩

private theorem parabolic_reduced_word {r : W} (hr : r ∈ parabolicSubgroup cs I) :
    ∃ a : List S, cs.IsReduced a ∧ cs.wordProd a = r ∧ ∀ i ∈ a, i ∈ I := by
  obtain ⟨a, rfl, ha⟩ := parabolic_word cs hr
  obtain ⟨b, hab, hb, hp⟩ := reduced_subword cs a
  exact ⟨b, hb, hp, fun i hi => ha i (hab.subset hi)⟩

private theorem parabolic_minimum (w : W) :
    ∃ r : parabolicSubgroup cs I, ∀ t : parabolicSubgroup cs I,
      cs.length ((r : W) * w) ≤ cs.length ((t : W) * w) := by
  classical
  have he : ∃ n, ∃ r : parabolicSubgroup cs I, cs.length ((r : W) * w) = n :=
    ⟨cs.length w, 1, by simp⟩
  obtain ⟨r, hr⟩ := Nat.find_spec he
  exact ⟨r, fun t => hr ▸ Nat.find_min' he ⟨t, rfl⟩⟩

private theorem length_parabolic_mul_of_minimum {y : W}
    (hy : ∀ r ∈ parabolicSubgroup cs I, cs.length y ≤ cs.length (r * y))
    {r : W} (hr : r ∈ parabolicSubgroup cs I) :
    cs.length (r * y) = cs.length r + cs.length y := by
  obtain ⟨a, ha, rfl, hI⟩ := parabolic_reduced_word cs hr
  obtain ⟨b, hb, hby⟩ := cs.exists_isReduced y
  suffices h : cs.IsReduced (a ++ b) by
    simpa only [CoxeterSystem.IsReduced, cs.wordProd_append, List.length_append,
      ha.eq, hby, hb.eq] using h
  clear hr
  induction a with
  | nil => simpa using hb
  | cons i a ih =>
    obtain ⟨ha', hia⟩ := (reduced_cons_iff cs i a).mp ha
    have hab := ih ha' (fun j hj => hI j (by simp [hj]))
    apply (reduced_cons_iff cs i (a ++ b)).2
    refine ⟨hab, ?_⟩
    intro hd
    obtain ⟨k, hk, he⟩ := exchange_left cs (cs.isReflection_simple i) hd
    rw [cs.wordProd_append, ← hby] at he
    by_cases hka : k < a.length
    · rw [List.eraseIdx_append_of_lt_length hka, cs.wordProd_append, ← hby, ← mul_assoc,
        mul_left_inj] at he
      have hshort := cs.length_wordProd_le (a.eraseIdx k)
      rw [List.length_eraseIdx, if_pos hka, ← he, cs.not_isLeftDescent_iff.mp hia, ha'.eq] at hshort
      omega
    · have hkb : k - a.length < b.length := by simp at hk; omega
      rw [List.eraseIdx_append_of_length_le (Nat.le_of_not_gt hka), cs.wordProd_append] at he
      let t := (cs.wordProd a)⁻¹ * cs.simple i * cs.wordProd a
      have hma : cs.wordProd a ∈ parabolicSubgroup cs I :=
        word_mem_parabolic cs fun j hj => hI j (by simp [hj])
      have hmt : t ∈ parabolicSubgroup cs I := (parabolicSubgroup cs I).mul_mem
        ((parabolicSubgroup cs I).mul_mem ((parabolicSubgroup cs I).inv_mem hma)
          (simple_mem_parabolic cs (hI i (by simp)))) hma
      have he' : t * y = cs.wordProd (b.eraseIdx (k - a.length)) := by
        dsimp [t]
        rw [mul_assoc, mul_assoc, he, ← mul_assoc, inv_mul_cancel, one_mul]
      have hl := hy t hmt
      have hs := cs.length_wordProd_le (b.eraseIdx (k - a.length))
      rw [List.length_eraseIdx, if_pos hkb] at hs
      rw [he', hby, hb.eq] at hl
      omega

private theorem parabolic_decompose (w : W) :
    ∃ r : parabolicSubgroup cs I, ∃ y : W,
      IsMinimalRep cs I y ∧ (r : W) * y = w ∧
      ∀ t ∈ parabolicSubgroup cs I, cs.length y ≤ cs.length (t * y) := by
  obtain ⟨a, ha⟩ := parabolic_minimum (I := I) cs w
  let y := (a : W) * w
  have hy : ∀ t ∈ parabolicSubgroup cs I, cs.length y ≤ cs.length (t * y) := by
    intro t ht
    simpa only [Subgroup.coe_mul, mul_assoc] using ha (⟨t, ht⟩ * a)
  refine ⟨a⁻¹, y, fun i hi => ?_, by simp [y], hy⟩
  exact lt_of_le_of_ne (hy _ (simple_mem_parabolic cs hi)) (cs.length_simple_mul_ne y i).symm

private theorem length_parabolic_mul {y : W} (hy : IsMinimalRep cs I y)
    {r : W} (hr : r ∈ parabolicSubgroup cs I) :
    cs.length (r * y) = cs.length r + cs.length y := by
  obtain ⟨a, z, _, haz, hz⟩ := parabolic_decompose (I := I) cs y
  suffices h : (a : W) = 1 by
    have : z = y := by simpa [h] using haz
    subst z
    exact length_parabolic_mul_of_minimum cs hz hr
  obtain ⟨l, hl, hp, hI⟩ := parabolic_reduced_word cs a.property
  cases l with
  | nil => simpa using hp.symm
  | cons i l =>
    exfalso
    have hprod : y = cs.simple i * (cs.wordProd l * z) := by
      rw [← haz, ← hp, cs.wordProd_cons, mul_assoc]
    have hs : cs.simple i * y = cs.wordProd l * z := by
      rw [hprod, cs.simple_mul_simple_cancel_left]
    have hyi := hy i (hI i (by simp))
    have hm : cs.wordProd l ∈ parabolicSubgroup cs I :=
      word_mem_parabolic cs fun j hj => hI j (by simp [hj])
    rw [hs, length_parabolic_mul_of_minimum cs hz hm, ← haz,
      length_parabolic_mul_of_minimum cs hz a.property, ← hp, hl.eq,
      ((reduced_cons_iff cs i l).mp hl).1.eq, List.length_cons] at hyi
    omega

private theorem parabolic_unique {x y : W} {r t : parabolicSubgroup cs I}
    (hx : IsMinimalRep cs I x) (hy : IsMinimalRep cs I y)
    (h : (r : W) * x = (t : W) * y) : r = t ∧ x = y := by
  have hxy : x = ((r⁻¹ * t : parabolicSubgroup cs I) : W) * y := by
    simp only [Subgroup.coe_inv, Subgroup.coe_mul, mul_assoc, ← h, inv_mul_cancel_left]
  have hyx : y = ((t⁻¹ * r : parabolicSubgroup cs I) : W) * x := by
    simp only [Subgroup.coe_inv, Subgroup.coe_mul, mul_assoc, h, inv_mul_cancel_left]
  have h₁ := length_parabolic_mul cs hy (r⁻¹ * t).property
  have h₂ := length_parabolic_mul cs hx (t⁻¹ * r).property
  rw [← hxy] at h₁
  rw [← hyx] at h₂
  have hl : cs.length ((r⁻¹ * t : parabolicSubgroup cs I) : W) = 0 := by omega
  rw [cs.length_eq_zero_iff, Subgroup.coe_mul, Subgroup.coe_inv, inv_mul_eq_one] at hl
  have hr : r = t := Subtype.ext hl
  subst t
  exact ⟨rfl, mul_left_cancel h⟩

private theorem minimal_one : IsMinimalRep cs I (1 : W) := by
  intro i _
  simp

private theorem minimal_right_step {y : W} (hy : IsMinimalRep cs I y) (i : S) :
    IsMinimalRep cs I (y * cs.simple i) ∨
      ∃ j ∈ I, y * cs.simple i = cs.simple j * y := by
  classical
  by_cases h : IsMinimalRep cs I (y * cs.simple i)
  · exact Or.inl h
  · right
    unfold IsMinimalRep at h
    push_neg at h
    obtain ⟨j, hj, hj'⟩ := h
    have hd : cs.IsLeftDescent (y * cs.simple i) j :=
      lt_of_le_of_ne hj' (cs.length_simple_mul_ne _ _)
    have hi : ¬ cs.IsRightDescent y i := by
      intro hi
      have hjy := hy j hj
      have h₁ := cs.isRightDescent_iff.mp hi
      have h₂ := cs.length_le_length_mul_add_right (cs.simple j * y) (cs.simple i)
      rw [cs.length_simple, mul_assoc] at h₂
      unfold CoxeterSystem.IsLeftDescent at hd
      omega
    have hlen := cs.not_isRightDescent_iff.mp hi
    have hh : ¬ cs.IsLeftDescent y j := not_lt.mpr (le_of_lt (hy j hj))
    have href : cs.IsReflection (y * cs.simple i * y⁻¹) := (cs.isReflection_simple i).conj y
    have hcross := cross_left cs (x := y) (y := y * cs.simple i) href
      (by rw [mul_assoc (y * cs.simple i) y⁻¹, ← mul_assoc y⁻¹ y,
        inv_mul_cancel, one_mul, cs.simple_mul_simple_cancel_right])
      hlen.symm hh hd
    exact ⟨j, hj, (congrArg (cs.simple j * ·) hcross).trans (cs.simple_mul_simple_cancel_left j) |>.symm⟩


end

section
variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private theorem left_right_exchange {w : W} {i j : B}
    (hL : ¬ cs.IsLeftDescent w i) (hR : ¬ cs.IsRightDescent w j)
    (hLR : cs.IsRightDescent (cs.simple i * w) j) :
    cs.simple i * w * cs.simple j = w := by
  have ht := (cs.isReflection_simple i).conj w⁻¹
  rw [inv_inv] at ht
  have he : w⁻¹ = (w⁻¹ * cs.simple i * w) * (cs.simple i * w)⁻¹ := by
    symm
    rw [mul_inv_rev, cs.inv_simple]
    calc
      _ = (w⁻¹ * cs.simple i) * (w * w⁻¹) * cs.simple i := by group
      _ = w⁻¹ * (cs.simple i * cs.simple i) := by rw [mul_inv_cancel, mul_one, mul_assoc]
      _ = _ := by rw [cs.simple_mul_simple_self, mul_one]
  have hlen := cs.not_isLeftDescent_iff.mp hL
  have hcross := cross_left cs ht he (i := j) (by simpa only [cs.length_inv] using hlen.symm)
    (by rwa [cs.isLeftDescent_inv_iff]) (by rwa [cs.isLeftDescent_inv_iff])
  have hi := congrArg (·⁻¹) hcross
  simpa only [inv_inv, mul_inv_rev, cs.inv_simple] using hi.symm

end

abbrev HeckeMod (W : Type*) := W →₀ LaurentPolynomial ℤ
noncomputable def leftHeckeOp {B W : Type*} [Group W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (i : B) :
    Module.End (LaurentPolynomial ℤ) (HeckeMod W) :=
  Finsupp.lsum (LaurentPolynomial ℤ) fun w : W =>
    LinearMap.toSpanSingleton (LaurentPolynomial ℤ) (HeckeMod W)
      (if cs.length (cs.simple i * w) > cs.length w then
        Finsupp.single (cs.simple i * w) (1 : LaurentPolynomial ℤ)
      else
        Finsupp.single (cs.simple i * w) (1 : LaurentPolynomial ℤ) +
          (LaurentPolynomial.T (-1) - LaurentPolynomial.T 1 : LaurentPolynomial ℤ) •
            Finsupp.single w (1 : LaurentPolynomial ℤ))

lemma isLeftDescent_simple_mul_of_not {B W : Type} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {w : W} {i : B} (h : ¬ cs.IsLeftDescent w i) :
    cs.IsLeftDescent (cs.simple i * w) i :=
  (cs.isLeftDescent_iff_not_isLeftDescent_mul (w := cs.simple i * w)).mpr
    (by rwa [cs.simple_mul_simple_cancel_left])

noncomputable abbrev vT : LaurentPolynomial ℤ := LaurentPolynomial.T 1

/-- Shorthand for `v⁻¹ = T (-1)` in `ℤ[v, v⁻¹]`. -/
noncomputable abbrev vInvT : LaurentPolynomial ℤ := LaurentPolynomial.T (-1)

lemma vT_mul_vInvT : vT * vInvT = (1 : LaurentPolynomial ℤ) := by
  rw [vT, vInvT, ← LaurentPolynomial.T_add]
  simp [LaurentPolynomial.T_zero]

lemma vInvT_mul_vT : vInvT * vT = (1 : LaurentPolynomial ℤ) := by
  rw [mul_comm, vT_mul_vInvT]

/-- Right Hecke operator `R_{s_j}` on `HeckeMod W`. -/
noncomputable def rightHeckeOp {B W : Type} [Group W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (j : B) :
    Module.End (LaurentPolynomial ℤ) (HeckeMod W) :=
  Finsupp.lsum (LaurentPolynomial ℤ) fun w : W =>
    LinearMap.toSpanSingleton (LaurentPolynomial ℤ) (HeckeMod W)
      (if cs.length (w * cs.simple j) > cs.length w then
        Finsupp.single (w * cs.simple j) (1 : LaurentPolynomial ℤ)
      else
        Finsupp.single (w * cs.simple j) (1 : LaurentPolynomial ℤ) +
          (vInvT - vT) • Finsupp.single w (1 : LaurentPolynomial ℤ))

lemma leftHeckeOp_single {B W : Type} [Group W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (i : B) (w : W) :
    leftHeckeOp cs i (Finsupp.single w (1 : LaurentPolynomial ℤ)) =
      if ¬ cs.IsLeftDescent w i then
        Finsupp.single (cs.simple i * w) (1 : LaurentPolynomial ℤ)
      else
        Finsupp.single (cs.simple i * w) (1 : LaurentPolynomial ℤ) +
          (vInvT - vT) • Finsupp.single w (1 : LaurentPolynomial ℤ) := by
  unfold leftHeckeOp
  simp only [Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul]
  have hiff : cs.length (cs.simple i * w) > cs.length w ↔ ¬ cs.IsLeftDescent w i := by
    rw [cs.not_isLeftDescent_iff]
    constructor
    · intro h; exact (cs.length_simple_mul w i).resolve_right (by omega)
    · intro h; omega
  by_cases h : ¬ cs.IsLeftDescent w i
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun hg => h (hiff.mp hg)), if_neg h]

lemma rightHeckeOp_single {B W : Type} [Group W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (j : B) (w : W) :
    rightHeckeOp cs j (Finsupp.single w (1 : LaurentPolynomial ℤ)) =
      if ¬ cs.IsRightDescent w j then
        Finsupp.single (w * cs.simple j) (1 : LaurentPolynomial ℤ)
      else
        Finsupp.single (w * cs.simple j) (1 : LaurentPolynomial ℤ) +
          (vInvT - vT) • Finsupp.single w (1 : LaurentPolynomial ℤ) := by
  unfold rightHeckeOp
  simp only [Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul]
  have hiff : cs.length (w * cs.simple j) > cs.length w ↔ ¬ cs.IsRightDescent w j := by
    rw [cs.not_isRightDescent_iff]
    constructor
    · intro h; exact (cs.length_mul_simple w j).resolve_right (by omega)
    · intro h; omega
  by_cases h : ¬ cs.IsRightDescent w j
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun hg => h (hiff.mp hg)), if_neg h]

lemma left_right_exchange' {B W : Type} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {w : W} {i j : B}
    (hL : ¬ cs.IsLeftDescent w i) (hR : ¬ cs.IsRightDescent w j)
    (hRL : cs.IsLeftDescent (w * cs.simple j) i) :
    cs.simple i * w * cs.simple j = w := by
  have h1 : ¬ cs.IsLeftDescent w⁻¹ j := by rwa [cs.isLeftDescent_inv_iff]
  have h2 : ¬ cs.IsRightDescent w⁻¹ i := by rwa [cs.isRightDescent_inv_iff]
  have h3 : cs.IsRightDescent (cs.simple j * w⁻¹) i := by
    have := cs.isRightDescent_inv_iff.mpr hRL
    simpa [mul_inv_rev] using this
  have heq := left_right_exchange cs h1 h2 h3
  have := congrArg (·⁻¹) heq
  simpa [mul_inv_rev, mul_assoc] using this

lemma leftHeckeOp_comm_rightHeckeOp {B W : Type}
    [Group W] [DecidableEq W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (i j : B) :
    leftHeckeOp cs i * rightHeckeOp cs j = rightHeckeOp cs j * leftHeckeOp cs i := by
  apply Finsupp.lhom_ext'
  intro w
  apply LinearMap.ext_ring
  simp only [LinearMap.coe_comp, Function.comp_apply, Module.End.mul_apply, Finsupp.lsingle_apply]
  by_cases hL : cs.IsLeftDescent w i <;> by_cases hR : cs.IsRightDescent w j
  · -- Both L and R descents
    have h1 := cs.isLeftDescent_iff.mp hL
    have h2 := cs.isRightDescent_iff.mp hR
    by_cases hLR : cs.IsRightDescent (cs.simple i * w) j
    · have hRL : cs.IsLeftDescent (w * cs.simple j) i := by
        have h3 := cs.isRightDescent_iff.mp hLR
        rw [cs.isLeftDescent_iff]
        have := cs.length_simple_mul (w * cs.simple j) i
        rw [← mul_assoc] at this ⊢
        omega
      rw [rightHeckeOp_single, if_neg (not_not.mpr hR), map_add, map_smul,
        leftHeckeOp_single, if_neg (not_not.mpr hRL),
        leftHeckeOp_single, if_neg (not_not.mpr hL), map_add, map_smul,
        rightHeckeOp_single, if_neg (not_not.mpr hLR),
        rightHeckeOp_single, if_neg (not_not.mpr hR), mul_assoc, smul_add, smul_add,
        add_assoc, add_assoc, add_left_comm ((vInvT - vT) •
          Finsupp.single (w * cs.simple j) (1 : LaurentPolynomial ℤ))]
    · have heq : cs.simple i * w = w * cs.simple j := by
        have hL' : ¬ cs.IsLeftDescent (cs.simple i * w) i :=
          cs.isLeftDescent_iff_not_isLeftDescent_mul.mp hL
        have hLR' : cs.IsRightDescent (cs.simple i * (cs.simple i * w)) j := by
          rwa [cs.simple_mul_simple_cancel_left]
        have h := left_right_exchange cs hL' hLR hLR'
        rw [cs.simple_mul_simple_cancel_left] at h
        exact h.symm
      have hRL : ¬ cs.IsLeftDescent (w * cs.simple j) i := by
        rw [← heq]; exact cs.isLeftDescent_iff_not_isLeftDescent_mul.mp hL
      rw [rightHeckeOp_single, if_neg (not_not.mpr hR), map_add, map_smul,
        leftHeckeOp_single, if_pos hRL,
        leftHeckeOp_single, if_neg (not_not.mpr hL), map_add, map_smul,
        rightHeckeOp_single, if_pos hLR, rightHeckeOp_single, if_neg (not_not.mpr hR),
        heq, cs.simple_mul_simple_cancel_right]
      rw [← heq, cs.simple_mul_simple_cancel_left, smul_add]
  · -- L descent, not R descent
    have h1 := cs.isLeftDescent_iff.mp hL
    have h2 := cs.not_isRightDescent_iff.mp hR
    have hLR : ¬ cs.IsRightDescent (cs.simple i * w) j := by
      intro hc
      have h3 := cs.isRightDescent_iff.mp hc
      have h4 := cs.length_simple_mul (w * cs.simple j) i
      rw [← mul_assoc] at h4
      omega
    have hRL : cs.IsLeftDescent (w * cs.simple j) i := by
      have h3 := cs.not_isRightDescent_iff.mp hLR
      rw [cs.isLeftDescent_iff, ← mul_assoc]
      omega
    rw [rightHeckeOp_single, if_pos hR, leftHeckeOp_single, if_neg (not_not.mpr hRL),
      leftHeckeOp_single, if_neg (not_not.mpr hL), map_add, map_smul,
      rightHeckeOp_single, if_pos hLR, rightHeckeOp_single, if_pos hR, mul_assoc]
  · -- Not L descent, R descent
    have h1 := cs.not_isLeftDescent_iff.mp hL
    have h2 := cs.isRightDescent_iff.mp hR
    have hRL : ¬ cs.IsLeftDescent (w * cs.simple j) i := by
      intro hc
      have h3 := cs.isLeftDescent_iff.mp hc
      have h4 := cs.length_mul_simple (cs.simple i * w) j
      rw [mul_assoc] at h4
      omega
    have hLR : cs.IsRightDescent (cs.simple i * w) j := by
      have h3 := cs.not_isLeftDescent_iff.mp hRL
      rw [cs.isRightDescent_iff, mul_assoc]
      omega
    rw [rightHeckeOp_single, if_neg (not_not.mpr hR), map_add, map_smul,
      leftHeckeOp_single, if_pos hRL, leftHeckeOp_single, if_pos hL,
      rightHeckeOp_single, if_neg (not_not.mpr hLR), mul_assoc]
  · -- Neither L nor R descent
    by_cases hLR : cs.IsRightDescent (cs.simple i * w) j
    · have heq := left_right_exchange cs hL hR hLR
      have hsw : cs.simple i * w = w * cs.simple j := by
        calc cs.simple i * w = (cs.simple i * w * cs.simple j) * cs.simple j := by
              rw [cs.simple_mul_simple_cancel_right]
          _ = w * cs.simple j := by rw [heq]
      have hRL : cs.IsLeftDescent (w * cs.simple j) i := by
        rw [← hsw]; exact isLeftDescent_simple_mul_of_not cs hL
      rw [rightHeckeOp_single, if_pos hR, leftHeckeOp_single, if_neg (not_not.mpr hRL),
        leftHeckeOp_single, if_pos hL, rightHeckeOp_single, if_neg (not_not.mpr hLR),
        ← hsw, cs.simple_mul_simple_cancel_left, hsw, cs.simple_mul_simple_cancel_right]
    · have hRL : ¬ cs.IsLeftDescent (w * cs.simple j) i := by
        intro hc
        have heq := left_right_exchange' cs hL hR hc
        have h1 := cs.not_isLeftDescent_iff.mp hL
        have h2 : cs.length (cs.simple i * w * cs.simple j) < cs.length (cs.simple i * w) := by
          rw [heq]; omega
        exact hLR h2
      rw [rightHeckeOp_single, if_pos hR, leftHeckeOp_single, if_pos hRL,
        leftHeckeOp_single, if_pos hL, rightHeckeOp_single, if_pos hLR, mul_assoc]


private abbrev L := LaurentPolynomial ℤ
open LaurentPolynomial (T)
private noncomputable def delta : L := T 1 - T (-1)
section
variable {B W : Type} [Group W] [DecidableEq W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W)

private noncomputable def invRight (s : B) : Module.End L (HeckeMod W) :=
  rightHeckeOp cs s + delta • 1

private theorem rSq (s : B) :
    rightHeckeOp cs s * rightHeckeOp cs s = 1 - delta • rightHeckeOp cs s := by
  apply Finsupp.lhom_ext'
  intro w
  apply LinearMap.ext_ring
  simp only [LinearMap.coe_comp, Function.comp_apply, Module.End.mul_apply, Finsupp.lsingle_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
  have hd : ¬ cs.IsRightDescent w s ↔ cs.IsRightDescent (w * cs.simple s) s := by
    rw [cs.isRightDescent_iff_not_isRightDescent_mul (w := w * cs.simple s),
      cs.simple_mul_simple_cancel_right]
  have hv : vInvT - vT = -delta := by simp [vInvT, vT, delta, neg_sub]
  by_cases h : cs.IsRightDescent w s
  · have h' : ¬ cs.IsRightDescent (w * cs.simple s) s := fun hn => hd.mpr hn h
    rw [rightHeckeOp_single, if_neg (not_not.mpr h), map_add, map_smul,
      rightHeckeOp_single, if_pos h', cs.simple_mul_simple_cancel_right,
      rightHeckeOp_single, if_neg (not_not.mpr h), hv, neg_smul, sub_eq_add_neg]
  · have h' := hd.mp h
    rw [rightHeckeOp_single, if_pos h, rightHeckeOp_single, if_neg (not_not.mpr h'),
      cs.simple_mul_simple_cancel_right, hv, neg_smul, sub_eq_add_neg]

private theorem invRight_apply (s : B) (x : W) :
    invRight cs s (Finsupp.single x 1) =
      if cs.length x < cs.length (x * cs.simple s) then
        Finsupp.single (x * cs.simple s) 1 + delta • Finsupp.single x 1
      else Finsupp.single (x * cs.simple s) 1 := by
  rw [invRight, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, rightHeckeOp_single]
  have hv : vInvT - vT = -delta := by simp [vInvT, vT, delta, neg_sub]
  rcases cs.length_mul_simple x s with h | h
  · rw [if_pos (cs.not_isRightDescent_iff.mpr h), if_pos (by omega)]
  · rw [if_neg (not_not.mpr (cs.isRightDescent_iff.mpr h)), if_neg (by omega), hv, neg_smul]
    abel

private theorem right_mul_inv (s : B) : rightHeckeOp cs s * invRight cs s = 1 := by
  rw [invRight, mul_add, Algebra.mul_smul_comm, mul_one, rSq]
  exact sub_add_cancel (1 : Module.End L (HeckeMod W)) (delta • rightHeckeOp cs s)

private theorem inv_mul_right (s : B) : invRight cs s * rightHeckeOp cs s = 1 := by
  rw [invRight, add_mul, Algebra.smul_mul_assoc, one_mul, rSq]
  exact sub_add_cancel (1 : Module.End L (HeckeMod W)) (delta • rightHeckeOp cs s)

private noncomputable def rightWord (w : List B) : Module.End L (HeckeMod W) :=
  (w.reverse.map (rightHeckeOp cs)).prod

private noncomputable def invWord (w : List B) : Module.End L (HeckeMod W) :=
  (w.map (invRight cs)).prod

private theorem rightWord_nil : rightWord cs [] = 1 := rfl

private theorem rightWord_cons (i : B) (w : List B) :
    rightWord cs (i :: w) = rightWord cs w * rightHeckeOp cs i := by
  simp [rightWord, List.reverse_cons, List.map_append, List.prod_append]

private theorem rightWord_append_singleton (w : List B) (i : B) :
    rightWord cs (w ++ [i]) = rightHeckeOp cs i * rightWord cs w := by
  simp [rightWord, List.reverse_append]

private theorem invWord_cons (i : B) (w : List B) :
    invWord cs (i :: w) = invRight cs i * invWord cs w := rfl

private theorem invWord_cancel (w : List B) :
    invWord cs w * rightWord cs w = 1 ∧ rightWord cs w * invWord cs w = 1 := by
  induction w with
  | nil => simp [rightWord, invWord]
  | cons i w ih =>
    rw [invWord_cons, rightWord_cons]
    constructor
    · rw [mul_assoc, ← mul_assoc (invWord cs w), ih.1, one_mul, inv_mul_right]
    · rw [mul_assoc, ← mul_assoc (rightHeckeOp cs i), right_mul_inv, one_mul, ih.2]

private theorem rightWord_eval (w : List B) (hw : cs.IsReduced w) :
    rightWord cs w (Finsupp.single 1 1) = Finsupp.single (cs.wordProd w) 1 := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w i ih =>
    have hw' : cs.IsReduced (w.concat i) := by simpa only [List.concat_eq_append] using hw
    obtain ⟨hpre, hd⟩ := (reduced_concat_iff cs w i).mp hw'
    rw [rightWord_append_singleton, Module.End.mul_apply, ih hpre,
      rightHeckeOp_single, if_pos hd, cs.wordProd_append, cs.wordProd_singleton]

private theorem rightWord_comm (w : List B) (i : B) :
    leftHeckeOp cs i * rightWord cs w = rightWord cs w * leftHeckeOp cs i := by
  induction w with
  | nil => simp [rightWord_nil]
  | cons j w ih =>
    rw [rightWord_cons, ← mul_assoc, ih, mul_assoc, leftHeckeOp_comm_rightHeckeOp, ← mul_assoc]

private theorem commuted_eval_eq (f g : Module.End L (HeckeMod W))
    (hf : ∀ i, leftHeckeOp cs i * f = f * leftHeckeOp cs i)
    (hg : ∀ i, leftHeckeOp cs i * g = g * leftHeckeOp cs i)
    (h : f (Finsupp.single 1 1) = g (Finsupp.single 1 1)) : f = g := by
  have he (w : List B) (hw : cs.IsReduced w) :
      f (Finsupp.single (cs.wordProd w) 1) = g (Finsupp.single (cs.wordProd w) 1) := by
    induction w with
    | nil => exact h
    | cons i w ih =>
      obtain ⟨hpre, hd⟩ := (reduced_cons_iff cs i w).mp hw
      have he := leftHeckeOp_single cs i (cs.wordProd w)
      rw [if_pos hd] at he
      rw [cs.wordProd_cons, ← he]
      have hf' := congrArg (fun k : Module.End L (HeckeMod W) => k (Finsupp.single (cs.wordProd w) 1)) (hf i)
      have hg' := congrArg (fun k : Module.End L (HeckeMod W) => k (Finsupp.single (cs.wordProd w) 1)) (hg i)
      calc
        _ = leftHeckeOp cs i (f (Finsupp.single (cs.wordProd w) 1)) := hf'.symm
        _ = leftHeckeOp cs i (g (Finsupp.single (cs.wordProd w) 1)) := congrArg (leftHeckeOp cs i) (ih hpre)
        _ = _ := hg' 
  apply Finsupp.lhom_ext'
  intro w
  apply LinearMap.ext_ring
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply]
  obtain ⟨u, hu, rfl⟩ := cs.exists_isReduced w
  exact he u hu

private theorem invWord_coherence (u w : List B) (hu : cs.IsReduced u)
    (hw : cs.IsReduced w) (h : cs.wordProd u = cs.wordProd w) : invWord cs u = invWord cs w := by
  have he : rightWord cs u = rightWord cs w :=
    commuted_eval_eq cs _ _ (rightWord_comm cs u) (rightWord_comm cs w)
      (by rw [rightWord_eval cs u hu, rightWord_eval cs w hw, h])
  calc
    invWord cs u = invWord cs u * (rightWord cs u * invWord cs w) := by
      rw [he, (invWord_cancel cs w).2, mul_one]
    _ = invWord cs w := by rw [← mul_assoc, (invWord_cancel cs u).1, one_mul]

end

private theorem affine_subword_closure {r : ℕ} (A : CoxeterMatrix (Fin (r + 1)))
    (x y : A.Group) (hxy : y = x ∨ OMA.S_mo_497012.bruhatLE A y x)
    (w : List (Fin (r + 1))) (hr : A.toCoxeterSystem.IsReduced w)
    (he : A.toCoxeterSystem.wordProd w = y) (u : List (Fin (r + 1))) (hu : u.Sublist w) :
    OMA.S_mo_497012.bruhatLE A (A.toCoxeterSystem.wordProd u) x := by
  let c := A.toCoxeterSystem
  have h₁ : Relation.ReflTransGen (reflectionStep c) y x := by
    rcases hxy with rfl | ⟨a, b, hab, ha, hb, hap, hbp⟩
    · exact .refl
    · have h := subword_chain c ha hb hab
      change Relation.ReflTransGen (reflectionStep c) (A.toCoxeterSystem.wordProd a)
        (A.toCoxeterSystem.wordProd b) at h
      rwa [hap, hbp] at h
  obtain ⟨v, hsub, hvr, hvp⟩ := reduced_subword c u
  have h₂ : Relation.ReflTransGen (reflectionStep c) (c.wordProd u) y := by
    have h := subword_chain c hvr hr (hsub.trans hu)
    change Relation.ReflTransGen (reflectionStep c) (c.wordProd v)
      (A.toCoxeterSystem.wordProd w) at h
    rwa [he, hvp] at h
  obtain ⟨a, har, hax⟩ := c.exists_isReduced x
  obtain ⟨b, hbr, hbp, hab⟩ := chain_subword c (h₂.trans h₁) a har hax.symm
  exact ⟨b, a, hab, hbr, har, hbp, hax.symm⟩


end OMA.SphericalShared

open OMA.S_mo_497012
open LaurentPolynomial (T)

namespace OMA.R_mo_497012_R1_H3_R1_H1_R1_H2_R1

private abbrev L := LaurentPolynomial ℤ

section
variable {r : ℕ} (M : CoxeterMatrix (Fin (r + 1)))

private noncomputable abbrev len := M.toCoxeterSystem.length
private abbrev prod := M.toCoxeterSystem.wordProd

private noncomputable def e (x : M.Group) : M.Group →₀ L := Finsupp.single x 1

private noncomputable def delta : L := T 1 - T (-1)

open Classical in
private noncomputable def stepBasis (s : Fin (r + 1)) (y : M.Group) : M.Group →₀ L :=
  let z := y * M.simple s
  if IsDominant M z then
    if len M y < len M z then e M z + delta • e M y else e M z
  else (T 1 : L) • e M y

private noncomputable def step (s : Fin (r + 1)) : (M.Group →₀ L) →ₗ[L] (M.Group →₀ L) :=
  Finsupp.linearCombination L (stepBasis M s)

private theorem step_e (s : Fin (r + 1)) (y : M.Group) :
    step M s (e M y) = stepBasis M s y := by
  simp [step, e, Finsupp.linearCombination_single]

open Classical in
private noncomputable def sphericalBar (w : List (Fin (r + 1))) : M.Group →₀ L :=
  w.foldl (fun c s =>
    c.sum fun x p =>
      let xs := x * M.simple s
      let terms := if IsDominant M xs then
        inverseSimpleTerms x xs true (decide (len M x < len M xs))
      else [(x, 1, 1)]
      terms.foldl (fun acc (y, exponent, coeff) =>
        acc + Finsupp.single y (p * LaurentPolynomial.C coeff * T exponent)) 0)
    (Finsupp.single 1 1)

open Classical in
private noncomputable def stepTerms (c : M.Group →₀ L) (s : Fin (r + 1)) : M.Group →₀ L :=
  c.sum fun y p =>
    let z := y * M.simple s
    let terms := if IsDominant M z then
      inverseSimpleTerms y z true (decide (len M y < len M z))
    else [(y, 1, 1)]
    terms.foldl (fun acc (j, e, a) => acc + Finsupp.single j (p * LaurentPolynomial.C a * T e)) 0

private theorem step_eq (c : M.Group →₀ L) (s : Fin (r + 1)) :
    stepTerms M c s = step M s c := by
  classical
  rw [stepTerms, step, Finsupp.linearCombination_apply]
  apply Finset.sum_congr rfl
  intro y hy
  change _ = c y • stepBasis M s y
  by_cases hd : IsDominant M (y * M.simple s)
  · by_cases hl : len M y < len M (y * M.simple s)
    · simp only [hd, hl, if_true, decide_true, inverseSimpleTerms, List.foldl_cons, List.foldl_nil,
        zero_add, map_one, mul_one, LaurentPolynomial.T_zero, stepBasis, e, delta,
        smul_add, smul_neg, Finsupp.smul_single, smul_eq_mul, map_neg,
        sub_eq_add_neg, add_assoc]
      rw [← Finsupp.single_add]
      congr 2
      ring
    · simp [hd, hl, inverseSimpleTerms, stepBasis, e, Finsupp.smul_single, smul_eq_mul]
      simp only [← Finsupp.single_mul, mul_one]
  · simp [hd, stepBasis, e, Finsupp.smul_single, smul_eq_mul]
    simp only [← Finsupp.single_mul, mul_one]

private theorem bar_append (w : List (Fin (r + 1))) (s : Fin (r + 1)) :
    sphericalBar M (w ++ [s]) = step M s (sphericalBar M w) := by
  classical
  rw [← step_eq]
  change (w ++ [s]).foldl (stepTerms M) (e M 1) =
    stepTerms M (w.foldl (stepTerms M) (e M 1)) s
  simp

private noncomputable def barColumn (x : M.Group) : M.Group →₀ L :=
  sphericalBar M (Classical.choose (M.toCoxeterSystem.exists_isReduced x))

private theorem barColumn_one : barColumn M 1 = e M 1 := by
  have hw := Classical.choose_spec (M.toCoxeterSystem.exists_isReduced (1 : M.Group))
  have hlen := hw.1.eq
  rw [← hw.2, M.toCoxeterSystem.length_one] at hlen
  unfold barColumn
  rw [List.eq_nil_of_length_eq_zero hlen.symm]
  rfl

private theorem prod_append (w : List (Fin (r + 1))) (s : Fin (r + 1)) :
    prod M (w ++ [s]) = prod M w * M.simple s := by
  simp [prod, M.toCoxeterSystem.wordProd_append, M.toCoxeterSystem.wordProd_singleton]

private theorem right_twice (x : M.Group) (s : Fin (r + 1)) :
    x * M.simple s * M.simple s = x := by
  exact M.toCoxeterSystem.simple_mul_simple_cancel_right (w := x) s

private theorem dom_one : IsDominant M 1 := by
  intro s hs
  have h : len M (M.simple s) = 1 := M.toCoxeterSystem.length_simple s
  simpa only [mul_one, M.toCoxeterSystem.length_one, len] using (by rw [h]; exact Nat.zero_lt_one : 0 < len M (M.simple s))

private theorem reduced_prefix {w : List (Fin (r + 1))} {s : Fin (r + 1)}
    (hw : M.toCoxeterSystem.IsReduced (w ++ [s])) :
    M.toCoxeterSystem.IsReduced w ∧ len M (prod M w) + 1 = len M (prod M (w ++ [s])) := by
  have h := hw.take w.length
  have hpre : (w ++ [s]).take w.length = w := by simp
  rw [hpre] at h
  refine ⟨h, ?_⟩
  change len M (M.toCoxeterSystem.wordProd w) + 1 =
    len M (M.toCoxeterSystem.wordProd (w ++ [s]))
  simp only [len, h.eq, hw.eq, List.length_append, List.length_singleton]

private theorem dominant_prefix {w : List (Fin (r + 1))} {s : Fin (r + 1)}
    (hw : M.toCoxeterSystem.IsReduced (w ++ [s]))
    (hd : IsDominant M (prod M (w ++ [s]))) : IsDominant M (prod M w) := by
  intro i hi
  have h := hd i hi
  have hp := (reduced_prefix M hw).2
  rw [prod_append, ← mul_assoc] at h
  have hle := M.toCoxeterSystem.length_mul_le (M.simple i * prod M w) (M.simple s)
  have hs : len M (M.simple s) = 1 := M.toCoxeterSystem.length_simple s
  simp only [len] at hs
  rw [hs] at hle
  rw [prod_append] at hp
  simp only [len] at hp
  omega

private theorem step_hit {s : Fin (r + 1)} {c : M.Group →₀ L} {z : M.Group}
    (hz : step M s c z ≠ 0) :
    ∃ y, c y ≠ 0 ∧ (z = y ∨ z = y * M.simple s ∧ IsDominant M z) := by
  classical
  by_contra h
  apply hz
  simp only [step, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro y hy
  have hn := fun hrel => h ⟨y, Finsupp.mem_support_iff.mp hy, hrel⟩
  have hne : z ≠ y := fun he => hn (Or.inl he)
  by_cases hd : IsDominant M (y * M.simple s)
  · have hnr : z ≠ y * M.simple s := fun he => hn (Or.inr ⟨he, he.symm ▸ hd⟩)
    by_cases hl : len M y < len M (y * M.simple s) <;>
      simp [stepBasis, hd, hl, e, Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne hnr]
  · simp [stepBasis, hd, e, Finsupp.single_eq_of_ne hne]

private theorem bar_hit (w : List (Fin (r + 1))) {z : M.Group}
    (hz : sphericalBar M w z ≠ 0) :
    IsDominant M z ∧ ∃ u, u.Sublist w ∧ prod M u = z := by
  induction w using List.reverseRecOn generalizing z with
  | nil =>
    have he : z = 1 := by
      by_contra h
      exact hz (Finsupp.single_eq_of_ne h)
    subst z
    exact ⟨dom_one M, [], List.Sublist.refl _, rfl⟩
  | append_singleton w s ih =>
    rw [bar_append] at hz
    obtain ⟨y, hy, he | ⟨he, hd⟩⟩ := step_hit M hz
    · subst z
      obtain ⟨hd, u, hu, he⟩ := ih hy
      exact ⟨hd, u, hu.trans (List.sublist_append_left _ _), he⟩
    · obtain ⟨_, u, hu, hprod⟩ := ih hy
      exact ⟨hd, u ++ [s], hu.append (List.Sublist.refl _), by rw [prod_append, hprod, he]⟩

private theorem bar_top (w : List (Fin (r + 1))) {z : M.Group}
    (hz : sphericalBar M w z ≠ 0) :
    len M z ≤ w.length ∧ (len M z = w.length → z = prod M w) := by
  obtain ⟨_, u, hu, he⟩ := bar_hit M w hz
  have hlen : len M z ≤ u.length := he ▸ M.toCoxeterSystem.length_wordProd_le u
  refine ⟨hlen.trans hu.length_le, fun hl => ?_⟩
  have heq : u = w := hu.length_eq.mp (by have := hu.length_le; omega)
  simpa [heq] using he.symm

private theorem bar_diag (w : List (Fin (r + 1))) (hw : M.toCoxeterSystem.IsReduced w)
    (hd : IsDominant M (prod M w)) : sphericalBar M w (prod M w) = 1 := by
  classical
  induction w using List.reverseRecOn with
  | nil => simp [sphericalBar, prod]
  | append_singleton w s ih =>
    obtain ⟨hr, hl⟩ := reduced_prefix M hw
    have hwd := dominant_prefix M hw hd
    rw [bar_append, prod_append]
    let y := prod M w
    let z := y * M.simple s
    change step M s (sphericalBar M w) z = 1
    have hy : sphericalBar M w y = 1 := ih hr hwd
    have hdz : IsDominant M z := by simpa [z, y, prod_append] using hd
    have hincr : len M y < len M z := by
      rw [prod_append] at hl
      exact hl ▸ Nat.lt_succ_self _
    have hzy : z ≠ y := fun he => (lt_irrefl (len M y)) (he ▸ hincr)
    simp only [step, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single_of_mem y (Finsupp.mem_support_iff.mpr (by rw [hy]; exact one_ne_zero))]
    · simp [hy, stepBasis, hdz, hincr, e, z, hzy]
    · intro j hj hne
      have hzj : z ≠ j := by
        intro he
        have hb := (bar_top M w (Finsupp.mem_support_iff.mp hj)).1
        have hylen := hr.eq
        change len M y = w.length at hylen
        rw [← he] at hb
        omega
      have hzr : z ≠ j * M.simple s := by
        intro he
        apply hne
        have hr' := congrArg (· * M.simple s) he
        change y * M.simple s * M.simple s = j * M.simple s * M.simple s at hr'
        simpa only [right_twice] using hr'.symm
      by_cases hjd : IsDominant M (j * M.simple s)
      · by_cases hjl : len M j < len M (j * M.simple s) <;>
          simp [stepBasis, hjd, hjl, e, Finsupp.single_eq_of_ne hzj, Finsupp.single_eq_of_ne hzr]
      · simp [stepBasis, hjd, e, Finsupp.single_eq_of_ne hzj]

end

section
variable {r : ℕ} (M : CoxeterMatrix (Fin (r + 1)))

private noncomputable def barMap : (M.Group →₀ L) →+ (M.Group →₀ L) where
  toFun c := c.sum fun y p => LaurentPolynomial.invert p • barColumn M y
  map_zero' := Finsupp.sum_zero_index
  map_add' c d := by
    apply Finsupp.sum_add_index'
    · intro y
      simp
    · intro y p q
      simp [add_smul]

private theorem bar_e (y : M.Group) : barMap M (e M y) = barColumn M y := by
  classical
  simp [barMap, e, Finsupp.sum_single_index]

private theorem bar_smul (p : L) (c : M.Group →₀ L) :
    barMap M (p • c) = LaurentPolynomial.invert p • barMap M c := by
  change (p • c).sum (fun y a => LaurentPolynomial.invert a • barColumn M y) =
    LaurentPolynomial.invert p • c.sum (fun y a => LaurentPolynomial.invert a • barColumn M y)
  rw [Finsupp.sum_smul_index (fun y => by simp)]
  simp only [Finsupp.sum, map_mul, mul_smul, Finset.smul_sum]

private theorem bar_eval (c : M.Group →₀ L) (z : M.Group) :
    barMap M c z = ∑ y ∈ c.support, LaurentPolynomial.invert (c y) * barColumn M y z := by
  simp only [barMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.sum,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]

private theorem inv_delta : LaurentPolynomial.invert delta = -delta := by
  simp [delta, neg_sub]

private theorem step_wall_cancel (c : M.Group →₀ L) :
    (T 1 : L) • c - delta • c = (T (-1) : L) • c := by
  rw [delta, sub_smul, sub_sub_cancel]

private def Ascending : Prop :=
  ∀ y : M.Group, ∀ s : Fin (r + 1), IsDominant M y → IsDominant M (y * M.simple s) →
    len M y < len M (y * M.simple s) →
    barColumn M (y * M.simple s) = step M s (barColumn M y)

private def Wall : Prop :=
  ∀ y : M.Group, ∀ s : Fin (r + 1), IsDominant M y → ¬ IsDominant M (y * M.simple s) →
    step M s (barColumn M y) = (T 1 : L) • barColumn M y

private theorem step_square_basis (s : Fin (r + 1)) (y : M.Group) (hy : IsDominant M y) :
    step M s (step M s (e M y)) - delta • step M s (e M y) = e M y := by
  classical
  let z := y * M.simple s
  have hright : z * M.simple s = y := right_twice M y s
  by_cases hz : IsDominant M z
  · by_cases hl : len M y < len M z
    · have hrev : ¬ len M z < len M y := not_lt.mpr hl.le
      have h1 : step M s (e M y) = e M z + delta • e M y := by
        rw [step_e]
        exact (if_pos hz).trans (if_pos hl)
      have h2 : step M s (e M z) = e M y := by
        rw [step_e]
        simp [stepBasis, hright, hy, hrev]
      conv_lhs => rw [show step M s (step M s (e M y)) =
          step M s (e M z + delta • e M y) from congrArg (step M s) h1]
      rw [map_add, LinearMap.map_smul, h2, add_sub_cancel_right]
    · have hrev : len M z < len M y :=
        lt_of_le_of_ne (Nat.le_of_not_gt hl) (M.toCoxeterSystem.length_mul_simple_ne y s)
      have h1 : step M s (e M y) = e M z := by
        rw [step_e]
        exact if_pos hz |>.trans (if_neg hl)
      have h2 : step M s (e M z) = e M y + delta • e M z := by
        rw [step_e]
        simp [stepBasis, hright, hy, hrev]
      rw [h1, h2, add_sub_cancel_right]
  · have h1 : step M s (e M y) = (T 1 : L) • e M y := by
      rw [step_e]
      exact if_neg hz
    calc
      _ = (T 1 : L) • ((T 1 : L) • e M y) - delta • ((T 1 : L) • e M y) := by
        simp only [h1, LinearMap.map_smul]
      _ = (T (-1) : L) • ((T 1 : L) • e M y) := step_wall_cancel M _
      _ = e M y := by rw [smul_smul, ← LaurentPolynomial.T_add]; simp

private theorem step_square (s : Fin (r + 1)) (c : M.Group →₀ L)
    (hc : ∀ y, c y ≠ 0 → IsDominant M y) :
    step M s (step M s c) - delta • step M s c = c := by
  classical
  let F : Module.End L (M.Group →₀ L) :=
    (step M s).comp (step M s) - delta • step M s
  change F c = c
  have heq : ∑ y ∈ c.support, c y • e M y = c := by
    simp only [e, Finsupp.smul_single_one]
    exact Finsupp.sum_single c
  conv_lhs => rw [← heq]
  rw [map_sum]
  conv_rhs => rw [← heq]
  apply Finset.sum_congr rfl
  intro y hy
  rw [LinearMap.map_smul]
  exact congrArg (c y • ·) (step_square_basis M s y (hc y (Finsupp.mem_support_iff.mp hy)))

private theorem bar_step_basis (ha : Ascending M) (hw : Wall M) (s : Fin (r + 1))
    (y : M.Group) (hy : IsDominant M y) :
    barMap M (step M s (e M y)) = step M s (barMap M (e M y)) - delta • barMap M (e M y) := by
  classical
  let z := y * M.simple s
  have hright : z * M.simple s = y := right_twice M y s
  by_cases hz : IsDominant M z
  · by_cases hl : len M y < len M z
    · have h1 : step M s (e M y) = e M z + delta • e M y := by
        rw [step_e]
        exact (if_pos hz).trans (if_pos hl)
      rw [h1, map_add, bar_smul, inv_delta, bar_e, bar_e, ha y s hy hz hl, neg_smul, sub_eq_add_neg]
    · have hrev : len M z < len M y :=
        lt_of_le_of_ne (Nat.le_of_not_gt hl) (M.toCoxeterSystem.length_mul_simple_ne y s)
      have h1 : step M s (e M y) = e M z := by
        rw [step_e]
        exact if_pos hz |>.trans (if_neg hl)
      have h2 := ha z s hz (hright.symm ▸ hy) (hright.symm ▸ hrev)
      rw [hright] at h2
      rw [h1, bar_e, bar_e, h2]
      symm
      apply step_square
      intro v hv
      exact (bar_hit M _ hv).1
  · have h1 : step M s (e M y) = (T 1 : L) • e M y := by
      rw [step_e]
      exact if_neg hz
    rw [h1, bar_smul, bar_e, hw y s hy hz, step_wall_cancel, LaurentPolynomial.invert_T]

private theorem bar_step (ha : Ascending M) (hw : Wall M) (s : Fin (r + 1))
    (c : M.Group →₀ L) (hc : ∀ y, c y ≠ 0 → IsDominant M y) :
    barMap M (step M s c) = step M s (barMap M c) - delta • barMap M c := by
  classical
  have heq : ∑ y ∈ c.support, c y • e M y = c := by
    simp only [e, Finsupp.smul_single_one]
    exact Finsupp.sum_single c
  conv_lhs => rw [← heq]
  conv_rhs => rw [← heq]
  simp only [map_sum, LinearMap.map_smul, bar_smul, Finset.smul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro y hy
  rw [bar_step_basis M ha hw s y (hc y (Finsupp.mem_support_iff.mp hy)), smul_sub]
  congr 1
  exact smul_comm _ _ _

private theorem involutive_e (ha : Ascending M) (hw : Wall M) (x : M.Group)
    (hx : IsDominant M x) : barMap M (barMap M (e M x)) = e M x := by
  have aux (w : List (Fin (r + 1))) (hr : M.toCoxeterSystem.IsReduced w)
      (hd : IsDominant M (prod M w)) :
      barMap M (barMap M (e M (prod M w))) = e M (prod M w) := by
    classical
    induction w using List.reverseRecOn with
    | nil =>
      change barMap M (barMap M (e M 1)) = e M 1
      rw [bar_e, barColumn_one, bar_e, barColumn_one]
    | append_singleton w s ih =>
      have hpre := dominant_prefix M hr hd
      obtain ⟨hre, hlen⟩ := reduced_prefix M hr
      rw [prod_append] at hd hlen ⊢
      have hlt : len M (prod M w) < len M (prod M w * M.simple s) := by omega
      have hih := ih hre hpre
      rw [bar_e, ha _ s hpre hd hlt,
        bar_step M ha hw s (barColumn M (prod M w)) (fun y hy => (bar_hit M _ hy).1), ← bar_e, hih,
        step_e]
      simp [stepBasis, hd, hlt]
  obtain ⟨w, hr, rfl⟩ := M.toCoxeterSystem.exists_isReduced x
  exact aux w hr hx

private theorem involutive_bar (ha : Ascending M) (hw : Wall M)
    (c : M.Group →₀ L) (hc : ∀ y, c y ≠ 0 → IsDominant M y) :
    barMap M (barMap M c) = c := by
  classical
  have heq : ∑ y ∈ c.support, c y • e M y = c := by
    simp only [e, Finsupp.smul_single_one]
    exact Finsupp.sum_single c
  conv_lhs => rw [← heq]
  conv_rhs => rw [← heq]
  simp only [map_sum, bar_smul]
  apply Finset.sum_congr rfl
  intro y hy
  rw [involutive_e M ha hw y (hc y (Finsupp.mem_support_iff.mp hy)), LaurentPolynomial.involutive_invert]

end
section
variable {r : ℕ} (M : CoxeterMatrix (Fin (r + 1)))

private def WordCoherence : Prop :=
  ∀ u w : List (Fin (r + 1)), M.toCoxeterSystem.IsReduced u →
    M.toCoxeterSystem.IsReduced w → prod M u = prod M w → sphericalBar M u = sphericalBar M w

private def WallReflection : Prop :=
  ∀ y : M.Group, ∀ s : Fin (r + 1), IsDominant M y → ¬ IsDominant M (y * M.simple s) →
    len M y < len M (y * M.simple s) ∧
      ∃ i : Fin (r + 1), i.val ≠ 0 ∧ y * M.simple s = M.simple i * y

private theorem reduced_append (w : List (Fin (r + 1))) (s : Fin (r + 1))
    (hr : M.toCoxeterSystem.IsReduced w) (ha : len M (prod M w) < len M (prod M w * M.simple s)) :
    M.toCoxeterSystem.IsReduced (w ++ [s]) := by
  rcases M.toCoxeterSystem.length_mul_simple (prod M w) s with hl | hl
  · have hw : len M (prod M w) = w.length := hr.eq
    have ht : len M (prod M (w ++ [s])) = (w ++ [s]).length := by
      rw [prod_append]
      change len M (prod M w * M.simple s) = _
      rw [List.length_append, List.length_singleton, ← hw]
      exact hl
    exact ht
  · exfalso
    have h : len M (prod M w * M.simple s) + 1 = len M (prod M w) := hl
    omega

private theorem barColumn_eq (h : WordCoherence M) (w : List (Fin (r + 1)))
    (hr : M.toCoxeterSystem.IsReduced w) (x : M.Group) (hp : prod M w = x) :
    barColumn M x = sphericalBar M w := by
  have hw := Classical.choose_spec (M.toCoxeterSystem.exists_isReduced x)
  exact h _ _ hw.1 hr (hw.2.symm.trans hp.symm)

private theorem coherence_ascending (h : WordCoherence M) : Ascending M := by
  intro y s _ _ ha
  have hw := Classical.choose_spec (M.toCoxeterSystem.exists_isReduced y)
  let w := Classical.choose (M.toCoxeterSystem.exists_isReduced y)
  have hp : prod M w = y := hw.2.symm
  have hlen : len M (prod M w) < len M (prod M w * M.simple s) := by simpa only [hp] using ha
  have hr := reduced_append M w s hw.1 hlen
  have hpz : prod M (w ++ [s]) = y * M.simple s := by rw [prod_append, hp]
  rw [barColumn_eq M h (w ++ [s]) hr (y * M.simple s) hpz, bar_append] <;> rfl

private theorem prefix_wall (i : Fin (r + 1)) (hi : i.val ≠ 0) (w : List (Fin (r + 1))) :
    sphericalBar M (i :: w) = (T 1 : L) • sphericalBar M w := by
  classical
  have hwall : ¬ IsDominant M (M.simple i) := by
    intro h
    have hi' := h i hi
    change len M (M.simple i) < len M (M.simple i * M.simple i) at hi'
    have he : M.simple i * M.simple i = 1 := M.toCoxeterSystem.simple_mul_simple_self i
    rw [he] at hi'
    rw [show len M (1 : M.Group) = 0 from M.toCoxeterSystem.length_one] at hi'
    exact (Nat.not_lt_zero _ hi')
  induction w using List.reverseRecOn with
  | nil =>
    have he : sphericalBar M [i] = step M i (e M 1) := bar_append M [] i
    rw [he, step_e]
    simp [stepBasis, hwall, sphericalBar, e]
  | append_singleton w s ih =>
    change sphericalBar M ((i :: w) ++ [s]) = _
    rw [bar_append, bar_append, ih, LinearMap.map_smul]

private theorem coherence_wall (h : WordCoherence M) (hw : WallReflection M) : Wall M := by
  intro y s hy hys
  obtain ⟨ha, i, hi, him⟩ := hw y s hy hys
  let w := Classical.choose (M.toCoxeterSystem.exists_isReduced y)
  have ⟨hr, hp⟩ := Classical.choose_spec (M.toCoxeterSystem.exists_isReduced y)
  have hp' : prod M w = y := hp.symm
  have hlen : len M (prod M w) < len M (prod M w * M.simple s) := by simpa only [hp'] using ha
  have hr' := reduced_append M w s hr hlen
  have hc : prod M (i :: w) = prod M (w ++ [s]) := by
    change M.toCoxeterSystem.wordProd (i :: w) = _
    rw [M.toCoxeterSystem.wordProd_cons, prod_append]
    change M.simple i * prod M w = prod M w * M.simple s
    rw [hp', him]
  have hrc : M.toCoxeterSystem.IsReduced (i :: w) := by
    have hl : len M (prod M (w ++ [s])) = (w ++ [s]).length := hr'.eq
    change len M (prod M (i :: w)) = (i :: w).length
    rw [hc, hl]
    simp [Nat.add_comm]
  change step M s (sphericalBar M w) = (T 1 : L) • sphericalBar M w
  rw [← bar_append, ← h (i :: w) (w ++ [s]) hrc hr' hc, prefix_wall M i hi w]

end

private def posPart (p : L) : L :=
  AddMonoidAlgebra.ofCoeff (p.coeff.filter fun n => 0 < n)

private theorem pos_zero : posPart 0 = 0 := by simp [posPart, Finsupp.filter_zero]

private theorem pos_add (p q : L) : posPart (p + q) = posPart p + posPart q := by
  simp only [posPart, AddMonoidAlgebra.coeff_add, Finsupp.filter_add,
    AddMonoidAlgebra.ofCoeff_add]

private theorem positive_part (f : L) :
    ∃ p : Polynomial ℤ, posPart f = LaurentPolynomial.T 1 * p.toLaurent := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨p, hp⟩ := hf
    obtain ⟨q, hq⟩ := hg
    exact ⟨p + q, by rw [pos_add, hp, hq, map_add, mul_add]⟩
  | C_mul_T n a =>
    by_cases hn : 0 < n
    · let m := (n - 1).toNat
      have hm : (m : ℤ) + 1 = n := by dsimp [m]; omega
      refine ⟨Polynomial.monomial m a, ?_⟩
      have hs : posPart (LaurentPolynomial.C a * LaurentPolynomial.T n) =
          LaurentPolynomial.C a * LaurentPolynomial.T n := by
        rw [← LaurentPolynomial.single_eq_C_mul_T]
        simp only [posPart, AddMonoidAlgebra.coeff_single, Finsupp.filter_single_of_pos _ hn]
        rfl
      rw [hs, Polynomial.toLaurent_C_mul_T, ← hm, add_comm (m : ℤ) 1,
        LaurentPolynomial.T_add]
      ring
    · refine ⟨0, ?_⟩
      rw [← LaurentPolynomial.single_eq_C_mul_T]
      simp only [posPart, AddMonoidAlgebra.coeff_single, Finsupp.filter_single_of_neg _ hn,
        AddMonoidAlgebra.ofCoeff_zero, map_zero, mul_zero]

private theorem pos_sub_invert (p : L) (hp : LaurentPolynomial.invert p = -p) :
    posPart p - LaurentPolynomial.invert (posPart p) = p := by
  ext n
  have ha (i : ℤ) : p.coeff (-i) = - p.coeff i := by
    simpa using congrArg (fun q : L => q.coeff i) hp
  change (posPart p - LaurentPolynomial.invert (posPart p)).coeff n = p.coeff n
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, LaurentPolynomial.invert_apply,
    posPart, Finsupp.filter_apply]
  by_cases hn : 0 < n
  · rw [if_pos hn, if_neg (show ¬ 0 < -n by omega), sub_zero]
  · by_cases hm : 0 < -n
    · rw [if_neg hn, if_pos hm, ha n, sub_neg_eq_add, zero_add]
    · have hzero : n = 0 := by omega
      have hh := ha 0
      simp only [neg_zero] at hh
      have hp0 : p.coeff 0 = 0 := by omega
      simp [hzero, hp0]

private def SubwordClosure {r : ℕ} (M : CoxeterMatrix (Fin (r + 1))) : Prop :=
  ∀ (x y : M.Group), (y = x ∨ bruhatLE M y x) →
    ∀ (w : List (Fin (r + 1))), M.toCoxeterSystem.IsReduced w → prod M w = y →
      ∀ u, u.Sublist w → bruhatLE M (prod M u) x

private theorem column_triangular {r : ℕ} (M : CoxeterMatrix (Fin (r + 1)))
    (closure : SubwordClosure M) (x y : M.Group)
    (hy : IsDominant M y ∧ (y = x ∨ bruhatLE M y x)) :
    barColumn M y y = 1 ∧ ∀ z, barColumn M y z ≠ 0 →
      (IsDominant M z ∧ (z = x ∨ bruhatLE M z x)) ∧
        (z = y ∨ len M z < len M y) := by
  let w := Classical.choose (M.toCoxeterSystem.exists_isReduced y)
  have ⟨hr, he⟩ := Classical.choose_spec (M.toCoxeterSystem.exists_isReduced y)
  have hp : y = prod M w := he
  have hd : IsDominant M (prod M w) := hp ▸ hy.1
  refine ⟨?_, ?_⟩
  · change sphericalBar M w y = 1
    rw [hp]
    exact bar_diag M w hr hd
  · intro z hz
    obtain ⟨hdom, u, hu, huz⟩ := bar_hit M w hz
    refine ⟨⟨hdom, Or.inr ?_⟩, ?_⟩
    · exact huz ▸ closure x y hy.2 w hr hp.symm u hu
    · obtain ⟨hle, htop⟩ := bar_top M w hz
      have hl : len M y = w.length := hp.symm ▸ hr.eq
      by_cases hzlen : len M z = w.length
      · exact Or.inl ((htop hzlen).trans hp.symm)
      · exact Or.inr (hl ▸ lt_of_le_of_ne hle hzlen)

open Classical in
private def Spherical {r : ℕ} (M : CoxeterMatrix (Fin (r + 1))) (x : M.Group)
    (c : M.Group →₀ L) : Prop :=
  c x = 1 ∧
  (∀ y, y ≠ x → if IsDominant M y ∧ bruhatLE M y x then
    ∃ p : Polynomial ℤ, c y = T 1 * p.toLaurent
    else c y = 0) ∧
  c = barMap M c

private theorem bar_normalization {r : ℕ} (M : CoxeterMatrix (Fin (r + 1)))
    (x : M.Group) (hx : IsDominant M x)
    (tri : ∀ y, IsDominant M y ∧ (y = x ∨ bruhatLE M y x) →
      let B := barColumn M y
      B y = 1 ∧ ∀ z, B z ≠ 0 →
        (IsDominant M z ∧ (z = x ∨ bruhatLE M z x)) ∧
          (z = y ∨ M.toCoxeterSystem.length z < M.toCoxeterSystem.length y))
    (invol : ∀ c : M.Group →₀ L, (∀ y, c y ≠ 0 → IsDominant M y) →
      barMap M (barMap M c) = c) :
    ∃ c : M.Group →₀ L, Spherical M x c := by
  classical
  let len := M.toCoxeterSystem.length
  let good := fun y : M.Group => IsDominant M y ∧ (y = x ∨ bruhatLE M y x)
  have hbar (c : M.Group →₀ L) (hc : ∀ y, c y ≠ 0 → good y) (z : M.Group)
      (hz : ¬ good z) : (barMap M c) z = 0 := by
    rw [bar_eval]
    apply Finset.sum_eq_zero
    intro y hy
    have hb := (tri y (hc y (Finsupp.mem_support_iff.mp hy))).2 z
    have hbz : barColumn M y z = 0 :=
      not_not.mp (fun h => hz (hb h).1)
    rw [hbz, mul_zero]
  have htop (c : M.Group →₀ L) (hc : ∀ y, c y ≠ 0 → good y) (z : M.Group)
      (hz : ∀ y, c y ≠ 0 → len y ≤ len z) :
      (barMap M c) z = LaurentPolynomial.invert (c z) := by
    rw [bar_eval]
    have hoff (y : M.Group) (hy : y ∈ c.support) (hyn : y ≠ z) :
        LaurentPolynomial.invert (c y) *
          barColumn M y z = 0 := by
      have hcy := Finsupp.mem_support_iff.mp hy
      have ht := (tri y (hc y hcy)).2 z
      have hbz : barColumn M y z = 0 := by
        by_contra hn
        rcases (ht hn).2 with he | hl
        · exact hyn he.symm
        · exact (not_lt_of_ge (hz y hcy)) hl
      rw [hbz, mul_zero]
    by_cases hcz : c z = 0
    · rw [hcz, map_zero]
      exact Finset.sum_eq_zero (fun y hy =>
        hoff y hy (fun h => Finsupp.mem_support_iff.mp hy (h ▸ hcz)))
    · rw [Finset.sum_eq_single_of_mem z (Finsupp.mem_support_iff.mpr hcz)]
      · rw [(tri z (hc z hcz)).1, mul_one]
      · exact hoff
  have fix (n : ℕ) (c : M.Group →₀ L) (hn : n ≤ len x) (hcx : c x = 1)
      (hc : ∀ y, c y ≠ 0 → good y)
      (hpos : ∀ y, y ≠ x → ∃ p : Polynomial ℤ, c y = LaurentPolynomial.T 1 * p.toLaurent)
      (herr : ∀ y, (barMap M c - c) y ≠ 0 → len y < n) :
      ∃ f : M.Group →₀ L, Spherical M x f := by
    induction n generalizing c with
    | zero =>
      refine ⟨c, hcx, ?_, ?_⟩
      · intro y hy
        split
        · exact hpos y hy
        · rename_i hnot
          by_contra hcy
          obtain ⟨hdom, he | hb⟩ := hc y hcy
          · exact hy he
          · exact hnot ⟨hdom, hb⟩
      · change c = barMap M c
        symm
        apply sub_eq_zero.mp
        apply Finsupp.ext
        intro y
        change (barMap M c - c) y = 0
        by_contra hh
        exact Nat.not_lt_zero _ (herr y hh)
    | succ n ih =>
      let err := barMap M c - c
      have herrGood (y : M.Group) (hy : err y ≠ 0) : good y := by
        by_contra hnot
        have hcz : c y = 0 := not_not.mp (fun h => hnot (hc y h))
        exact hy (by simp [err, hbar c hc y hnot, hcz])
      have herrInv : barMap M err = -err := by
        rw [show err = barMap M c - c from rfl, map_sub,
          invol c (fun y hy => (hc y hy).1), neg_sub]
      let q := (err.filter fun y => len y = n).mapRange posPart pos_zero
      have heval (y : M.Group) : q y = if len y = n then posPart (err y) else 0 := by
        by_cases h : len y = n <;> simp [q, Finsupp.mapRange_apply, h, pos_zero]
      have hq (y : M.Group) (hy : q y ≠ 0) : good y ∧ len y = n := by
        by_cases h : len y = n
        · refine ⟨herrGood y ?_, h⟩
          intro he
          exact hy (by simp [heval, h, he, pos_zero])
        · exact (hy (by simp [heval, h])).elim
      apply ih (c + q) (Nat.le_of_succ_le hn)
      · have hqx : q x = 0 := by
          rw [heval, if_neg]
          omega
        simp [hcx, hqx]
      · intro y hy
        by_contra hnot
        have hcz : c y = 0 := not_not.mp (fun h => hnot (hc y h))
        have hqz : q y = 0 := not_not.mp (fun h => hnot (hq y h).1)
        exact hy (by simp [hcz, hqz])
      · intro y hy
        obtain ⟨p, hp⟩ := hpos y hy
        by_cases he : len y = n
        · obtain ⟨t, ht⟩ := positive_part (err y)
          exact ⟨p + t, by simp [heval, hp, he, ht, map_add, mul_add]⟩
        · exact ⟨p, by simp [heval, hp, he]⟩
      · intro y hy
        by_contra hnot
        have hny : n ≤ len y := Nat.le_of_not_gt hnot
        have hbq := htop q (fun z hz => (hq z hz).1) y
          (fun z hz => (hq z hz).2.le.trans hny)
        have hcanc : err y + LaurentPolynomial.invert (q y) - q y = 0 := by
          by_cases he : len y = n
          · have hbe := htop err herrGood y (fun z hz => by
              have := herr z hz
              omega)
            have hanti : LaurentPolynomial.invert (err y) = -err y := by
              rw [← hbe, herrInv, Finsupp.neg_apply]
            rw [heval, if_pos he]
            have hh := pos_sub_invert (err y) hanti
            calc
              _ = (posPart (err y) - LaurentPolynomial.invert (posPart (err y))) +
                    LaurentPolynomial.invert (posPart (err y)) - posPart (err y) :=
                congrArg (fun a : L => a + LaurentPolynomial.invert (posPart (err y)) -
                  posPart (err y)) hh.symm
              _ = 0 := by abel
          · have hey : err y = 0 := by
              by_contra h
              have := herr y h
              omega
            simp [heval, he, hey]
        apply hy
        rw [map_add, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.add_apply, hbq]
        change (barMap M c) y + LaurentPolynomial.invert (q y) - (c y + q y) = 0
        have hh : err y = (barMap M c) y - c y := rfl
        rw [hh] at hcanc
        convert hcanc using 1 <;> abel
  let e : M.Group →₀ L := Finsupp.single x 1
  have hxe : good x := ⟨hx, Or.inl rfl⟩
  have hebar : barMap M e =
      barColumn M x := by
    exact bar_e M x
  refine fix (len x) e le_rfl (Finsupp.single_eq_same) ?_ ?_ ?_
  · intro y hy
    have he : y = x := by
      by_contra hn
      exact hy (Finsupp.single_eq_of_ne hn)
    exact he.symm ▸ hxe
  · intro y hy
    exact ⟨0, by simp [e, Finsupp.single_eq_of_ne hy]⟩
  · intro y hy
    have hb := tri x hxe
    have hne : y ≠ x := by
      intro he
      subst y
      exact hy (by simp [hebar, e, hb.1])
    have hby : barColumn M x y ≠ 0 := by
      simpa [hebar, e, Finsupp.single_eq_of_ne hne] using hy
    exact ((hb.2 y hby).2).resolve_left hne

open scoped Classical

section
variable {r : ℕ} (M : CoxeterMatrix (Fin (r + 1)))

open OMA.SphericalShared

private abbrev finiteNodes (r : ℕ) : Set (Fin (r + 1)) := {i | i.val ≠ 0}

private abbrev parabolic := parabolicSubgroup M.toCoxeterSystem (finiteNodes r)

private noncomputable def weight (p : M.Group) : L := T (-(len M p : ℤ))

private noncomputable def part (x : M.Group) : parabolic M :=
  Classical.choose (parabolic_decompose (I := finiteNodes r) M.toCoxeterSystem x)

private noncomputable def representative (x : M.Group) : M.Group :=
  Classical.choose (Classical.choose_spec (parabolic_decompose (I := finiteNodes r) M.toCoxeterSystem x))

private theorem decomp (x : M.Group) : IsDominant M (representative M x) ∧
    (part M x : M.Group) * representative M x = x := by
  obtain ⟨h, he, _⟩ := Classical.choose_spec
    (Classical.choose_spec (parabolic_decompose (I := finiteNodes r) M.toCoxeterSystem x))
  exact ⟨h, he⟩

private noncomputable def proj : Module.End L (M.Group →₀ L) :=
  Finsupp.linearCombination L (fun x => weight M (part M x) • e M (representative M x))

private theorem proj_e (x y : M.Group) (p : parabolic M)
    (hy : IsDominant M y) (hp : (p : M.Group) * y = x) :
    proj M (e M x) = weight M p • e M y := by
  obtain ⟨hp', hy'⟩ := parabolic_unique (I := finiteNodes r) M.toCoxeterSystem
    (decomp M x).1 hy ((decomp M x).2.trans hp.symm)
  simp [proj, e, Finsupp.linearCombination_single, hp', hy']

private theorem weight_succ {p q : M.Group} (h : len M q = len M p + 1) :
    weight M q = (T (-1) : L) * weight M p := by
  unfold weight
  rw [← LaurentPolynomial.T_add]
  congr 1
  omega

private theorem weight_pred {p q : M.Group} (h : len M q + 1 = len M p) :
    weight M q = (T 1 : L) * weight M p := by
  unfold weight
  rw [← LaurentPolynomial.T_add]
  congr 1
  omega

private theorem proj_step_basis (s : Fin (r + 1)) (x : M.Group) :
    proj M (invRight M.toCoxeterSystem s (e M x)) = step M s (proj M (e M x)) := by
  classical
  obtain ⟨p, y, hy, hp, _⟩ := parabolic_decompose (I := finiteNodes r) M.toCoxeterSystem x
  have hy' : IsDominant M y := hy
  change (p : M.Group) * y = x at hp
  have hpLen := length_parabolic_mul (I := finiteNodes r) M.toCoxeterSystem hy p.property
  change len M ((p : M.Group) * y) = len M p + len M y at hpLen
  rw [hp] at hpLen
  have hi := invRight_apply M.toCoxeterSystem s x
  change invRight M.toCoxeterSystem s (e M x) =
    (if len M x < len M (x * M.simple s) then
      e M (x * M.simple s) + OMA.SphericalShared.delta • e M x
    else e M (x * M.simple s)) at hi
  have hdelta : OMA.SphericalShared.delta = delta := rfl
  rw [hdelta] at hi
  rw [hi, proj_e M x y p hy' hp, LinearMap.map_smul, step_e]
  by_cases hdy : IsDominant M (y * M.simple s)
  · have he : (p : M.Group) * (y * M.simple s) = x * M.simple s := by rw [← mul_assoc, hp]
    have hl := length_parabolic_mul (I := finiteNodes r) M.toCoxeterSystem
      (y := y * M.simple s) hdy p.property
    change len M ((p : M.Group) * (y * M.simple s)) = len M p + len M (y * M.simple s) at hl
    rw [he] at hl
    by_cases h : len M y < len M (y * M.simple s)
    · have h' : len M x < len M (x * M.simple s) := by omega
      rw [if_pos h', map_add, LinearMap.map_smul, proj_e M _ _ p hdy he, proj_e M x y p hy' hp]
      simp only [stepBasis, hdy, h, if_true, smul_add, smul_smul]
      rw [mul_comm delta]
    · have h' : ¬ len M x < len M (x * M.simple s) := by omega
      rw [if_neg h', proj_e M _ _ p hdy he]
      simp only [stepBasis, hdy, h, if_true, if_false]
  · obtain hd | ⟨i, hi, hiEq⟩ := minimal_right_step (I := finiteNodes r) M.toCoxeterSystem hy s
    · exact (hdy hd).elim
    · have hiProd : y * M.simple s = M.simple i * y := hiEq
      let q : parabolic M := p * ⟨M.simple i, simple_mem_parabolic M.toCoxeterSystem hi⟩
      have he : (q : M.Group) * y = x * M.simple s := by
        change ((p : M.Group) * M.simple i) * y = _
        rw [mul_assoc, ← hiProd, ← mul_assoc, hp]
      have hl := length_parabolic_mul (I := finiteNodes r) M.toCoxeterSystem hy q.property
      change len M ((q : M.Group) * y) = len M q + len M y at hl
      rw [he] at hl
      rcases M.toCoxeterSystem.length_mul_simple (p : M.Group) i with h | h
      · have hq : len M q = len M p + 1 := h
        have h' : len M x < len M (x * M.simple s) := by omega
        rw [if_pos h', map_add, LinearMap.map_smul, proj_e M _ _ q hy' he, proj_e M x y p hy' hp,
          weight_succ M hq]
        simp only [stepBasis, hdy, if_false, smul_smul, ← add_smul]
        congr 1
        unfold delta
        ring
      · have hq : len M q + 1 = len M p := h
        have h' : ¬ len M x < len M (x * M.simple s) := by omega
        rw [if_neg h', proj_e M _ _ q hy' he, weight_pred M hq]
        simp only [stepBasis, hdy, if_false, smul_smul]
        rw [mul_comm]

private theorem proj_step (s : Fin (r + 1)) (f : M.Group →₀ L) :
    proj M (invRight M.toCoxeterSystem s f) = step M s (proj M f) := by
  classical
  have h : (proj M).comp (invRight M.toCoxeterSystem s) = (step M s).comp (proj M) := by
    apply Finsupp.lhom_ext'
    intro w
    apply LinearMap.ext_ring
    change proj M (invRight M.toCoxeterSystem s (e M w)) = step M s (proj M (e M w))
    exact proj_step_basis M s w
  exact congrArg (fun g : Module.End L (M.Group →₀ L) => g f) h

private theorem proj_word (w : List (Fin (r + 1))) :
    proj M (invWord M.toCoxeterSystem w.reverse (e M 1)) = sphericalBar M w := by
  classical
  induction w using List.reverseRecOn with
  | nil =>
    change proj M (e M 1) = e M 1
    rw [proj_e M 1 1 1 (dom_one M) (by simp)]
    simp [weight, len]
  | append_singleton w s ih =>
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
      invWord_cons, Module.End.mul_apply, proj_step, ih, bar_append]

private theorem word_coherence : WordCoherence M := by
  classical
  intro u w hu hw he
  rw [← proj_word, ← proj_word]
  have hp : prod M u.reverse = prod M w.reverse := by
    simp only [prod, M.toCoxeterSystem.wordProd_reverse] at he ⊢
    rw [he]
  rw [invWord_coherence M.toCoxeterSystem u.reverse w.reverse hu.reverse hw.reverse hp]

end

private theorem wall_reflection_from_exchange {r : ℕ} (M : CoxeterMatrix (Fin (r + 1))) :
    WallReflection M := by
  intro y s hy hnd
  obtain hd | ⟨i, hi, he⟩ := OMA.SphericalShared.minimal_right_step
    (I := finiteNodes r) M.toCoxeterSystem hy s
  · exact (hnd hd).elim
  · have he' : y * M.simple s = M.simple i * y := he
    refine ⟨?_, i, hi, he'⟩
    rw [he']
    exact hy i hi

end OMA.R_mo_497012_R1_H3_R1_H1_R1_H2_R1

open OMA.R_mo_497012_R1_H3_R1_H1_R1_H2_R1 in
theorem OMA.solution : OMA.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
  classical
  intro d hd M hm
  have ha := coherence_ascending M (word_coherence M)
  have hw := coherence_wall M (word_coherence M) (wall_reflection_from_exchange M)
  have hs (x : M.Group) (hx : IsDominant M x) :
      ∃ c : M.Group →₀ L, Spherical M x c :=
    bar_normalization M x hx (column_triangular M (OMA.SphericalShared.affine_subword_closure M) x)
      (involutive_bar M ha hw)
  let S := fun x : M.Group => if hx : IsDominant M x then Classical.choose (hs x hx) else 0
  refine ⟨S, ?_⟩
  intro x hx
  change Spherical M x (S x)
  simpa only [S, dif_pos hx] using Classical.choose_spec (hs x hx)
