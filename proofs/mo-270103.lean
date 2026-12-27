import OMAStatements.S_mo_270103
import Mathlib.Tactic

-- Credit: @pankajarm

open OMA.S_mo_270103

namespace OMA.P_mo_270103

private theorem mul_assoc_q (a b c : ℚ × ℚ) :
    qiMul (qiMul a b) c = qiMul a (qiMul b c) := by
  ext <;> simp only [qiMul] <;> ring

private theorem mul_comm_q (a b : ℚ × ℚ) : qiMul a b = qiMul b a := by
  ext <;> simp only [qiMul] <;> ring

@[local simp] theorem mul_zero_q (a : ℚ × ℚ) : qiMul a (0, 0) = (0, 0) := by
  simp [qiMul]

@[local simp] theorem zero_mul_q (a : ℚ × ℚ) : qiMul (0, 0) a = (0, 0) := by
  simp [qiMul]

@[local simp] theorem sub_zero_q (a : ℚ × ℚ) : qiSub a (0, 0) = a := by
  rcases a with ⟨a, b⟩
  simp [qiSub]

private theorem sub_eq_zero_q (a b : ℚ × ℚ) : qiSub a b = (0, 0) ↔ a = b := by
  rcases a with ⟨a₁, a₂⟩
  rcases b with ⟨b₁, b₂⟩
  simp [qiSub, sub_eq_zero]

private def leftSolve (a z : ℚ × ℚ) : ℚ × ℚ :=
  ((a.1 * z.1 + a.2 * z.2) / (a.1 * a.1 + a.2 * a.2),
   (a.1 * z.2 - a.2 * z.1) / (a.1 * a.1 + a.2 * a.2))

private theorem leftSolve_spec (a z : ℚ × ℚ) (ha : a ≠ (0, 0)) :
    qiMul a (leftSolve a z) = z := by
  rcases a with ⟨a, b⟩
  rcases z with ⟨r, s⟩
  have h : a * a + b * b ≠ 0 := by
    intro hz
    have h₁ : a * a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have h₂ : b * b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact ha (Prod.ext ((mul_eq_zero.mp h₁).elim id id) ((mul_eq_zero.mp h₂).elim id id))
  have h₂ : a ^ 2 + b ^ 2 ≠ 0 := by simpa only [pow_two] using h
  simp only [qiMul, leftSolve, Prod.mk.injEq]
  constructor <;> field_simp [h, h₂] <;> ring

private theorem mul_inj_q (a : ℚ × ℚ) (ha : a ≠ (0, 0)) :
    Function.Injective (qiMul a) := by
  let inv := leftSolve a (1, 0)
  have h : qiMul inv a = (1, 0) := by
    rw [mul_comm_q]
    exact leftSolve_spec a (1, 0) ha
  have cancel (x : ℚ × ℚ) : qiMul inv (qiMul a x) = x := by
    rw [← mul_assoc_q, h]
    rcases x with ⟨r, s⟩
    simp [qiMul]
  intro x y he
  simpa only [cancel] using congrArg (qiMul inv) he

private theorem commute_action (a b x : ℚ × ℚ) :
    qiMul a (qiMul b x) = qiMul b (qiMul a x) := by
  rw [← mul_assoc_q, mul_comm_q a b, mul_assoc_q]

private theorem locExact (l k : ℚ × ℚ) (hl : l ≠ (1, 0)) :
    (∀ x, locD1 l k (locD0 l k x) = (0, 0)) ∧
    (∀ x, locD0 l k x = ((0, 0), (0, 0)) → x = (0, 0)) ∧
    (∀ p, locD1 l k p = (0, 0) ↔ ∃ x, locD0 l k x = p) ∧
    (∀ z, ∃ p, locD1 l k p = z) := by
  let a := qiSub l (1, 0)
  let b := qiSub k (1, 0)
  have ha : a ≠ (0, 0) := fun h => hl ((sub_eq_zero_q l (1, 0)).mp h)
  have chain (x : ℚ × ℚ) : locD1 l k (locD0 l k x) = (0, 0) :=
    (sub_eq_zero_q _ _).mpr (commute_action a b x)
  refine ⟨chain, ?_, ?_, ?_⟩
  · intro x h
    apply mul_inj_q a ha
    rw [mul_zero_q]
    exact congrArg Prod.fst h
  · rintro ⟨u, v⟩
    constructor
    · intro h
      have he : qiMul a v = qiMul b u := (sub_eq_zero_q _ _).mp h
      let x := leftSolve a u
      have hx : qiMul a x = u := leftSolve_spec a u ha
      refine ⟨x, Prod.ext hx (mul_inj_q a ha ?_)⟩
      change qiMul a (qiMul b x) = qiMul a v
      rw [commute_action, hx, he]
    · rintro ⟨x, hx⟩
      rw [← hx]
      exact chain x
  · intro z
    refine ⟨((0, 0), leftSolve a z), ?_⟩
    change qiSub (qiMul a (leftSolve a z)) (qiMul b (0, 0)) = z
    rw [mul_zero_q, sub_zero_q, leftSolve_spec a z ha]

private theorem eigNonzero (t : ℚ × ℚ) (hp : 0 < t.1*t.1 + t.2*t.2)
    (hb : t.1*t.1 + t.2*t.2 < 1) (m n : ℤ) : dbarEig t m n ≠ (0, 0) := by
  intro h
  have hm : t.1 = -(m : ℚ) := by
    have e := congrArg Prod.fst h
    change (m : ℚ) + t.1 = 0 at e
    linarith
  have hn : t.2 = (n : ℚ) := by
    have e := congrArg Prod.snd h
    change -(n : ℚ) + t.2 = 0 at e
    linarith
  rw [hm, hn, neg_mul_neg] at hp hb
  have hl : (0 : ℤ) < m*m + n*n := by exact_mod_cast hp
  have hu : m*m + n*n < (1 : ℤ) := by exact_mod_cast hb
  omega

private theorem centralEig (m n : ℤ) (h : m ≠ 0 ∨ n ≠ 0) :
    dbarEig (0, 0) m n ≠ (0, 0) := by
  intro he
  have em : (m : ℚ) = 0 := by simpa [dbarEig] using congrArg Prod.fst he
  have en : (n : ℚ) = 0 := by simpa [dbarEig] using congrArg Prod.snd he
  exact h.elim (fun hm => hm (by exact_mod_cast em)) (fun hn => hn (by exact_mod_cast en))

private theorem atOrigin (f : ℤ × ℤ → ℚ × ℚ) : dbarOp (0, 0) f (0, 0) = (0, 0) := by
  have h : dbarEig (0, 0) 0 0 = (0, 0) := by norm_num [dbarEig]
  change qiMul (dbarEig (0, 0) 0 0) (f (0, 0)) = (0, 0)
  rw [h, zero_mul_q]

private theorem centralKer (f : ℤ × ℤ → ℚ × ℚ) :
    dbarOp (0, 0) f = (fun _ => (0, 0)) ↔
      ∀ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) → f (m, n) = (0, 0) := by
  constructor
  · intro h m n hn
    apply mul_inj_q _ (centralEig m n hn)
    rw [mul_zero_q]
    exact congrFun h (m, n)
  · intro h
    funext ⟨m, n⟩
    by_cases hn : m ≠ 0 ∨ n ≠ 0
    · change qiMul _ (f (m, n)) = (0, 0)
      rw [h m n hn, mul_zero_q]
    · push_neg at hn
      rcases hn with ⟨rfl, rfl⟩
      exact atOrigin f

end OMA.P_mo_270103

open OMA.P_mo_270103

theorem OMA.solution : type_of% @OMA.S_mo_270103.main := by
  refine ⟨locExact, ?_, ?_, ?_, ?_⟩
  · intro t hp hb
    have h := eigNonzero t hp hb
    have inj : Function.Injective (dbarOp t) := by
      intro f g he
      funext p
      exact mul_inj_q _ (h p.1 p.2) (congrFun he p)
    refine ⟨h, inj, ?_, ?_⟩
    · intro g
      exact ⟨fun p => leftSolve (dbarEig t p.1 p.2) (g p),
        funext fun p => leftSolve_spec _ _ (h p.1 p.2)⟩
    · intro f hf
      apply inj
      exact hf.trans (funext fun p => (mul_zero_q _).symm)
  · refine ⟨by norm_num [dbarEig], centralEig, centralKer, ?_, ?_⟩
    · intro g
      constructor
      · rintro ⟨f, rfl⟩
        exact atOrigin f
      · intro hg
        refine ⟨fun p => leftSolve (dbarEig (0, 0) p.1 p.2) (g p), ?_⟩
        funext ⟨m, n⟩
        by_cases hn : m ≠ 0 ∨ n ≠ 0
        · exact leftSolve_spec _ _ (centralEig m n hn)
        · push_neg at hn
          rcases hn with ⟨rfl, rfl⟩
          exact (atOrigin _).trans hg.symm
    · let f : ℤ × ℤ → ℚ × ℚ := fun p => if p = (0, 0) then (1, 0) else (0, 0)
      refine ⟨f, ?_, (centralKer f).mpr ?_⟩
      · intro h
        have he := congrFun h (0, 0)
        norm_num [f] at he
      · intro m n h
        have hp : (m, n) ≠ (0, 0) := by
          intro e
          exact h.elim (fun hm => hm (congrArg Prod.fst e))
            (fun hn => hn (congrArg Prod.snd e))
        exact if_neg hp
  · norm_num [delEig0]
  · intro l
    have h : ((-1 : ℚ), (0 : ℚ)) ≠ (1, 0) := by norm_num
    refine ⟨fun p hp => ((locExact _ l h).2.2.1 p).mp hp, fun _ => (1, 0), ?_⟩
    intro f he
    have hz := (atOrigin f).symm.trans (congrFun he (0, 0))
    norm_num at hz
