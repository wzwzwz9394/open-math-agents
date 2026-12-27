import OMAReductions.R_finance_berry_two_armed_bandit_R2

-- Source: D. A. Berry (1972), Conjecture B
-- Credit: @qixingyiguan. The exchange calculation follows @bigdegenenergy in R2.
namespace OMA.R_finance_berry_two_armed_bandit_R2_H2_R1
open OMA.S_finance_berry_two_armed_bandit

/-- The first arm is not strictly preferable after its own failure. -/
def H1 : Prop :=
  ∀ (n : ℕ) (a b c d : ℝ), 1 ≤ n → 0 < a → 0 < b → 0 < c → 0 < d →
    a+b ≤ c+d → c/(c+d) ≤ a/(a+b) → a/(a+b) < (c+1)/(c+1+d) →
    pullFirst n a b (c+1) d < pullSecond n a b (c+1) d →
    pullFirst n a (b+1) c d ≤ pullSecond n a (b+1) c d →
    c/(c+d) * (pullSecond n a b (c+1) d - pullFirst n a b (c+1) d) ≤
      a/(a+b) * (pullFirst n (a+1) b c d - pullSecond n (a+1) b c d)

/-- Retain the extra continuation value after a first-arm failure. -/
def H2 : Prop :=
  ∀ (n : ℕ) (a b c d : ℝ), 1 ≤ n → 0 < a → 0 < b → 0 < c → 0 < d →
    a+b ≤ c+d → c/(c+d) ≤ a/(a+b) → a/(a+b) < (c+1)/(c+1+d) →
    pullFirst n a b (c+1) d < pullSecond n a b (c+1) d →
    pullSecond n a (b+1) c d < pullFirst n a (b+1) c d →
    c/(c+d) * (pullSecond n a b (c+1) d - pullFirst n a b (c+1) d) ≤
      a/(a+b) * max (pullFirst n (a+1) b c d - pullSecond n (a+1) b c d) 0 +
      b/(a+b) * (pullFirst n a (b+1) c d - pullSecond n a (b+1) c d)

lemma exchange (n : ℕ) (a b c d : ℝ) (hab : a+b ≠ 0) (hcd : c+d ≠ 0) :
    c/(c+d) * (1 + pullFirst n a b (c+1) d) + d/(c+d) * pullFirst n a b c (d+1) =
    a/(a+b) * (1 + pullSecond n (a+1) b c d) + b/(a+b) * pullSecond n a (b+1) c d := by
  simp only [pullFirst,pullSecond]
  field_simp [hab,hcd]
  ring

lemma success_order (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (hs : a+b ≤ c+d) (hm : c/(c+d) ≤ a/(a+b)) :
    (c+1)/(c+1+d) ≤ (a+1)/(a+1+b) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hm ⊢
  have bd : b ≤ d := by
    apply le_of_mul_le_mul_left _ (show 0 < a+b by positivity)
    nlinarith only [hm,mul_le_mul_of_nonneg_left hs hb.le]
  nlinarith only [hm,bd]

theorem main : H1 → H2 → OMA.R_finance_berry_two_armed_bandit_R2.H2 := by
  intro h₁ h₂ N a b c d ha hb hc hd hs hm overtakes
  clear overtakes
  have val (n : ℕ) (u v w z : ℝ) :
      value (n+1) u v w z = max (pullFirst n u v w z) (pullSecond n u v w z) := rfl
  induction N generalizing c d with
  | zero => simpa [pullFirst,pullSecond,value] using hm
  | succ n ih =>
    have hfail : pullSecond n a b c (d+1) ≤ pullFirst n a b c (d+1) :=
      ih c (d+1) hc (by positivity) (by linarith)
        ((div_le_div_of_nonneg_left hc.le (by positivity) (by linarith : c+d ≤ c+(d+1))).trans hm)
    have hp : 0 ≤ a/(a+b) := by positivity
    have hq : 0 ≤ c/(c+d) := by positivity
    have hb' : 0 ≤ b/(a+b) := by positivity
    let u := pullFirst n (a+1) b c d - pullSecond n (a+1) b c d
    let v := pullFirst n a (b+1) c d - pullSecond n a (b+1) c d
    let w := pullSecond n a b (c+1) d - pullFirst n a b (c+1) d
    have gain : c/(c+d) * max w 0 ≤ a/(a+b) * max u 0 + b/(a+b) * max v 0 := by
      by_cases hw : w ≤ 0
      · rw [max_eq_right hw,mul_zero]
        exact add_nonneg (mul_nonneg hp (le_max_right _ _)) (mul_nonneg hb' (le_max_right _ _))
      have hw' : pullFirst n a b (c+1) d < pullSecond n a b (c+1) d :=
        sub_pos.mp (lt_of_not_ge hw)
      have rev : a/(a+b) < (c+1)/(c+1+d) :=
        lt_of_not_ge fun h => hw'.not_ge (ih (c+1) d (by positivity) hd (by linarith) h)
      rw [max_eq_left (lt_of_not_ge hw).le]
      have upper : a/(a+b)*u ≤ a/(a+b)*max u 0 + b/(a+b)*max v 0 :=
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hp).trans
          (le_add_of_nonneg_right (mul_nonneg hb' (le_max_right _ _)))
      by_cases hn : n = 0
      · subst n
        apply le_trans _ upper
        simp only [u,w,pullFirst,pullSecond,value,add_zero,mul_zero,mul_one]
        have hnext := success_order a b c d ha hb hc hd hs hm
        exact (mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr rev.le)).trans
          (mul_le_mul_of_nonneg_left (by linarith only [hm,hnext]) hp)
      rcases le_or_gt (pullFirst n a (b+1) c d) (pullSecond n a (b+1) c d) with h|h
      · exact (h₁ n a b c d (by omega) ha hb hc hd hs hm rev hw' h).trans upper
      · rw [max_eq_left (show 0 ≤ v from sub_nonneg.mpr h.le)]
        exact h₂ n a b c d (by omega) ha hb hc hd hs hm rev hw' h
    have opt (x y : ℝ) : max x y = y + max (x-y) 0 := by
      rcases le_total x y with h|h
      · rw [max_eq_right h,max_eq_right (sub_nonpos.mpr h),add_zero]
      · rw [max_eq_left h,max_eq_left (sub_nonneg.mpr h)]; ring
    rw [pullFirst,pullSecond,val,val,val,val,max_eq_left hfail]
    rw [opt (pullFirst n (a+1) b c d),opt (pullFirst n a (b+1) c d)]
    rw [max_comm (pullFirst n a b (c+1) d),opt (pullSecond n a b (c+1) d)]
    dsimp only [u,v,w] at gain
    linarith only [gain,exchange n a b c d (by positivity) (by positivity)]

end OMA.R_finance_berry_two_armed_bandit_R2_H2_R1
