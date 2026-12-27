import OMAStatements.S_barely_lonely_runners_sum_triple

-- Reduction barely-lonely-runners-sum-triple.R2 of Do barely lonely speed sets always contain a, b and a + b?
-- Credit: @abishekraom
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Yi, Gill, Kim and Bu, arXiv:2610.40694v3, Conjecture 1.20.
In scaled time s = n*t, label k v selects the closed interval
[n*k v + 1, n*(k v + 1) - 1] / v. Pair inequalities compare every
left endpoint to every right endpoint. All label searches are finite
on the indicated sets. Only values at member speeds matter.

The deletion observation in the LTS note by @Harry-Jing (25 Dec 2026)
motivates tracking interval widths. Here any deleted speed x can be
reinserted if any common interval at scale n has width at least 2/x.
-/

namespace OMA.R_barely_lonely_runners_sum_triple_R2

open OMA.S_barely_lonely_runners_sum_triple

/-- Small dimensions covered by the classification in the source paper.
The task here is to construct bounded integer labels. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 7 → ∀ V : Finset ℕ, V.card = n →
    (∀ v ∈ V, 0 < v) → (∀ a ∈ V, ∀ b ∈ V, a ≠ b → a + b ∉ V) →
    ∃ k : ℕ → ℕ, (∀ a ∈ V, k a < a) ∧
      ∀ a ∈ V, ∀ b ∈ V, (n * k a + 1) * b + a ≤ n * (k b + 1) * a

/-- Critical extension problem. Every single deletion admits labels
at the stronger threshold. Yet for each x, every choice of labels on
the remaining speeds has some right endpoint strictly less than 2/x
above some left endpoint at the new scale. -/
def H2 : Prop :=
  ∀ n : ℕ, 8 ≤ n → ∀ V : Finset ℕ, V.card = n →
    (∀ v ∈ V, 0 < v) → (∀ a ∈ V, ∀ b ∈ V, a ≠ b → a + b ∉ V) →
    (∀ x ∈ V, ∃ k : ℕ → ℕ, (∀ a ∈ V.erase x, k a < a) ∧
      ∀ a ∈ V.erase x, ∀ b ∈ V.erase x,
        ((n - 1) * k a + 1) * b + a ≤ (n - 1) * (k b + 1) * a) →
    (∀ x ∈ V, ∀ k : ℕ → ℕ, (∀ a ∈ V.erase x, k a < a) →
      ∃ a ∈ V.erase x, ∃ b ∈ V.erase x,
        x * (n * (k b + 1) * a) < x * ((n * k a + 1) * b + a) + 2 * a * b) →
    ∃ k : ℕ → ℕ, (∀ a ∈ V, k a < a) ∧
      ∀ a ∈ V, ∀ b ∈ V, (n * k a + 1) * b + a ≤ n * (k b + 1) * a

lemma latestLeft {W : Finset ℕ} (ne : W.Nonempty) (pos : ∀ v ∈ W, 0 < v)
    (n : ℕ) (k : ℕ → ℕ) :
    ∃ a ∈ W, ∀ b ∈ W, (n * k b + 1) * a ≤ (n * k a + 1) * b := by
  obtain ⟨a, ha, h⟩ := W.exists_max_image (fun b => ((n * k b + 1 : ℕ) : ℝ) / b) ne
  refine ⟨a, ha, fun b hb => ?_⟩
  have pa : (0 : ℝ) < a := by exact_mod_cast pos a ha
  have pb : (0 : ℝ) < b := by exact_mod_cast pos b hb
  exact_mod_cast (div_le_div_iff₀ pb pa).mp (h b hb)

lemma insertWide {n x : ℕ} (hn : 2 ≤ n) (hx : 0 < x)
    {W : Finset ℕ} (ne : W.Nonempty) (pos : ∀ v ∈ W, 0 < v)
    (out : x ∉ W) (k : ℕ → ℕ) (bound : ∀ a ∈ W, k a < a)
    (wide : ∀ a ∈ W, ∀ b ∈ W,
      x * ((n * k a + 1) * b + a) + 2 * a * b ≤ x * (n * (k b + 1) * a)) :
    ∃ f : ℕ → ℕ, (∀ a ∈ insert x W, f a < a) ∧
      ∀ a ∈ insert x W, ∀ b ∈ insert x W,
        (n * f a + 1) * b + a ≤ n * (f b + 1) * a := by
  obtain ⟨a, ha, last⟩ := latestLeft ne pos n k
  have pa := pos a ha
  let u := x * (n * k a + 1) + a
  let j := u / (n * a)
  have lo : n * a * j ≤ u := Nat.mul_div_le u (n * a)
  have hi : u < n * a * (j + 1) := Nat.lt_mul_div_succ u (by positivity)
  have left (b : ℕ) (hb : b ∈ W) :
      (n * j + 1) * b + x ≤ n * (k b + 1) * x := by
    apply Nat.le_of_mul_le_mul_left _ pa
    have h := Nat.mul_le_mul_right b lo
    dsimp [u] at h
    nlinarith only [h, wide a ha b hb]
  have right (b : ℕ) (hb : b ∈ W) :
      (n * k b + 1) * x + b ≤ n * (j + 1) * b := by
    apply Nat.le_of_mul_le_mul_left _ pa
    have h := Nat.mul_le_mul_right b hi.le
    dsimp [u] at h
    nlinarith only [h, Nat.mul_le_mul_left x (last b hb)]
  have small : j < x := by
    apply Nat.lt_of_mul_lt_mul_left (a := n * a)
    have h := Nat.mul_le_mul_left (n * x) (show k a + 1 ≤ a from bound a ha)
    nlinarith only [left a ha, h, pa, hx]
  let f := fun b => if b = x then j else k b
  have fx : f x = j := if_pos rfl
  have fw (b : ℕ) (hb : b ∈ W) : f b = k b := if_neg (by rintro rfl; contradiction)
  refine ⟨f, ?_, ?_⟩
  · intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · rwa [fx]
    · rw [fw b hb]
      exact bound b hb
  intro b hb c hc
  rcases Finset.mem_insert.mp hb with eb | wb <;>
    rcases Finset.mem_insert.mp hc with ec | wc
  · rw [eb, ec]
    nlinarith only [Nat.mul_le_mul_right x hn]
  · rw [eb, fx, fw c wc]
    exact left c wc
  · rw [fw b wb, ec, fx]
    exact right b wb
  · rw [fw b wb, fw c wc]
    exact Nat.le_of_mul_le_mul_left (le_trans (Nat.le_add_right _ _) (wide b wb c wc)) hx

lemma realize {V : Finset ℕ} (ne : V.Nonempty) (pos : ∀ v ∈ V, 0 < v)
    {n : ℕ} (hn : 0 < n) (k : ℕ → ℕ)
    (pair : ∀ a ∈ V, ∀ b ∈ V, (n * k a + 1) * b + a ≤ n * (k b + 1) * a) :
    1 / (n : ℝ) ≤ ML V := by
  obtain ⟨a, ha, last⟩ := latestLeft ne pos n k
  have pa : (0 : ℝ) < a := by exact_mod_cast pos a ha
  have pn : (0 : ℝ) < n := by exact_mod_cast hn
  let t : ℝ := ((n : ℝ) * k a + 1) / (n * (a : ℝ))
  have good (b : ℕ) (hb : b ∈ V) : 1 / (n : ℝ) ≤ nearestIntDist (b * t) := by
    have l : ((n : ℝ) * k b + 1) * a ≤ (n * (k a : ℝ) + 1) * b := by
      exact_mod_cast last b hb
    have u : ((n : ℝ) * k a + 1) * b + a ≤ n * ((k b : ℝ) + 1) * a := by
      exact_mod_cast pair a ha b hb
    have low : (k b : ℝ) + 1 / n ≤ b * t := by
      dsimp [t]
      field_simp
      linarith
    have high : (b : ℝ) * t + 1 / n ≤ (k b : ℝ) + 1 := by
      dsimp [t]
      field_simp
      linarith
    unfold nearestIntDist
    rcases le_or_gt (round ((b : ℝ) * t)) (k b : ℤ) with h | h
    · have h' : (round ((b : ℝ) * t) : ℝ) ≤ k b := by exact_mod_cast h
      exact le_trans (by linarith) (le_abs_self _)
    · have h' : (k b : ℝ) + 1 ≤ round ((b : ℝ) * t) := by
        exact_mod_cast (show (k b : ℤ) + 1 ≤ round ((b : ℝ) * t) by omega)
      exact le_trans (by linarith) (neg_le_abs _)
  let : Nonempty V := ⟨⟨a, ha⟩⟩
  unfold ML
  refine le_trans (b := ⨅ v : V, nearestIntDist ((v.val : ℝ) * t))
    (le_ciInf (fun v => good v.val v.property)) ?_
  refine le_ciSup (f := fun s : ℝ => ⨅ v : V, nearestIntDist ((v.val : ℝ) * s)) ?_ t
  refine ⟨1 / 2, ?_⟩
  rintro _ ⟨s, rfl⟩
  exact le_trans (ciInf_le (f := fun v : V => nearestIntDist ((v.val : ℝ) * s))
    (Set.finite_range _).bddBelow (⟨a, ha⟩ : V)) (abs_sub_round _)

lemma assemble (base : H1) (step : H2) (n : ℕ) (hn : 4 ≤ n)
    (V : Finset ℕ) (card : V.card = n) (pos : ∀ v ∈ V, 0 < v)
    (free : ∀ a ∈ V, ∀ b ∈ V, a ≠ b → a + b ∉ V) :
    ∃ k : ℕ → ℕ, (∀ a ∈ V, k a < a) ∧
      ∀ a ∈ V, ∀ b ∈ V, (n * k a + 1) * b + a ≤ n * (k b + 1) * a := by
  induction n using Nat.strong_induction_on generalizing V with
  | h n ih =>
    by_cases small : n ≤ 7
    · exact base n hn small V card pos free
    have ec (x : ℕ) (hx : x ∈ V) : (V.erase x).card = n - 1 := by
      rw [Finset.card_erase_of_mem hx, card]
    by_cases narrow : ∀ x ∈ V, ∀ k : ℕ → ℕ, (∀ a ∈ V.erase x, k a < a) →
        ∃ a ∈ V.erase x, ∃ b ∈ V.erase x,
          x * (n * (k b + 1) * a) < x * ((n * k a + 1) * b + a) + 2 * a * b
    · refine step n (by omega) V card pos free ?_ narrow
      intro x hx
      have sub := Finset.erase_subset x V
      exact ih (n - 1) (by omega) (by omega) (V.erase x) (ec x hx)
        (fun v hv => pos v (sub hv))
        (fun a ha b hb ab mem => free a (sub ha) b (sub hb) ab (sub mem))
    push Not at narrow
    obtain ⟨x, hx, k, bound, wide⟩ := narrow
    have ne : (V.erase x).Nonempty := Finset.card_pos.mp (by rw [ec x hx]; omega)
    have sol := insertWide (n := n) (by omega) (pos x hx) ne
      (fun v hv => pos v (Finset.mem_of_mem_erase hv)) (Finset.notMem_erase _ _) k bound wide
    rwa [Finset.insert_erase hx] at sol

theorem main : H1 → H2 → type_of% @OMA.S_barely_lonely_runners_sum_triple.main := by
  intro base step n hn V pos card small
  by_contra no
  have free : ∀ a ∈ V, ∀ b ∈ V, a ≠ b → a + b ∉ V := by
    intro a ha b hb ab mem
    have pa := pos a ha
    have pb := pos b hb
    exact no ⟨a, ha, b, hb, a + b, mem, ab, by omega, by omega, rfl⟩
  obtain ⟨k, _, pair⟩ := assemble base step n hn V card pos free
  have ne : V.Nonempty := Finset.card_pos.mp (by omega)
  exact small.not_ge (realize ne pos (by omega) k pair)

end OMA.R_barely_lonely_runners_sum_triple_R2
