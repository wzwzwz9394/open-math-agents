import OMAReductions.R_ceil_hydra_walk_R1

-- Source: https://wiki.bbchallenge.org/wiki/CounterScript
-- Credit: @qixingyiguan. Uses the orbit coding of @Antimony67.
namespace OMA.R_ceil_hydra_walk_R1_H1_R1
open OMA.R_ceil_hydra_walk_R1

/-- At a tight block starting even-even, test the upper endpoints
two positions later against the three-quarter mark. -/
def H1 : Prop :=
  ∀ a c : ℕ → ℕ, a 0 = 1 → c 0 = 0 →
    (∀ n, 2*a (n+1) = 3*a n + a n%2) → (∀ n, c (n+1) = c n + a n%2) →
    ∀ n, n = 3*c n → a n%2 = 0 → a (n+1)%2 = 0 →
    ∀ t : ℕ, 3^t * (4*a (n+2)+3) ≤ 2^t * (4*(a (n+2+t)+1))

/-- At an even-odd-even boundary only the one-quarter mark is needed. -/
def H2 : Prop :=
  ∀ a c : ℕ → ℕ, a 0 = 1 → c 0 = 0 →
    (∀ n, 2*a (n+1) = 3*a n + a n%2) → (∀ n, c (n+1) = c n + a n%2) →
    ∀ n, n = 3*c n → a n%2 = 0 → a (n+1)%2 = 1 → a (n+2)%2 = 0 →
    ∀ t : ℕ, 3^t * (4*a (n+2)+1) ≤ 2^t * (4*(a (n+2+t)+1))

theorem main : H1 → H2 → OMA.R_ceil_hydra_walk_R1.H1 := by
  intro h₁ h₂ x hx hu hg
  obtain ⟨a,c,az,cz,ha,hc⟩ := orbit_exists
  have he := (coded a az ha x).mp ⟨hx,hu,hg⟩
  let r := fun i : ℕ => 2*(x*(3/2)^i) - (a i : ℝ)
  have top (i : ℕ) : r i < 1 := sub_lt_iff_lt_add'.mpr (he i).2
  have bot (i : ℕ) : 0 ≤ r i := sub_nonneg.mpr (he i).1
  have mark (i q : ℕ)
      (hh : ∀ t : ℕ, 3^t * (4*a i+q) ≤ 2^t * (4*(a (i+t)+1))) :
      (q : ℝ) ≤ 4 * r i := by
    by_contra! hf
    obtain ⟨t,ht⟩ := pow_unbounded_of_one_lt (4/((q:ℝ)-4*r i))
      (by norm_num : 1 < (3/2:ℝ))
    rw [div_lt_iff₀ (sub_pos.mpr hf)] at ht
    have up : (3/2:ℝ)^t * (4*(a i:ℝ)+q) ≤ 4*((a (i+t):ℝ)+1) := by
      rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm _ ((2:ℝ)^t)]
      exact_mod_cast hh t
    have low := (he (i+t)).1
    rw [pow_add] at low
    unfold r at ht
    linarith only [ht,up,low]
  have evenStep (i : ℕ) (hi : a i%2 = 0) : 2*r (i+1) = 3*r i := by
    have e := residue_step a ha x i
    rw [hi,Nat.cast_zero,sub_zero] at e
    exact e
  have oddStep (i : ℕ) (hi : a i%2 = 1) : 2*r (i+1) = 3*r i - 1 := by
    have e := residue_step a ha x i
    rw [hi,Nat.cast_one] at e
    exact e
  have tight (n : ℕ) (h : n = 3*c n) : 1/3 ≤ r n := by
    by_cases h0 : a n%2 = 1
    · linarith only [oddStep n h0,bot (n+1)]
    have e0 : a n%2 = 0 := by omega
    have s0 := evenStep n e0
    by_cases e1 : a (n+1)%2 = 0
    · have b := mark (n+2) 3 (h₁ a c az cz ha hc n h e0 e1)
      norm_num at b
      linarith only [b,s0,evenStep (n+1) e1]
    have o1 : a (n+1)%2 = 1 := by omega
    have s1 := oddStep (n+1) o1
    by_cases e2 : a (n+2)%2 = 0
    · have b := mark (n+2) 1 (h₂ a c az cz ha hc n h e0 o1 e2)
      norm_num at b
      linarith only [b,s0,s1]
    have o2 : a (n+2)%2 = 1 := by omega
    linarith only [s0,s1,oddStep (n+2) o2,bot (n+3)]
  have cnt (m : ℕ) : m ≤ c (3*m) := by
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      rw [Nat.mul_succ]
      let n := 3*m
      change m ≤ c n at ih
      change m+1 ≤ c (n+3)
      have c0 := hc n
      have c1 : c (n+2) = c (n+1) + a (n+1)%2 := hc (n+1)
      have c2 : c (n+3) = c (n+2) + a (n+2)%2 := hc (n+2)
      by_contra hz
      have eq : c n = m := by omega
      have b := tight n (by rw [eq])
      have e0 : a n%2 = 0 := by omega
      have e1 : a (n+1)%2 = 0 := by omega
      have e2 : a (n+2)%2 = 0 := by omega
      linarith only [b,evenStep n e0,evenStep (n+1) e1,evenStep (n+2) e2,top (n+3)]
  intro m
  rw [cumulative a az ha c cz hc x he (3*m)]
  change (m:ℝ)+4/3 ≤ 1+(c (3*m):ℝ)+r (3*m)
  rcases (cnt m).eq_or_lt with h|h
  · have b := tight (3*m) (by rw [← h])
    rw [← h]
    linarith
  · have l : (m:ℝ)+1 ≤ c (3*m) := by exact_mod_cast (show m+1 ≤ c (3*m) from h)
    linarith only [l,bot (3*m)]

end OMA.R_ceil_hydra_walk_R1_H1_R1
