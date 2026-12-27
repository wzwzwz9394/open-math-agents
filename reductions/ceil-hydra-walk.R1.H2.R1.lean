import OMAReductions.R_ceil_hydra_walk_R1

-- Credit: @qixingyiguan
-- Source: https://wiki.bbchallenge.org/wiki/CounterScript
-- Uses the orbit coding of @Antimony67 in ceil-hydra-walk.R1.
namespace OMA.R_ceil_hydra_walk_R1_H2_R1
open OMA.R_ceil_hydra_walk_R1

/-- Exclude a late odd multiple of three followed by another odd term
within four steps. Counts refer to the prefix strictly before j. -/
def H1 : Prop :=
  ∀ a c : ℕ → ℕ, a 0 = 1 → c 0 = 0 →
    (∀ n, 2*a (n+1) = 3*a n + a n%2) → (∀ n, c (n+1) = c n + a n%2) →
    ∀ j, j = 3*c j + 1 → a j%2 = 1 → 3 ∣ a j →
      ¬ ∃ t : ℕ, 1 ≤ t ∧ t ≤ 4 ∧ a (j+t)%2 = 1

/-- Two steps late forces a multiple of nine and a shorter return window. -/
def H2 : Prop :=
  ∀ a c : ℕ → ℕ, a 0 = 1 → c 0 = 0 →
    (∀ n, 2*a (n+1) = 3*a n + a n%2) → (∀ n, c (n+1) = c n + a n%2) →
    ∀ j, j = 3*c j + 2 → a j%2 = 1 → 9 ∣ a j →
      ¬ ∃ t : ℕ, 1 ≤ t ∧ t ≤ 2 ∧ a (j+t)%2 = 1

theorem main : H1 → H2 → OMA.R_ceil_hydra_walk_R1.H2 := by
  intro h₁ h₂ x hx hu hg m
  dsimp only
  intro hlo hhi
  obtain ⟨a,c,az,cz,ha,hc⟩ := orbit_exists
  have he := (coded a az ha x).mp ⟨hx,hu,hg⟩
  have hs := cumulative a az ha c cz hc x he (3*m)
  rw [hs] at hlo hhi
  let r := fun i : ℕ => 2*(x*(3/2)^i) - (a i : ℝ)
  have top (i : ℕ) : r i < 1 := sub_lt_iff_lt_add'.mpr (he i).2
  have bot (i : ℕ) : 0 ≤ r i := sub_nonneg.mpr (he i).1
  let n := 3*m
  change (m:ℝ)+4/3 ≤ 1+(c n:ℝ)+r n at hlo
  change 1+(c n:ℝ)+r n < (m:ℝ)+5/3 at hhi
  have cm : c n = m := by
    have l : (m:ℝ) < ((c n+1:ℕ):ℝ) := by push_cast; linarith only [hlo,top n]
    have u : (c n:ℝ) < ((m+1:ℕ):ℝ) := by push_cast; linarith only [hhi,bot n]
    have := Nat.cast_lt.mp l
    have := Nat.cast_lt.mp u
    omega
  rw [cm] at hlo
  have lb : 1/3 ≤ r n := by linarith only [hlo]
  have evenStep (i : ℕ) (hi : a i%2 = 0) : 2*r (i+1) = 3*r i := by
    have e := residue_step a ha x i
    rw [hi,Nat.cast_zero,sub_zero] at e
    exact e
  have oddStep (i : ℕ) (hi : a i%2 = 1) : 2*r (i+1) = 3*r i - 1 := by
    have e := residue_step a ha x i
    rw [hi,Nat.cast_one] at e
    exact e
  have two (i : ℕ) (hi : a i%2 = 0) (hj : a (i+1)%2 = 0) :
      4*r (i+2) = 9*r i := by
    linarith only [evenStep i hi,evenStep (i+1) hj]
  by_cases hn : a n%2 = 1
  · have ht := translate _ _ (he n)
    rw [hn,Nat.cast_one] at ht
    change 2*Int.fract (x*(3/2)^n) = r n + 1 at ht
    change 2 ≤ 3*Int.fract (x*(3/2)^n)
    linarith only [ht,lb]
  have e₀ : a n%2 = 0 := by omega
  have cn : c (n+1) = m := by rw [hc,e₀,cm,Nat.add_zero]
  have an := ha n
  exfalso
  by_cases h : a (n+1)%2 = 1
  · apply h₁ a c az cz ha hc (n+1) (by rw [cn]) h (by omega)
    by_contra hno
    have z (t : ℕ) (hl : 1 ≤ t) (ht : t ≤ 4) : a (n+1+t)%2 = 0 := by
      have : a (n+1+t)%2 ≠ 1 := fun ht' => hno ⟨t,hl,ht,ht'⟩
      omega
    linarith only [lb,evenStep n e₀,oddStep (n+1) h,
      two (n+2) (z 1 le_rfl (by decide)) (z 2 (by decide) (by decide)),
      two (n+4) (z 3 (by decide) (by decide)) (z 4 (by decide) le_rfl),top (n+6)]
  · have e₁ : a (n+1)%2 = 0 := by omega
    have c₂ : c (n+2) = m := by rw [hc (n+1),e₁,cn,Nat.add_zero]
    have a₁ := ha (n+1)
    have h₂' : a (n+2)%2 = 1 := by
      by_contra hf
      have e₂ : a (n+2)%2 = 0 := by omega
      linarith only [lb,two n e₀ e₁,evenStep (n+2) e₂,top (n+3)]
    have hd : 9 ∣ a (n+2) := by
      apply (show Nat.Coprime 9 4 by decide).dvd_of_dvd_mul_left
      rw [e₀, Nat.add_zero] at an
      rw [e₁, Nat.add_zero] at a₁
      refine ⟨a n, ?_⟩
      change 4 * a (n+1+1) = 9 * a n
      calc
        _ = 2 * (2 * a (n+1+1)) := by ring
        _ = 3 * (2 * a (n+1)) := by rw [a₁]; ring
        _ = 9 * a n := by rw [an]; ring
    apply h₂ a c az cz ha hc (n+2) (by rw [c₂]) h₂' hd
    by_contra hno
    have z₁ : a (n+3)%2 ≠ 1 := fun h' => hno ⟨1,le_rfl,by decide,h'⟩
    have z₂ : a (n+4)%2 ≠ 1 := fun h' => hno ⟨2,by decide,le_rfl,h'⟩
    linarith only [lb,two n e₀ e₁,oddStep (n+2) h₂',
      two (n+3) (by omega) (by change a (n+4)%2 = 0; omega),top (n+5)]

end OMA.R_ceil_hydra_walk_R1_H2_R1
