import OMAReductions.R_oeis_a341037_R1_H2_R1_H1_R1
import Mathlib

/-!
# Two disjoint images for the decimal predecessor maps

Credit: @yi908478-oss with OpenAI Codex.
The maps F and G come from the reduction by @Zihanbubu.
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a341037.R1.H2.R1.H1.R1.lean

If F(z) = G(w), the decimal widths of z and w agree and w must be
three below its width. For w = F(y), this would make the width of y
divide 3(y - 1), which is impossible for y > 1.
-/

namespace DecimalSpread

def place (n : ℕ) : ℕ := 10 ^ (Nat.digits 10 n).length
def F (n : ℕ) : ℕ := n * (place n - 3)
def G (n : ℕ) : ℕ := n * (place n / 2 - 2)

theorem below (x : ℕ) : x < place x :=
  Nat.lt_base_pow_length_digits (by decide : 1 < 10)

theorem lenPos {x : ℕ} (hx : 1 ≤ x) : 1 ≤ (Nat.digits 10 x).length :=
  (Nat.lt_digits_length_iff (by decide : 1 < 10) x).mpr (by simpa using hx)

theorem wide {x : ℕ} (hx : 1 ≤ x) : 10 ≤ place x :=
  Nat.pow_le_pow_right (by decide : 0 < 10) (lenPos hx)

theorem placeMono : Monotone place := by
  intro x y h
  exact Nat.pow_le_pow_right (by decide : 0 < 10) (Nat.le_length_digits_le 10 x y h)

theorem strictF : StrictMono F := by
  intro x y h
  have hy := wide (show 1 ≤ y by omega)
  have hxy := placeMono h.le
  exact lt_of_le_of_lt
    (Nat.mul_le_mul_left x (show place x - 3 ≤ place y - 3 by omega))
    (Nat.mul_lt_mul_of_pos_right h (by omega))

theorem strictG : StrictMono G := by
  intro x y h
  have hy := wide (show 1 ≤ y by omega)
  have hxy := placeMono h.le
  exact lt_of_le_of_lt
    (Nat.mul_le_mul_left x (show place x / 2 - 2 ≤ place y / 2 - 2 by omega))
    (Nat.mul_lt_mul_of_pos_right h (by omega))

theorem leF {x : ℕ} (hx : 1 ≤ x) : x ≤ F x := by
  have := wide hx
  exact Nat.le_mul_of_pos_right x (by omega : 0 < place x - 3)

theorem leG {x : ℕ} (hx : 1 ≤ x) : x ≤ G x := by
  have := wide hx
  exact Nat.le_mul_of_pos_right x (by omega : 0 < place x / 2 - 2)

theorem gap {x : ℕ} (hx : 1 ≤ x) : G x < F x := by
  have := wide hx
  exact Nat.mul_lt_mul_of_pos_left (by omega : place x / 2 - 2 < place x - 3) hx

theorem small {x d : ℕ} (hx : x < 10 ^ d) : F x < 10 ^ (d * 2) := by
  have h : place x ≤ 10 ^ d :=
    Nat.pow_le_pow_right (by decide : 0 < 10)
      ((Nat.digits_length_le_iff (by decide : 1 < 10) x).mpr hx)
  rw [pow_mul, sq]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left x (show place x - 3 ≤ 10 ^ d by omega))
    (Nat.mul_lt_mul_of_pos_right hx (by positivity))

-- A smaller width would shrink both factors too much.
theorem samePlace {z w : ℕ} (hz : 1 ≤ z) (hw : 1 ≤ w) (he : F z = G w) :
    place z = place w := by
  have lt : z < w := by
    by_contra! le
    exact (ne_of_lt ((gap hw).trans_le (strictF.monotone le))) he.symm
  have hl := Nat.le_length_digits_le 10 z w lt.le
  by_cases eq : (Nat.digits 10 z).length = (Nat.digits 10 w).length
  · unfold place
    rw [eq]
  have hp : 10 ^ ((Nat.digits 10 z).length + 1) ≤ 10 ^ (Nat.digits 10 w).length :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ] at hp
  change place z * 10 ≤ place w at hp
  have := wide hw
  have hfac : place z - 3 < place w / 2 - 2 := by omega
  have hf : F z < G w :=
    (Nat.mul_lt_mul_of_pos_left hfac hz).trans_le
      (Nat.mul_le_mul_right _ lt.le)
  exact (ne_of_lt hf he).elim

-- With equal widths, the factor of F divides G(w), so it divides
-- twice G(w) plus w, and hence divides w itself.
theorem exceptional {z w : ℕ} (hz : 1 ≤ z) (hw : 1 ≤ w) (he : F z = G w) :
    w + 3 = place w := by
  have hD := samePlace hz hw he
  have hd : place w - 3 ∣ G w := by
    rw [← he]
    unfold F
    rw [hD]
    exact Nat.dvd_mul_left _ _
  have hw10 := wide hw
  have even : 2 * (place w / 2 - 2) + 1 = place w - 3 := by
    have hten : 10 ∣ place w := Nat.pow_dvd_pow 10 (lenPos hw)
    obtain ⟨r, hr⟩ := hten
    omega
  have dv : place w - 3 ∣ w := by
    apply (Nat.dvd_add_iff_right (Nat.dvd_mul_left_of_dvd hd 2)).mpr
    have eq : 2 * G w + w = w * (place w - 3) := by
      calc
        _ = w * (2 * (place w / 2 - 2) + 1) := by unfold G; ring
        _ = _ := by rw [even]
    rw [eq]
    exact Nat.dvd_mul_left _ _
  have hlo := Nat.le_of_dvd hw dv
  have hhi := below w
  by_contra hne
  have hrs : 0 < w - (place w - 3) := by omega
  have := Nat.le_of_dvd hrs (Nat.dvd_sub dv (Nat.dvd_refl _))
  omega

theorem noCollision {y z : ℕ} (hy : 7 ≤ y) (hz : 1 ≤ z) : F z ≠ G (F y) := by
  intro he
  have h₁ : 1 ≤ y := by omega
  have hyf := leF h₁
  have hD := exceptional hz (h₁.trans hyf) he
  have div : place y ∣ place (F y) :=
    Nat.pow_dvd_pow 10 (Nat.le_length_digits_le 10 y (F y) hyf)
  have hprod : F y + 3 * y = place y * y := by
    have hge : 3 ≤ place y := le_trans (by decide) (wide h₁)
    unfold F
    rw [Nat.mul_comm y, ← Nat.add_mul, Nat.sub_add_cancel hge]
  have hc : Nat.Coprime (place y) 3 :=
    Nat.Coprime.pow_left (Nat.digits 10 y).length (by decide : Nat.Coprime 10 3)
  have key : place y ∣ 3 * (y - 1) := by
    apply (Nat.dvd_add_iff_right div).mpr
    rw [show place (F y) + 3 * (y - 1) = place y * y by omega]
    exact Nat.dvd_mul_right _ _
  have := Nat.le_of_dvd (by omega : 0 < y - 1) (hc.dvd_of_dvd_mul_left key)
  have hlt := below y
  omega

end DecimalSpread

open DecimalSpread Finset

theorem OMA.solution : OMA.R_oeis_a341037_R1_H2_R1_H1_R1.H2 := by
  change ∀ (d : ℕ) (S : Finset ℕ), S ⊆ Ico 7 (10^d) →
    ∃ T : Finset ℕ, T ⊆ Ico 7 (10^(d*4)) ∧ 2*S.card ≤ T.card ∧
      ∀ x ∈ T, ∃ y ∈ S, x = F (F y) ∨ (x = G (F y) ∧ ∀ z : ℕ, 1 ≤ z → F z ≠ x)
  intro d S sub
  let P := fun y => F (F y)
  let Q := fun y => G (F y)
  have ok (y : ℕ) (hy : y ∈ S) :
      P y ∈ Ico 7 (10^(d*4)) ∧ Q y ∈ Ico 7 (10^(d*4)) := by
    obtain ⟨lo, hi⟩ := mem_Ico.mp (sub hy)
    have low := lo.trans (leF (by omega : 1 ≤ y))
    have pos : 1 ≤ F y := by omega
    have up := small (small hi)
    rw [Nat.mul_assoc d 2 2] at up
    exact ⟨mem_Ico.mpr ⟨low.trans (leF pos), up⟩,
      mem_Ico.mpr ⟨low.trans (leG pos), (gap pos).trans up⟩⟩
  have dis : Disjoint (S.image P) (S.image Q) := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨u, hu, e⟩ := mem_image.mp hx
    obtain ⟨y, hy, e'⟩ := mem_image.mp hx'
    have ulo : 1 ≤ u := le_trans (by decide) (mem_Ico.mp (sub hu)).1
    exact noCollision (mem_Ico.mp (sub hy)).1 (ulo.trans (leF ulo)) (e.trans e'.symm)
  refine ⟨S.image P ∪ S.image Q, ?_, ?_, ?_⟩
  · intro x hx
    rcases mem_union.mp hx with a | b
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp a
      exact (ok y hy).1
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp b
      exact (ok y hy).2
  · have ip : Function.Injective P := strictF.injective.comp strictF.injective
    have iq : Function.Injective Q := strictG.injective.comp strictF.injective
    rw [card_union_of_disjoint dis, card_image_of_injective _ ip, card_image_of_injective _ iq]
    omega
  · intro x hx
    rcases mem_union.mp hx with a | b
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp a
      exact ⟨y, hy, Or.inl rfl⟩
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp b
      exact ⟨y, hy, Or.inr ⟨rfl, fun _ hz => noCollision (mem_Ico.mp (sub hy)).1 hz⟩⟩
