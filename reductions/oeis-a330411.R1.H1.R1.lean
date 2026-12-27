import OMAReductions.R_oeis_a330411_R1
import Mathlib

/-!
# A finite repetition test for the binary running modulus recursion
Source: https://oeis.org/A330411. Statement by @Jakeybakeypants.
Reference for comparison: Dearden and Metzger, Running Modulus Recursions,
J. Integer Sequences 13 (2010), Theorem 2 (rational digit series).
https://cs.uwaterloo.ca/journals/JIS/VOL13/Dearden/dearden3.pdf
Here we work with a single finite repetition and integer differences.
Normalization by @kimihiro64. Credit: @Zihanbubu.

H1 asks for just one sufficiently long finite match in the carry word.
H2 is a finite comparison lemma for arbitrary integer sequences.
On a nonvanishing orbit the state and its complement both stay positive.
Apply H2 to both to trap the p-shift difference strictly between 0 and p.
Two of its first p values then agree. The difference determines the next
carry, giving another match with strictly smaller shift. The length margin
p + 2*t makes the descent work without an infinite periodicity assumption.
-/

namespace OMA.R_oeis_a330411_R1_H1_R1
open Filter Finset OMA.S_oeis_a330411
open scoped Topology

def H1 : Prop :=
  ∀ (d : ℕ) (r : ℤ), 1 < d → 0 < r → r < (d : ℤ) →
    let f := z 2 (2*d) (2*r)
    let c := fun i : ℕ => if 2 * f i < (↑(i+1+2*d : ℕ) : ℤ) then (0 : ℤ) else 1
    ∃ s p t L : ℕ, 0 < p ∧ p + 2*t ≤ L ∧
      2*d + s + p + p*L < 2^t ∧ ∀ j < p*L, c (s+j) = c (s+p+j)

def H2 : Prop :=
  ∀ (p t : ℕ) (c D U : ℕ → ℤ), 0 < p →
    (∀ j ≤ 2*t, -((2 : ℤ)^t) < D j ∧ 0 < U j ∧ U j < (2 : ℤ)^t) →
    (∀ j < 2*t, 0 ≤ c j ∧ D (j+1) = 2*D j - (p : ℤ)*c j ∧
      (c j = 0 → 2*U j ≤ U (j+1))) → 0 < D 0

lemma collision {p : ℕ} (hp : 0 < p) (D : ℕ → ℤ)
    (hd : ∀ j < p, 0 < D j ∧ D j < (p : ℤ)) :
    ∃ a b : ℕ, a < b ∧ b < p ∧ D a = D b := by
  let g : Fin p → Fin (p-1) := fun j =>
    ⟨(D j.val).toNat-1, by have := hd j.val j.isLt; omega⟩
  obtain ⟨a, b, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp; omega)
  have hab : a.val ≠ b.val := fun h => hne (Fin.ext h)
  have eq : (D a.val).toNat-1 = (D b.val).toNat-1 := congrArg Fin.val he
  have ha := hd a.val a.isLt
  have hb := hd b.val b.isLt
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨a.val, b.val, h, b.isLt, by omega⟩
  · exact ⟨b.val, a.val, h, a.isLt, by omega⟩

lemma noMatch (h : H2) (n t L : ℕ) (u c : ℕ → ℤ)
    (hu : ∀ i : ℕ, 0 < u i ∧ u i < (n : ℤ) + i)
    (hc : ∀ i : ℕ, (c i = 0 ∨ c i = 1) ∧
      u (i+1) = 2*u i - (n + (i : ℤ) + 1)*c i) :
    ∀ p s : ℕ, 0 < p → p + 2*t ≤ L → n+s+p+p*L < 2^t →
      (∀ j < p*L, c (s+j) = c (s+p+j)) → False := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro s hp hL hmax matchc
    let D : ℕ → ℤ := fun j => u (s+p+j) - u (s+j)
    have recD (j : ℕ) (hj : j < p*L) :
        D (j+1) = 2*D j - p*c (s+j) := by
      dsimp [D]
      rw [← Nat.add_assoc, ← Nat.add_assoc, (hc (s+p+j)).2, (hc (s+j)).2, ← matchc j hj]
      push_cast
      ring
    have bound (j : ℕ) (hj : j + 2*t ≤ p*L) :
        0 < D j ∧ D j < (p : ℤ) := by
      have sz (v : ℕ) (hv : v ≤ 2*t) :
          (n : ℤ) + (s+p+(j+v) : ℕ) < (2 : ℤ)^t := by
        exact_mod_cast (show n + (s+p+(j+v)) < 2^t by omega)
      have lo : 0 < D (j+0) := by
        apply h p t (fun v => c (s+(j+v))) (fun v => D (j+v)) (fun v => u (s+(j+v))) hp
        · intro v hv
          dsimp [D]
          have a := hu (s+(j+v))
          have b := hu (s+p+(j+v))
          have e := sz v hv
          omega
        · intro v hv
          have a := hc (s+(j+v))
          refine ⟨by omega, recD (j+v) (by omega), ?_⟩
          intro hz
          rw [← Nat.add_assoc j v 1, ← Nat.add_assoc s (j+v) 1, a.2, hz]
          simp
      have hi : 0 < (p : ℤ) - D (j+0) := by
        apply h p t (fun v => 1-c (s+(j+v))) (fun v => (p : ℤ) - D (j+v))
          (fun v => (n : ℤ) + (s+(j+v) : ℕ) - u (s+(j+v))) hp
        · intro v hv
          dsimp [D]
          have a := hu (s+(j+v))
          have b := hu (s+p+(j+v))
          have e := sz v hv
          omega
        · intro v hv
          have a := hc (s+(j+v))
          refine ⟨by omega, ?_, ?_⟩
          · rw [← Nat.add_assoc j v 1, recD (j+v) (by omega)]
            ring
          · intro hz
            have hc1 : c (s+(j+v)) = 1 := by omega
            rw [← Nat.add_assoc j v 1, ← Nat.add_assoc s (j+v) 1, a.2, hc1, mul_one]
            omega
      exact ⟨lo, by simpa using sub_pos.mp hi⟩

    have one : L ≤ p*L := by simpa using Nat.mul_le_mul_right L hp
    obtain ⟨a,b,hab,hbp,eq⟩ := collision hp D (fun j hj => bound j (by omega))
    have lim : (b-a)*L + L ≤ p*L := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    have same (j : ℕ) (hj : j < (b-a)*L) (he : D (a+j) = D (b+j)) :
        c (s+(a+j)) = c (s+(b+j)) ∧ D (a+j+1) = D (b+j+1) := by
      have ha := recD (a+j) (by omega)
      have hb := recD (b+j) (by omega)
      have ra := bound (a+j+1) (by omega)
      have rb := bound (b+j+1) (by omega)
      rcases (hc (s+(a+j))).1 with ua | ua <;>
        rcases (hc (s+(b+j))).1 with ub | ub <;>
        rw [ua] at ha <;> rw [ub] at hb <;> simp only [mul_zero, mul_one] at ha hb <;> omega
    apply ih (b-a) (by omega) (s+a) (by omega) (by omega) (by omega)
    intro j hj
    have deq : D (a+j) = D (b+j) := by
      induction j with
      | zero => exact eq
      | succ j hrec => exact (same j (by omega) (hrec (by omega))).2
    rw [show s+a+(b-a)+j = s+(b+j) by omega, Nat.add_assoc s a j]
    exact (same j hj deq).1

theorem main : H1 → H2 → OMA.R_oeis_a330411_R1.H1 := by
  intro h h' d r hd hr hr'
  let u := z 2 (2*d) (2*r)
  let c := fun i : ℕ => if 2 * u i < (↑(i+1+2*d : ℕ) : ℤ) then (0 : ℤ) else 1
  by_cases hz : ∃ k, u k = 0
  · obtain ⟨k,hk⟩ := hz
    refine ⟨k, ?_⟩
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact hk
    | succ j _ ih => simp [z, ih]
  push Not at hz
  have hu (i : ℕ) : 0 < u i ∧ u i < (↑(2*d : ℕ) : ℤ) + i := by
    cases i with
    | zero => simp only [u, z]; omega
    | succ i =>
      have e : u (i+1) = (2 * u i) % (↑(i+1+2*d : ℕ) : ℤ) := by simp [u, z]
      have hp : 0 < (↑(i+1+2*d : ℕ) : ℤ) := by omega
      have hl := Int.emod_lt_of_pos (2*u i) hp
      have hn := Int.emod_nonneg (2*u i) hp.ne'
      have := hz (i+1)
      omega
  obtain ⟨s,p,t,L,hp,hL,hmax,hm⟩ := h d r hd hr hr'
  exfalso
  refine noMatch h' (2*d) t L u c hu ?_ p s hp hL hmax hm
  intro i
  have hi := hu i
  have e : u (i+1) = (2 * u i) % (↑(i+1+2*d : ℕ) : ℤ) := by simp [u, z]
  dsimp only [c]
  split
  · rw [e, Int.emod_eq_of_lt (by omega) (by omega)]
    simp
  · have he : (2 * u i) % (↑(i+1+2*d : ℕ) : ℤ) =
        2 * u i - (↑(i+1+2*d : ℕ) : ℤ) := by
      rw [← Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [e, he, mul_one]
    omega

end OMA.R_oeis_a330411_R1_H1_R1
