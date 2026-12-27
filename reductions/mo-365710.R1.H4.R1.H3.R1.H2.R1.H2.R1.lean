import OMAReductions.R_mo_365710_R1_H4_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Matrix OMA.S_mo_365710 OMA.R_mo_365710_R1_H4_R1_H3_R1
open private U Sp image posCoordinate diffCoordinate contactPosition contactDerivative
  WeylSystem PairCentralizer SystemCentralizer from OMAReductions.R_mo_365710_R1_H4_R1_H3_R1

namespace OMA.R_mo_365710_R1_H4_R1_H3_R1_H2_R1_H2_R1

theorem diagonalMem {K : Type} [Field K] {m : ℕ} (i : Fin m) :
    fromBlocks (Matrix.single i.succ.succ i.succ.succ (1 : K)) 0 0
      (-Matrix.single i.succ.succ i.succ.succ 1) ∈ Sp K (m + 1 + 1) := by
  simp [blockMem, Matrix.transpose_single]

theorem scaledRootMem {K : Type} [Field K] {m : ℕ} (i : Fin m) :
    fromBlocks 0 (Matrix.single (0 : Fin (m + 1)).succ i.succ.succ (2 : K) +
      Matrix.single i.succ.succ (0 : Fin (m + 1)).succ 2) 0 0 ∈ Sp K (m + 1 + 1) := by
  simp [blockMem, Matrix.transpose_single, add_comm]

def H1 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (m : ℕ)
    (D : Type) [DivisionRing D] [Algebra K D]
    (f : U K (m + 1 + 1) →ₐ[K] D), Function.Injective f →
    let k (i : Fin m) : Sp K (m + 1 + 1) := ⟨_, diagonalMem i⟩
    let z (i : Fin m) : Sp K (m + 1 + 1) := ⟨_, scaledRootMem i⟩
    let pos (i : Fin m) := (posCoordinate f 0)⁻¹ * image f (z i) -
      contactPosition f i.succ * contactPosition f 0
    let der (i : Fin m) := (pos i)⁻¹ *
      (image f (k i) - contactPosition f i.succ * contactDerivative f i.succ)
    let A := PairCentralizer (posCoordinate f 0) (diffCoordinate f 0) ⊓
      SystemCentralizer (contactPosition f) (contactDerivative f)
    WeylSystem pos der ∧
      (∀ i, pos i ∈ A) ∧ (∀ i, der i ∈ A)

/-- The remaining rank is `(m + 1)^2 + 1`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (m : ℕ), 3 ≤ m + 1 + 1 →
    ∀ (D : Type) [DivisionRing D] [Algebra K D]
      (f : U K (m + 1 + 1) →ₐ[K] D), IsFractionEmbedding f.toRingHom →
      let k (i : Fin m) : Sp K (m + 1 + 1) := ⟨_, diagonalMem i⟩
      let z (i : Fin m) : Sp K (m + 1 + 1) := ⟨_, scaledRootMem i⟩
      let pos (i : Fin m) := (posCoordinate f 0)⁻¹ * image f (z i) -
        contactPosition f i.succ * contactPosition f 0
      let der (i : Fin m) := (pos i)⁻¹ *
        (image f (k i) - contactPosition f i.succ * contactDerivative f i.succ)
      let A := PairCentralizer (posCoordinate f 0) (diffCoordinate f 0) ⊓
        SystemCentralizer (contactPosition f) (contactDerivative f)
      let B := A ⊓ SystemCentralizer pos der
      ∃ p q : Fin ((m + 1) * (m + 1) + 1) → D, WeylSystem p q ∧
        (∀ i, p i ∈ B) ∧ (∀ i, q i ∈ B) ∧
        ∀ S : Subring D, Subring.center D ≤ S →
          (∀ i, pos i ∈ S) → (∀ i, der i ∈ S) →
          (∀ i, p i ∈ S) → (∀ i, q i ∈ S) → (∀ z ∈ S, z⁻¹ ∈ S) → A ≤ S

theorem main : H1 → H2 → OMA.R_mo_365710_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 K _ _ _ l hm D _ _ f hf
  cases l with
  | zero => omega
  | succ m =>
    let k (i : Fin m) : Sp K (m + 1 + 1) := ⟨_, diagonalMem i⟩
    let z (i : Fin m) : Sp K (m + 1 + 1) := ⟨_, scaledRootMem i⟩
    let pos (i : Fin m) := (posCoordinate f 0)⁻¹ * image f (z i) -
      contactPosition f i.succ * contactPosition f 0
    let der (i : Fin m) := (pos i)⁻¹ *
      (image f (k i) - contactPosition f i.succ * contactDerivative f i.succ)
    let A := PairCentralizer (posCoordinate f 0) (diffCoordinate f 0) ⊓
      SystemCentralizer (contactPosition f) (contactDerivative f)
    obtain ⟨hweyl, hpos, hder⟩ := h1 K m D f hf.1
    obtain ⟨p, q, hpq, hp, hq, hgen⟩ := h2 K m hm D f hf
    have h : ∃ u v : Fin (m + ((m + 1) * (m + 1) + 1)) → D, WeylSystem u v ∧
        (∀ i, u i ∈ A) ∧ (∀ i, v i ∈ A) ∧
        ∀ S : Subring D, Subring.center D ≤ S → (∀ i, u i ∈ S) → (∀ i, v i ∈ S) →
          (∀ z ∈ S, z⁻¹ ∈ S) → A ≤ S := by
      refine ⟨Fin.append pos p, Fin.append der q,
        appendWeyl hweyl hpq (fun i => (hp i).2) (fun i => (hq i).2), ?_, ?_, ?_⟩
      · intro i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simpa only [Fin.append_left] using hpos j
        · simpa [A, Fin.append_right] using (hp j).1
      · intro i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simpa only [Fin.append_left] using hder j
        · simpa [A, Fin.append_right] using (hq j).1
      · intro S hZ hu hv hi
        exact hgen S hZ (fun i => by simpa only [Fin.append_left] using hu (Fin.castAdd _ i))
          (fun i => by simpa only [Fin.append_left] using hv (Fin.castAdd _ i))
          (fun i => by simpa only [Fin.append_right] using hu (Fin.natAdd _ i))
          (fun i => by simpa only [Fin.append_right] using hv (Fin.natAdd _ i)) hi
    have hs : m + ((m + 1) * (m + 1) + 1) = (m + 1 + 1) * (m + 1) := by ring
    rw [hs] at h
    exact h

end OMA.R_mo_365710_R1_H4_R1_H3_R1_H2_R1_H2_R1
