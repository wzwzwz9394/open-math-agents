import OMAReductions.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Candidate signer and signing verifier reduction for brace Pfaffian signing
(mo-403860.R1.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3).

The brace signer is the conditional composition of two polynomial-time stages,
glued by `OMA.R_mo_403860_R1_H2_R1_H2_R1.tm2_cond_comp`:
- H1 (candidate signer, ear decomposition): for every brace `B`, output
  `true :: encS S` for a `{-1,0,1}` signing `S` with the support of `B`, such that
  `S` is Pfaffian whenever `B` has any Pfaffian signing. (Little / Lovasz-Plummer:
  orient each ear of a bipartite ear decomposition so that its new nice cycle is
  oddly oriented; Pfaffian signings of a matching covered graph are unique up to
  determinant-preserving switching.)
- H2 (signing verifier, Robertson-Seymour-Thomas + Vazirani-Yannakakis): from the
  encoded signing alone, decide in polynomial time whether `det S` equals the number
  of perfect matchings of the brace, returning `true :: encS S` or `false :: []`.
-/

open OMA.S_mo_403860

namespace OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1

private def condComp (f g : List Bool → List Bool) : List Bool → List Bool :=
  fun s =>
    match f s with
    | false :: rest => rest
    | true :: rest => g rest
    | [] => []

private abbrev patS {n : ℕ} (B : Fin n → Fin n → Bool) (S : Fin n → Fin n → ℤ) : Prop :=
  ∀ i j, (B i j = false → S i j = 0) ∧ (B i j = true → S i j = 1 ∨ S i j = -1)

private abbrev okS {n : ℕ} (B : Fin n → Fin n → Bool) (S : Fin n → Fin n → ℤ) : Prop :=
  (∀ i j, (B i j = false → S i j = 0) ∧ (B i j = true → S i j = 1 ∨ S i j = -1)) ∧
    Matrix.det S = (matchings B : ℤ)

private abbrev encS {n : ℕ} (S : Fin n → Fin n → ℤ) : List Bool :=
  encode (fun (i : Fin n) (j : Fin (2 * n)) =>
    if h : j.1 < n then decide (S i ⟨j.1, h⟩ = 1) else decide (S i ⟨j.1 - n, by omega⟩ = -1))

private abbrev isBrace {n : ℕ} (B : Fin n → Fin n → Bool) : Prop :=
  4 ≤ n ∧ (∀ i, B i i = true) ∧
    (∀ i j, B i j = true → ∃ e : Fin n ≃ Fin n, (∀ t, B t (e t) = true) ∧ e i = j) ∧
    (∀ X : Finset (Fin n), 1 ≤ X.card → X.card + 2 ≤ n →
      X.card + 2 ≤ (Finset.univ.filter fun j => ∃ i ∈ X, B i j = true).card)

def H1 : Prop :=
  ∃ cand : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime id id cand) ∧
    ∀ (n : ℕ) (B : Fin n → Fin n → Bool), isBrace B →
      ∃ S : Fin n → Fin n → ℤ, patS B S ∧ ((∃ S', okS B S') → okS B S) ∧
        cand (encode B) = true :: encS S

def H2 : Prop :=
  ∃ ver : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime id id ver) ∧
    ∀ (n : ℕ) (B : Fin n → Fin n → Bool) (S : Fin n → Fin n → ℤ), isBrace B → patS B S →
      (okS B S ∧ ver (encS S) = true :: encS S) ∨
        (¬ okS B S ∧ ver (encS S) = false :: [])

theorem main : H1 → H2 → OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1.H3 := by
  rintro ⟨cand, ⟨hc_tm⟩, hc⟩ ⟨ver, ⟨hv_tm⟩, hv⟩
  unfold OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1.H3
  intro ok encS'
  refine ⟨condComp cand ver, OMA.R_mo_403860_R1_H2_R1_H2_R1.tm2_cond_comp hc_tm hv_tm, ?_⟩
  intro n B hn hdiag hcov hext
  obtain ⟨S, hpat, hpf, hceq⟩ := hc n B ⟨hn, hdiag, hcov, hext⟩
  have hcc : condComp cand ver (encode B) = ver (encS S) := by
    simp only [condComp, hceq]
  rcases hv n B S ⟨hn, hdiag, hcov, hext⟩ hpat with ⟨hok, hveq⟩ | ⟨hnok, hveq⟩
  · left
    exact ⟨S, hok, hcc.trans hveq⟩
  · right
    exact ⟨fun ⟨S', hS'⟩ => hnok (hpf ⟨S', hS'⟩), hcc.trans hveq⟩

end OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1
