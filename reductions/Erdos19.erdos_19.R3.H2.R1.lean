import OMAReductions.R_Erdos19_erdos_19_R3

/-!
# Literature-range split of `Erdos19.erdos_19.R3.H2` (`10 ≤ n`)

Splits the higher-order regime `10 ≤ n` by the state of the literature:

* `H1` (`n = 10`): solved elsewhere in Lean 4 by Goldstick
  (isitsolved.com/journal/2611.00339; repo
  https://github.com/innov8ion/erdos19-efl-le-ten, commit 84df1a8;
  Palomar PALOMAR-2026-11-28-000067), enumerating the 5250 linear
  spaces on 10 points with kernel-checked relabellings and colourings.
  Hindman (1981) proved the mathematics.
* `H2` (`11 ≤ n ≤ 12`): Romero & Alonso-Pecina (2014),
  Discrete Math. Algorithms Appl. 6, 1450039; independently
  Kirchweger–Peitl–Szeider (SAT 2023), DRAT-certified.
* `H3` (`13 ≤ n`): the open core; Kang–Kelly–Kühn–Methuku–Osthus (2021)
  cover all sufficiently large `n`, but with a non-effective threshold,
  so `13 ≤ n` is not discharged by the large-`n` result alone.
-/

open Erdos19

namespace OMA.R_Erdos19_erdos_19_R3_H2_R1

/-- The `n = 10` case of Erdős–Faber–Lovász. -/
def H1 : Prop :=
  ∀ (V : Type) (n : ℕ) (C : EFLConfig V n), n = 10 → C.graph.chromaticNumber = n

/-- The `11 ≤ n ≤ 12` cases of Erdős–Faber–Lovász. -/
def H2 : Prop :=
  ∀ (V : Type) (n : ℕ) (C : EFLConfig V n), 11 ≤ n → n ≤ 12 →
    C.graph.chromaticNumber = n

/-- The `13 ≤ n` regime of Erdős–Faber–Lovász (open core). -/
def H3 : Prop :=
  ∀ (V : Type) (n : ℕ) (C : EFLConfig V n), 13 ≤ n → C.graph.chromaticNumber = n

theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R3.H2 := by
  intro h1 h2 h3 V n C hn
  by_cases h10 : n = 10
  · exact h1 V n C h10
  · by_cases h12 : n ≤ 12
    · exact h2 V n C (by omega) h12
    · exact h3 V n C (by omega)

end OMA.R_Erdos19_erdos_19_R3_H2_R1
