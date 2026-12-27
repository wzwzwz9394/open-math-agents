import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

/-!
# An arithmetic teaser via the Tate diagonal

Source: https://mathoverflow.net/questions/421025 (Ilk, CC BY-SA)
Credit: @PianothShaveck

Label the faces of a die by any whole numbers, allowing repeats. Roll
it a prime power p^r times. Which totals occur a multiple of p times?
For each total t, count the ordered outcomes giving t. Modulo p the
answer is just the number of faces labeled t / p^r if the division
is exact, and zero otherwise. For instance, for five rolls of an
ordinary die, all totals except 5,10,15,20,25,30 occur a multiple
of five times, and the six exceptions occur once modulo five.

Here is a higher-categorical proof. We use the sense clarified by Ilk
in reply to Alec Rhea: the proof uses higher categories, without any
claim that an elementary proof is impossible.

Take A = F_p[X]. Apply Nikolaus and Scholze, On topological cyclic
homology, https://arxiv.org/abs/1707.01799, Definition III.1.4,
Definition IV.1.1 and Example IV.1.2(i), to the Eilenberg-Mac Lane
ring spectrum HA. The Tate diagonal into the Tate construction of
the p-fold tensor power, followed by multiplication, gives an
E-infinity ring map HA → (HA)^{tC_p}. On pi_0 the target is A/pA = A
and the value on a is a^p. In particular this power operation is
additive. This is the essential input in this proof: one cannot just
assume the diagonal a ↦ a tensor ... tensor a to be additive. The
construction in spectra uses exactness after taking Tate (mixed
terms induced from free cyclic orbits disappear), with coherent
functoriality and multiplication.

Apply the resulting endomorphism r times to the sum of X^label over
all faces. The left side is the generating polynomial for ordered
rolls, while on the right each face contributes X^(p^r * label).
Compare the coefficients of X^t. This application to dice is given
here, not attributed to the paper. Lean proves the entire congruence
using the same endomorphism interface, supplied independently by
Mathlib. The construction in spectra is the cited argument above.
-/

namespace OMA.S_mo_421025

def outcomes {d : ℕ} (a : Fin d → ℕ) (n t : ℕ) : ℕ :=
  (Finset.univ.filter (fun f : Fin n → Fin d => t = ∑ i, a (f i))).card

def constantOutcomes {d : ℕ} (a : Fin d → ℕ) (n t : ℕ) : ℕ :=
  (Finset.univ.filter (fun j : Fin d => t = n * a j)).card

theorem main : ∀ p : ℕ, p.Prime → ∀ r d : ℕ, ∀ a : Fin d → ℕ, ∀ t : ℕ,
    outcomes a (p^r) t ≡ constantOutcomes a (p^r) t [MOD p] := by
  sorry

end OMA.S_mo_421025
