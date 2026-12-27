import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Short effective error-correcting codes for auxiliary traffic

Source: https://math.stackexchange.com/questions/107395 (Alexander Chervov, CC BY-SA)
Credit: @PianothShaveck

The question asks for practical research problems and specifically proposes
short codes for control messages. A quantitative design problem is to
maximize the probability of correct decoding at fixed short blocklength,
message count and measured error law. How can one find optimal small
decoders when the error law changes, for example to favor bursts?

Here is an exact benchmark for the author's example. The parameters are
our choice, as the question prescribes none. Use 57 uniform message bits,
63 transmitted bits, one block, and additive noise independent of the
message. Assume that no error has highest probability and all single
errors tie for second place. No independence of the errors within a block
is required. The decoder corrects one error and is optimal even against
nonlinear encoders and arbitrary deterministic decoders. In particular
the block error probability is 1 - w(0) - 63 q, where q is the probability
of each specific single error. This does not predict performance on a
particular network.

Construction: R. W. Hamming, Error detecting and error correcting codes
(1950), see also https://errorcorrectionzoo.org/c/hamming . Use each
nonzero six-bit column once. Subtract the error indexed by the syndrome.
The zero index denotes no flip. The codebook itself labels the messages,
with a bijection to 57-bit strings certified below. No novelty claimed.
-/

namespace OMA.S_mse_107395

abbrev Label := Fin 6 → ZMod 2
abbrev Position := {j : Label // j ≠ 0}
abbrev Word := Position → ZMod 2
abbrev Payload := Fin 57 → ZMod 2

def flipAt (i : Label) : Word := fun j => if j.val = i then 1 else 0

def syndrome (x : Word) : Label := ∑ j : Position, x j • j.val

def correct (y : Word) : Word := y - flipAt (syndrome y)

abbrev Message := {x : Word // syndrome x = 0}

/-- Sum over received words of the likelihood of each decoder's choice,
divided by the number of equiprobable messages. -/
noncomputable def success (w : Word → ℝ) (E : Message → Word) (D : Word → Message) : ℝ :=
  (∑ y : Word, w (y - E (D y))) / (2^57 : ℝ)

theorem main : Fintype.card Position = 63 ∧ Nonempty (Payload ≃ Message) ∧
    ∃ D : Word → Message, (∀ y, (D y).val = correct y) ∧
      (∀ m : Message, ∀ i : Label, D (m.val + flipAt i) = m) ∧
      ∀ (w : Word → ℝ) (q : ℝ), (∀ e, 0 ≤ w e) → (∑ e, w e) = 1 →
        q ≤ w 0 → (∀ e, e ≠ 0 → w e ≤ q) →
        (∀ i, i ≠ 0 → w (flipAt i) = q) →
        success w Subtype.val D = w 0 + 63 * q ∧
        ∀ (E' : Message → Word) (D' : Word → Message),
          success w E' D' ≤ success w Subtype.val D := by
  sorry

end OMA.S_mse_107395
