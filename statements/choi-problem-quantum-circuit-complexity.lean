import Mathlib

/-!
# The Choi problem: isometry complexity against Choi-state complexity

Source: problem `choi-problem-quantum-circuit-complexity` of Left to Solve.

An isometry from `n` qubits to `m` qubits can be prepared by a circuit acting on the input
register and ancillas; its CHOI STATE, obtained by applying it to half of a maximally entangled
pair, can be prepared by a circuit that may also act on the reference half. Preparing the Choi
state is therefore no harder. Is it polynomially harder, that is, is the isometry cost bounded by
a polynomial in the Choi-state cost and the two register sizes? Only a bound exponential in the
magic of the Choi-state circuit is known.

Encoding of circuits. The gate set is Clifford plus `T`, as the entry fixes: the Hadamard, the
phase gate, the `T` gate and the controlled not, each on named wires. A state is an amplitude for
every assignment of bits to wires, which keeps the tensor structure implicit and avoids index
arithmetic on numbers; each gate acts by its matrix on its wire, the controlled not by permuting
assignments. The wires are the reference register, then the input register and the ancillas; the
ancillas start in the zero state and may be left in any state, and the output register is a choice
of `m` wires among the input register and the ancillas, which is what letting the circuit `produce
the register` means. A circuit NOT ACTING on the reference is one whose every gate touches no
reference wire.

Encoding of success. The reduced state on reference and output is written as a sum over pairs of
assignments agreeing on the environment, which is the partial trace. Closeness in TRACE DISTANCE
is written by its variational characterization: the distance is at most the accuracy exactly when
every operator between zero and one has expectation difference at most the accuracy. That avoids
eigenvalues of a matrix built from the circuit, which cannot be named before the circuit is, and
is an equivalence rather than a weakening. The accuracy is the entry's one third.

Encoding of the question. Rather than name the two costs as minima, the question is stated as an
implication between circuits: from ANY successful circuit with however many gates, one gets a
successful circuit NOT ACTING on the reference - with its own ancillas and output choice - whose
gate count is at most a fixed constant times a fixed power of the first count and the register
sizes. That is exactly a polynomial bound on the isometry cost by the Choi-state cost and needs no
attainment of either minimum.

`main` asserts the polynomial bound; a proof of its negation is a family of isometries whose Choi
states are cheap and which are themselves not.
-/

namespace OMA.S_choi_problem_quantum_circuit_complexity

open scoped Classical

/-- A gate of the Clifford plus `T` set on named wires. -/
inductive G (W : ℕ) where
  | hd : Fin W → G W
  | ph : Fin W → G W
  | tg : Fin W → G W
  | cx : Fin W → Fin W → G W

/-- The gate acts on the wire. -/
def touches {W : ℕ} : G W → Fin W → Prop
  | .hd q, w => w = q
  | .ph q, w => w = q
  | .tg q, w => w = q
  | .cx q r, w => w = q ∨ w = r

/-- The matrix of the Hadamard gate. -/
noncomputable def hmat (a b : Bool) : ℂ :=
  if a && b then -(1 / Real.sqrt 2 : ℝ) else (1 / Real.sqrt 2 : ℝ)

/-- The matrix of the phase gate. -/
noncomputable def pmat (a b : Bool) : ℂ := if a = b then (if a then Complex.I else 1) else 0

/-- The matrix of the `T` gate. -/
noncomputable def tmat (a b : Bool) : ℂ :=
  if a = b then (if a then Complex.exp (Complex.I * (Real.pi / 4)) else 1) else 0

/-- A one-qubit gate acting on one wire of a state. -/
noncomputable def ap1 {W : ℕ} (M : Bool → Bool → ℂ) (q : Fin W) (ps : (Fin W → Bool) → ℂ) :
    (Fin W → Bool) → ℂ :=
  fun f => ∑ b : Bool, M (f q) b * ps (Function.update f q b)

/-- One gate acting on a state. -/
noncomputable def step {W : ℕ} (g : G W) (ps : (Fin W → Bool) → ℂ) : (Fin W → Bool) → ℂ :=
  match g with
  | .hd q => ap1 hmat q ps
  | .ph q => ap1 pmat q ps
  | .tg q => ap1 tmat q ps
  | .cx q r => fun f => if f q then ps (Function.update f r (! f r)) else ps f

/-- A circuit acting on a state. -/
noncomputable def runC {W : ℕ} : List (G W) → ((Fin W → Bool) → ℂ) → (Fin W → Bool) → ℂ
  | [], ps => ps
  | g :: gs, ps => runC gs (step g ps)

/-- The reference wires. -/
def lw (n k : ℕ) : Fin n → Fin (n + (n + k)) := Fin.castAdd (n + k)

/-- The input-register wires. -/
def rw (n k : ℕ) : Fin n → Fin (n + (n + k)) := fun j => Fin.natAdd n (Fin.castAdd k j)

/-- The ancilla wires. -/
def aw (n k : ℕ) : Fin k → Fin (n + (n + k)) := fun i => Fin.natAdd n (Fin.natAdd n i)

/-- The output wires, chosen among the input register and the ancillas. -/
def ow {n k m : ℕ} (rs : Fin m → Fin (n + k)) : Fin m → Fin (n + (n + k)) :=
  fun i => Fin.natAdd n (rs i)

/-- The amplitude of each branch of a maximally entangled pair of `n` qubits. -/
noncomputable def amp (n : ℕ) : ℝ := Real.sqrt (((2 : ℝ) ^ n)⁻¹)

/-- The initial state: a maximally entangled pair and ancillas in the zero state. -/
noncomputable def init (n k : ℕ) : (Fin (n + (n + k)) → Bool) → ℂ :=
  fun f => if (∀ j : Fin n, f (lw n k j) = f (rw n k j)) ∧ (∀ i : Fin k, f (aw n k i) = false)
    then (amp n : ℂ) else 0

/-- The reduced state on the reference and output registers: the partial trace. -/
noncomputable def red {n k m : ℕ} (rs : Fin m → Fin (n + k))
    (ps : (Fin (n + (n + k)) → Bool) → ℂ)
    (x : Fin n → Bool) (y : Fin m → Bool) (x2 : Fin n → Bool) (y2 : Fin m → Bool) : ℂ :=
  ∑ f : Fin (n + (n + k)) → Bool, ∑ g : Fin (n + (n + k)) → Bool,
    if (∀ j : Fin n, f (lw n k j) = x j) ∧ (∀ i : Fin m, f (ow rs i) = y i) ∧
      (∀ j : Fin n, g (lw n k j) = x2 j) ∧ (∀ i : Fin m, g (ow rs i) = y2 i) ∧
      (∀ w : Fin (n + (n + k)),
        ((∀ j : Fin n, w ≠ lw n k j) ∧ ∀ i : Fin m, w ≠ ow rs i) → f w = g w)
    then ps f * (starRingEnd ℂ) (ps g) else 0

/-- The state of the Choi pair of an isometry. -/
noncomputable def chi {n m : ℕ} (V : (Fin m → Bool) → (Fin n → Bool) → ℂ) (x : Fin n → Bool)
    (y : Fin m → Bool) : ℂ :=
  (amp n : ℂ) * V y x

/-- The map is an isometry. -/
def IsIso {n m : ℕ} (V : (Fin m → Bool) → (Fin n → Bool) → ℂ) : Prop :=
  ∀ z z2 : Fin n → Bool,
    (∑ y : Fin m → Bool, (starRingEnd ℂ) (V y z) * V y z2) = if z = z2 then 1 else 0

/-- The reduced state is within the accuracy of the Choi state, in trace distance. -/
def Close {n m : ℕ} (rh : (Fin n → Bool) → (Fin m → Bool) → (Fin n → Bool) → (Fin m → Bool) → ℂ)
    (V : (Fin m → Bool) → (Fin n → Bool) → ℂ) (e : ℝ) : Prop :=
  ∀ M : (Fin n → Bool) → (Fin m → Bool) → (Fin n → Bool) → (Fin m → Bool) → ℂ,
    (∀ x y x2 y2, M x y x2 y2 = (starRingEnd ℂ) (M x2 y2 x y)) →
    (∀ v : (Fin n → Bool) → (Fin m → Bool) → ℂ,
      0 ≤ (∑ x, ∑ y, ∑ x2, ∑ y2, (starRingEnd ℂ) (v x y) * M x y x2 y2 * v x2 y2).re ∧
        (∑ x, ∑ y, ∑ x2, ∑ y2, (starRingEnd ℂ) (v x y) * M x y x2 y2 * v x2 y2).re ≤
          ∑ x, ∑ y, ‖v x y‖ ^ 2) →
    (∑ x, ∑ y, ∑ x2, ∑ y2,
      M x y x2 y2 * (rh x2 y2 x y - chi V x2 y2 * (starRingEnd ℂ) (chi V x y))).re ≤ e

/-- The circuit prepares the Choi state of the isometry on the reference and output registers. -/
def Succeeds {n m k : ℕ} (rs : Fin m → Fin (n + k)) (V : (Fin m → Bool) → (Fin n → Bool) → ℂ)
    (C : List (G (n + (n + k)))) : Prop :=
  Function.Injective rs ∧ Close (red rs (runC C (init n k))) V (1 / 3)

/-- The circuit does not act on the reference register. -/
def NoRef {n k : ℕ} (C : List (G (n + (n + k)))) : Prop :=
  ∀ g ∈ C, ∀ j : Fin n, ¬ touches g (lw n k j)

/-- The cost of an isometry is polynomially bounded by the cost of its Choi state. -/
theorem main :
    ∃ A e : ℕ, 1 ≤ A ∧
      ∀ (n m k : ℕ) (V : (Fin m → Bool) → (Fin n → Bool) → ℂ) (rs : Fin m → Fin (n + k))
        (C : List (G (n + (n + k)))), IsIso V → Succeeds rs V C →
        ∃ (k2 : ℕ) (rs2 : Fin m → Fin (n + k2)) (C2 : List (G (n + (n + k2)))),
          Succeeds rs2 V C2 ∧ NoRef C2 ∧ C2.length ≤ A * (C.length + n + m + 2) ^ e := by
  sorry

end OMA.S_choi_problem_quantum_circuit_complexity
