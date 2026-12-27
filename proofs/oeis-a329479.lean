import OMAStatements.S_oeis_a329479

-- Original Lean proof: @justusklocke-cloud.
open OMA.S_oeis_a329479

-- Track the partial Horner evaluations. For arbitrary leading values
-- the recurrence has a correction depending only on evaluation at 2.
-- The two possible next bits preserve their total correction.
abbrev State := ZMod 3 × ZMod 3
def step (f : State) (b : Bool) : State := (1*f.1+bit b,2*f.2+bit b)
def G : ℕ → State → ℤ
  | 0, f => if f.1=0 ∧ f.2=0 then 1 else 0
  | n+1, f => G n (step f true) + G n (step f false)

theorem paths (n) (f : State) : G n f = ∑ w : Fin n → Bool,
    if evalBits (List.ofFn w) 1 f.1 = 0 ∧ evalBits (List.ofFn w) 2 f.2 = 0 then 1 else 0 := by
  induction n generalizing f with
  | zero => simp [G,evalBits]
  | succ n ih =>
    rw [G,← Fintype.sum_bool (fun b => G n (step f b))]
    simp_rw [ih]
    rw [← Fintype.sum_prod_type']
    apply Fintype.sum_equiv (Fin.consEquiv fun _ => Bool)
    intro p
    simp only [Fin.consEquiv,Equiv.coe_fn_mk,List.ofFn_cons]
    rfl

def bias (f : State) := (f.2.val:ℤ) - 1

set_option maxHeartbeats 800000 in
theorem recG (n : ℕ) : ∀ f,
    G (n+8) f = 2*G (n+7) f + 2*G (n+6) f - 5*G (n+5) f - 2*G (n+4) f +
      10*G (n+3) f - 4*G (n+2) f - 4*G (n+1) f + 8*G n f + bias f := by
  induction n with
  | zero => decide
  | succ n ih =>
    intro f
    have e k : G (n+1+k) f = G (n+k) (step f true) + G (n+k) (step f false) := by
      rw [Nat.succ_add,G]
    have b : ∀ f, bias (step f true) + bias (step f false) = bias f := by decide
    have z : G (n+1) f = G n (step f true) + G n (step f false) := rfl
    simp only [e,z,ih]
    rw [← b f]
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a329479.main := by
  intro n
  have t (l) : (∀ x : ZMod 3, x * evalBits l x 1 = 0) ↔
      evalBits l 1 1 = 0 ∧ evalBits l 2 1 = 0 := by
    constructor
    · exact fun h => ⟨by simpa using h 1,(show ∀ e : ZMod 3, 2*e=0 → e=0 by decide) _ (h 2)⟩
    · rintro ⟨a,b⟩ x
      rcases (show ∀ x : ZMod 3, x=0 ∨ x=1 ∨ x=2 by decide) x with rfl|rfl|rfl <;> simp [a,b]
  simpa only [paths,a,t,show bias (1,1) = 0 by decide,add_zero] using recG n (1,1)
