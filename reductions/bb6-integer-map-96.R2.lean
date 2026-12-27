import OMAStatements.S_bb6_integer_map_96
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Nat.Basic

-- Reduction bb6-integer-map-96.R2
-- Credit: @sturdy4days
-- Source: https://github.com/google-deepmind/cryptids/blob/main/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_HHH1RD.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/353249 (R1 by @survexman)
-- C(a,b,d) represents 1^a (10)^b A> 1^d, with arbitrary zero padding.
-- H1 specifies local sweeps without truncated differences. In particular at
-- b = d-1, d >= 2 the new right run has length 1.
-- H2 is purely arithmetic. D drains the first counter. At the section a=0
-- we combine all consecutive doubling steps in a single jump. The proof
-- below also supplies the prefix from the blank tape to the seed (1,57).

namespace OMA.R_bb6_integer_map_96_R2
open OMA.S_bb6_integer_map_96

def H1 : Prop :=
  let c := fun a b d i j : ℕ => (⟨.A, (List.replicate b [Symbol.s0, Symbol.s1]).flatten ++
    List.replicate a .s1 ++ List.replicate i .s0,
    (List.replicate d Symbol.s1 ++ List.replicate j Symbol.s0).headD .s0,
    (List.replicate d Symbol.s1 ++ List.replicate j Symbol.s0).tail⟩ : Cfg)
  let R := fun a b d x y z : ℕ => ∀ i j : ℕ, ∃ m i' j' : ℕ, 0 < m ∧
    (fun o : Option Cfg => o.bind step)^[m] (some (c a b d i j)) = some (c x y z i' j')
  (∀ a b, R a b 0 (a+1) 0 (2*b+2)) ∧
  (∀ a b d, R (a+3) b (d+1) a (b+2) d) ∧
  (∀ b d, R 2 b (d+1) 0 (b+1) d) ∧
  (∀ b d, R 1 (b+1) (d+1) 1 (b+3) d) ∧
  (∀ d, R 1 0 (d+1) 0 0 (d+3)) ∧
  R 0 0 1 0 2 5 ∧
  (∀ b, R 0 (b+1) 1 0 2 (2*b+3)) ∧
  (∀ r s, R 0 (r+s+1) (s+2) (3*s+2) 3 (2*r+1)) ∧
  (∀ b, R 0 b (b+3) (3*b+2) 0 6) ∧
  (∀ b, R 0 b (b+4) (3*b+4) 0 4) ∧
  (∀ b k, R 0 b (b+5+k) (3*b+3) 2 k)

def H2 : Prop :=
  ∃ D : ℕ → ℕ → ℕ → ℕ × ℕ,
    (∀ b d, D 0 b d = (b,d)) ∧
    (∀ b, D 1 b 0 = (1,2*b+1)) ∧
    (∀ d, D 1 0 (d+1) = (0,d+3)) ∧
    (∀ b d, D 1 (b+1) (d+1) = (1,2*b+4*d+7)) ∧
    (∀ b d, D 2 b (d+1) = (b+1,d)) ∧
    (∀ a b d, D (a+3) b (d+1) = D a (b+2) d) ∧
    (∀ a b, D (a+2) b 0 = D a 2 (2*b+1)) ∧
    ∃ P : ℕ × ℕ → Prop, P (1,57) ∧
      ∀ b d, P (b,d) → d ≠ b+2 ∧
        if 2*b+6 ≤ d then
          ∃ n x y : ℕ, 0 < n ∧ x+4 = (b+4)*2^n ∧
            y+2*x = d+2*b+2*n ∧ y < 2*x+6 ∧ P (x,y)
        else if d = 0 then P (0,2*b+4)
        else if d = 1 then P (2,if b = 0 then 5 else 2*b+1)
        else if d ≤ b+1 then P (D (3*d-4) 3 (2*b+3-2*d))
        else if d = b+3 then P (D (3*b+2) 0 6)
        else if d = b+4 then P (D (3*b+4) 0 4)
        else P (D (3*b+3) 2 (d-(b+5)))

section
variable {R : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop}
  (tr : ∀ {a b d x y z u v w}, R a b d x y z → R x y z u v w → R a b d u v w)
  (empty : ∀ a b, R a b 0 (a+1) 0 (2*b+2))
  (diag : ∀ a b d, R (a+3) b (d+1) a (b+2) d)
  (two : ∀ b d, R 2 b (d+1) 0 (b+1) d)
  (one : ∀ b d, R 1 (b+1) (d+1) 1 (b+3) d)
  (oneZero : ∀ d, R 1 0 (d+1) 0 0 (d+3))

include tr one in
lemma sweep (b d : ℕ) : R 1 (b+1) (d+1) 1 (b+2*d+3) 0 := by
  induction d generalizing b with
  | zero => exact one b 0
  | succ d ih =>
    have h := tr (one b (d+1)) (ih (b+2))
    rw [show b+2+2*d+3 = b+2*(d+1)+3 by omega] at h
    exact h

include tr empty diag two one oneZero in
lemma drain (D : ℕ → ℕ → ℕ → ℕ × ℕ)
    (z0 : ∀ b d, D 0 b d = (b,d))
    (z1 : ∀ b, D 1 b 0 = (1,2*b+1))
    (z2 : ∀ d, D 1 0 (d+1) = (0,d+3))
    (z3 : ∀ b d, D 1 (b+1) (d+1) = (1,2*b+4*d+7))
    (z4 : ∀ b d, D 2 b (d+1) = (b+1,d))
    (z5 : ∀ a b d, D (a+3) b (d+1) = D a (b+2) d)
    (z6 : ∀ a b, D (a+2) b 0 = D a 2 (2*b+1))
    (a b d : ℕ) (ha : 0 < a) : R a b d 0 (D a b d).1 (D a b d).2 := by
  induction a using Nat.strong_induction_on generalizing b d with
  | h a ih =>
    match a, d with
    | 0, _ => omega
    | 1, 0 =>
      rw [z1]
      exact tr (empty 1 b) (two 0 (2*b+1))
    | 1, d+1 =>
      cases b with
      | zero =>
        rw [z2]
        exact oneZero d
      | succ b =>
        rw [z3]
        have h := tr (sweep (R := R) tr one b d)
          (tr (empty 1 (b+2*d+3)) (two 0 (2*(b+2*d+3)+1)))
        rw [show 2*(b+2*d+3)+1 = 2*b+4*d+7 by omega] at h
        exact h
    | a+2, 0 =>
      rw [z6]
      have h := tr (empty (a+2) b) (diag a 0 (2*b+1))
      by_cases h0 : a = 0
      · subst a
        rw [z0]
        exact h
      · exact tr h (ih a (by omega) 2 (2*b+1) (by omega))
    | 2, d+1 =>
      rw [z4]
      exact two b d
    | a+3, d+1 =>
      rw [z5]
      by_cases h0 : a = 0
      · subst a
        rw [z0]
        exact diag 0 b d
      · exact tr (diag a b d) (ih a (by omega) (b+2) d (by omega))

include tr diag in
lemma diagonal (a b d t : ℕ) :
    0 < t → R (a+3*t) b (d+t) a (b+2*t) d := by
  induction t generalizing b with
  | zero => omega
  | succ t ih =>
    intro _
    have h := diag (a+3*t) b (d+t)
    rw [show a+3*t+3 = a+3*(t+1) by omega] at h
    cases t with
    | zero => exact h
    | succ t =>
      have l := tr h (ih (b+2) (by omega))
      rw [show b+2+2*(t+1) = b+2*(t+1+1) by omega] at l
      exact l

include tr diag in
lemma launch (wide : ∀ b k, R 0 b (b+5+k) (3*b+3) 2 k) (b y : ℕ) :
    R 0 b (y+2*b+6) 0 (2*b+4) y := by
  have h := wide b (y+(b+1))
  rw [show b+5+(y+(b+1)) = y+2*b+6 by omega, show 3*b+3 = 0+3*(b+1) by omega] at h
  have s := tr h (diagonal (R := R) tr diag 0 2 y (b+1) (by omega))
  rw [show 2+2*(b+1) = 2*b+4 by omega] at s
  exact s

-- Prove a closed expression for the entire doubling phase, working from
-- its endpoint backwards. No lower bound on an intermediate d is needed.
include tr in
lemma launchMany (go : ∀ b y, R 0 b (y+2*b+6) 0 (2*b+4) y)
    (n b d x y : ℕ) (hn : 0 < n)
    (hx : x+4 = (b+4)*2^n) (hy : y+2*x = d+2*b+2*n) :
    R 0 b d 0 x y := by
  induction n generalizing x y with
  | zero => omega
  | succ n ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc] at hx
    cases n with
    | zero =>
      simp only [Nat.pow_zero, Nat.mul_one] at hx
      rw [show x = 2*b+4 by omega, show d = y+2*b+6 by omega]
      exact go b y
    | succ n =>
      have lo : 4 ≤ (b+4)*2^(n+1) := by
        exact Nat.le_trans (show 4 ≤ b+4 by omega)
          (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
      obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le lo
      have h := ih w (y+2*w+6) (by omega) (by omega) (by omega)
      rw [show x = 2*w+4 by omega]
      exact tr h (go w y)
end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/bb6-integer-map-96.R1.lean#L18-L22 (via LTS Wiki)
theorem run_add (N m : ℕ) :
    run (N + m) = (fun o : Option Cfg => o.bind step)^[m] (run N) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← Nat.add_assoc, Function.iterate_succ_apply', ← ih]; rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/bb6-integer-map-96.R1.lean#L24-L27 (via LTS Wiki)
theorem iter_none (m : ℕ) : (fun o : Option Cfg => o.bind step)^[m] none = none := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih]; rfl

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → type_of% @OMA.S_bb6_integer_map_96.main := by
  intro h1 h2
  let c := fun a b d i j : ℕ => (⟨.A, (List.replicate b [Symbol.s0, Symbol.s1]).flatten ++
    List.replicate a .s1 ++ List.replicate i .s0,
    (List.replicate d Symbol.s1 ++ List.replicate j Symbol.s0).headD .s0,
    (List.replicate d Symbol.s1 ++ List.replicate j Symbol.s0).tail⟩ : Cfg)
  let R := fun a b d x y z : ℕ => ∀ i j : ℕ, ∃ m i' j' : ℕ, 0 < m ∧
    (fun o : Option Cfg => o.bind step)^[m] (some (c a b d i j)) = some (c x y z i' j')
  have tr : ∀ {a b d x y z u v w}, R a b d x y z → R x y z u v w → R a b d u v w := by
    intro a b d x y z u v w r s i j
    obtain ⟨l, i₁, j₁, hl, h⟩ := r i j
    obtain ⟨m, i₂, j₂, hm, k⟩ := s i₁ j₁
    exact ⟨m+l, i₂, j₂, by omega, by rw [Function.iterate_add_apply, h, k]⟩
  obtain ⟨empty, diag, two, one, oneZero, init, lone, small, extra3, extra4, wide⟩ := h1
  obtain ⟨D, z0, z1, z2, z3, z4, z5, z6, P, seed, keep⟩ := h2
  have finish := drain (R := R) tr empty diag two one oneZero D z0 z1 z2 z3 z4 z5 z6
  have go := launch (R := R) tr diag wide
  -- This prefix reaches the recurrent two-counter regime without using P.
  have startPath : R 0 0 0 0 1 57 := by
    have r0 : R 0 0 0 0 0 4 := tr (empty 0 0) (oneZero 1)
    have r1 : R 0 0 4 0 1 17 := by
      have e : D 4 0 4 = (1,17) := (z5 1 0 3).trans (z3 1 2)
      have h := finish 4 0 4 (by decide)
      rw [e] at h
      exact tr (extra4 0) h
    have r2 : R 0 6 9 0 2 25 := by
      have h := diagonal (R := R) tr diag 2 0 0 6 (by decide)
      exact tr (extra3 6) (tr h (tr (empty 2 12) (diag 0 0 25)))
    have r3 : R 0 8 15 0 1 57 := by
      have h := diagonal (R := R) tr diag 21 2 0 2 (by decide)
      have g := diagonal (R := R) tr diag 1 0 7 7 (by decide)
      have t := finish 1 14 7 (by decide)
      rw [z3 13 6] at t
      exact tr (wide 8 2) (tr h (tr (empty 21 6) (tr g t)))
    exact tr r0 (tr r1 (tr (go 1 9) (tr r2 (tr (go 2 15) r3))))
  have progress : ∀ b d, P (b,d) → ∃ x y, P (x,y) ∧ R 0 b d 0 x y := by
    intro b d hp
    obtain ⟨safe, hk⟩ := keep b d hp
    split at hk
    · obtain ⟨n, x, y, hn, hx, hy, _, p⟩ := hk
      exact ⟨x,y,p,launchMany (R := R) tr go n b d x y hn hx hy⟩
    split at hk
    · subst d
      exact ⟨_, _, hk, tr (empty 0 b) (oneZero (2*b+1))⟩
    split at hk
    · subst d
      cases b with
      | zero => exact ⟨_, _, hk, init⟩
      | succ b =>
        rw [if_neg (by omega : b+1 ≠ 0), show 2*(b+1)+1 = 2*b+3 by omega] at hk
        exact ⟨_, _, hk, lone b⟩
    have close : ∀ a u v, 0 < a → R 0 b d a u v → P (D a u v) →
        ∃ x y, P (x,y) ∧ R 0 b d 0 x y := by
      intro a u v ha hv h
      exact ⟨_, _, h, tr hv (finish a u v ha)⟩
    split at hk
    · refine close _ _ _ (by omega) ?_ hk
      have h := small (b+1-d) (d-2)
      rw [show b+1-d+(d-2)+1 = b by omega, show d-2+2 = d by omega,
        show 3*(d-2)+2 = 3*d-4 by omega, show 2*(b+1-d)+1 = 2*b+3-2*d by omega] at h
      exact h
    split at hk
    · subst d
      exact close _ _ _ (by omega) (extra3 b) hk
    split at hk
    · subst d
      exact close _ _ _ (by omega) (extra4 b) hk
    · have h := wide b (d-(b+5))
      rw [show b+5+(d-(b+5)) = d by omega] at h
      exact close _ _ _ (by omega) h hk
  have far : ∀ n : ℕ, ∃ N b d i j, n ≤ N ∧ P (b,d) ∧ run N = some (c 0 b d i j) := by
    intro n
    induction n with
    | zero =>
      obtain ⟨m,i,j,_,h⟩ := startPath 0 0
      exact ⟨0+m,1,57,i,j,Nat.zero_le _,seed,by rw [run_add]; exact h⟩
    | succ n ih =>
      obtain ⟨N,b,d,i,j,hn,hp,hr⟩ := ih
      obtain ⟨x,y,hq,r⟩ := progress b d hp
      obtain ⟨m,u,v,hm,h⟩ := r i j
      exact ⟨N+m,x,y,u,v,by omega,hq,by rw [run_add,hr,h]⟩
  intro n stop
  obtain ⟨N,b,d,i,j,hn,_,h⟩ := far n
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [run_add,stop,iter_none] at h
  contradiction

end OMA.R_bb6_integer_map_96_R2
