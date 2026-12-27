import OMAStatements.S_single_axiom_implication_falsum_19

-- Credit: @TeranUpchurch
-- Source: https://lefttosolve.com/r/129376#proofs/single-axiom-implication-falsum-19.lean
-- Shorter proof by @micmor624. We use TeranUpchurch’s grammar, with false → false as the witness.
-- Cut needs recursion only under lift, where the antecedent strictly decreases.

open OMA.S_single_axiom_implication_falsum_19 F

private inductive Safe : F → Prop
  | keep {a b c : F} : Safe (C (C a b) (C c (C a b)))
  | pass {a b c : F} : Safe (C a (C (C b a) (C c a)))
  | left {a b c d e : F} : Safe (C (C (C a (C (C (C b c) k) d)) b) (C e b))
  | ax {a b c d e : F} : Safe (C (C (C (C (C a b) k) c) d) (C (C d a) (C e a)))
  | copy {a b c d e : F} : Safe (C (C (C (C a b) (C c b)) (C b d)) (C e (C b d)))
  | both {a b c d e g : F} : Safe (C (C (C (C a (C (C (C b c) k) d))
                  (C e (C (C (C b c) k) d))) b) (C g b))
  | pad {t x : F} : Safe t → Safe (C x t)
  | lift {t d e : F} : Safe t → Safe (C (C t d) (C e d))

variable {a b : F}

private theorem shape (h : Safe (C a b)) : ∃ x y, b = C x y := by
  cases h with
  | pad t => cases t <;> exact ⟨_, _, rfl⟩
  | _ => exact ⟨_, _, rfl⟩

private theorem cut {a b : F} (h : Safe (C a b)) (u : Safe a) : Safe b := by
  match h with
  | .keep => exact .pad u
  | .pass => exact .pad (.pad u)
  | .pad t => exact t
  | .lift t => exact .pad (cut u t)
  | .left | .both => cases u with
    | pad t => exact .pad t
  | .ax =>
    match u with
    | .pad t => exact .lift t
    | .keep => exact .left
    | .pass => exact .both
    | .ax => exact .copy
    | .lift t => obtain ⟨_, _, e⟩ := shape t; cases e
  | .copy =>
    apply Safe.pad
    match u with
    | .pad t => exact t
    | .keep => exact .pass
    | .copy => exact .keep
    | .lift t => obtain ⟨_, _, e⟩ := shape t; cases e; exact .keep
termination_by a

private theorem safe (p : Thm F17 a) : Safe a := by
  induction p with
  | ax s => exact .ax
  | mp _ _ f x => exact cut f x

theorem OMA.disproof : ¬ (type_of% @OMA.S_single_axiom_implication_falsum_19.main) := by
  intro h
  obtain ⟨_, _, e⟩ := shape (safe (h (C k k) ⟨trivial, trivial⟩ (fun _ => rfl)))
  cases e
