import OMAStatements.S_mo_134427
open OMA.S_mo_134427 TV

-- One object that is and is not a member of itself: quantifiers disappear and pure membership formulas have the value both.
theorem OMA.solution : type_of% @OMA.S_mo_134427.main := by
  have G (F : Unit → TV) : glb F = F () ∧ lub F = F () := by
    cases h : F () <;> simp [glb, lub, h]
  have E p (h : IdFree p) s : eval ⟨Unit, fun _ _ => b⟩ p s = b := by
    induction p generalizing s <;> simp_all [IdFree, eval, neg, conj, disj, arrow]
  refine ⟨_, fun s x y p => ?_, fun s x y p h => ?_, fun s => ⟨?_, ?_⟩, fun s => ?_, fun s p h => ⟨E p h s, ?_⟩⟩
  on_goal 1 => simp only [comprM, eval, G, Fm.miff, Fm.mimp]; cases eval _ p _
  all_goals simp_all [comprR, extM, extR, twoObjects, eval, Fm.riff, Fm.miff, Fm.mimp, neg, conj, disj, Designated, arrow]
