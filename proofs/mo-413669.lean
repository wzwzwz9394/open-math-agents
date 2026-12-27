import OMAStatements.S_mo_413669

namespace OMA.P_mo_413669

open OMA.S_mo_413669 List

theorem stab {Γ} : ∀ φ, IntND Γ (.imp (neg (neg (gg φ))) (gg φ))
  | .var _ | .disj _ _ =>
    .impI (.impI (.impE (.ax (.tail _ (.head _))) (.impI (.impE (.ax (.head _)) (.ax (by simp))))))
  | .bot => .impI (.impE (.ax (.head _)) (.impI (.ax (.head _))))
  | .imp _ ψ => .impI (.impI (.impE (stab ψ) (.impI (.impE (.ax (.tail _ (.tail _ (.head _))))
      (.impI (.impE (.ax (.tail _ (.head _))) (.impE (.ax (.head _)) (.ax (by simp)))))))))
  | .conj _ _ => by
    refine .impI (.conjI (.impE (stab _) ?_) (.impE (stab _) ?_)) <;>
      refine .impI (.impE (.ax (.tail _ (.head _))) (.impI (.impE (.ax (.tail _ (.head _))) ?_)))
    exact .conjE₁ (.ax (.head _))
    exact .conjE₂ (.ax (.head _))

theorem toInt {Γ φ Δ} : ClassND Γ φ → Γ.map gg <+ Δ → IntND Δ (gg φ)
  | .ax h, s => .ax (s.mem (mem_map_of_mem h))
  | .botE h, s => .botE (toInt h s)
  | .dne h, s => .impE (stab _) (toInt h s)
  | .impI h, s => .impI (toInt h (.cons_cons _ s))
  | .impE f a, s => .impE (toInt f s) (toInt a s)
  | .conjI a b, s => .conjI (toInt a s) (toInt b s)
  | .conjE₁ h, s => .conjE₁ (toInt h s)
  | .conjE₂ h, s => .conjE₂ (toInt h s)
  | .disjI₁ h, s | .disjI₂ h, s => .impI (.impE
      (by first | exact .conjE₁ (.ax (.head _)) | exact .conjE₂ (.ax (.head _))) (toInt h (.cons _ s)))
  | .disjE h a b, s => .impE (stab _) (.impI (.impE (toInt h (.cons _ s))
      (.conjI (.impI (.impE (.ax (.tail _ (.head _))) (toInt a (.cons_cons _ (.cons _ s)))))
        (.impI (.impE (.ax (.tail _ (.head _))) (toInt b (.cons_cons _ (.cons _ s))))))))

theorem equiv {Γ} : ∀ φ, ClassND Γ (.imp (gg φ) φ) ∧ ClassND Γ (.imp φ (gg φ))
  | .var _ => ⟨.impI (.dne (.ax (.head _))), .impI (.impI (.impE (.ax (.head _)) (.ax (by simp))))⟩
  | .bot | .imp _ _ | .conj _ _ => by
    constructor <;> (first
      | refine .impI (.impI (.impE ?_ (.impE (.ax (.tail _ (.head _))) (.impE ?_ (.ax (.head _))))))
      | refine .impI (.conjI (.impE ?_ (.conjE₁ (.ax (.head _)))) (.impE ?_ (.conjE₂ (.ax (.head _)))))
      | exact .impI (.ax (.head _))) <;> simp [equiv]
  | .disj φ ψ => ⟨.impI (.dne (.impI (.impE (.ax (.tail _ (.head _))) (.conjI
      (.impI (.impE (.ax (.tail _ (.head _))) (.disjI₁ (.impE (equiv φ).1 (.ax (.head _))))))
      (.impI (.impE (.ax (.tail _ (.head _))) (.disjI₂ (.impE (equiv ψ).1 (.ax (.head _)))))))))),
    .impI (.disjE (.ax (.head _))
      (.impI (.impE (.conjE₁ (.ax (.head _))) (.impE (equiv φ).2 (.ax (by simp)))))
      (.impI (.impE (.conjE₂ (.ax (.head _))) (.impE (equiv ψ).2 (.ax (by simp))))))⟩

theorem evalgg (v φ) : eval v (gg φ) = eval v φ := by
  induction φ <;> simp [gg, neg, eval, *]

end OMA.P_mo_413669

theorem OMA.solution : type_of% @OMA.S_mo_413669.main :=
  ⟨fun _ _ h => h.rec .ax (fun _ => .botE) (fun _ => .impI) (fun _ _ => .impE) (fun _ _ => .conjI)
    (fun _ => .conjE₁) (fun _ => .conjE₂) (fun _ => .disjI₁) (fun _ => .disjI₂) (fun _ _ _ => .disjE),
   fun _ _ h => OMA.P_mo_413669.toInt h (.refl _), OMA.P_mo_413669.equiv, OMA.P_mo_413669.stab,
   OMA.P_mo_413669.evalgg⟩
