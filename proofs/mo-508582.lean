import OMAStatements.S_mo_508582
open Nat.Partrec Code Encodable OMA.S_mo_508582

-- Part 1: f e = p applied to its own number, where p = e after d and d computes x ↦ (number of x applied to x).
-- Part 3: otherwise the union of the N i is the set of all non-halting programs, which is not r.e.
-- Parts 2 and 4 are instances of part 3 (constant family; programs c with encode c ≤ n still running after k steps, (n, k) ∈ B).
theorem OMA.solution : type_of% @OMA.S_mo_508582.main := by
  refine ⟨?_, and_left_comm.2 ((and_iff_left_of_imp fun t => ⟨fun N _ h a b => by
    simpa using t (fun _ => N) (Partrec.comp h .snd) fun _ c n k => b c ⟨n, a c k⟩, fun B y h => ?_⟩).2 fun N y h => ?_)⟩
  · obtain ⟨d, h⟩ := exists_code.1 (Nat.Partrec.of_primrec (Primrec.nat_iff.1 (Primrec.encode.comp
      (primrec₂_comp.comp (.ofNat Code) primrec_const))))
    have p := primrec₂_comp.comp .id (.const d)
    exact ⟨_, (primrec₂_comp.comp p (primrec_const.comp (Primrec.encode.comp p))).to_comp, fun e => by
      simp [Halts, eval, h, bind]; erw [Part.bind_some]⟩
  · by_contra! g
    obtain ⟨e, q⟩ := exists_code.1 y
    have u := Primrec.unpair.comp (.snd (α := Code))
    refine ComputablePred.halting_problem_not_re 0 ((Partrec.rfindOpt
      (f := fun c n => evaln n.unpair.1 e (encode (n.unpair.2, c))) (primrec_evaln.comp
      (((Primrec.fst.comp u).pair (.const e)).pair (Primrec.encode.comp ((Primrec.snd.comp u).pair .fst)))).to_comp).dom_re.of_eq
      fun c => .trans ?_ ⟨fun ⟨i, k⟩ => h i c k, g c⟩)
    have r i : c ∈ N i ↔ ∃ x s, x ∈ evaln s e (encode (i, c)) := by
      simp_rw [← evaln_complete, q]
      simp
    simp only [Nat.rfindOpt_dom, r]
    exact ⟨fun ⟨n, x, h⟩ => ⟨_, x, _, h⟩, fun ⟨i, x, s, h⟩ => ⟨s.pair i, x, by simpa⟩⟩
  · have u := Primrec.unpair.comp (.fst (β := Code))
    have ⟨c, a, b⟩ := t (fun i => {c | (encode c ≤ i.unpair.1 ∧ evaln i.unpair.2 c 0 = .none) ∧ i.unpair ∈ B})
      ((Partrec.cond (Primrec.and.comp (Primrec.nat_le.decide.comp (Primrec.encode.comp .snd) (Primrec.fst.comp u))
        (Primrec.eq.decide.comp (primrec_evaln.comp (((Primrec.snd.comp u).pair .snd).pair (.const 0))) (.const .none))).to_comp
        (Partrec.comp y u.to_comp) .none).dom_re.of_eq fun a => by
          simp [Bool.cond_eq_ite, apply_ite Part.Dom, Part.assert]) fun i c ⟨⟨l, m⟩, n⟩ o => by
        have ⟨x, y⟩ := Option.isSome_iff_exists.1 (Nat.sInf_mem
          ((evaln_complete.1 (Part.get_mem o)).imp fun _ => Option.isSome_of_mem))
        have := Finset.le_sup (f := fun i => time (Denumerable.ofNat Code i)) (Finset.mem_range_succ_iff.2 l)
        simp at this
        simpa [m] using evaln_mono (this.trans (h _ n)) y
    refine ⟨encode c, fun n l k m => b (n.pair k) ?_⟩
    simp [l, m]
    exact Option.eq_none_iff_forall_not_mem.2 fun x h => a (Part.dom_iff_mem.2 ⟨x, evaln_sound h⟩)
