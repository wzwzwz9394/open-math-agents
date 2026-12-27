import OMAReductions.R_Erdos1013_erdos_1013_parts_ii_R3_H2_R1

/-! Monotonicity of the minimum order via Mycielski graphs and color class deletion. -/

open SimpleGraph Erdos1013

namespace TriangleStep

variable {V : Type} (G : SimpleGraph V)

-- False marks original vertices, true marks their independent copies.
private def liftGraph : SimpleGraph (Option (V × Bool)) where
  Adj
    | none, none => False
    | none, some p => p.2 = true
    | some p, none => p.2 = true
    | some p, some q => G.Adj p.1 q.1 ∧ (p.2 = false ∨ q.2 = false)
  symm := by
    constructor
    rintro (_ | x) (_ | y) h
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩
  loopless := by
    constructor
    rintro (_ | x) h
    · exact h
    · exact h.1.ne rfl

private lemma free (hg : G.CliqueFree 3) : (liftGraph G).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨a,b,c,hab,hac,hbc,-⟩ := is3Clique_iff.mp hs
  cases a <;> cases b <;> cases c <;> simp [liftGraph] at hab hac hbc
  · grind
  · grind
  · grind
  · exact hg _ (is3Clique_triple_iff.mpr ⟨hab.1,hac.1,hbc.1⟩)

private lemma number {k : ℕ} (hk : G.chromaticNumber = k) :
    (liftGraph G).chromaticNumber = ↑k + 1 := by
  rw [chromaticNumber_eq_iff_colorable_not_colorable]
  have hc := chromaticNumber_le_iff_colorable.mp hk.le
  obtain ⟨C⟩ := hc
  constructor
  · refine ⟨Coloring.mk (fun x => match x with
      | none => Fin.last k
      | some p => (C p.1).castSucc) ?_⟩
    rintro (_ | x) (_ | y) h
    · exact False.elim h
    · exact (Fin.castSucc_ne_last _).symm
    · exact Fin.castSucc_ne_last _
    · exact fun e => C.valid h.1 (Fin.castSucc_injective _ e)
  · rintro ⟨D⟩
    let f := fun v : V => if D (some (v,false)) = D none then
      D (some (v,true)) else D (some (v,false))
    have hf : ∀ {v w : V}, G.Adj v w → f v ≠ f w := by
      intro v w h
      have h₀ := D.valid (v := some (v,false)) (w := some (w,false)) ⟨h,.inl rfl⟩
      unfold f
      split <;> split
      · grind
      · exact D.valid ⟨h,.inr rfl⟩
      · exact D.valid ⟨h,.inl rfl⟩
      · exact h₀
    obtain ⟨v,hv⟩ := (chromaticNumber_eq_iff_forall_surjective
      (show G.Colorable k from ⟨C⟩)).mp hk (Coloring.mk f hf) (D none)
    change f v = D none at hv
    unfold f at hv
    split at hv
    · exact D.valid (v := some (v,true)) (w := none) rfl hv
    · contradiction

private lemma finiteForm [Fintype V] {k : ℕ} (hg : G.CliqueFree 3)
    (hk : G.chromaticNumber = k) :
    ∃ H : SimpleGraph (Fin (Fintype.card V)), H.CliqueFree 3 ∧ H.chromaticNumber = k := by
  let e := (Fintype.equivFin V).symm
  exact ⟨G.comap e, hg.comap ⟨(Iso.comap e G).toCopy⟩,
    (chromaticNumber_congr (Iso.comap e G)).trans hk⟩

private lemma witness (k : ℕ) :
    ∃ n : ℕ, ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.chromaticNumber = k := by
  induction k with
  | zero =>
    exact ⟨0, ⊥, cliqueFree_bot (by decide), by simp [chromaticNumber_eq_zero_of_isEmpty]⟩
  | succ k ih =>
    obtain ⟨n,G,hg,hk⟩ := ih
    exact ⟨_, finiteForm _ (free G hg) (by rw [Nat.cast_succ]; exact number G hk)⟩

end TriangleStep

open TriangleStep

theorem OMA.solution : OMA.R_Erdos1013_erdos_1013_parts_ii_R3_H2_R1.H2 := by
  classical
  apply monotone_nat_of_le_succ
  intro k
  obtain ⟨G,hg,hk⟩ := Nat.sInf_mem (show
    {n : ℕ | ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.chromaticNumber = ↑(k+1 : ℕ)}.Nonempty
      from witness (k+1))
  have hopt := chromaticNumber_eq_iff_colorable_not_colorable.mp (hk.trans (Nat.cast_succ k))
  obtain ⟨C⟩ := hopt.1
  let S := {v | (C v).val < k}
  let H := G.induce S
  have hc : H.Colorable k :=
    ⟨Coloring.mk (fun v => ⟨(C v.val).val, v.property⟩)
      (fun h e => C.valid h (Fin.ext (congrArg (@Fin.val k) e)))⟩
  have he : H.chromaticNumber = k := by
    rw [chromaticNumber_eq_iff_forall_surjective hc]
    intro D i
    by_contra hi
    apply hopt.2
    refine ⟨Coloring.mk (fun v => if h : v ∈ S then D ⟨v,h⟩ else i) ?_⟩
    intro v w h
    split <;> split
    · exact D.valid h
    · exact fun e => hi ⟨_,e⟩
    · exact fun e => hi ⟨_,e.symm⟩
    · apply False.elim
      apply C.valid h
      apply Fin.ext
      unfold S at *
      simp only [Set.mem_ofPred_eq] at *
      omega
  obtain ⟨F,hf,hn⟩ := finiteForm H (hg.comap ⟨Copy.induce G S⟩) he
  apply (h3_le F hf hn).trans
  exact (Fintype.card_subtype_le _).trans (by rw [Fintype.card_fin]; exact le_rfl)
