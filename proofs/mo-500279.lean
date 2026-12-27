import OMAStatements.S_mo_500279
-- Idea: glue a family of multi embeddings into one embedding (G), show that G is bijective, and take e to be the
-- inverse of G. The formula t for g then gives openness and the composition law.
open OMA.S_mo_500279 Topology

theorem OMA.solution : type_of% @OMA.S_mo_500279.main := by
  intro D _ _
  let ⟨a⟩ := ‹ConnectedSpace D›.2
  have G m k (p : Σ f : Fin m → Fin k, ∀ j, Emb (Σ _ : {i // f i = j}, D) D) :
      ∃ g : Emb (Disks m D) (Disks k D), ∀ i x, g.1 ⟨i, x⟩ = ⟨p.1 i, (p.2 (p.1 i)).1 ⟨⟨i, rfl⟩, x⟩⟩ := by
    let ⟨f, c⟩ := p
    let F (z : Disks m D) : Disks k D := ⟨f z.1, (c (f z.1)).1 ⟨⟨z.1, rfl⟩, z.2⟩⟩
    have q i := (IsOpenEmbedding.sigmaMk (σ := fun _ => D) (i := f i)).comp
      ((c (f i)).2.comp (.sigmaMk (i := ⟨i, rfl⟩)))
    have v j : ∀ u, F ⟨u.1, u.2⟩ = ⟨j, (c j).1 u⟩ := fun ⟨⟨i, h⟩, x⟩ => by subst h; rfl
    have o : IsOpenEmbedding F := .of_continuous_injective_isOpenMap
      (continuous_sigma fun i => (q i).continuous) (fun ⟨i, x⟩ ⟨j, y⟩ h => by
        have := (c (f j)).2.injective (sigma_mk_injective ((v (f j) ⟨⟨i, congr($h.1)⟩, x⟩).symm.trans h))
        simp_all) (isOpenMap_sigma.2 fun i => (q i).isOpenMap)
    exact ⟨⟨⟨F, o.continuous⟩, o⟩, fun _ _ => rfl⟩
  choose G h using G
  have b m k : (G m k).Bijective := by
    constructor
    · rintro ⟨f, c⟩ ⟨f', c'⟩ r
      have r i x := (h _ _ _ i x).symm.trans (congr($r.1 ⟨i, x⟩) |>.trans (h _ _ _ i x))
      obtain rfl : f = f' := funext fun i => congr($(r i a).1)
      congr
      ext j ⟨⟨i, rfl⟩, x⟩
      simpa using r i x
    · intro g
      have c i x : (g.1 ⟨i, x⟩).1 = (g.1 ⟨i, a⟩).1 := PreconnectedSpace.constant inferInstance
        ((continuous_sigma fun _ => continuous_const).comp (g.1.continuous.comp continuous_sigmaMk))
      have o j : IsOpenEmbedding fun z : Σ _ : {i // (g.1 ⟨i, a⟩).1 = j}, D => (g.1 ⟨z.1, z.2⟩).2 :=
        .of_comp _ (.sigmaMk (σ := fun _ => D) (i := j)) (by
          convert g.2.comp ((isOpenEmbedding_sigmaMap Subtype.val_injective).2 fun _ => .id) using 1
          exact funext fun z => Sigma.ext (z.1.2.symm.trans (c _ _).symm) .rfl)
      exact ⟨⟨_, fun j => ⟨⟨_, (o j).continuous⟩, o j⟩⟩, Subtype.ext (ContinuousMap.ext fun ⟨i, x⟩ =>
        (h _ _ _ i x).trans (Sigma.ext (c i x).symm .rfl))⟩
  let e m k := Equiv.ofBijective _ (b m k)
  have t m k g i x := congr($((e m k).apply_symm_apply g).1 ⟨i, x⟩).symm.trans (h m k ((e m k).symm g) i x)
  refine ⟨fun m k => (e m k).symm, t, fun m k f => ?_, fun m k n g g' h H => funext fun i => ?_⟩
  · have u : (fun g => ((e m k).symm g).1) = fun g i => (g.1 ⟨i, a⟩).1 := by ext; simp [t]
    exact (isOpen_discrete {f}).preimage (u ▸ continuous_pi fun i => (continuous_sigma fun _ => continuous_const).comp ((continuous_eval_const _).comp continuous_subtype_val))
  · simpa [t] using congr($(H ⟨i, a⟩).1)
