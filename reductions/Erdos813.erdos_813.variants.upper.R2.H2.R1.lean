import OMAReductions.R_Erdos813_erdos_813_variants_upper_R2

namespace OMA.R_Erdos813_erdos_813_variants_upper_R2_H2_R1

/-- Sparse graph thinning. Discard the half of the vertices with highest degree,
then greedily take one vertex and discard its closed neighborhood at each step.
The same embedding works for all test sets and all thresholds. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (D : Finset (Fin (2*n) × Fin (2*n))), D.card ≤ n*d →
    ∃ f : Fin n ↪ Fin (2*n), ∀ (a : ℕ) (s : Finset (Fin n)),
      s.card = (2*d+1)*a + 1 →
      ∃ t ⊆ s, t.card = a + 1 ∧
        ∀ x ∈ t, ∀ y ∈ t, x ≠ y → (f x, f y) ∉ D

/-- Construct a host with small independence number and a small edge transversal
of the forbidden copies. The pairs in D may be oriented arbitrarily. There is
no bound on the number of copies sharing a marked edge or on the maximum
number of marks at a vertex. The parameter d can grow with n. -/
def H2 : Prop :=
  let E : Finset (Fin 7 × Fin 7) :=
    {(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (0, 4), (0, 5), (4, 5), (4, 6), (5, 6), (3, 6)}
  let M : SimpleGraph (Fin 7) :=
    { Adj := fun a b => a ≠ b ∧ ((a, b) ∈ E ∨ (b, a) ∈ E)
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  ∃ q : ℕ, 3 ≤ q ∧ ∃ C N₀ : ℕ, 0 < C ∧ ∀ n : ℕ, N₀ ≤ n →
    ∃ (G : SimpleGraph (Fin (2*n))) (D : Finset (Fin (2*n) × Fin (2*n))) (a d : ℕ),
      D.card ≤ n*d ∧ ((2*d+1)*a) ^ (2*q) ≤ C * n ^ (q-2) ∧
      Gᶜ.CliqueFree (a+1) ∧
      (∀ s : Finset (Fin (2*n)), G.IsNClique 4 s →
        ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ (x,y) ∈ D) ∧
      (∀ g : Fin 7 ↪ Fin (2*n), (∀ x y, M.Adj x y → G.Adj (g x) (g y)) →
        ∃ x y, M.Adj x y ∧ (g x, g y) ∈ D)

theorem main : H1 → H2 → OMA.R_Erdos813_erdos_813_variants_upper_R2.H2 := by
  intro thin host
  obtain ⟨q,hq,C,N,hC,h⟩ := host
  refine ⟨q,hq,C,N,hC,fun n hn => ?_⟩
  obtain ⟨G,D,a,d,hD,hpow,hi,h4,h7⟩ := h n hn
  obtain ⟨f,hf⟩ := thin n d D hD
  let H : SimpleGraph (Fin n) :=
    { Adj := fun x y => G.Adj (f x) (f y) ∧ (f x,f y) ∉ D ∧ (f y,f x) ∉ D
      symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.2,e.2.1⟩⟩
      loopless := ⟨fun _ e => e.1.ne rfl⟩ }
  refine ⟨H, ?_, ?_, (2*d+1)*a, hpow, ?_⟩
  · intro s hs
    have hc : G.IsNClique 4 (s.map f) := by
      refine ⟨?_, (Finset.card_map f).trans hs.card_eq⟩
      intro x hx y hy hxy
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hy
      exact (hs.isClique hu hv (fun e => hxy (congrArg f e))).1
    obtain ⟨x,hx,y,hy,hxy,hd⟩ := h4 _ hc
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hy
    exact (hs.isClique hu hv (fun e => hxy (congrArg f e))).2.1 hd
  · rintro ⟨g⟩
    obtain ⟨x,y,e,hd⟩ := h7 (g.toEmbedding.trans f) (fun _ _ e => (g.toHom.map_adj e).1)
    exact (g.toHom.map_adj e).2.1 hd
  · intro s hs
    obtain ⟨t,ht,htc,htD⟩ := hf a s hs.card_eq
    apply hi (t.map f)
    refine ⟨?_, (Finset.card_map f).trans htc⟩
    intro x hx y hy hxy
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hy
    have huv : u ≠ v := fun e => hxy (congrArg f e)
    exact ⟨hxy, fun e => (hs.isClique (ht hu) (ht hv) huv).2
      ⟨e,htD u hu v hv huv,htD v hv u hu huv.symm⟩⟩

end OMA.R_Erdos813_erdos_813_variants_upper_R2_H2_R1
