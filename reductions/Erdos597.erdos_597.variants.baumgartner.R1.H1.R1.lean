import OMAReductions.R_Erdos597_erdos_597_variants_baumgartner_R1

namespace OMA.R_Erdos597_erdos_597_variants_baumgartner_R1_H1_R1
open Set Function Ordinal
open scoped Ordinal

/-- Construct predecessor sets on the first uncountable ordinal. Require finite
common upper neighborhoods of increasing sequences and exclude alternating
chains separately. The hitting test uses only increasing labels and cofinal
subsets of the corresponding disjoint blocks. -/
def H1 : Prop :=
  let W := (ω_ 1 : Ordinal.{0}).ToType
  ∃ (b : (W × W) ↪ W) (N : W → Set W),
    (∀ x y, x ∈ N y → x < y) ∧
    (∀ f : ℕ → W, StrictMono f → {y | ∀ i, f i ∈ N y}.Finite) ∧
    (∀ f g : ℕ → W, StrictMono f → StrictMono g →
      (∀ i j, i ≤ j → f i ∈ N (g j)) →
      ∃ i j, j < i ∧ g j ∉ N (f i)) ∧
    ∀ (a : ℕ → W) (S : ℕ → Set W), StrictMono a →
      (∀ i t, ∃ u ∈ S i, t < u) →
      (∀ i, S i ⊆ range (fun x => b (a i,x))) →
      ∃ i j, i ≠ j ∧ ∃ u ∈ S i, ∃ v ∈ S j, u ∈ N v

/-- Two disjoint sequences of countable ordinals admit increasing
subsequences which are separated in either order or interlace. -/
def H2 : Prop :=
  let W := (ω_ 1 : Ordinal.{0}).ToType
  ∀ f g : ℕ ↪ W, (∀ i j, f i ≠ g j) →
    ∃ p q : ℕ → ℕ, StrictMono (f ∘ p) ∧ StrictMono (g ∘ q) ∧
      ((∀ i j, f (p i) < g (q j)) ∨ (∀ i j, g (q j) < f (p i)) ∨
        (∀ i j, f (p i) < g (q j) ↔ i ≤ j))

/-- Every copy of the first uncountable ordinal is cofinal. -/
def H3 : Prop :=
  let W := (ω_ 1 : Ordinal.{0}).ToType
  ∀ e : W ↪ W, ∀ t, ∃ x, t < e x

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos597_erdos_597_variants_baumgartner_R1.H1 := by
  classical
  rintro ⟨b,N,lt,small,alt,hit⟩ thin cofinal
  let W := (ω_ 1 : Ordinal.{0}).ToType
  let d : (W ×ₗ W) ↪ W := ⟨fun z => b (ofLex z), fun _ _ h =>
    congrArg toLex (b.injective h)⟩
  let G : SimpleGraph (W ×ₗ W) := {
    Adj := fun x y => d x ∈ N (d y) ∨ d y ∈ N (d x)
    symm := ⟨fun _ _ h => Or.symm h⟩
    loopless := ⟨fun x h => lt_irrefl _ (lt _ _ (h.elim id id))⟩ }
  refine ⟨G, ?_, ?_⟩
  · intro l r _ _
    by_contra! all
    let f := l.trans d
    let g := r.trans d
    have dis : ∀ i j, f i ≠ g j := by
      intro i j eq
      exact G.loopless.irrefl _ ((d.injective eq : l i = r j) ▸ all i j : G.Adj (r j) (r j))
    have sep : ∀ u v : ℕ → W, StrictMono u → StrictMono v →
        (∀ i j, u i ∈ N (v j)) → False := by
      intro u v hu hv h
      exact (infinite_range_of_injective hv.injective)
        ((small u hu).subset (by rintro _ ⟨j,rfl⟩; exact fun i => h i j))
    obtain ⟨p,q,hp,hq,order⟩ := thin f g dis
    have fw (i j : ℕ) (h : f (p i) < g (q j)) : f (p i) ∈ N (g (q j)) :=
      (all (p i) (q j)).resolve_right (fun z => h.not_gt (lt _ _ z))
    have bw (i j : ℕ) (h : ¬ f (p i) < g (q j)) : g (q j) ∈ N (f (p i)) :=
      (all (p i) (q j)).resolve_left (fun z => h (lt _ _ z))
    rcases order with h|h|h
    · exact sep _ _ hp hq (fun i j => fw i j (h i j))
    · exact sep _ _ hq hp (fun j i => bw i j (h i j).not_gt)
    · obtain ⟨i,j,hji,bad⟩ := alt _ _ hp hq (fun i j hij => fw i j ((h i j).mpr hij))
      exact bad (bw i j (fun z => hji.not_ge ((h i j).mp z)))
  · intro r c _
    obtain ⟨p,_,hp,_⟩ := thin
      (⟨fun i => r (2*i),fun i j h => by have := r.injective h; omega⟩)
      (⟨fun i => r (2*i+1),fun i j h => by have := r.injective h; omega⟩)
      (fun i j h => by have := r.injective h; omega)
    let k := fun i => 2*p i
    let e (i : ℕ) : W ↪ W := ⟨fun x => b (r (k i),c (k i,x)), by
      intro x y h
      exact (Prod.mk.inj (c.injective (Prod.mk.inj (b.injective h)).2)).2⟩
    obtain ⟨i,j,ne,_,⟨x,rfl⟩,_,⟨y,rfl⟩,edge⟩ :=
      hit (fun i => r (k i)) (fun i => range (e i)) hp
        (fun i t => by obtain ⟨x,h⟩ := cofinal (e i) t; exact ⟨_,⟨x,rfl⟩,h⟩)
        (by rintro i _ ⟨x,rfl⟩; exact ⟨_,rfl⟩)
    exact ⟨k i,k j,x,y,fun h => ne (hp.injective (congrArg r h)),Or.inl edge⟩

end OMA.R_Erdos597_erdos_597_variants_baumgartner_R1_H1_R1
