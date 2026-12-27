import OMAReductions.R_mo_509392_R1_H2_R1

-- Credit: @bigdegenenergy
open OMA.S_mo_509392 OMA.R_mo_509392_R1_H2_R1

namespace OMA.P_mo_509392_R1_H2_R1_H3

private def corner (p : Fin 4) : Cell := (p.val / 2, p.val % 2)

private def atBlock (r c : ℕ) (b : Cell) (p : Fin 4) : Cell :=
  (r + 2*b.1 + (corner p).1, c + 2*b.2 + (corner p).2)

private def around (p q : Fin 4) : Fin 4 :=
  if p.val / 2 = q.val / 2 then p+2 else if p.val % 2 = 0 then p+1 else p-1

private def detour (p q : Fin 4) : List (Fin 4) := [p, around p q, around q p, q]

private def CornerAdj (p q : Fin 4) : Prop := adjacent (corner p) (corner q)

private instance (p q : Fin 4) : Decidable (CornerAdj p q) := by
  unfold CornerAdj adjacent
  infer_instance

private def EdgeIn (p q : Fin 4) (l : List (Fin 4)) : Prop :=
  [p,q] <:+: l ∨ [q,p] <:+: l

private instance (p q : Fin 4) (l : List (Fin 4)) : Decidable (EdgeIn p q l) := by
  unfold EdgeIn
  infer_instance

private theorem detour_valid : ∀ p q, CornerAdj p q →
    (detour p q).Nodup ∧ (detour p q).IsChain CornerAdj := by
  decide +kernel

private theorem detour_edge (p : Fin 4) : ∀ q x y, CornerAdj p q → CornerAdj x y →
    x ≠ p ∨ y ≠ q → x ≠ q ∨ y ≠ p → EdgeIn x y (detour p q) := by
  fin_cases p <;> decide +kernel

private theorem edge_flip : ∀ p q, CornerAdj p q → p ≠ q := by
  decide +kernel

private theorem corner_exists {a b : ℕ} (ha : a < 2) (hb : b < 2) :
    ∃ k : Fin 4, corner k = (a,b) := by
  refine ⟨⟨2*a+b, by omega⟩, ?_⟩
  apply Prod.ext <;> simp only [corner] <;> omega

private theorem block_cells_eq {r c : ℕ} {b d : Cell} {i j : Fin 4}
    (he : atBlock r c b i = atBlock r c d j) : b = d ∧ i = j := by
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  simp only [atBlock, corner] at h₁ h₂
  refine ⟨Prod.ext (by omega) (by omega), Fin.ext (by omega)⟩

private theorem adjacent_corners {r c : ℕ} {b : Cell} {i j : Fin 4} :
    adjacent (atBlock r c b i) (atBlock r c b j) ↔ CornerAdj i j := by
  unfold adjacent CornerAdj atBlock
  simp only [adjacent]
  omega

private theorem ports {r c : ℕ} {b d : Cell} (he : adjacent b d) (e : Fin 4) :
    ∃ x y : Fin 4, CornerAdj e x ∧ adjacent (atBlock r c b x) (atBlock r c d y) := by
  unfold adjacent at he
  rcases he with ⟨hs, ht | ht⟩ | ⟨hs, ht | ht⟩
  · fin_cases e
    · refine ⟨1,0,by decide +kernel,?_⟩
      simp [adjacent, atBlock, corner]; omega
    · refine ⟨3,2,by decide +kernel,?_⟩
      simp [adjacent, atBlock, corner]; omega
    · refine ⟨3,2,by decide +kernel,?_⟩
      simp [adjacent, atBlock, corner]; omega
    · refine ⟨1,0,by decide +kernel,?_⟩
      simp [adjacent, atBlock, corner]; omega
  · fin_cases e
    · refine ⟨2,3,by decide +kernel,?_⟩
      simp [adjacent, atBlock, corner]; omega
    · refine ⟨0,1,by decide +kernel,?_⟩
      simp [adjacent, atBlock, corner]; omega
    · refine ⟨0,1,by decide +kernel,?_⟩
      simp [adjacent, atBlock, corner]; omega
    · refine ⟨2,3,by decide +kernel,?_⟩
      simp [adjacent, atBlock, corner]; omega
  · fin_cases e
    · refine ⟨2,0,by decide +kernel,?_⟩
      simp [adjacent, atBlock, corner]; omega
    · refine ⟨3,1,by decide +kernel,?_⟩
      simp [adjacent, atBlock, corner]; omega
    · refine ⟨3,1,by decide +kernel,?_⟩
      simp [adjacent, atBlock, corner]; omega
    · refine ⟨2,0,by decide +kernel,?_⟩
      simp [adjacent, atBlock, corner]; omega
  · fin_cases e
    · refine ⟨1,3,by decide +kernel,?_⟩
      simp [adjacent, atBlock, corner]; omega
    · refine ⟨0,2,by decide +kernel,?_⟩
      simp [adjacent, atBlock, corner]; omega
    · refine ⟨0,2,by decide +kernel,?_⟩
      simp [adjacent, atBlock, corner]; omega
    · refine ⟨1,3,by decide +kernel,?_⟩
      simp [adjacent, atBlock, corner]; omega

private theorem exit_corner : ∀ e : Fin 4, ∃ x, CornerAdj e x := by
  decide +kernel

private theorem edge_of_infix {p q : Cell} {l s : List Cell}
    (h : usesEdge p q l) (hs : l <:+: s) : usesEdge p q s :=
  h.elim (fun e => Or.inl (e.trans hs)) (fun e => Or.inr (e.trans hs))

private theorem block_piece {n r c : ℕ} {m : Cell → Cell} {b : Cell}
    (hm : packing n m) (hb : ∀ k, onBoard n (atBlock r c b k))
    (hc : ∀ k, ∃ j, m (atBlock r c b k) = atBlock r c b j)
    {e x : Fin 4} (he : CornerAdj e x) :
    ∃ l : List Cell, respectingPath n m l ∧ 2 ≤ l.length ∧
      l.head? = some (atBlock r c b e) ∧ l.getLast? = some (atBlock r c b x) ∧
      ∀ p ∈ l, ∃ k, p = atBlock r c b k := by
  let f := atBlock r c b
  have hf : Function.Injective f := fun _ _ h => (block_cells_eq h).2
  by_cases hx : m (f e) = f x
  · have hy : m (f x) = f e := by rw [← hx]; exact (hm _ (hb e)).2.1
    refine ⟨[f e,f x], ⟨?_, ?_, ?_, ?_⟩, by simp, rfl, rfl, ?_⟩
    · exact fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact hb e
        · exact hb x
    · simpa using fun h => edge_flip e x he (hf h)
    · simpa using (adjacent_corners.mpr he : adjacent (f e) (f x))
    · intro p hp _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · rw [hx]
        exact Or.inl List.infix_rfl
      · rw [hy]
        exact Or.inr List.infix_rfl
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨e,rfl⟩
      · exact ⟨x,rfl⟩
  · have hy : m (f x) ≠ f e := by
      intro hy
      apply hx
      rw [← hy]
      exact (hm _ (hb x)).2.1
    obtain ⟨hd, ha⟩ := detour_valid e x he
    refine ⟨(detour e x).map f, ⟨?_, hd.map hf, ?_, ?_⟩,
      by simp [detour], rfl, rfl, ?_⟩
    · intro p hp
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
      exact hb k
    · exact List.isChain_map_of_isChain f (fun _ _ h => adjacent_corners.mpr h) ha
    · intro p hp hne
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
      obtain ⟨j, hj⟩ := hc k
      have ha' := (hm _ (hb k)).2.2.resolve_left hne
      rw [hj] at ha' ⊢
      have hno : k ≠ e ∨ j ≠ x := by
        by_contra! h
        rcases h with ⟨rfl,rfl⟩
        exact hx hj
      have hno' : k ≠ x ∨ j ≠ e := by
        by_contra! h
        rcases h with ⟨rfl,rfl⟩
        exact hy hj
      rcases detour_edge e x k j he (adjacent_corners.mp ha') hno hno' with h | h
      · exact Or.inl (h.map f)
      · exact Or.inr (h.map f)
    · intro p hp
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
      exact ⟨k,rfl⟩

private theorem path_append {n : ℕ} {m : Cell → Cell} {l s : List Cell}
    (hl : respectingPath n m l) (hs : respectingPath n m s) (hd : l.Disjoint s)
    (ha : ∀ p ∈ l.getLast?, ∀ q ∈ s.head?, adjacent p q) :
    respectingPath n m (l ++ s) := by
  refine ⟨?_, hl.2.1.append hs.2.1 hd, hl.2.2.1.append hs.2.2.1 ha, ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hl.1 p hp
    · exact hs.1 p hp
  · intro p hp hne
    rcases List.mem_append.mp hp with hp | hp
    · exact edge_of_infix (hl.2.2.2 p hp hne) (by simpa using List.infix_append [] l s)
    · exact edge_of_infix (hs.2.2.2 p hp hne) (by simpa using List.infix_append l s [])

private theorem build {n r c : ℕ} {m : Cell → Cell} (hm : packing n m)
    (bs : List Cell) (hd : bs.Nodup) (ha : bs.IsChain adjacent)
    (hb : ∀ b ∈ bs, ∀ k, onBoard n (atBlock r c b k))
    (hc : ∀ b ∈ bs, ∀ k, ∃ j, m (atBlock r c b k) = atBlock r c b j)
    (e : Fin 4) :
    ∃ l : List Cell, respectingPath n m l ∧ 2 * bs.length ≤ l.length ∧
      l.head? = bs.head?.map (fun b => atBlock r c b e) ∧
      ∀ p ∈ l, ∃ b ∈ bs, ∃ k, p = atBlock r c b k := by
  induction bs generalizing e with
  | nil => exact ⟨[], by simp [respectingPath], by simp, rfl, by simp⟩
  | cons b bs ih =>
    have hb' := hb b (by simp)
    have hc' := hc b (by simp)
    cases bs with
    | nil =>
      obtain ⟨x, hx⟩ := exit_corner e
      obtain ⟨l, h, hn, he, _, hp⟩ := block_piece hm hb' hc' hx
      refine ⟨l,h,by simpa using hn,he,?_⟩
      intro p hp'
      exact ⟨b,by simp,hp p hp'⟩
    | cons d ds =>
      have hbd := (List.isChain_cons_cons.mp ha).1
      obtain ⟨x,y,hx,hxy⟩ := ports (r := r) (c := c) hbd e
      obtain ⟨l,hl,hlpos,hfirst,hlast,hlmem⟩ := block_piece hm hb' hc' hx
      obtain ⟨s,hs,hslen,hhead,hsmem⟩ := ih hd.of_cons ha.tail
        (fun a h => hb a (List.mem_cons_of_mem _ h))
        (fun a h => hc a (List.mem_cons_of_mem _ h)) y
      have hdis : l.Disjoint s := by
        intro p hpl hps
        obtain ⟨i,hi⟩ := hlmem p hpl
        obtain ⟨a,ham,j,hj⟩ := hsmem p hps
        have heq := (block_cells_eq (hi.symm.trans hj)).1
        exact (List.nodup_cons.mp hd).1 (heq ▸ ham)
      have hlink : ∀ p ∈ l.getLast?, ∀ q ∈ s.head?, adjacent p q := by
        intro p hp q hq
        simp only [hlast, hhead, List.head?_cons, Option.map_some, Option.mem_some_iff] at hp hq
        simpa [hp,hq] using hxy
      refine ⟨l ++ s, path_append hl hs hdis hlink, ?_, ?_, ?_⟩
      · simp only [List.length_cons, List.length_append] at *
        omega
      · have hnl : l ≠ [] := by rintro rfl; simp at hlpos
        simpa using (List.head?_append_of_ne_nil (l₂ := s) l hnl).trans hfirst
      · intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact ⟨b,by simp,hlmem p hp⟩
        · obtain ⟨a,ham,i,hi⟩ := hsmem p hp
          exact ⟨a,List.mem_cons_of_mem _ ham,i,hi⟩

theorem sealed_blocks : H3 := by
  intro n m hm hx
  obtain ⟨r,c,bs,hd,ha,hsize,hclosed⟩ := hx
  have bound (b : Cell) (hb : b ∈ bs) (k : Fin 4) :
      onBoard n (atBlock r c b k) := by
    obtain ⟨h₁,h₂,_⟩ := hclosed b hb
    have hk := k.isLt
    unfold onBoard atBlock corner
    omega
  have closed (b : Cell) (hb : b ∈ bs) (k : Fin 4) :
      ∃ j, m (atBlock r c b k) = atBlock r c b j := by
    have hk := k.isLt
    obtain ⟨a',d',ha',hd',he⟩ := (hclosed b hb).2.2 (k.val/2) (k.val%2) (by omega) (by omega)
    obtain ⟨j,hj⟩ := corner_exists ha' hd'
    exact ⟨j,by simpa [atBlock, corner, show j.val/2 = a' from congrArg Prod.fst hj,
      show j.val%2 = d' from congrArg Prod.snd hj] using he⟩
  obtain ⟨l,hl,hcount,_,_⟩ := build hm bs hd ha bound closed 0
  exact ⟨l,hl,hsize.trans (Nat.mul_le_mul_left _ hcount)⟩

end OMA.P_mo_509392_R1_H2_R1_H3

theorem OMA.solution : OMA.R_mo_509392_R1_H2_R1.H3 :=
  OMA.P_mo_509392_R1_H2_R1_H3.sealed_blocks
