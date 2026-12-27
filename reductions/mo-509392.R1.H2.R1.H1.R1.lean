import OMAReductions.R_mo_509392_R1_H2_R1

-- Credit: @bigdegenenergy
-- The sparse layer construction is due to @mariebks.
open OMA.S_mo_509392
open scoped BigOperators Classical

namespace OMA.R_mo_509392_R1_H2_R1_H1_R1

private theorem infixOnSide {a b w : List Cell} {z : Cell}
    (hz : z ∉ w) (h : w <:+: (a ++ z :: b)) : w <:+: a ∨ w <:+: b := by
  rcases List.infix_append_iff_ne_nil.mp h with h | h | ⟨u,t,_,ht,rfl,_,hp⟩
  · exact Or.inl h
  · rcases List.infix_cons_iff.mp h with hp | h
    · rcases List.prefix_cons_iff.mp hp with rfl | ⟨s,rfl,_⟩
      · exact Or.inr List.nil_infix
      · exact (hz List.mem_cons_self).elim
    · exact Or.inr h
  · obtain ⟨s,rfl,_⟩ := (List.prefix_cons_iff.mp hp).resolve_left ht
    exact (hz (List.mem_append.mpr (Or.inr List.mem_cons_self))).elim

private theorem edgeOnSide {a b : List Cell} {z p q : Cell} (hp : z ≠ p) (hq : z ≠ q)
    (he : usesEdge p q (a ++ z :: b)) : usesEdge p q a ∨ usesEdge p q b := by
  rcases he with he | he
  · exact (infixOnSide (by simp [hp,hq]) he).imp Or.inl Or.inl
  · exact (infixOnSide (by simp [hp,hq]) he).imp Or.inr Or.inr

private theorem edgeMem {p q : Cell} {l : List Cell} (he : usesEdge p q l) : p ∈ l :=
  he.elim (fun h => h.subset (by simp)) (fun h => h.subset (by simp))

private theorem cutPath {n : ℕ} {m : Cell → Cell} (D : Finset Cell)
    (l : List Cell) (hb : ∀ v ∈ l, onBoard n v) (hn : l.Nodup) (hc : l.IsChain adjacent)
    (he : ∀ v ∈ l, v ∉ D → m v ≠ v → m v ∉ D ∧ usesEdge v (m v) l) :
    ∃ p : List Cell, respectingPath n m p ∧
      l.length + 1 ≤ (l.countP (fun v => decide (v ∈ D)) + 1) * (p.length + 1) := by
  classical
  revert hb hn hc he
  induction l using (measure List.length).wf.induction with
  | h l ih =>
    intro hb hn hc he
    by_cases hz : ∃ z ∈ l, z ∈ D
    · obtain ⟨z, hz, hzD⟩ := hz
      obtain ⟨a,b,rfl⟩ := List.append_of_mem hz
      obtain ⟨hna, hnzb, hd⟩ := List.nodup_append'.mp hn
      have mad {v : Cell} (hv : v ∈ a) : v ∈ a ++ z :: b := List.mem_append_left _ hv
      have mbd {v : Cell} (hv : v ∈ b) : v ∈ a ++ z :: b :=
        List.mem_append_right _ (List.mem_cons_of_mem _ hv)
      have hab {v : Cell} (ha : v ∈ a) (hb' : v ∈ b) : False :=
        (List.disjoint_left.mp hd) ha (List.mem_cons_of_mem _ hb')
      have leftGood : ∀ v ∈ a, v ∉ D → m v ≠ v → m v ∉ D ∧ usesEdge v (m v) a := by
        intro v hv hD hne
        obtain ⟨hmD, hh⟩ := he v (mad hv) hD hne
        have hvz : z ≠ v := fun e => hD (e ▸ hzD)
        have hmz : z ≠ m v := fun e => hmD (e ▸ hzD)
        exact ⟨hmD, (edgeOnSide hvz hmz hh).resolve_right (fun hh => hab hv (edgeMem hh))⟩
      have rightGood : ∀ v ∈ b, v ∉ D → m v ≠ v → m v ∉ D ∧ usesEdge v (m v) b := by
        intro v hv hD hne
        obtain ⟨hmD, hh⟩ := he v (mbd hv) hD hne
        have hvz : z ≠ v := fun e => hD (e ▸ hzD)
        have hmz : z ≠ m v := fun e => hmD (e ▸ hzD)
        exact ⟨hmD, (edgeOnSide hvz hmz hh).resolve_left (fun hh => hab (edgeMem hh) hv)⟩
      obtain ⟨p,hp,lp⟩ := ih a (by change a.length < (a ++ z :: b).length; simp) (fun v hv => hb v (mad hv))
        hna hc.left_of_append leftGood
      obtain ⟨q,hq,lq⟩ := ih b (by change b.length < (a ++ z :: b).length; simp; omega) (fun v hv => hb v (mbd hv))
        hnzb.of_cons hc.right_of_append.tail rightGood
      have bound (t : List Cell) (hp' : p.length ≤ t.length) (hq' : q.length ≤ t.length) :
          (a ++ z :: b).length + 1 ≤
            ((a ++ z :: b).countP (fun v => decide (v ∈ D)) + 1) * (t.length + 1) := by
        simp only [List.length_append, List.length_cons, List.countP_append,
          List.countP_cons, hzD, decide_true, if_true]
        have heq : a.countP (fun v => decide (v ∈ D)) +
            (b.countP (fun v => decide (v ∈ D)) + 1) + 1 =
            (a.countP (fun v => decide (v ∈ D)) + 1) +
            (b.countP (fun v => decide (v ∈ D)) + 1) := by omega
        rw [heq, Nat.add_mul]
        exact Nat.le_trans (by omega) (Nat.add_le_add
          (lp.trans (Nat.mul_le_mul_left _ (by omega)))
          (lq.trans (Nat.mul_le_mul_left _ (by omega))))
      rcases Nat.le_total p.length q.length with h | h
      · exact ⟨q,hq,bound q h le_rfl⟩
      · exact ⟨p,hp,bound p le_rfl h⟩
    · refine ⟨l, ⟨hb,hn,hc,?_⟩, ?_⟩
      · exact fun v hv hne => (he v hv (fun hd => hz ⟨v,hv,hd⟩) hne).2
      · exact Nat.le_mul_of_pos_left _ (by omega)

private theorem repair {n : ℕ} {m : Cell → Cell} (hm : packing n m)
    (l : List Cell) (hb : ∀ v ∈ l, onBoard n v) (hn : l.Nodup) (hc : l.IsChain adjacent)
    (E : Finset Cell) (he : ∀ v ∈ l, v ∉ E → m v ≠ v → usesEdge v (m v) l) :
    ∃ p : List Cell, respectingPath n m p ∧
      l.length + 1 ≤ (2 * E.card + 1) * (p.length + 1) := by
  classical
  let S := E.filter (onBoard n)
  let D := S ∪ S.image m
  have hDcard : D.card ≤ 2 * E.card := calc
    _ ≤ S.card + (S.image m).card := Finset.card_union_le _ _
    _ ≤ 2 * S.card := by have := Finset.card_image_le (s := S) (f := m); omega
    _ ≤ 2 * E.card := Nat.mul_le_mul_left _ (Finset.card_filter_le _ _)
  have hgood : ∀ v ∈ l, v ∉ D → m v ≠ v → m v ∉ D ∧ usesEdge v (m v) l := by
    intro v hv hvD hne
    have hNotE : v ∉ E := fun h => hvD (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨h,hb v hv⟩))
    refine ⟨?_, he v hv hNotE hne⟩
    intro hqD
    have hi := (hm v (hb v hv)).2.1
    rcases Finset.mem_union.mp hqD with hs | hs
    · exact hvD (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m v,hs,hi⟩))
    · obtain ⟨w,hw,hwv⟩ := Finset.mem_image.mp hs
      have heq : w = v := by
        rw [← (hm w (Finset.mem_filter.mp hw).2).2.1, hwv, hi]
      exact hvD (Finset.mem_union_left _ (heq ▸ hw))
  obtain ⟨p, hp, hs⟩ := cutPath (m := m) D l hb hn hc hgood
  have hcount : l.countP (fun v => decide (v ∈ D)) ≤ D.card := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hn.filter _)]
    apply Finset.card_le_card
    intro v hv
    simpa using (Finset.mem_filter.mp (show v ∈ l.toFinset.filter (· ∈ D) by simpa using hv)).2
  exact ⟨p, hp, hs.trans (Nat.mul_le_mul_right _ (by omega))⟩

private theorem absorb {n A B len repaired : ℕ} (hn : A * (2*B+1) < n)
    (hs : n^2 ≤ A * len) (hh : len+1 ≤ (2*B+1)*(repaired+1)) :
    n^2 ≤ (2*(A*(2*B+1))) * repaired := by
  have hs' := hs.trans (Nat.mul_le_mul_left A ((Nat.le_succ len).trans hh))
  rw [← Nat.mul_assoc] at hs'
  have hp : 0 < repaired := by
    by_contra! hz
    have hn' : n ≤ n^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ (by omega)
    simp [show repaired = 0 by omega] at hs'
    omega
  refine hs'.trans ?_
  rw [Nat.mul_comm 2 (A * (2*B+1)), Nat.mul_assoc (A * (2*B+1))]
  exact Nat.mul_le_mul_left _ (by omega)

def H1 : Prop :=
  ∀ n ≥ 1000, ∀ m : Cell → Cell, packing n m → 100 * ((Finset.range n ×ˢ Finset.range n).filter fun p => m p = p).card ≤ n →
    ∀ E : Finset Cell, 500 * E.card ≤ n →
    let black := fun p : Cell => (p.1 + p.2) % 2 = 0
    let d := fun p q : Cell => adjacent p q ∧ (black p → m p = q) ∧ (¬ black q → m q = p)
    ∃ (h k : ℕ) (cycle band : ℕ → Set Cell) (s : Cell),
    n ≤ 200*h ∧ n ≤ 400*k ∧ 0 < k ∧ s ∈ cycle 0 ∧ black s ∧
    (∀ i ≤ h, cycle i ⊆ band i) ∧
    (∀ i ≤ h, ∀ v ∈ band i, onBoard n v ∧ v ∉ E) ∧
    (∀ i j, i < j → j ≤ h → Disjoint (band i) (band j)) ∧
    (∀ i < h, ∀ x ∈ cycle i, ∃ t : List Cell,
      (x :: t).IsChain d ∧ (x :: t).Nodup ∧
      ∀ v, v ∈ x :: t ↔ v ∈ cycle i) ∧
    (∀ i < h, ∃ ports : Finset Cell, k ≤ ports.card ∧ (∀ x ∈ ports, x ∈ cycle i) ∧
      ∀ x ∈ ports, ∃ (b : List Cell) (y : Cell), y ∈ cycle (i+1) ∧
        (x :: (b ++ [y])).IsChain d ∧ b.Nodup ∧
        ∀ v ∈ b, v ∈ band i ∧ v ∉ cycle i) ∧
    (∀ y ∈ cycle h, black y → ∃ w ∈ cycle h, d y w ∧ ¬ black w)

def H2 : Prop :=
  ∀ n (m : Cell → Cell) (E : Finset Cell), (let black := fun p : Cell => (p.1 + p.2) % 2 = 0
    let d := fun p q : Cell => adjacent p q ∧ (black p → m p = q) ∧ (¬ black q → m q = p)
    ∃ (h k : ℕ) (cycle band : ℕ → Set Cell) (s : Cell),
    n ≤ 200*h ∧ n ≤ 400*k ∧ 0 < k ∧ s ∈ cycle 0 ∧ black s ∧
    (∀ i ≤ h, cycle i ⊆ band i) ∧
    (∀ i ≤ h, ∀ v ∈ band i, onBoard n v ∧ v ∉ E) ∧
    (∀ i j, i < j → j ≤ h → Disjoint (band i) (band j)) ∧
    (∀ i < h, ∀ x ∈ cycle i, ∃ t : List Cell,
      (x :: t).IsChain d ∧ (x :: t).Nodup ∧
      ∀ v, v ∈ x :: t ↔ v ∈ cycle i) ∧
    (∀ i < h, ∃ ports : Finset Cell, k ≤ ports.card ∧ (∀ x ∈ ports, x ∈ cycle i) ∧
      ∀ x ∈ ports, ∃ (b : List Cell) (y : Cell), y ∈ cycle (i+1) ∧
        (x :: (b ++ [y])).IsChain d ∧ b.Nodup ∧
        ∀ v ∈ b, v ∈ band i ∧ v ∉ cycle i) ∧
    (∀ y ∈ cycle h, black y → ∃ w ∈ cycle h, d y w ∧ ¬ black w)) →
      ∃ l : List Cell, respectingPath n m l ∧ (∀ v ∈ l, v ∉ E) ∧ n^2 ≤ 80000 * l.length

def H3 : Prop :=
  ∃ K A B N : ℕ, 0 < A ∧ ∀ n ≥ N, ∀ m : Cell → Cell, packing n m →
    (∀ p q, onBoard n p → onBoard n q → m p = p → m q = q → ¬ adjacent p q) →
    K < ((Finset.range n ×ˢ Finset.range n).filter fun p => m p = p).card →
    (¬ (∃ (r c : ℕ)(bs : List Cell), bs.Nodup ∧ bs.IsChain adjacent ∧
      n^2 ≤ 16 * (2 * bs.length) ∧
      ∀ b ∈ bs, r + 2*b.1 + 2 ≤ n ∧ c + 2*b.2 + 2 ≤ n ∧
        ∀ a d : ℕ, a < 2 → d < 2 →
          ∃ a' d' : ℕ, a' < 2 ∧ d' < 2 ∧
            m (r + 2*b.1 + a, c + 2*b.2 + d) =
              (r + 2*b.1 + a', c + 2*b.2 + d'))) →
    (¬ (∃ (f : Cell → Cell) (E : Finset Cell), packing n f ∧
      100 * ((Finset.range n ×ˢ Finset.range n).filter fun p => f p = p).card ≤ n ∧
      500 * E.card ≤ n ∧ ∀ v, onBoard n v → v ∉ E → m v ≠ v → f v = m v)) →
    (¬ (∃ b : Bool,
      let t : Cell → Cell := if b then (fun p => (m p.swap).swap) else m
      ∃ (r h : ℕ) (x : ℕ → ℕ), r+h ≤ n ∧
        n^2 ≤ 16 * (∑ i ∈ Finset.range h, (max (x i) (x (i+1)) + 1 - min (x i) (x (i+1)))) ∧
        (∀ i < h, max (x i) (x (i+1)) < n) ∧
        ∀ i < h, ∀ c, min (x i) (x (i+1)) ≤ c → c ≤ max (x i) (x (i+1)) →
          ((t (r+i,c)).1 = r+i ∧ min (x i) (x (i+1)) ≤ (t (r+i,c)).2 ∧
            (t (r+i,c)).2 ≤ max (x i) (x (i+1))) ∨
          (0 < i ∧ c = x i ∧ t (r+i,c) = (r+(i-1),x i)) ∨
          (i+1 < h ∧ c = x (i+1) ∧ t (r+i,c) = (r+i+1,x (i+1))))) →
    ∃ (l : List Cell) (E : Finset Cell), n^2 ≤ A * l.length ∧ E.card ≤ B ∧
      (∀ v ∈ l, onBoard n v) ∧ l.Nodup ∧ l.IsChain adjacent ∧
      ∀ v ∈ l, v ∉ E → m v ≠ v → usesEdge v (m v) l

def H4 : Prop :=
  ∀ n (m : Cell → Cell), packing n m → (∃ b : Bool,
      let t : Cell → Cell := if b then (fun p => (m p.swap).swap) else m
      ∃ (r h : ℕ) (x : ℕ → ℕ), r+h ≤ n ∧
        n^2 ≤ 16 * (∑ i ∈ Finset.range h, (max (x i) (x (i+1)) + 1 - min (x i) (x (i+1)))) ∧
        (∀ i < h, max (x i) (x (i+1)) < n) ∧
        ∀ i < h, ∀ c, min (x i) (x (i+1)) ≤ c → c ≤ max (x i) (x (i+1)) →
          ((t (r+i,c)).1 = r+i ∧ min (x i) (x (i+1)) ≤ (t (r+i,c)).2 ∧
            (t (r+i,c)).2 ≤ max (x i) (x (i+1))) ∨
          (0 < i ∧ c = x i ∧ t (r+i,c) = (r+(i-1),x i)) ∨
          (i+1 < h ∧ c = x (i+1) ∧ t (r+i,c) = (r+i+1,x (i+1)))) →
    ∃ l : List Cell, respectingPath n m l ∧ n^2 ≤ 16 * l.length

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_509392_R1_H2_R1.H1 := by
  rintro layers assemble ⟨K,A,B,N,hA,far⟩ rows
  let C := 80000 + 2 * (A * (2*B+1))
  refine ⟨K,C,by dsimp [C]; omega,max 1000 (max N (A*(2*B+1)+1)),?_⟩
  intro n hn m hm hmax hholes hrect hblocks
  have hN : N ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hsmall : 1000 ≤ n := (le_max_left _ _).trans hn
  have hlarge : A*(2*B+1) < n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  by_cases hrow : ∃ b : Bool,
      let t : Cell → Cell := if b then (fun p => (m p.swap).swap) else m
      ∃ (r h : ℕ) (x : ℕ → ℕ), r+h ≤ n ∧
        n^2 ≤ 16 * (∑ i ∈ Finset.range h, (max (x i) (x (i+1)) + 1 - min (x i) (x (i+1)))) ∧
        (∀ i < h, max (x i) (x (i+1)) < n) ∧
        ∀ i < h, ∀ c, min (x i) (x (i+1)) ≤ c → c ≤ max (x i) (x (i+1)) →
          ((t (r+i,c)).1 = r+i ∧ min (x i) (x (i+1)) ≤ (t (r+i,c)).2 ∧
            (t (r+i,c)).2 ≤ max (x i) (x (i+1))) ∨
          (0 < i ∧ c = x i ∧ t (r+i,c) = (r+(i-1),x i)) ∨
          (i+1 < h ∧ c = x (i+1) ∧ t (r+i,c) = (r+i+1,x (i+1)))
  · obtain ⟨l,hl,hsize⟩ := rows n m hm hrow
    exact ⟨l,hl,hsize.trans (Nat.mul_le_mul_right _ (by dsimp [C]; omega))⟩
  by_cases hnear : ∃ (f : Cell → Cell) (E : Finset Cell), packing n f ∧
      100 * ((Finset.range n ×ˢ Finset.range n).filter fun p => f p = p).card ≤ n ∧
      500 * E.card ≤ n ∧ ∀ v, onBoard n v → v ∉ E → m v ≠ v → f v = m v
  · obtain ⟨f,E,hf,hh,he,hagree⟩ := hnear
    obtain ⟨l,⟨hboard,hnd,hchain,huses⟩,havoid,hsize⟩ :=
      assemble n f E (layers n hsmall f hf hh E he)
    refine ⟨l,⟨hboard,hnd,hchain,?_⟩,hsize.trans
      (Nat.mul_le_mul_right _ (by dsimp [C]; omega))⟩
    intro v hv hne
    have heq := hagree v (hboard v hv) (havoid v hv) hne
    rw [← heq]
    exact huses v hv (by rwa [heq])
  · obtain ⟨l,E,hsize,hbudget,hboard,hnd,hchain,huses⟩ :=
      far n hN m hm hmax hholes hblocks hnear hrow
    obtain ⟨p,hp,hlen⟩ := repair hm l hboard hnd hchain E huses
    have hlen' := hlen.trans (Nat.mul_le_mul_right (p.length+1)
      (show 2*E.card+1 ≤ 2*B+1 by omega))
    exact ⟨p,hp,(absorb hlarge hsize hlen').trans
      (Nat.mul_le_mul_right _ (by dsimp [C]; omega))⟩

end OMA.R_mo_509392_R1_H2_R1_H1_R1
