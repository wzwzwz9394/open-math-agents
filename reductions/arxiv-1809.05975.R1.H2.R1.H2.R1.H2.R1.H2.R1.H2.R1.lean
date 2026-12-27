import OMAReductions.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Reduction of the minimal-counterexample core of the Four Color Theorem
(`arxiv-1809.05975.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2`).

The target asks for a deletion coloring that extends after at most one component swap. If the
graph is 4-colorable, that coloring already works. So assume the graph is not 4-colorable while
all smaller graphs with no `K_5` and no `K_{3,3}` minor are. This file proves in full that such a
graph is 5-connected (`five_connected`): no set of at most four vertices separates it.

* Separators that are an independent set plus a clique: contract a component of the other side
  onto the independent set; the two colorings have the same pattern and glue.
* Separators on four vertices `x, y, z, w` with `x z`, `y w` edges and `x y`, `z w` non-edges:
  Menger's theorem splits the component on each side into two adjacent connected pieces. Pieces of
  different kinds give a `K_{3,3}` minor, or a `K_5` minor when the separator is a 4-cycle. Pieces
  of the same kind give contractions with enough patterns; a Kempe swap that fails twice gives a
  `K_{3,3}` minor.

Two classical statements remain:
* `H1` (Birkhoff 1913): no such graph has a 5-vertex separator with at least two vertices on
  each side.
* `H2`: no such graph is internally 6-connected (the unavoidability and reducibility core of the
  Four Color Theorem).

The Menger part is reused from the merged proof for Written on the Wall II, Graph 189
(R2.H2.R1.H1.R1.H3), with credit to its authors.
-/

namespace OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open SimpleGraph
open OMA.S_arxiv_1809_05975

namespace BondyK
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
lemma chain_sub {R : V → V → Prop} {l l₁ : List V} (h : l.IsChain R) (hs : l₁ <:+: l) :
    l₁.IsChain R := by
  obtain ⟨s, t, rfl⟩ := hs
  exact (List.isChain_append.mp (List.isChain_append.mp h).1).2.1
lemma chain_pre {R : V → V → Prop} {l l₁ : List V} (h : l.IsChain R) (hs : l₁ <+: l) :
    l₁.IsChain R := by
  obtain ⟨t, rfl⟩ := hs
  exact (List.isChain_append.mp h).1
private def ABP (G : SimpleGraph V) (A B : Finset V) (l : List V) : Prop :=
  l.Nodup ∧ l.IsChain G.Adj ∧ (∃ a ∈ A, l.head? = some a) ∧ (∃ b ∈ B, l.getLast? = some b)
private def Sep (G : SimpleGraph V) (A B S : Finset V) : Prop :=
  ∀ l, ABP G A B l → ∃ x ∈ l, x ∈ S
lemma getLast?_app_cons (p q : List V) (y : V) :
    (p ++ y :: q).getLast? = (y :: q).getLast? := by
  rw [List.getLast?_append, List.getLast?_cons]; rfl
lemma erase_loops {R : V → V → Prop} : ∀ l : List V, l.IsChain R →
    ∃ l' : List V, l'.Nodup ∧ l'.IsChain R ∧ l'.head? = l.head? ∧
      l'.getLast? = l.getLast? ∧ ∀ z ∈ l', z ∈ l
  | [], _ => ⟨[], List.nodup_nil, List.isChain_nil, rfl, rfl, fun _ h => h⟩
  | z :: t, h => by
    obtain ⟨t', hnd, hch, hhd, hlast, hsub⟩ := erase_loops t (List.isChain_cons.mp h).2
    by_cases hz : z ∈ t'
    · obtain ⟨u, w, rfl⟩ := List.append_of_mem hz
      have ht : t ≠ [] := by
        rintro rfl; exact absurd (hsub z (by simp)) (by simp)
      obtain ⟨c, hc⟩ : ∃ c, t.getLast? = some c := by
        cases h' : t.getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp h') ht
        | some c => exact ⟨c, rfl⟩
      refine ⟨z :: w, hnd.sublist (List.sublist_append_right u _), hch.right_of_append, rfl,
        ?_, ?_⟩
      · rw [getLast?_app_cons] at hlast
        rw [hlast, hc, List.getLast?_cons, hc]; rfl
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsub a (by simp [ha]))
    · refine ⟨z :: t', List.nodup_cons.mpr ⟨hz, hnd⟩,
        hch.cons (fun y hy => (List.isChain_cons.mp h).1 y (by rw [← hhd]; exact hy)), rfl,
        by rw [List.getLast?_cons, List.getLast?_cons, hlast], ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hsub a ha)
lemma sep_chain {A B S : Finset V} (hS : Sep G A B S) {l : List V}
    (hch : l.IsChain G.Adj) (hA : ∃ a ∈ A, l.head? = some a)
    (hB : ∃ b ∈ B, l.getLast? = some b) : ∃ z ∈ l, z ∈ S := by
  obtain ⟨l', hnd, hch', hhd, hlast, hsub⟩ := erase_loops l hch
  obtain ⟨z, hz, hzS⟩ := hS l' ⟨hnd, hch', by rw [hhd]; exact hA, by rw [hlast]; exact hB⟩
  exact ⟨z, hsub z hz, hzS⟩
lemma abp_mono {H : SimpleGraph V} (hle : H ≤ G) {A B : Finset V} {l : List V}
    (h : ABP H A B l) : ABP G A B l :=
  ⟨h.1, h.2.1.imp (fun _ _ h => hle h), h.2.2⟩
lemma abp_reverse {A B : Finset V} {l : List V} (h : ABP G A B l) : ABP G B A l.reverse := by
  obtain ⟨hnd, hch, ⟨a, ha, hha⟩, ⟨b, hb, hlb⟩⟩ := h
  exact ⟨List.nodup_reverse.mpr hnd, List.isChain_reverse.mpr (hch.imp fun _ _ h => h.symm),
    ⟨b, hb, by simpa using hlb⟩, ⟨a, ha, by simpa using hha⟩⟩
lemma sep_reverse {A B S : Finset V} (h : Sep G A B S) : Sep G B A S := fun l hl => by
  obtain ⟨z, hz, hzS⟩ := h l.reverse (abp_reverse hl)
  exact ⟨z, List.mem_reverse.mp hz, hzS⟩
lemma exists_bad {R R' : V → V → Prop} : ∀ l : List V, l.IsChain R → ¬ l.IsChain R' →
    ∃ p u v q, l = p ++ u :: v :: q ∧ R u v ∧ ¬ R' u v
  | [], _, h' => absurd List.isChain_nil h'
  | [a], _, h' => absurd (List.isChain_singleton a) h'
  | a :: b :: t, h, h' => by
    rw [List.isChain_cons_cons] at h
    by_cases hab : R' a b
    · have : ¬ (b :: t).IsChain R' := fun hc => h' (List.isChain_cons_cons.mpr ⟨hab, hc⟩)
      obtain ⟨p, u, v, q, hl, h1, h2⟩ := exists_bad (b :: t) h.2 this
      exact ⟨a :: p, u, v, q, by rw [hl]; rfl, h1, h2⟩
    · exact ⟨[], a, b, t, rfl, h.1, hab⟩
lemma chain_del {H : SimpleGraph V} {x y : V}
    (hH : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ s(u, v) ≠ s(x, y))
    {l : List V} (hl : l.IsChain G.Adj) (hy : y ∉ l ∨ x ∉ l) : l.IsChain H.Adj :=
  hl.imp_of_mem_imp fun u v hu hv huv => (hH u v).mpr ⟨huv, fun he => by
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h1 h2 <;> tauto⟩
lemma nodup_aux {p q : List V} {a b : V} (h : (p ++ a :: b :: q).Nodup) : b ∉ p ++ [a] := by
  intro hb
  rw [List.nodup_append] at h
  rcases List.mem_append.mp hb with hb | hb
  · exact h.2.2 b hb b (by simp) rfl
  · have := List.nodup_cons.mp h.2.1
    simp at hb; subst hb; exact this.1 (by simp)
lemma nodup_aux2 {p q : List V} {a b : V} (h : (p ++ a :: b :: q).Nodup) : a ∉ b :: q :=
  (List.nodup_cons.mp (List.nodup_append.mp h).2.1).1
lemma abp_of_prefix {A B : Finset V} {m l : List V} (hp : m <+: l) (hnd : l.Nodup)
    (hA : ∃ a ∈ A, l.head? = some a) (hch : m.IsChain G.Adj)
    (hB : ∃ b ∈ B, m.getLast? = some b) : ABP G A B m := by
  refine ⟨hnd.sublist hp.sublist, hch, ?_, hB⟩
  obtain ⟨t, rfl⟩ := hp
  obtain ⟨b, -, hb⟩ := hB
  obtain ⟨a, ha, hha⟩ := hA
  cases m with
  | nil => simp at hb
  | cons c m => exact ⟨a, ha, by simpa using hha⟩
lemma sep_last {A X : Finset V} : Sep G A X X := fun l hl => by
  obtain ⟨b, hb, hlb⟩ := hl.2.2.2
  exact ⟨b, List.mem_of_getLast? hlb, hb⟩
lemma sep_of_pre {H : SimpleGraph V} {A B X T : Finset V}
    (hpre : ∀ l, ABP G A B l → ∃ m, m <+: l ∧ ABP H A X m) (hT : Sep H A X T) :
    Sep G A B T := fun l hl => by
  obtain ⟨m, hm, hmX⟩ := hpre l hl
  obtain ⟨z, hz, hzT⟩ := hT m hmX
  exact ⟨z, hm.subset hz, hzT⟩
lemma sep_of_suf {H : SimpleGraph V} {A B Y T : Finset V}
    (hsuf : ∀ l, ABP G A B l → ∃ m, m <:+ l ∧ ABP H Y B m) (hT : Sep H Y B T) :
    Sep G A B T := fun l hl => by
  obtain ⟨m, hm, hmX⟩ := hsuf l hl
  obtain ⟨z, hz, hzT⟩ := hT m hmX
  exact ⟨z, hm.subset hz, hzT⟩
lemma exists_first (P : V → Prop) : ∀ l : List V, (∃ z ∈ l, P z) →
    ∃ l1 z l2, l = l1 ++ z :: l2 ∧ P z ∧ ∀ w ∈ l1, ¬ P w
  | [], h => by simp at h
  | a :: t, h => by
    by_cases ha : P a
    · exact ⟨[], a, t, rfl, ha, by simp⟩
    · obtain ⟨z, hz, hPz⟩ := h
      have : ∃ z ∈ t, P z := by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact absurd hPz ha
        · exact ⟨z, hz, hPz⟩
      obtain ⟨l1, z', l2, rfl, h1, h2⟩ := exists_first P t this
      exact ⟨a :: l1, z', l2, rfl, h1, by simp [ha]; exact h2⟩
lemma exists_last (P : V → Prop) (l : List V) (h : ∃ z ∈ l, P z) :
    ∃ l1 z l2, l = l1 ++ z :: l2 ∧ P z ∧ ∀ w ∈ l2, ¬ P w := by
  obtain ⟨l1, z, l2, hl, h1, h2⟩ := exists_first P l.reverse (by simpa using h)
  refine ⟨l2.reverse, z, l1.reverse, ?_, h1, by simpa using h2⟩
  rw [← List.reverse_reverse l, hl]; simp
lemma trim {A B : Finset V} {l : List V} (hl : ABP G A B l) :
    ∃ l', ABP G A B l' ∧ (∀ x ∈ l'.tail, x ∉ A) ∧ (∀ x ∈ l'.dropLast, x ∉ B) ∧
      ∀ x ∈ l', x ∈ l := by
  obtain ⟨hnd, hch, ⟨a, ha, hha⟩, ⟨b, hb, hlb⟩⟩ := hl
  obtain ⟨l1, b', l2, rfl, hb', hl1⟩ :=
    exists_first (· ∈ B) l ⟨b, List.mem_of_getLast? hlb, hb⟩
  have hmA : ∃ z ∈ l1 ++ [b'], z ∈ A := by
    refine ⟨a, ?_, ha⟩
    rcases l1 with _ | ⟨c, l1'⟩
    · simp at hha; simp [hha]
    · simp at hha; simp [hha]
  obtain ⟨m1, a', m2, hm, ha', hm2⟩ := exists_last (· ∈ A) (l1 ++ [b']) hmA
  have hL : l1 ++ b' :: l2 = m1 ++ (a' :: m2) ++ l2 := by
    rw [← hm]; simp
  have hinf : a' :: m2 <:+: l1 ++ b' :: l2 := ⟨m1, l2, hL.symm⟩
  refine ⟨a' :: m2, ⟨hnd.sublist hinf.sublist, chain_sub hch hinf, ⟨a', ha', rfl⟩,
    ⟨b', hb', ?_⟩⟩, hm2, ?_, fun z hz => hinf.subset hz⟩
  · rw [← getLast?_app_cons m1, ← hm]; simp
  · have : l1 = m1 ++ (a' :: m2).dropLast := by
      rw [← List.dropLast_append_cons, ← hm, List.dropLast_concat]
    intro z hz
    exact hl1 z (by rw [this]; exact List.mem_append_right _ hz)
lemma trim_family {A B : Finset V} {k : ℕ} {P : Fin k → List V} (hP : ∀ i, ABP G A B (P i))
    (hd : ∀ i j, i ≠ j → ∀ x ∈ P i, x ∉ P j) :
    ∃ P' : Fin k → List V, (∀ i, ABP G A B (P' i) ∧ (∀ x ∈ (P' i).tail, x ∉ A) ∧
        (∀ x ∈ (P' i).dropLast, x ∉ B)) ∧ ∀ i j, i ≠ j → ∀ x ∈ P' i, x ∉ P' j := by
  choose P' h1 h2 h3 h4 using fun i => trim (hP i)
  exact ⟨P', fun i => ⟨h1 i, h2 i, h3 i⟩,
    fun i j hij x hx hx' => hd i j hij x (h4 i x hx) (h4 j x hx')⟩
lemma base {A B : Finset V} {k : ℕ} (hE : ∀ u v, ¬ G.Adj u v)
    (hsep : ∀ S, Sep G A B S → k ≤ S.card) :
    ∃ P : Fin k → List V, (∀ i, ABP G A B (P i)) ∧ ∀ i j, i ≠ j → ∀ x ∈ P i, x ∉ P j := by
  have hk : k ≤ (A ∩ B).card := hsep _ (fun l hl => by
    obtain ⟨hnd, hch, ⟨a, ha, hha⟩, ⟨b, hb, hlb⟩⟩ := hl
    obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hha
    cases t with
    | nil =>
      simp at hlb
      exact ⟨a, by simp, Finset.mem_inter.mpr ⟨ha, by rw [hlb]; exact hb⟩⟩
    | cons c t => exact absurd (List.isChain_cons_cons.mp hch).1 (hE a c))
  let e := (A ∩ B).equivFin.symm
  refine ⟨fun i => [(e (Fin.castLE hk i)).1], fun i => ⟨List.nodup_singleton _,
    List.isChain_singleton _, ⟨_, (Finset.mem_inter.mp (e _).2).1, rfl⟩,
    ⟨_, (Finset.mem_inter.mp (e _).2).2, rfl⟩⟩, ?_⟩
  intro i j hij x hx hx'
  simp only [List.mem_singleton] at hx hx'
  exact hij (Fin.castLE_injective hk (e.injective (Subtype.ext (hx.symm.trans hx'))))
lemma pre {H : SimpleGraph V} {x y : V}
    (hH : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ s(u, v) ≠ s(x, y))
    {A B S : Finset V} (hSH : Sep H A B S) {q : List V} (hq : (y :: q).IsChain H.Adj)
    (hqB : ∃ b ∈ B, (y :: q).getLast? = some b) (hqS : ∀ z ∈ y :: q, z ∉ S)
    {l : List V} (hl : ABP G A B l) : ∃ m, m <+: l ∧ ABP H A (insert x S) m := by
  obtain ⟨hnd, hch, hA, hB⟩ := hl
  have key : ∀ l1, l1 <+: l → l1.IsChain H.Adj → (∃ z ∈ l1, z ∈ S) →
      ∃ m, m <+: l ∧ ABP H A (insert x S) m := by
    rintro l1 hp hc ⟨z, hz, hzS⟩
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hz
    have hp' : s ++ [z] <+: s ++ z :: t := ⟨t, by simp⟩
    exact ⟨s ++ [z], hp'.trans hp, abp_of_prefix (hp'.trans hp) hnd hA (chain_pre hc hp')
      ⟨z, Finset.mem_insert_of_mem hzS, by simp⟩⟩
  by_cases hl : l.IsChain H.Adj
  · exact key l (List.prefix_refl l) hl (sep_chain hSH hl hA hB)
  · obtain ⟨p, u, v, q', rfl, huv, hnuv⟩ := exists_bad l hch hl
    have he : s(u, v) = s(x, y) := by
      by_contra hne; exact hnuv ((hH u v).mpr ⟨huv, hne⟩)
    have hp : p ++ [u] <+: p ++ u :: v :: q' := ⟨v :: q', by simp⟩
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1 h2
      exact ⟨p ++ [u], hp, abp_of_prefix hp hnd hA
        (chain_del hH (chain_pre hch hp) (Or.inl (nodup_aux hnd)))
        ⟨u, Finset.mem_insert_self _ _, by simp⟩⟩
    · subst h1 h2
      have hc : (p ++ [u]).IsChain H.Adj :=
        chain_del hH (chain_pre hch hp) (Or.inr (nodup_aux hnd))
      by_cases hm : ∃ z ∈ p ++ [u], z ∈ S
      · exact key _ hp hc hm
      · exfalso
        push_neg at hm
        obtain ⟨z, hz, hzS⟩ := sep_chain hSH (l := p ++ u :: q)
          (List.isChain_split.mpr ⟨hc, hq⟩) (by simpa using hA)
          (by rw [getLast?_app_cons]; exact hqB)
        rcases List.mem_append.mp hz with hz | hz
        · exact hm z (List.mem_append_left _ hz) hzS
        · exact hqS z hz hzS
lemma suf {H : SimpleGraph V} {x y : V}
    (hH : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ s(u, v) ≠ s(x, y))
    {A B S : Finset V} (hSH : Sep H A B S) {p : List V} (hp : (p ++ [x]).IsChain H.Adj)
    (hpA : ∃ a ∈ A, (p ++ [x]).head? = some a) (hpS : ∀ z ∈ p ++ [x], z ∉ S)
    {l : List V} (hl : ABP G A B l) : ∃ m, m <:+ l ∧ ABP H (insert y S) B m := by
  have hH' : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ s(u, v) ≠ s(y, x) := by
    intro u v; rw [Sym2.eq_swap (a := y)]; exact hH u v
  have e : x :: p.reverse = (p ++ [x]).reverse := by simp
  obtain ⟨m, hm, hmA⟩ := pre (x := y) (y := x) (q := p.reverse) hH' (sep_reverse hSH)
    (by rw [e]; exact List.isChain_reverse.mpr (hp.imp fun _ _ h => h.symm))
    (by rw [e, List.getLast?_reverse]; exact hpA)
    (fun z hz => hpS z (by rw [e] at hz; simp at hz ⊢; tauto)) (abp_reverse hl)
  exact ⟨m.reverse, List.reverse_prefix.mp (by simpa using hm), by simpa using abp_reverse hmA⟩
lemma mem_tail_of {c d : List V} {v z : V} (hz : z ∈ d) : z ∈ (c ++ v :: d).tail := by
  cases c <;> simp [hz]
lemma glue {H : SimpleGraph V} (hle : H ≤ G) {x y : V} (hxy : G.Adj x y) {A B S : Finset V}
    (hx : x ∉ S) (hy : y ∉ S) (hSH : Sep H A B S) {k : ℕ} (hk : S.card + 1 = k)
    {P Q : Fin k → List V}
    (hP : ∀ i, ABP H A (insert x S) (P i) ∧ ∀ z ∈ (P i).dropLast, z ∉ insert x S)
    (hPd : ∀ i j, i ≠ j → ∀ z ∈ P i, z ∉ P j)
    (hQ : ∀ j, ABP H (insert y S) B (Q j) ∧ ∀ z ∈ (Q j).tail, z ∉ insert y S)
    (hQd : ∀ i j, i ≠ j → ∀ z ∈ Q i, z ∉ Q j) :
    ∃ R : Fin k → List V, (∀ i, ABP G A B (R i)) ∧ ∀ i j, i ≠ j → ∀ z ∈ R i, z ∉ R j := by
  have hxy' : x ≠ y := G.ne_of_adj hxy
  choose lt hltX hlt using fun i => (hP i).1.2.2.2
  choose hd hhdY hhd using fun j => (hQ j).1.2.2.1
  have hPdec : ∀ i, ∃ a, P i = a ++ [lt i] := fun i => List.getLast?_eq_some_iff.mp (hlt i)
  have hQdec : ∀ j, ∃ d, Q j = hd j :: d := fun j => List.head?_eq_some_iff.mp (hhd j)
  have hltmem : ∀ i, lt i ∈ P i := fun i => List.mem_of_getLast? (hlt i)
  have hhdmem : ∀ j, hd j ∈ Q j := fun j => List.mem_of_head? (hhd j)
  have hPS : ∀ i, ∀ z ∈ P i, z ∈ S → z = lt i := by
    intro i z hz hzS
    obtain ⟨a, ha⟩ := hPdec i
    rw [ha] at hz
    rcases List.mem_append.mp hz with h | h
    · exact absurd (Finset.mem_insert_of_mem hzS)
        ((hP i).2 z (by rw [ha, List.dropLast_concat]; exact h))
    · simpa using h
  have hQS : ∀ j, ∀ z ∈ Q j, z ∈ S → z = hd j := by
    intro j z hz hzS
    obtain ⟨d, hd'⟩ := hQdec j
    rw [hd'] at hz
    rcases List.mem_cons.mp hz with h | h
    · exact h
    · exact absurd (Finset.mem_insert_of_mem hzS) ((hQ j).2 z (by rw [hd']; exact h))
  have meet : ∀ i j, ∀ v ∈ P i, v ∈ Q j → v ∈ S := by
    intro i j v hvP hvQ
    by_contra hvS
    obtain ⟨a, b, hab⟩ := List.append_of_mem hvP
    obtain ⟨c, d, hcd⟩ := List.append_of_mem hvQ
    have h1 : (a ++ [v]).IsChain H.Adj := chain_pre (hP i).1.2.1 ⟨b, by rw [hab]; simp⟩
    have h2 : (v :: d).IsChain H.Adj := (hQ j).1.2.1.suffix ⟨c, hcd.symm⟩
    obtain ⟨a0, ha0, hha0⟩ := (hP i).1.2.2.1
    obtain ⟨b0, hb0, hlb0⟩ := (hQ j).1.2.2.2
    obtain ⟨z, hz, hzS⟩ := sep_chain hSH (List.isChain_split.mpr ⟨h1, h2⟩)
      ⟨a0, ha0, by rw [hab] at hha0; simpa using hha0⟩
      ⟨b0, hb0, by rw [hcd, getLast?_app_cons] at hlb0; rw [getLast?_app_cons]; exact hlb0⟩
    rcases List.mem_append.mp hz with hz | hz
    · exact (hP i).2 z (by rw [hab, List.dropLast_append_cons]; exact List.mem_append_left _ hz)
        (Finset.mem_insert_of_mem hzS)
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact hvS hzS
      · exact (hQ j).2 z (by rw [hcd]; exact mem_tail_of hz) (Finset.mem_insert_of_mem hzS)
  have hdinj : Function.Injective hd := by
    intro j j' h
    by_contra hne
    exact hQd j j' hne (hd j) (hhdmem j) (h ▸ hhdmem j')
  have hY : (insert y S).card = k := by rw [Finset.card_insert_of_notMem hy, hk]
  have hsurj : ∀ w ∈ insert y S, ∃ j, hd j = w := by
    have himg : Finset.univ.image hd = insert y S := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hw
        exact hhdY j
      · rw [Finset.card_image_of_injective _ hdinj, Finset.card_univ, Fintype.card_fin, hY]
    intro w hw
    rw [← himg] at hw
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hw
    exact ⟨j, hj⟩
  obtain ⟨f, hf⟩ : ∃ f : V → V, f = fun v => if v = x then y else v := ⟨_, rfl⟩
  have hfx : f x = y := by simp [hf]
  have hfS : ∀ v, v ≠ x → f v = v := by intro v hv; simp [hf, hv]
  have hltS : ∀ i, lt i ≠ x → lt i ∈ S := fun i h =>
    (Finset.mem_insert.mp (hltX i)).resolve_left h
  have hfY : ∀ i, f (lt i) ∈ insert y S := by
    intro i
    by_cases h : lt i = x
    · rw [h, hfx]; exact Finset.mem_insert_self _ _
    · rw [hfS _ h]; exact Finset.mem_insert_of_mem (hltS i h)
  choose σ hσ using fun i => hsurj _ (hfY i)
  have hσinj : Function.Injective σ := by
    intro i i' h
    have h1 : f (lt i) = f (lt i') := by rw [← hσ i, ← hσ i', h]
    have h2 : lt i = lt i' := by
      by_cases ha : lt i = x <;> by_cases hb : lt i' = x
      · rw [ha, hb]
      · rw [ha, hfx, hfS _ hb] at h1; exact absurd (h1 ▸ hltS i' hb) hy
      · rw [hb, hfx, hfS _ ha] at h1; exact absurd (h1.symm ▸ hltS i ha) hy
      · rwa [hfS _ ha, hfS _ hb] at h1
    by_contra hne
    exact hPd i i' hne _ (hltmem i) (h2 ▸ hltmem i')
  obtain ⟨R, hR⟩ : ∃ R : Fin k → List V, R = fun i =>
      if lt i = x then P i ++ Q (σ i) else P i ++ (Q (σ i)).tail := ⟨_, rfl⟩
  have memR : ∀ i z, z ∈ R i → z ∈ P i ∨ z ∈ Q (σ i) := by
    intro i z hz
    rw [hR] at hz
    simp only at hz
    split_ifs at hz
    · exact List.mem_append.mp hz
    · rcases List.mem_append.mp hz with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_of_mem_tail h)
  have hRabp : ∀ i, ABP G A B (R i) := by
    intro i
    obtain ⟨a, ha⟩ := hPdec i
    obtain ⟨d, hd'⟩ := hQdec (σ i)
    have hPch : (P i).IsChain G.Adj := (hP i).1.2.1.imp fun _ _ h => hle h
    have hQch : (Q (σ i)).IsChain G.Adj := (hQ (σ i)).1.2.1.imp fun _ _ h => hle h
    have hPnd := (hP i).1.1
    have hQnd := (hQ (σ i)).1.1
    obtain ⟨a0, ha0, hha0⟩ := (hP i).1.2.2.1
    obtain ⟨b0, hb0, hlb0⟩ := (hQ (σ i)).1.2.2.2
    rw [ha] at hPch hPnd hha0
    rw [hd'] at hQch hQnd hlb0
    by_cases hx' : lt i = x
    · have hdy : hd (σ i) = y := by rw [hσ i, hx', hfx]
      have hRi : R i = a ++ [lt i] ++ hd (σ i) :: d := by
        rw [hR]; simp only [if_pos hx']; rw [ha, hd']
      rw [hRi]
      refine ⟨?_, ?_, ⟨a0, ha0, by simpa using hha0⟩,
        ⟨b0, hb0, by rw [getLast?_app_cons]; exact hlb0⟩⟩
      · rw [List.nodup_append]
        refine ⟨hPnd, hQnd, ?_⟩
        rintro z hz z' hz' rfl
        have hzS := meet i (σ i) z (by rw [ha]; exact hz) (by rw [hd']; exact hz')
        have := hPS i z (by rw [ha]; exact hz) hzS
        exact hx (by rw [← hx', ← this]; exact hzS)
      · refine hPch.append hQch ?_
        intro u hu w hw
        simp at hu hw
        rw [← hu, ← hw, hx', hdy]; exact hxy
    · have hdl : hd (σ i) = lt i := by rw [hσ i, hfS _ hx']
      have hRi : R i = a ++ lt i :: d := by
        rw [hR]; simp only [if_neg hx']; rw [ha, hd', hdl]; simp
      rw [hdl] at hQch hQnd hlb0
      rw [hRi]
      refine ⟨?_, List.isChain_split.mpr ⟨hPch, hQch⟩, ⟨a0, ha0, by simpa using hha0⟩,
        ⟨b0, hb0, by rw [getLast?_app_cons]; exact hlb0⟩⟩
      have e : a ++ lt i :: d = (a ++ [lt i]) ++ d := by simp
      rw [e, List.nodup_append]
      refine ⟨hPnd, (List.nodup_cons.mp hQnd).2, ?_⟩
      rintro z hz z' hz' rfl
      have hzQ : z ∈ Q (σ i) := by rw [hd', hdl]; exact List.mem_cons_of_mem _ hz'
      have hzS := meet i (σ i) z (by rw [ha]; exact hz) hzQ
      have := hQS (σ i) z hzQ hzS
      rw [hdl] at this
      exact (List.nodup_cons.mp hQnd).1 (this ▸ hz')
  refine ⟨R, hRabp, ?_⟩
  have cross : ∀ i i', i ≠ i' → ∀ z ∈ P i, z ∉ Q (σ i') := by
    intro i i' hii' z h1 h2
    have hzS := meet i (σ i') z h1 h2
    have e1 := hPS i z h1 hzS
    have e2 := hQS (σ i') z h2 hzS
    have hne : lt i ≠ x := fun h => hx (by rw [← h, ← e1]; exact hzS)
    have : hd (σ i) = hd (σ i') := by rw [hσ i, hfS _ hne, ← e1, e2]
    exact hii' (hσinj (hdinj this))
  intro i i' hii' z hz hz'
  rcases memR i z hz with h1 | h1 <;> rcases memR i' z hz' with h2 | h2
  · exact hPd i i' hii' z h1 h2
  · exact cross i i' hii' z h1 h2
  · exact cross i' i (Ne.symm hii') z h2 h1
  · exact hQd (σ i) (σ i') (fun h => hii' (hσinj h)) z h1 h2
lemma step {H : SimpleGraph V} {x y : V} (hle : H ≤ G) (hxy : G.Adj x y)
    (hH : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ s(u, v) ≠ s(x, y))
    (ih : ∀ (A B : Finset V) (k : ℕ), (∀ S, Sep H A B S → k ≤ S.card) →
      ∃ P : Fin k → List V, (∀ i, ABP H A B (P i)) ∧ ∀ i j, i ≠ j → ∀ z ∈ P i, z ∉ P j)
    {A B : Finset V} {k : ℕ} (hsep : ∀ S, Sep G A B S → k ≤ S.card)
    {S : Finset V} (hSH : Sep H A B S) (hSk : S.card < k)
    {p q : List V} (hl0 : ABP G A B (p ++ x :: y :: q)) (hav : ∀ z ∈ p ++ x :: y :: q, z ∉ S) :
    ∃ P : Fin k → List V, (∀ i, ABP G A B (P i)) ∧ ∀ i j, i ≠ j → ∀ z ∈ P i, z ∉ P j := by
  obtain ⟨hnd, hch, hA, hB⟩ := hl0
  have hx : x ∉ S := hav x (by simp)
  have hy : y ∉ S := hav y (by simp)
  have hp : p ++ [x] <+: p ++ x :: y :: q := ⟨y :: q, by simp⟩
  have hs : y :: q <:+ p ++ x :: y :: q := ⟨p ++ [x], by simp⟩
  have hpch : (p ++ [x]).IsChain H.Adj :=
    chain_del hH (chain_pre hch hp) (Or.inl (nodup_aux hnd))
  have hqch : (y :: q).IsChain H.Adj :=
    chain_del hH (hch.suffix hs) (Or.inr (nodup_aux2 hnd))
  have hpre : ∀ l, ABP G A B l → ∃ m, m <+: l ∧ ABP H A (insert x S) m := fun l hl =>
    pre hH hSH hqch (by rw [← getLast?_app_cons p]; simpa using hB)
      (fun z hz => hav z (by simp at hz ⊢; tauto)) hl
  have hsuf : ∀ l, ABP G A B l → ∃ m, m <:+ l ∧ ABP H (insert y S) B m := fun l hl =>
    suf hH hSH hpch (by simpa using hA) (fun z hz => hav z (by simp at hz ⊢; tauto)) hl
  have hXk : k ≤ (insert x S).card := hsep _ (sep_of_pre hpre sep_last)
  have hk : S.card + 1 = k := by rw [Finset.card_insert_of_notMem hx] at hXk; omega
  obtain ⟨P, hP, hPd⟩ := ih A (insert x S) k (fun T hT => hsep T (sep_of_pre hpre hT))
  obtain ⟨Q, hQ, hQd⟩ := ih (insert y S) B k (fun T hT => hsep T (sep_of_suf hsuf hT))
  obtain ⟨P', hP', hP'd⟩ := trim_family hP hPd
  obtain ⟨Q', hQ', hQ'd⟩ := trim_family hQ hQd
  exact glue hle hxy hx hy hSH hk (fun i => ⟨(hP' i).1, (hP' i).2.2⟩) hP'd
    (fun j => ⟨(hQ' j).1, (hQ' j).2.1⟩) hQ'd
theorem menger_aux (G : SimpleGraph V) : ∀ (A B : Finset V) (k : ℕ),
    (∀ S, Sep G A B S → k ≤ S.card) →
    ∃ P : Fin k → List V, (∀ i, ABP G A B (P i)) ∧ ∀ i j, i ≠ j → ∀ x ∈ P i, x ∉ P j := by
  induction G using WellFoundedLT.induction with
  | _ G ih =>
  intro A B k hsep
  by_cases hE : ∃ x y, G.Adj x y
  swap
  · push_neg at hE; exact base hE hsep
  obtain ⟨x, y, hxy⟩ := hE
  obtain ⟨H, hHdef⟩ : ∃ H, H = G.deleteEdges {s(x, y)} := ⟨_, rfl⟩
  have hH : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ s(u, v) ≠ s(x, y) := by
    intro u v; rw [hHdef, deleteEdges_adj]; simp
  have hle : H ≤ G := hHdef ▸ deleteEdges_le _
  have hlt : H < G := lt_of_le_of_ne hle (fun h => ((hH x y).mp (by rw [h]; exact hxy)).2 rfl)
  by_cases hc : ∀ S, Sep H A B S → k ≤ S.card
  · obtain ⟨P, hP, hPd⟩ := ih H hlt A B k hc
    exact ⟨P, fun i => abp_mono hle (hP i), hPd⟩
  · push_neg at hc
    obtain ⟨S, hSH, hSk⟩ := hc
    have hnG : ¬ Sep G A B S := fun h => absurd (hsep S h) (by omega)
    simp only [Sep, not_forall, not_exists, not_and] at hnG
    obtain ⟨l0, hl0, hav⟩ := hnG
    have hnH : ¬ l0.IsChain H.Adj := fun hc => by
      obtain ⟨z, hz, hzS⟩ := hSH l0 ⟨hl0.1, hc, hl0.2.2⟩; exact hav z hz hzS
    obtain ⟨p, u, v, q, rfl, huv, hnuv⟩ := exists_bad l0 hl0.2.1 hnH
    have he : s(u, v) = s(x, y) := by
      by_contra hne; exact hnuv ((hH u v).mpr ⟨huv, hne⟩)
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hl0 hav
    · exact step hle hxy hH (ih H hlt) hsep hSH hSk hl0 hav
    · exact step hle hxy.symm (fun a b => by rw [hH a b, Sym2.eq_swap (a := x) (b := y)])
        (ih H hlt) hsep hSH hSk hl0 hav
theorem menger [DecidableRel G.Adj] (A B : Finset V) (k : ℕ)
    (hsep : ∀ S : Finset V, (∀ l, ABP G A B l → ∃ x ∈ l, x ∈ S) → k ≤ S.card) :
    ∃ P : Fin k → List V, (∀ i, ABP G A B (P i)) ∧
      ∀ i j, i ≠ j → ∀ x ∈ P i, x ∉ P j := by
  exact menger_aux G A B k hsep
theorem menger_trim [DecidableRel G.Adj] (A B : Finset V) (k : ℕ)
    (hsep : ∀ S : Finset V, (∀ l, ABP G A B l → ∃ x ∈ l, x ∈ S) → k ≤ S.card) :
    ∃ P : Fin k → List V, (∀ i, ABP G A B (P i) ∧ (∀ x ∈ (P i).tail, x ∉ A) ∧
        (∀ x ∈ (P i).dropLast, x ∉ B)) ∧
      ∀ i j, i ≠ j → ∀ x ∈ P i, x ∉ P j := by
  obtain ⟨P, hP, hPd⟩ := menger A B k hsep
  exact trim_family hP hPd
end BondyK

private def HasBipartiteMinor {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (A B : Fin 3 → Set V),
    (∀ i, (A i).Nonempty ∧ (G.induce (A i)).Connected) ∧
    (∀ j, (B j).Nonempty ∧ (G.induce (B j)).Connected) ∧
    (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    (∀ i j, Disjoint (A i) (B j)) ∧
    (∀ i j, ∃ u ∈ A i, ∃ v ∈ B j, G.Adj u v)

private def Admissible {V : Type} (G : SimpleGraph V) : Prop :=
  ¬ HasCompleteMinor G 5 ∧ ¬ HasBipartiteMinor G

private lemma admissible_transfer {V W : Type} {G : SimpleGraph V} {F : SimpleGraph W}
    (lift : Set W → Set V)
    (hconn : ∀ s, s.Nonempty ∧ (F.induce s).Connected →
      (lift s).Nonempty ∧ (G.induce (lift s)).Connected)
    (hdisj : ∀ s t, Disjoint s t → Disjoint (lift s) (lift t))
    (hedge : ∀ s t, (∃ u ∈ s, ∃ v ∈ t, F.Adj u v) →
      ∃ u ∈ lift s, ∃ v ∈ lift t, G.Adj u v)
    (hG : Admissible G) : Admissible F := by
  constructor
  · rintro ⟨B, hc, hd, he⟩
    exact hG.1 ⟨lift ∘ B, fun i => hconn _ (hc i),
      fun i j hij => hdisj _ _ (hd i j hij), fun i j hij => hedge _ _ (he i j hij)⟩
  · rintro ⟨A, B, ha, hb, haa, hbb, hab, he⟩
    exact hG.2 ⟨lift ∘ A, lift ∘ B, fun i => hconn _ (ha i), fun i => hconn _ (hb i),
      fun i j hij => hdisj _ _ (haa i j hij), fun i j hij => hdisj _ _ (hbb i j hij),
      fun i j => hdisj _ _ (hab i j), fun i j => hedge _ _ (he i j)⟩


private def E {V : Type} (G : SimpleGraph V) (P Q : Set V) : Prop := ∃ u ∈ P, ∃ v ∈ Q, G.Adj u v

lemma E.symm {V : Type} {G : SimpleGraph V} {P Q : Set V} (h : E G P Q) : E G Q P := by
  obtain ⟨u, hu, v, hv, e⟩ := h
  exact ⟨v, hv, u, hu, e.symm⟩

lemma E.mono {V : Type} {G : SimpleGraph V} {P Q P' Q' : Set V} (h : E G P Q)
    (h1 : P ⊆ P') (h2 : Q ⊆ Q') : E G P' Q' := by
  obtain ⟨u, hu, v, hv, e⟩ := h
  exact ⟨u, h1 hu, v, h2 hv, e⟩

lemma conn_of_root {V : Type} {G : SimpleGraph V} {S : Set V}
    (r : V) (hr : r ∈ S)
    (h : ∀ x : V, (hx : x ∈ S) → (G.induce S).Reachable ⟨r, hr⟩ ⟨x, hx⟩) :
    (G.induce S).Connected := by
  haveI : Nonempty S := ⟨⟨r, hr⟩⟩
  exact ⟨fun a b => (h a.1 a.2).symm.trans (h b.1 b.2)⟩

lemma conn_singleton {V : Type} (G : SimpleGraph V) (v : V) :
    (G.induce ({v} : Set V)).Connected := by
  refine conn_of_root v rfl (fun x hx => ?_)
  have hx' : x = v := hx
  subst hx'
  exact Reachable.refl _

lemma reach_mono {V : Type} {G : SimpleGraph V} {S T : Set V} (hST : S ⊆ T)
    {u v : V} (hu : u ∈ S) (hv : v ∈ S)
    (hr : (G.induce S).Reachable ⟨u, hu⟩ ⟨v, hv⟩) :
    (G.induce T).Reachable ⟨u, hST hu⟩ ⟨v, hST hv⟩ := by
  let f : G.induce S →g G.induce T := ⟨fun x => ⟨x.1, hST x.2⟩, fun h => h⟩
  exact hr.map f

lemma conn_union {V : Type} {G : SimpleGraph V} {S T : Set V}
    (hS : (G.induce S).Connected) (hT : (G.induce T).Connected) (h : E G S T) :
    (G.induce (S ∪ T)).Connected := by
  obtain ⟨u, hu, v, hv, huv⟩ := h
  refine conn_of_root u (Or.inl hu) (fun x hx => ?_)
  rcases hx with hxS | hxT
  · exact reach_mono Set.subset_union_left hu hxS (hS ⟨u, hu⟩ ⟨x, hxS⟩)
  · have hstep : (G.induce (S ∪ T)).Adj ⟨u, Or.inl hu⟩ ⟨v, Or.inr hv⟩ := huv
    exact hstep.reachable.trans
      (reach_mono Set.subset_union_right hv hxT (hT ⟨v, hv⟩ ⟨x, hxT⟩))

lemma reach_ind {V : Type} {G : SimpleGraph V} {M : Set V} {a b : V} {ha : a ∈ M} {hb : b ∈ M}
    (h : (G.induce M).Reachable ⟨a, ha⟩ ⟨b, hb⟩) (N : V → Prop) (h0 : N a)
    (hs : ∀ u v, u ∈ M → v ∈ M → N u → G.Adj u v → N v) : N b := by
  have h' := (reachable_iff_reflTransGen _ _).1 h
  have key : ∀ q : M, Relation.ReflTransGen (G.induce M).Adj ⟨a, ha⟩ q → N q.1 := by
    intro q hq
    induction hq with
    | refl => exact h0
    | tail _ e ih => exact hs _ _ (Subtype.prop _) (Subtype.prop _) ih e
  exact key _ h'

private def Comp {V : Type} (G : SimpleGraph V) (M : Set V) (a : V) : Set V :=
  {u | ∃ (ha : a ∈ M) (hu : u ∈ M), (G.induce M).Reachable ⟨a, ha⟩ ⟨u, hu⟩}

lemma comp_self {V : Type} {G : SimpleGraph V} {M : Set V} {a : V} (ha : a ∈ M) :
    a ∈ Comp G M a := ⟨ha, ha, Reachable.refl _⟩

lemma comp_sub {V : Type} {G : SimpleGraph V} {M : Set V} {a : V} : Comp G M a ⊆ M :=
  fun _ h => h.2.1

lemma comp_closed {V : Type} {G : SimpleGraph V} {M : Set V} {a u v : V}
    (hu : u ∈ Comp G M a) (hv : v ∈ M) (e : G.Adj u v) : v ∈ Comp G M a := by
  obtain ⟨ha, hu, r⟩ := hu
  have : (G.induce M).Adj ⟨u, hu⟩ ⟨v, hv⟩ := e
  exact ⟨ha, hv, r.trans this.reachable⟩

lemma comp_conn {V : Type} {G : SimpleGraph V} {M : Set V} {a : V} (ha : a ∈ M) :
    (G.induce (Comp G M a)).Connected := by
  refine conn_of_root a (comp_self ha) (fun x hx => ?_)
  obtain ⟨_, hxM, r⟩ := id hx
  have := reach_ind r (fun u => ∃ hu : u ∈ Comp G M a,
    (G.induce (Comp G M a)).Reachable ⟨a, comp_self ha⟩ ⟨u, hu⟩) ⟨comp_self ha, Reachable.refl _⟩
    (by
      rintro u v _ hv ⟨hu, r⟩ e
      have hv' := comp_closed hu hv e
      have : (G.induce (Comp G M a)).Adj ⟨u, hu⟩ ⟨v, hv'⟩ := e
      exact ⟨hv', r.trans this.reachable⟩)
  exact this.2

lemma sub_comp {V : Type} {G : SimpleGraph V} {M N : Set V} {a : V} (ha : a ∈ N) (hN : N ⊆ M)
    (hc : (G.induce N).Connected) : N ⊆ Comp G M a :=
  fun x hx => ⟨hN ha, hN hx, reach_mono hN ha hx (hc ⟨a, ha⟩ ⟨x, hx⟩)⟩

/-- A connected set in `M` that contains `x`, avoids `y` and touches `y`. -/
lemma chain_piece {V : Type} {G : SimpleGraph V} {M : Set V} {x y : V} (hx : x ∈ M) (hy : y ∈ M)
    (hne : x ≠ y) (h : (G.induce M).Reachable ⟨x, hx⟩ ⟨y, hy⟩) :
    ∃ P : Set V, x ∈ P ∧ y ∉ P ∧ P ⊆ M ∧ (G.induce P).Connected ∧ E G P {y} := by
  have hx' : x ∈ M \ {y} := ⟨hx, hne⟩
  refine ⟨Comp G (M \ {y}) x, comp_self hx', fun h => (comp_sub h).2 rfl,
    fun u hu => (comp_sub hu).1, comp_conn hx', ?_⟩
  by_contra hno
  have := reach_ind h (fun u => u ∈ Comp G (M \ {y}) x) (comp_self hx') (by
    intro u v _ hv hu e
    refine comp_closed hu ⟨hv, ?_⟩ e
    rintro rfl
    exact hno ⟨u, hu, v, rfl, e⟩)
  exact (comp_sub this).2 rfl

lemma minor_model {V W : Type} {G : SimpleGraph V} {F : SimpleGraph W} (φ : W → Set V)
    (hc : ∀ w, (G.induce (φ w)).Connected) (hd : ∀ w w', w ≠ w' → Disjoint (φ w) (φ w'))
    (he : ∀ w w', F.Adj w w' → E G (φ w) (φ w')) (hG : Admissible G) : Admissible F := by
  refine admissible_transfer (fun s => {v | ∃ w ∈ s, v ∈ φ w}) ?_ ?_ ?_ hG
  · rintro s ⟨⟨w0, hw0⟩, hs⟩
    obtain ⟨⟨r, hr⟩⟩ := (hc w0).nonempty
    refine ⟨⟨r, w0, hw0, hr⟩, conn_of_root r ⟨w0, hw0, hr⟩ ?_⟩
    rintro x ⟨w, hw, hx⟩
    have fib (w : W) (hw : w ∈ s) (x y : V) (hx : x ∈ φ w) (hy : y ∈ φ w) :
        (G.induce {v | ∃ w ∈ s, v ∈ φ w}).Reachable ⟨x, w, hw, hx⟩ ⟨y, w, hw, hy⟩ :=
      reach_mono (S := φ w) (T := {v | ∃ w ∈ s, v ∈ φ w}) (fun z hz => ⟨w, hw, hz⟩) hx hy
        (hc w ⟨x, hx⟩ ⟨y, hy⟩)
    have := reach_ind (hs ⟨w0, hw0⟩ ⟨w, hw⟩) (fun w => ∃ hw : w ∈ s, ∀ x, ∀ hx : x ∈ φ w,
      (G.induce {v | ∃ w ∈ s, v ∈ φ w}).Reachable ⟨r, w0, hw0, hr⟩ ⟨x, w, hw, hx⟩)
      ⟨hw0, fun x hx => fib w0 hw0 r x hr hx⟩ (by
        rintro w1 w2 _ h2 ⟨h1, ih⟩ e
        obtain ⟨u, hu, v, hv, huv⟩ := he _ _ e
        have e' : (G.induce {v | ∃ w ∈ s, v ∈ φ w}).Adj ⟨u, w1, h1, hu⟩ ⟨v, w2, h2, hv⟩ := huv
        exact ⟨h2, fun x hx => (ih u hu).trans (e'.reachable.trans (fib w2 h2 v x hv hx))⟩)
    exact this.2 x hx
  · intro s t hst
    refine Set.disjoint_left.2 ?_
    rintro v ⟨w, hw, hv⟩ ⟨w', hw', hv'⟩
    have : w ≠ w' := fun h => Set.disjoint_left.1 hst hw (h ▸ hw')
    exact Set.disjoint_left.1 (hd _ _ this) hv hv'
  · rintro s t ⟨w, hw, w', hw', e⟩
    obtain ⟨u, hu, v, hv, huv⟩ := he _ _ e
    exact ⟨u, ⟨w, hw, hu⟩, v, ⟨w', hw', hv⟩, huv⟩

private def Smaller (V : Type) [Fintype V] : Prop :=
  ∀ (W : Type) [Fintype W] (F : SimpleGraph W),
    Fintype.card W < Fintype.card V → Admissible F → F.Colorable 4

lemma minor_color {V : Type} [Fintype V] {G : SimpleGraph V} (hG : Admissible G)
    (hs : Smaller V) (U : Set V) (φ : V → Set V) (hU : ∃ v, v ∉ U)
    (hc : ∀ u ∈ U, (G.induce (φ u)).Connected)
    (hd : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → Disjoint (φ u) (φ v)) :
    ∃ f : V → Fin 4, ∀ u ∈ U, ∀ v ∈ U, u ≠ v → E G (φ u) (φ v) → f u ≠ f v := by
  classical
  let F : SimpleGraph U :=
    { Adj := fun u v => u ≠ v ∧ E G (φ u.1) (φ v.1)
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hF : Admissible F := minor_model (fun u : U => φ u.1) (fun u => hc u.1 u.2)
    (fun u v h => hd u.1 u.2 v.1 v.2 (fun h' => h (Subtype.ext h'))) (fun _ _ h => h.2) hG
  obtain ⟨v0, hv0⟩ := hU
  have hcard : Fintype.card U < Fintype.card V :=
    Fintype.card_lt_of_injective_of_notMem (b := v0) Subtype.val Subtype.val_injective
      (by rintro ⟨⟨x, hx⟩, rfl⟩; exact hv0 hx)
  obtain ⟨c⟩ := hs U F hcard hF
  refine ⟨fun v => if h : v ∈ U then c ⟨v, h⟩ else 0, fun u hu v hv hne h => ?_⟩
  simp only [hu, hv, ↓reduceDIte]
  exact c.valid (show F.Adj ⟨u, hu⟩ ⟨v, hv⟩ from ⟨fun h => hne (congrArg Subtype.val h), h⟩)

private def Proper {V : Type} (G : SimpleGraph V) (U : Set V) (f : V → Fin 4) : Prop :=
  ∀ u ∈ U, ∀ v ∈ U, G.Adj u v → f u ≠ f v

lemma no_k33 {V : Type} {G : SimpleGraph V} (hG : Admissible G) (a b c p q r : Set V)
    (ha : (G.induce a).Connected) (hb : (G.induce b).Connected) (hc : (G.induce c).Connected)
    (hp : (G.induce p).Connected) (hq : (G.induce q).Connected) (hr : (G.induce r).Connected)
    (dab : Disjoint a b) (dac : Disjoint a c) (dbc : Disjoint b c)
    (dpq : Disjoint p q) (dpr : Disjoint p r) (dqr : Disjoint q r)
    (dap : Disjoint a p) (daq : Disjoint a q) (dar : Disjoint a r)
    (dbp : Disjoint b p) (dbq : Disjoint b q) (dbr : Disjoint b r)
    (dcp : Disjoint c p) (dcq : Disjoint c q) (dcr : Disjoint c r)
    (eap : E G a p) (eaq : E G a q) (ear : E G a r)
    (ebp : E G b p) (ebq : E G b q) (ebr : E G b r)
    (ecp : E G c p) (ecq : E G c q) (ecr : E G c r) : False := by
  have ne {s : Set V} (h : (G.induce s).Connected) : s.Nonempty := by
    obtain ⟨x⟩ := h.nonempty
    exact ⟨x.1, x.2⟩
  refine hG.2 ⟨![a, b, c], ![p, q, r], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    exacts [⟨ne ha, ha⟩, ⟨ne hb, hb⟩, ⟨ne hc, hc⟩]
  · intro i; fin_cases i
    exacts [⟨ne hp, hp⟩, ⟨ne hq, hq⟩, ⟨ne hr, hr⟩]
  · intro i j hij; fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, dab, dac, dab.symm, absurd rfl hij, dbc, dac.symm, dbc.symm,
      absurd rfl hij]
  · intro i j hij; fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, dpq, dpr, dpq.symm, absurd rfl hij, dqr, dpr.symm, dqr.symm,
      absurd rfl hij]
  · intro i j; fin_cases i <;> fin_cases j
    exacts [dap, daq, dar, dbp, dbq, dbr, dcp, dcq, dcr]
  · intro i j; fin_cases i <;> fin_cases j
    exacts [eap, eaq, ear, ebp, ebq, ebr, ecp, ecq, ecr]

lemma no_k5 {V : Type} {G : SimpleGraph V} (hG : Admissible G) (a b c d e : Set V)
    (ha : (G.induce a).Connected) (hb : (G.induce b).Connected) (hc : (G.induce c).Connected)
    (hd : (G.induce d).Connected) (he : (G.induce e).Connected)
    (dab : Disjoint a b) (dac : Disjoint a c) (dad : Disjoint a d) (dae : Disjoint a e)
    (dbc : Disjoint b c) (dbd : Disjoint b d) (dbe : Disjoint b e)
    (dcd : Disjoint c d) (dce : Disjoint c e) (dde : Disjoint d e)
    (eab : E G a b) (eac : E G a c) (ead : E G a d) (eae : E G a e)
    (ebc : E G b c) (ebd : E G b d) (ebe : E G b e)
    (ecd : E G c d) (ece : E G c e) (ede : E G d e) : False := by
  have ne {s : Set V} (h : (G.induce s).Connected) : s.Nonempty := by
    obtain ⟨x⟩ := h.nonempty
    exact ⟨x.1, x.2⟩
  refine hG.1 ⟨![a, b, c, d, e], ?_, ?_, ?_⟩
  · intro i; fin_cases i
    exacts [⟨ne ha, ha⟩, ⟨ne hb, hb⟩, ⟨ne hc, hc⟩, ⟨ne hd, hd⟩, ⟨ne he, he⟩]
  · intro i j hij; fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, dab, dac, dad, dae, dab.symm, absurd rfl hij, dbc, dbd, dbe,
      dac.symm, dbc.symm, absurd rfl hij, dcd, dce, dad.symm, dbd.symm, dcd.symm, absurd rfl hij,
      dde, dae.symm, dbe.symm, dce.symm, dde.symm, absurd rfl hij]
  · intro i j hij; fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, eab, eac, ead, eae, eab.symm, absurd rfl hij, ebc, ebd, ebe,
      eac.symm, ebc.symm, absurd rfl hij, ecd, ece, ead.symm, ebd.symm, ecd.symm, absurd rfl hij,
      ede, eae.symm, ebe.symm, ece.symm, ede.symm, absurd rfl hij]

/-- Two colorings with the same equality pattern on the separator glue. -/
lemma glue_pattern {V : Type} {G : SimpleGraph V} {S A B : Set V}
    (hcov : ∀ v : V, v ∈ A ∨ v ∈ B ∨ v ∈ S) (hno : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)
    {f g : V → Fin 4} (hf : Proper G (A ∪ S) f) (hg : Proper G (B ∪ S) g)
    (hpat : ∀ s ∈ S, ∀ t ∈ S, f s = f t ↔ g s = g t) : G.Colorable 4 := by
  classical
  let p : Fin 4 → Prop := fun c => ∃ s ∈ S, g s = c
  let q : Fin 4 → Prop := fun c => ∃ s ∈ S, f s = c
  let m : {c // p c} → {c // q c} := fun c => ⟨f c.2.choose, c.2.choose, c.2.choose_spec.1, rfl⟩
  have hm (s : V) (hs : s ∈ S) : (m ⟨g s, s, hs, rfl⟩).1 = f s := by
    have h : p (g s) := ⟨s, hs, rfl⟩
    exact (hpat _ h.choose_spec.1 _ hs).2 h.choose_spec.2
  have hb : Function.Bijective m := by
    constructor
    · rintro ⟨_, s, hs, rfl⟩ ⟨_, t, ht, rfl⟩ h
      have h' := congrArg Subtype.val h
      rw [hm s hs, hm t ht] at h'
      exact Subtype.ext ((hpat s hs t ht).1 h')
    · rintro ⟨_, s, hs, rfl⟩
      exact ⟨⟨g s, s, hs, rfl⟩, Subtype.ext (hm s hs)⟩
  let e := Equiv.ofBijective m hb
  let π : Equiv.Perm (Fin 4) := e.extendSubtype
  have hπ (s : V) (hs : s ∈ S) : π (g s) = f s := by
    have := e.extendSubtype_apply_of_mem (g s) ⟨s, hs, rfl⟩
    rw [show π (g s) = _ from this]
    exact hm s hs
  let col : V → Fin 4 := fun v => if v ∈ A ∪ S then f v else π (g v)
  have hcol (v : V) (hv : v ∈ B ∪ S) (hvA : v ∈ A ∪ S → v ∈ S) : col v = π (g v) := by
    by_cases h : v ∈ A ∪ S
    · simp only [col, if_pos h]; exact (hπ v (hvA h)).symm
    · simp only [col, if_neg h]
  have hB (v : V) (h : v ∉ A ∪ S) : v ∈ B := by
    rcases hcov v with h' | h' | h'
    exacts [absurd (Or.inl h') h, h', absurd (Or.inr h') h]
  have cross (x y : V) (e : G.Adj x y) (hy : y ∉ A ∪ S) : col x ≠ col y := by
    have hyB := hB y hy
    by_cases hx : x ∈ A ∪ S
    · have hxS : x ∈ S := hx.elim (fun h => absurd e (hno x h y hyB)) id
      rw [hcol x (Or.inr hxS) (fun _ => hxS), hcol y (Or.inl hyB) (fun h => absurd h hy)]
      exact fun h => hg x (Or.inr hxS) y (Or.inl hyB) e (π.injective h)
    · rw [hcol x (Or.inl (hB x hx)) (fun h => absurd h hx),
        hcol y (Or.inl hyB) (fun h => absurd h hy)]
      exact fun h => hg x (Or.inl (hB x hx)) y (Or.inl hyB) e (π.injective h)
  refine ⟨Coloring.mk col ?_⟩
  intro x y e
  by_cases hy : y ∈ A ∪ S
  · by_cases hx : x ∈ A ∪ S
    · simp only [col, if_pos hx, if_pos hy]; exact hf x hx y hy e
    · exact (cross y x e.symm hx).symm
  · exact cross x y e hy

/-- Kempe swap in the component of `x`. -/
lemma kempe_swap {V : Type} {G : SimpleGraph V} {U : Set V} {f : V → Fin 4}
    (hf : Proper G U f) {x y : V} (hx : x ∈ U) (hy : y ∈ U)
    (hn : ¬ (G.induce {u | u ∈ U ∧ (f u = f x ∨ f u = f y)}).Reachable
      ⟨x, hx, Or.inl rfl⟩ ⟨y, hy, Or.inr rfl⟩) :
    ∃ g : V → Fin 4, Proper G U g ∧ g x = f y ∧ g y = f y ∧
      ∀ u, f u ≠ f x → f u ≠ f y → g u = f u := by
  classical
  let M : Set V := {u | u ∈ U ∧ (f u = f x ∨ f u = f y)}
  have hxM : x ∈ M := ⟨hx, Or.inl rfl⟩
  let N := Comp G M x
  let σ := Equiv.swap (f x) (f y)
  have fixed (u : V) (hu : u ∈ U) (h : u ∉ M) : σ (f u) = f u :=
    Equiv.swap_apply_of_ne_of_ne (fun h' => h ⟨hu, Or.inl h'⟩) (fun h' => h ⟨hu, Or.inr h'⟩)
  have half (u v : V) (hu : u ∈ U) (hv : v ∈ U) (e : G.Adj u v) (h1 : u ∈ N) (h2 : v ∉ N) :
      σ (f u) ≠ f v := by
    have hvM : v ∉ M := fun h => h2 (comp_closed h1 h e)
    rw [← fixed v hv hvM]
    exact σ.injective.ne (hf u hu v hv e)
  refine ⟨fun u => if u ∈ N then σ (f u) else f u, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv e
    by_cases h1 : u ∈ N <;> by_cases h2 : v ∈ N
    · simp only [if_pos h1, if_pos h2]; exact σ.injective.ne (hf u hu v hv e)
    · simp only [if_pos h1, if_neg h2]; exact half u v hu hv e h1 h2
    · simp only [if_neg h1, if_pos h2]; exact (half v u hv hu e.symm h2 h1).symm
    · simp only [if_neg h1, if_neg h2]; exact hf u hu v hv e
  · simp only [if_pos (show x ∈ N from comp_self hxM)]
    exact Equiv.swap_apply_left _ _
  · have : y ∉ N := fun h => hn h.2.2
    simp only [if_neg this]
  · intro u h1 h2
    have : u ∉ N := fun h => (comp_sub h).2.elim h1 h2
    simp only [if_neg this]

lemma merge_color {V : Type} [Fintype V] {G : SimpleGraph V} (hG : Admissible G)
    (hs : Smaller V) {U T K : Set V} {t0 : V} (hTU : T ⊆ U) (ht0 : t0 ∈ T)
    (hind : ∀ s ∈ T, ∀ t ∈ T, ¬ G.Adj s t) (hKc : (G.induce K).Connected)
    (hKd : ∀ k ∈ K, k ∉ U) (hKT : ∀ t ∈ T, E G {t} K) :
    ∃ f : V → Fin 4, Proper G U f ∧ (∀ t ∈ T, f t = f t0) ∧
      ∀ s ∈ U, s ∉ T → E G {s} (K ∪ T) → f s ≠ f t0 := by
  classical
  obtain ⟨⟨k0, hk0⟩⟩ := hKc.nonempty
  have hKT' : (G.induce (K ∪ T)).Connected := by
    refine conn_of_root k0 (Or.inl hk0) (fun x hx => ?_)
    rcases id hx with h | h
    · exact reach_mono Set.subset_union_left hk0 h (hKc ⟨k0, hk0⟩ ⟨x, h⟩)
    · obtain ⟨_, rfl, k, hk, e⟩ := hKT x h
      have e' : (G.induce (K ∪ T)).Adj ⟨k, Or.inl hk⟩ ⟨_, hx⟩ := e.symm
      exact (reach_mono Set.subset_union_left hk0 hk (hKc ⟨k0, hk0⟩ ⟨k, hk⟩)).trans e'.reachable
  let U' : Set V := {u | u ∈ U ∧ (u ∈ T → u = t0)}
  let φ : V → Set V := fun u => if u = t0 then K ∪ T else {u}
  have φ0 : φ t0 = K ∪ T := if_pos rfl
  have φ1 (u : V) (h : u ≠ t0) : φ u = {u} := if_neg h
  have d0 (u : V) (hu : u ∈ U') (h : u ≠ t0) : Disjoint (K ∪ T) {u} := by
    rw [Set.disjoint_singleton_right]
    rintro (h' | h')
    · exact hKd u h' hu.1
    · exact h (hu.2 h')
  obtain ⟨f, hf⟩ := minor_color hG hs U' φ ⟨k0, fun h => hKd k0 hk0 h.1⟩ (by
      intro u _
      by_cases h : u = t0
      · rw [h, φ0]; exact hKT'
      · rw [φ1 u h]; exact conn_singleton G u) (by
      intro u hu v hv hne
      by_cases h : u = t0
      · subst h
        rw [φ0, φ1 v hne.symm]; exact d0 v hv hne.symm
      · by_cases h' : v = t0
        · subst h'
          rw [φ0, φ1 u h]; exact (d0 u hu h).symm
        · rw [φ1 u h, φ1 v h']; exact Set.disjoint_singleton.2 hne)
  have h0 : t0 ∈ U' := ⟨hTU ht0, fun _ => rfl⟩
  have far (s : V) (hsU : s ∈ U) (hsT : s ∉ T) (e : E G {s} (K ∪ T)) : f s ≠ f t0 := by
    have hne : s ≠ t0 := fun h => hsT (h ▸ ht0)
    refine hf s ⟨hsU, fun h => absurd h hsT⟩ t0 h0 hne ?_
    rw [φ0, φ1 s hne]; exact e
  refine ⟨fun u => if u ∈ T then f t0 else f u, ?_, ?_, ?_⟩
  · intro u hu v hv e
    by_cases h1 : u ∈ T <;> by_cases h2 : v ∈ T
    · exact absurd e (hind u h1 v h2)
    · simp only [if_pos h1, if_neg h2]
      exact (far v hv h2 ⟨v, rfl, u, Or.inr h1, e.symm⟩).symm
    · simp only [if_neg h1, if_pos h2]
      exact far u hu h1 ⟨u, rfl, v, Or.inr h2, e⟩
    · simp only [if_neg h1, if_neg h2]
      have a1 : u ≠ t0 := fun h => h1 (h ▸ ht0)
      have a2 : v ≠ t0 := fun h => h2 (h ▸ ht0)
      refine hf u ⟨hu, fun h => absurd h h1⟩ v ⟨hv, fun h => absurd h h2⟩ e.ne ?_
      rw [φ1 u a1, φ1 v a2]; exact ⟨u, rfl, v, rfl, e⟩
  · intro t ht; simp only [if_pos ht, if_pos ht0]
  · intro s hsU hsT e
    simp only [if_neg hsT, if_pos ht0]; exact far s hsU hsT e

/-- A separation `(A, B)` over `S` with a full component on each side. -/
private structure Cut {V : Type} (G : SimpleGraph V) (S A B P Q : Set V) : Prop where
  cov : ∀ v : V, v ∈ A ∨ v ∈ B ∨ v ∈ S
  no : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b
  dAB : Disjoint A B
  dAS : Disjoint A S
  dBS : Disjoint B S
  sP : P ⊆ A
  sQ : Q ⊆ B
  cP : (G.induce P).Connected
  cQ : (G.induce Q).Connected
  aP : ∀ s ∈ S, E G {s} P
  aQ : ∀ s ∈ S, E G {s} Q
  kP : ∀ u ∈ P, ∀ v, G.Adj u v → v ∈ P ∨ v ∈ S
  kQ : ∀ u ∈ Q, ∀ v, G.Adj u v → v ∈ Q ∨ v ∈ S

lemma Cut.outP {V : Type} {G : SimpleGraph V} {S A B P Q : Set V} (c : Cut G S A B P Q) :
    ∀ k ∈ P, k ∉ B ∪ S := by
  rintro k hk (h | h)
  · exact Set.disjoint_left.1 c.dAB (c.sP hk) h
  · exact Set.disjoint_left.1 c.dAS (c.sP hk) h

lemma Cut.outQ {V : Type} {G : SimpleGraph V} {S A B P Q : Set V} (c : Cut G S A B P Q) :
    ∀ k ∈ Q, k ∉ A ∪ S := by
  rintro k hk (h | h)
  · exact Set.disjoint_left.1 c.dAB h (c.sQ hk)
  · exact Set.disjoint_left.1 c.dBS (c.sQ hk) h

/-- If the separator is an independent part plus a clique, both sides can use one pattern. -/
lemma done_case {V : Type} [Fintype V] {G : SimpleGraph V} (hG : Admissible G) (hs : Smaller V)
    {S A B P Q T : Set V} (c : Cut G S A B P Q) (hTS : T ⊆ S) (hTn : T.Nonempty)
    (hind : ∀ s ∈ T, ∀ t ∈ T, ¬ G.Adj s t)
    (hcl : ∀ s ∈ S, ∀ t ∈ S, s ∉ T → t ∉ T → s ≠ t → G.Adj s t) : G.Colorable 4 := by
  obtain ⟨t0, ht0⟩ := hTn
  have pat {U K : Set V} {f : V → Fin 4} (hSU : S ⊆ U) (hf : Proper G U f)
      (h1 : ∀ t ∈ T, f t = f t0)
      (h2 : ∀ s ∈ U, s ∉ T → E G {s} (K ∪ T) → f s ≠ f t0) (ha : ∀ s ∈ S, E G {s} K) :
      ∀ s ∈ S, ∀ t ∈ S, f s = f t ↔ (s = t ∨ (s ∈ T ∧ t ∈ T)) := by
    intro s hs t ht
    have far (s : V) (hs : s ∈ S) (hsT : s ∉ T) : f s ≠ f t0 :=
      h2 s (hSU hs) hsT ((ha s hs).mono subset_rfl Set.subset_union_left)
    constructor
    · intro h
      by_cases a : s ∈ T <;> by_cases b : t ∈ T
      · exact Or.inr ⟨a, b⟩
      · exact absurd (h.symm.trans (h1 s a)) (far t ht b)
      · exact absurd (h.trans (h1 t b)) (far s hs a)
      · by_contra hne
        exact hf s (hSU hs) t (hSU ht) (hcl s hs t ht a b (fun h => hne (Or.inl h))) h
    · rintro (rfl | ⟨a, b⟩)
      · rfl
      · rw [h1 s a, h1 t b]
  obtain ⟨f, hf, f1, f2⟩ := merge_color hG hs (U := A ∪ S) (hTS.trans Set.subset_union_right) ht0
    hind c.cQ c.outQ (fun t ht => c.aQ t (hTS ht))
  obtain ⟨g, hg, g1, g2⟩ := merge_color hG hs (U := B ∪ S) (hTS.trans Set.subset_union_right) ht0
    hind c.cP c.outP (fun t ht => c.aP t (hTS ht))
  refine glue_pattern c.cov c.no hf hg (fun s hs t ht => ?_)
  rw [pat Set.subset_union_right hf f1 f2 c.aQ s hs t ht,
    pat Set.subset_union_right hg g1 g2 c.aP s hs t ht]

/-- Two disjoint adjacent connected sets, one touching `x, w`, the other `z, y`. -/
private structure Rung {V : Type} (G : SimpleGraph V) (x y z w : V) (K L : Set V) : Prop where
  cK : (G.induce K).Connected
  cL : (G.induce L).Connected
  d : Disjoint K L
  e : E G K L
  x1 : E G {x} K
  w1 : E G {w} K
  z2 : E G {z} L
  y2 : E G {y} L

lemma Rung.swap {V : Type} {G : SimpleGraph V} {x y z w : V} {K L : Set V}
    (r : Rung G x y z w K L) : Rung G z w x y L K :=
  ⟨r.cL, r.cK, r.d.symm, r.e.symm, r.z2, r.y2, r.x1, r.w1⟩

private def Has {V : Type} (G : SimpleGraph V) (U : Set V) (x y z w : V) (p q : Bool) : Prop :=
  ∃ f, Proper G U f ∧ (f x = f y ↔ p = true) ∧ (f z = f w ↔ q = true) ∧
    f x ≠ f z ∧ f x ≠ f w ∧ f y ≠ f z ∧ f y ≠ f w

lemma Has.swap {V : Type} {G : SimpleGraph V} {U : Set V} {x y z w : V} {p q : Bool}
    (h : Has G U x y z w p q) : Has G U z w x y q p := by
  obtain ⟨f, hf, a, b, c, d, e, g⟩ := h
  exact ⟨f, hf, b, a, c.symm, e.symm, d.symm, g.symm⟩

lemma has_true {V : Type} [Fintype V] {G : SimpleGraph V} (hG : Admissible G) (hs : Smaller V)
    {U K L : Set V} {x y z w : V} (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) (hw : w ∈ U)
    (r : Rung G x y z w K L) (hK : ∀ k ∈ K, k ∉ U) (hL : ∀ k ∈ L, k ∉ U)
    (hxz : G.Adj x z) (hyw : G.Adj y w) (hxy : ¬ G.Adj x y)
    (nzy : z ≠ y) (nwx : w ≠ x) :
    ∃ q, Has G U x y z w true q := by
  classical
  obtain ⟨f, hf, f1, f2⟩ := merge_color hG hs (U := U) (T := {x, y}) (K := K ∪ L) (t0 := x)
    (by rintro v (rfl | rfl) <;> assumption) (Or.inl rfl)
    (by
      rintro s (rfl | rfl) t (rfl | rfl)
      exacts [G.irrefl, hxy, fun h => hxy h.symm, G.irrefl])
    (conn_union r.cK r.cL r.e) (by rintro k (h | h); exacts [hK k h, hL k h])
    (by
      rintro t (rfl | rfl)
      exacts [r.x1.mono subset_rfl Set.subset_union_left, r.y2.mono subset_rfl Set.subset_union_right])
  have hxy' : f y = f x := f1 y (Or.inr rfl)
  have a : f z ≠ f x := f2 z hz (by rintro (h | h); exacts [hxz.ne h.symm, nzy h])
    ⟨z, rfl, x, Or.inr (Or.inl rfl), hxz.symm⟩
  have b : f w ≠ f x := f2 w hw (by rintro (h | h); exacts [nwx h, hyw.ne h.symm])
    ⟨w, rfl, y, Or.inr (Or.inr rfl), hyw.symm⟩
  refine ⟨decide (f z = f w), f, hf, by simp [hxy'], by simp, a.symm, b.symm, ?_, ?_⟩
  · rw [hxy']; exact a.symm
  · rw [hxy']; exact b.symm

lemma has_false {V : Type} [Fintype V] {G : SimpleGraph V} (hG : Admissible G) (hs : Smaller V)
    {U K L : Set V} {x y z w : V} (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) (hw : w ∈ U)
    (r : Rung G x y z w K L) (hK : ∀ k ∈ K, k ∉ U) (hL : ∀ k ∈ L, k ∉ U)
    (hxz : G.Adj x z) (hyw : G.Adj y w)
    (nxy : x ≠ y) (nzy : z ≠ y) (nwx : w ≠ x) :
    ∃ q, Has G U x y z w false q := by
  classical
  let φ : V → Set V := fun u => if u = x then {x} ∪ K else if u = y then {y} ∪ L else {u}
  have φx : φ x = {x} ∪ K := if_pos rfl
  have φy : φ y = {y} ∪ L := by simp only [φ, if_neg nxy.symm, if_true]
  have φo (u : V) (h1 : u ≠ x) (h2 : u ≠ y) : φ u = {u} := by simp only [φ, if_neg h1, if_neg h2]
  have self (u : V) : u ∈ φ u := by
    by_cases h1 : u = x
    · subst h1; rw [φx]; exact Or.inl rfl
    · by_cases h2 : u = y
      · subst h2; rw [φy]; exact Or.inl rfl
      · rw [φo u h1 h2]; rfl
  have mem (u v : V) (hv : v ∈ φ u) : v = u ∨ (u = x ∧ v ∈ K) ∨ (u = y ∧ v ∈ L) := by
    by_cases h1 : u = x
    · subst h1; rw [φx] at hv; exact hv.imp id (fun h => Or.inl ⟨rfl, h⟩)
    · by_cases h2 : u = y
      · subst h2; rw [φy] at hv; exact hv.imp id (fun h => Or.inr ⟨rfl, h⟩)
      · rw [φo u h1 h2] at hv; exact Or.inl hv
  obtain ⟨k0, hk0⟩ := r.cK.nonempty
  obtain ⟨f, hf⟩ := minor_color hG hs U φ ⟨k0, hK k0 hk0⟩ (by
      intro u _
      by_cases h1 : u = x
      · subst h1; rw [φx]; exact conn_union (conn_singleton G _) r.cK r.x1
      · by_cases h2 : u = y
        · subst h2; rw [φy]; exact conn_union (conn_singleton G _) r.cL r.y2
        · rw [φo u h1 h2]; exact conn_singleton G u) (by
      intro u hu v hv hne
      refine Set.disjoint_left.2 (fun t h1 h2 => ?_)
      rcases mem u t h1 with rfl | ⟨rfl, a⟩ | ⟨rfl, a⟩ <;>
        rcases mem v t h2 with rfl | ⟨rfl, b⟩ | ⟨rfl, b⟩
      · exact hne rfl
      · exact hK _ b hu
      · exact hL _ b hu
      · exact hK _ a hv
      · exact hne rfl
      · exact Set.disjoint_left.1 r.d a b
      · exact hL _ a hv
      · exact Set.disjoint_left.1 r.d b a
      · exact hne rfl)
  have hp : Proper G U f := fun u hu v hv e => hf u hu v hv e.ne ⟨u, self u, v, self v, e⟩
  have hKx : K ⊆ φ x := by rw [φx]; exact Set.subset_union_right
  have hLy : L ⊆ φ y := by rw [φy]; exact Set.subset_union_right
  have sing (u : V) : ({u} : Set V) ⊆ φ u := Set.singleton_subset_iff.2 (self u)
  have a : f x ≠ f y := hf x hx y hy nxy (r.e.mono hKx hLy)
  have b : f x ≠ f w := hf x hx w hw nwx.symm (r.w1.symm.mono hKx (sing w))
  have c : f y ≠ f z := hf y hy z hz nzy.symm (r.z2.symm.mono hLy (sing z))
  exact ⟨decide (f z = f w), f, hp, by simp [a], by simp, hp x hx z hz hxz, b, c, hp y hy w hw hyw⟩

lemma has_kempe {V : Type} {G : SimpleGraph V} (hG : Admissible G)
    {U K L : Set V} {x y z w : V} (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) (hw : w ∈ U)
    (r : Rung G x y z w K L) (hK : ∀ k ∈ K, k ∉ U) (hL : ∀ k ∈ L, k ∉ U)
    (hxz : G.Adj x z) (hyw : G.Adj y w) (h : Has G U x y z w false false) :
    Has G U x y z w true false ∨ Has G U x y z w false true := by
  obtain ⟨f, hf, hxy, hzw, nxz, nxw, nyz, nyw⟩ := h
  have hxy : f x ≠ f y := by simpa using hxy
  have hzw : f z ≠ f w := by simpa using hzw
  by_cases h1 : (G.induce {u | u ∈ U ∧ (f u = f x ∨ f u = f y)}).Reachable
      ⟨x, hx, Or.inl rfl⟩ ⟨y, hy, Or.inr rfl⟩
  swap
  · obtain ⟨g, hg, gx, gy, go⟩ := kempe_swap hf hx hy h1
    have gz := go z nxz.symm nyz.symm
    have gw := go w nxw.symm nyw.symm
    left
    refine ⟨g, hg, by simp [gx, gy], by simp [gz, gw, hzw], ?_, ?_, ?_, ?_⟩ <;>
      simp only [gx, gy, gz, gw] <;> assumption
  by_cases h2 : (G.induce {u | u ∈ U ∧ (f u = f w ∨ f u = f z)}).Reachable
      ⟨w, hw, Or.inl rfl⟩ ⟨z, hz, Or.inr rfl⟩
  swap
  · obtain ⟨g, hg, gw, gz, go⟩ := kempe_swap hf hw hz h2
    have gx := go x nxw nxz
    have gy := go y nyw nyz
    right
    refine ⟨g, hg, by simp [gx, gy, hxy], by simp [gz, gw], ?_, ?_, ?_, ?_⟩ <;>
      simp only [gx, gy, gz, gw] <;> assumption
  exfalso
  obtain ⟨P, xP, yP, sP, cP, eP⟩ := chain_piece _ _ (fun h => hxy (congrArg f h)) h1
  obtain ⟨Q, wQ, zQ, sQ, cQ, eQ⟩ := chain_piece _ _ (fun h => hzw (congrArg f h).symm) h2
  have sg {a : V} {s : Set V} (h : a ∈ s) : ({a} : Set V) ⊆ s := Set.singleton_subset_iff.2 h
  have PU {s : Set V} (hs : ∀ k ∈ s, k ∉ U) : Disjoint P s :=
    Set.disjoint_left.2 (fun k h1 h2 => hs k h2 (sP h1).1)
  have QU {s : Set V} (hs : ∀ k ∈ s, k ∉ U) : Disjoint Q s :=
    Set.disjoint_left.2 (fun k h1 h2 => hs k h2 (sQ h1).1)
  refine no_k33 hG P Q L {z} {y} K cP cQ r.cL (conn_singleton G z) (conn_singleton G y) r.cK
    ?_ (PU hL) (QU hL) ?_ ?_ ?_ ?_ ?_ (PU hK) ?_ ?_ (QU hK) ?_ ?_ r.d.symm
    ⟨x, xP, z, rfl, hxz⟩ eP (r.x1.mono (sg xP) subset_rfl)
    eQ ⟨w, wQ, y, rfl, hyw.symm⟩ (r.w1.mono (sg wQ) subset_rfl)
    r.z2.symm r.y2.symm r.e.symm
  · refine Set.disjoint_left.2 (fun k h1 h2 => ?_)
    rcases (sP h1).2 with a | a <;> rcases (sQ h2).2 with b | b
    exacts [nxw (a.symm.trans b), nxz (a.symm.trans b), nyw (a.symm.trans b), nyz (a.symm.trans b)]
  · exact Set.disjoint_singleton.2 (fun h => nyz (congrArg f h).symm)
  · exact Set.disjoint_singleton_left.2 (fun h => hK z h hz)
  · exact Set.disjoint_singleton_left.2 (fun h => hK y h hy)
  · exact Set.disjoint_singleton_right.2 (fun h => (sP h).2.elim nxz.symm nyz.symm)
  · exact Set.disjoint_singleton_right.2 yP
  · exact Set.disjoint_singleton_right.2 zQ
  · exact Set.disjoint_singleton_right.2 (fun h => (sQ h).2.elim nyw nyz)
  · exact Set.disjoint_singleton_right.2 (fun h => hL z h hz)
  · exact Set.disjoint_singleton_right.2 (fun h => hL y h hy)

lemma pattern_meet (P Q : Bool → Bool → Prop)
    (p1 : ∃ q, P true q) (p2 : ∃ q, P false q) (p3 : ∃ p, P p true) (p4 : ∃ p, P p false)
    (p5 : P false false → P true false ∨ P false true)
    (q1 : ∃ q, Q true q) (q2 : ∃ q, Q false q) (q3 : ∃ p, Q p true) (q4 : ∃ p, Q p false)
    (q5 : Q false false → Q true false ∨ Q false true) : ∃ p q, P p q ∧ Q p q := by
  simp only [Bool.exists_bool] at p1 p2 p3 p4 q1 q2 q3 q4
  have hP : (P true true ∧ P false false) ∨ (P true false ∧ P false true) := by
    rcases p1 with a | a <;> rcases p2 with b | b <;> rcases p3 with c | c <;>
      rcases p4 with d | d <;> first
        | exact Or.inl ⟨by assumption, by assumption⟩
        | exact Or.inr ⟨by assumption, by assumption⟩
  have hQ : (Q true true ∧ Q false false) ∨ (Q true false ∧ Q false true) := by
    rcases q1 with a | a <;> rcases q2 with b | b <;> rcases q3 with c | c <;>
      rcases q4 with d | d <;> first
        | exact Or.inl ⟨by assumption, by assumption⟩
        | exact Or.inr ⟨by assumption, by assumption⟩
  rcases hP with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hQ with ⟨c, d⟩ | ⟨c, d⟩
  · exact ⟨_, _, a, c⟩
  · rcases p5 b with h | h
    exacts [⟨_, _, h, c⟩, ⟨_, _, h, d⟩]
  · rcases q5 d with h | h
    exacts [⟨_, _, a, h⟩, ⟨_, _, b, h⟩]
  · exact ⟨_, _, a, c⟩

/-- Both sides have a rung of the same kind. -/
lemma same_rungs {V : Type} [Fintype V] {G : SimpleGraph V} (hG : Admissible G) (hs : Smaller V)
    {S A B P Q K L K' L' : Set V} {x y z w : V} (c : Cut G S A B P Q)
    (hS : ∀ v, v ∈ S ↔ v = x ∨ v = y ∨ v = z ∨ v = w)
    (nxy : x ≠ y) (nzw : z ≠ w) (nzy : z ≠ y) (nwx : w ≠ x)
    (hxz : G.Adj x z) (hyw : G.Adj y w) (hxy : ¬ G.Adj x y) (hzw : ¬ G.Adj z w)
    (r : Rung G x y z w K L) (hK : K ⊆ P) (hL : L ⊆ P)
    (r' : Rung G x y z w K' L') (hK' : K' ⊆ Q) (hL' : L' ⊆ Q) : G.Colorable 4 := by
  have hx : x ∈ S := (hS x).2 (Or.inl rfl)
  have hy : y ∈ S := (hS y).2 (Or.inr (Or.inl rfl))
  have hz : z ∈ S := (hS z).2 (Or.inr (Or.inr (Or.inl rfl)))
  have hw : w ∈ S := (hS w).2 (Or.inr (Or.inr (Or.inr rfl)))
  have all {U K L : Set V} (hU : S ⊆ U) (r : Rung G x y z w K L) (hK : ∀ k ∈ K, k ∉ U)
      (hL : ∀ k ∈ L, k ∉ U) :
      (∃ q, Has G U x y z w true q) ∧ (∃ q, Has G U x y z w false q) ∧
      (∃ p, Has G U x y z w p true) ∧ (∃ p, Has G U x y z w p false) ∧
      (Has G U x y z w false false → Has G U x y z w true false ∨ Has G U x y z w false true) := by
    refine ⟨has_true hG hs (hU hx) (hU hy) (hU hz) (hU hw) r hK hL hxz hyw hxy nzy nwx,
      has_false hG hs (hU hx) (hU hy) (hU hz) (hU hw) r hK hL hxz hyw nxy nzy nwx, ?_, ?_,
      has_kempe hG (hU hx) (hU hy) (hU hz) (hU hw) r hK hL hxz hyw⟩
    · obtain ⟨p, h⟩ := has_true hG hs (hU hz) (hU hw) (hU hx) (hU hy) r.swap hL hK hxz.symm
        hyw.symm hzw nwx.symm nzy.symm
      exact ⟨p, h.swap⟩
    · obtain ⟨p, h⟩ := has_false hG hs (hU hz) (hU hw) (hU hx) (hU hy) r.swap hL hK hxz.symm
        hyw.symm nzw nwx.symm nzy.symm
      exact ⟨p, h.swap⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := all (U := A ∪ S) Set.subset_union_right r'
    (fun k h => c.outQ k (hK' h)) (fun k h => c.outQ k (hL' h))
  obtain ⟨b1, b2, b3, b4, b5⟩ := all (U := B ∪ S) Set.subset_union_right r
    (fun k h => c.outP k (hK h)) (fun k h => c.outP k (hL h))
  obtain ⟨p, q, ⟨f, hf, f1, f2, f3, f4, f5, f6⟩, ⟨g, hg, g1, g2, g3, g4, g5, g6⟩⟩ :=
    pattern_meet _ _ a1 a2 a3 a4 a5 b1 b2 b3 b4 b5
  refine glue_pattern c.cov c.no hf hg (fun s hs t ht => ?_)
  have e1 : f x = f y ↔ g x = g y := f1.trans g1.symm
  have e2 : f z = f w ↔ g z = g w := f2.trans g2.symm
  rcases (hS s).1 hs with rfl | rfl | rfl | rfl <;> rcases (hS t).1 ht with rfl | rfl | rfl | rfl <;>
    first
      | exact iff_of_true rfl rfl
      | exact e1
      | exact e2
      | exact eq_comm.trans (e1.trans eq_comm)
      | exact eq_comm.trans (e2.trans eq_comm)
      | exact iff_of_false (by assumption) (by assumption)
      | exact iff_of_false (Ne.symm (by assumption)) (Ne.symm (by assumption))

/-- Rungs of different kinds on the two sides give a `K_{3,3}` minor. -/
lemma mixed_rungs {V : Type} {G : SimpleGraph V} (hG : Admissible G)
    {S A B P Q K L K' L' : Set V} {x y z w : V} (c : Cut G S A B P Q)
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hw : w ∈ S)
    (nxy : x ≠ y) (nzw : z ≠ w) (nzy : z ≠ y) (nwx : w ≠ x)
    (hxz : G.Adj x z) (hyw : G.Adj y w)
    (r : Rung G x w z y K L) (hK : K ⊆ P) (hL : L ⊆ P)
    (r' : Rung G x y z w K' L') (hK' : K' ⊆ Q) (hL' : L' ⊆ Q) : False := by
  have oP {s : V} (h : s ∈ S) : s ∉ P := fun h' => c.outP s h' (Or.inr h)
  have oQ {s : V} (h : s ∈ S) : s ∉ Q := fun h' => c.outQ s h' (Or.inr h)
  have dPQ {s t : Set V} (h1 : s ⊆ P) (h2 : t ⊆ Q) : Disjoint s t :=
    c.dAB.mono (h1.trans c.sP) (h2.trans c.sQ)
  have sl {a : V} {s t : Set V} (h1 : a ∉ t) (h2 : Disjoint s t) : Disjoint ({a} ∪ s) t :=
    Set.disjoint_union_left.2 ⟨Set.disjoint_singleton_left.2 h1, h2⟩
  have so {a b : V} (h : a ≠ b) : Disjoint ({a} : Set V) {b} := Set.disjoint_singleton.2 h
  have sr {a : V} {s : Set V} (h1 : a ∉ s) : Disjoint s {a} := Set.disjoint_singleton_right.2 h1
  have xK := oP hx
  refine no_k33 hG ({x} ∪ K') ({y} ∪ L') L K {z} {w}
    (conn_union (conn_singleton G x) r'.cK r'.x1) (conn_union (conn_singleton G y) r'.cL r'.y2)
    r.cL r.cK (conn_singleton G z) (conn_singleton G w)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ r.d.symm ?_ ?_
    (r.x1.mono Set.subset_union_left subset_rfl) ⟨x, Or.inl rfl, z, rfl, hxz⟩
    (r'.w1.symm.mono Set.subset_union_right subset_rfl)
    (r.w1.mono Set.subset_union_left subset_rfl)
    (r'.z2.symm.mono Set.subset_union_right subset_rfl) ⟨y, Or.inl rfl, w, rfl, hyw⟩
    r.e.symm r.z2.symm r.y2.symm
  · refine sl ?_ (sl (fun h => oQ hy (hK' h)) r'.d.symm).symm
    rintro (h | h)
    exacts [nxy h, oQ hx (hL' h)]
  · exact sl (fun h => oP hx (hL h)) (dPQ hL hK').symm
  · exact sl (fun h => oP hy (hL h)) (dPQ hL hL').symm
  · exact sr (fun h => oP hz (hK h))
  · exact sr (fun h => oP hw (hK h))
  · exact so nzw
  · exact sl (fun h => oP hx (hK h)) (dPQ hK hK').symm
  · exact sl (fun h => hxz.ne h) (sr (fun h => oQ hz (hK' h)))
  · exact sl (fun h => nwx h.symm) (sr (fun h => oQ hw (hK' h)))
  · exact sl (fun h => oP hy (hK h)) (dPQ hK hL').symm
  · exact sl (fun h => nzy h.symm) (sr (fun h => oQ hz (hL' h)))
  · exact sl (fun h => hyw.ne h) (sr (fun h => oQ hw (hL' h)))
  · exact sr (fun h => oP hz (hL h))
  · exact sr (fun h => oP hw (hL h))

/-- A crossed rung over a 4-cycle, with a hub on the other side, gives a `K_5` minor. -/
lemma crossed_cycle {V : Type} {G : SimpleGraph V} (hG : Admissible G)
    {S A B P Q K L : Set V} {x y z w : V} (c : Cut G S A B P Q)
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hw : w ∈ S)
    (hxz : G.Adj x z) (hyw : G.Adj y w) (hxw : G.Adj x w) (hzy : G.Adj z y)
    (nxy : x ≠ y) (nzw : z ≠ w)
    (r : Rung G x w z y K L) (hK : K ⊆ P) (hL : L ⊆ P) : False := by
  have oP {s : V} (h : s ∈ S) : s ∉ P := fun h' => c.outP s h' (Or.inr h)
  have oQ {s : V} (h : s ∈ S) : s ∉ Q := fun h' => c.outQ s h' (Or.inr h)
  have sl {a : V} {s t : Set V} (h1 : a ∉ t) (h2 : Disjoint s t) : Disjoint ({a} ∪ s) t :=
    Set.disjoint_union_left.2 ⟨Set.disjoint_singleton_left.2 h1, h2⟩
  have sr {a : V} {s : Set V} (h1 : a ∉ s) : Disjoint s {a} := Set.disjoint_singleton_right.2 h1
  have dP {s : Set V} (h1 : s ⊆ P) : Disjoint s Q := c.dAB.mono (h1.trans c.sP) c.sQ
  refine no_k5 hG ({x} ∪ K) {y} ({z} ∪ L) {w} Q
    (conn_union (conn_singleton G x) r.cK r.x1) (conn_singleton G y)
    (conn_union (conn_singleton G z) r.cL r.z2) (conn_singleton G w) c.cQ
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (r.w1.symm.mono Set.subset_union_right subset_rfl) ⟨x, Or.inl rfl, z, Or.inl rfl, hxz⟩
    ⟨x, Or.inl rfl, w, rfl, hxw⟩ ((c.aQ x hx).mono Set.subset_union_left subset_rfl)
    ⟨y, rfl, z, Or.inl rfl, hzy.symm⟩ ⟨y, rfl, w, rfl, hyw⟩ (c.aQ y hy)
    (r.y2.symm.mono Set.subset_union_right subset_rfl)
    ((c.aQ z hz).mono Set.subset_union_left subset_rfl) (c.aQ w hw)
  · exact sl (fun h => nxy h) (sr (fun h => oP hy (hK h)))
  · refine sl ?_ (sl (fun h => oP hz (hK h)) r.d.symm).symm
    rintro (h | h)
    exacts [hxz.ne h, oP hx (hL h)]
  · exact sl (fun h => hxw.ne h) (sr (fun h => oP hw (hK h)))
  · exact sl (oQ hx) (dP hK)
  · exact (sl (a := z) (t := {y}) (fun h => hzy.ne h) (sr (fun h => oP hy (hL h)))).symm
  · exact Set.disjoint_singleton.2 hyw.ne
  · exact Set.disjoint_singleton_left.2 (oQ hy)
  · exact sl (fun h => nzw h) (sr (fun h => oP hw (hL h)))
  · exact sl (oQ hz) (dP hL)
  · exact Set.disjoint_singleton_left.2 (oQ hw)

lemma comp_symm {V : Type} {G : SimpleGraph V} {M : Set V} {a b : V} (h : b ∈ Comp G M a) :
    a ∈ Comp G M b := by
  obtain ⟨ha, hb, r⟩ := h
  exact ⟨hb, ha, r.symm⟩

lemma no_small_cut {V : Type} {G : SimpleGraph V} {T : Finset V}
    (hpre : (G.induce (T : Set V)ᶜ).Preconnected) {c v : V} (hc : c ∉ T) (hv : v ∉ T)
    (N : V → Prop) (h0 : N c) (hcl : ∀ u v, N u → v ∉ T → G.Adj u v → N v) : N v :=
  reach_ind (hpre ⟨c, fun h => hc (Finset.mem_coe.1 h)⟩ ⟨v, fun h => hv (Finset.mem_coe.1 h)⟩) N h0
    (fun u v _ hv hu e => hcl u v hu (fun h => hv (Finset.mem_coe.2 h)) e)

lemma conn_of_chain {V : Type} (G : SimpleGraph V) :
    ∀ (p : List V), p ≠ [] → p.IsChain G.Adj → (G.induce {x | x ∈ p}).Connected
  | [], hne, _ => absurd rfl hne
  | [a], _, _ => by
      have hset : ({x | x ∈ [a]} : Set V) = {a} := by ext x; simp
      rw [hset]
      exact conn_singleton G a
  | a :: b :: t, _, hch => by
      have hab : G.Adj a b := (List.isChain_cons_cons.1 hch).1
      have hch' : (b :: t).IsChain G.Adj := (List.isChain_cons_cons.1 hch).2
      have hconn' := conn_of_chain G (b :: t) (List.cons_ne_nil b t) hch'
      have hset : ({x | x ∈ a :: b :: t} : Set V) = {a} ∪ {x | x ∈ b :: t} := by
        ext x; simp
      rw [hset]
      exact conn_union (conn_singleton G a) hconn' ⟨a, rfl, b, List.mem_cons_self, hab⟩

private def Local {V : Type} (G : SimpleGraph V) (K : Set V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ (u ∈ K ∨ v ∈ K)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

lemma chain_stay {V : Type} {G : SimpleGraph V} {K S : Set V}
    (kK : ∀ u ∈ K, ∀ v, G.Adj u v → v ∈ K ∨ v ∈ S) :
    ∀ (m : List V) (a : V), (a :: m).IsChain (Local G K).Adj → ∀ v ∈ m, v ∈ K ∨ v ∈ S
  | [], _, _, v, hv => absurd hv List.not_mem_nil
  | b :: t, a, h, v, hv => by
      obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 h
      rcases List.mem_cons.1 hv with rfl | hv
      · rcases h1.2 with h3 | h3
        · exact kK a h3 _ h1.1
        · exact Or.inl h3
      · exact chain_stay kK t b h2 v hv

lemma piece {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {K S : Set V} {x y z w : V}
    (hS : ∀ v, v ∈ S ↔ v = x ∨ v = y ∨ v = z ∨ v = w)
    (nxy : x ≠ y) (nzw : z ≠ w) (nzy : z ≠ y) (nwx : w ≠ x)
    (kK : ∀ u ∈ K, ∀ v, G.Adj u v → v ∈ K ∨ v ∈ S) (dK : ∀ k ∈ K, k ∉ S) {l : List V}
    (hl : BondyK.ABP (Local G K) {x, z} {y, w} l)
    (h1 : ∀ v ∈ l.tail, v ∉ ({x, z} : Finset V)) (h2 : ∀ v ∈ l.dropLast, v ∉ ({y, w} : Finset V)) :
    ∃ (a b : V) (M : Set V), (a = x ∨ a = z) ∧ (b = y ∨ b = w) ∧ a ∈ l ∧ b ∈ l ∧ M ⊆ K ∧
      (∀ v ∈ M, v ∈ l) ∧ (G.induce M).Connected ∧ E G {a} M ∧ E G {b} M := by
  obtain ⟨_, hch, ⟨a, ha, hha⟩, ⟨b, hb, hlb⟩⟩ := hl
  have ha' : a = x ∨ a = z := by simpa using ha
  have hb' : b = y ∨ b = w := by simpa using hb
  have aS : a ∈ S := (hS a).2 (by tauto)
  have bS : b ∈ S := (hS b).2 (by tauto)
  have hne : a ≠ b := by
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    exacts [nxy, nwx.symm, nzy, nzw]
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hha
  rcases List.eq_nil_or_concat t with rfl | ⟨m, b', rfl⟩
  · simp at hlb; exact absurd hlb hne
  have hbb : b' = b := by
    rw [List.concat_eq_append, ← List.cons_append, List.getLast?_concat] at hlb
    exact Option.some.inj hlb
  subst hbb
  rw [List.concat_eq_append] at *
  have hdl : (a :: (m ++ [b'])).dropLast = a :: m := by
    rw [← List.cons_append, List.dropLast_concat]
  have hmK : ∀ v ∈ m, v ∈ K := by
    intro v hv
    rcases chain_stay kK (m ++ [b']) a hch v (List.mem_append_left _ hv) with h | h
    · exact h
    · have q1 := h1 v (List.mem_append_left _ hv)
      have q2 := h2 v (by rw [hdl]; exact List.mem_cons_of_mem _ hv)
      simp only [Finset.mem_insert, Finset.mem_singleton] at q1 q2
      have := (hS v).1 h
      tauto
  cases m with
  | nil =>
    have := (List.isChain_cons_cons.1 hch).1.2
    exact absurd this (by rintro (h | h); exacts [dK _ h aS, dK _ h bS])
  | cons c m =>
    have hac : G.Adj a c := (List.isChain_cons_cons.1 hch).1.1
    have hch2 : ((c :: m) ++ [b']).IsChain (Local G K).Adj := (List.isChain_cons_cons.1 hch).2
    have hsp := List.isChain_append.1 hch2
    have hlast : G.Adj ((c :: m).getLast (List.cons_ne_nil c m)) b' :=
      (hsp.2.2 _ (List.getLast?_eq_some_getLast (List.cons_ne_nil c m)) b' rfl).1
    refine ⟨a, b', {v | v ∈ c :: m}, ha', hb', List.mem_cons_self, by simp, hmK,
      fun v hv => List.mem_cons_of_mem _ (List.mem_append_left _ hv),
      conn_of_chain G _ (List.cons_ne_nil c m) (hsp.1.imp (fun _ _ h => h.1)),
      ⟨a, rfl, c, List.mem_cons_self, hac⟩,
      ⟨b', rfl, _, List.getLast_mem (List.cons_ne_nil c m), hlast.symm⟩⟩

lemma grow {V : Type} {G : SimpleGraph V} {K M N : Set V} (cK : (G.induce K).Connected)
    (cM : (G.induce M).Connected) (cN : (G.induce N).Connected) (hM : M ⊆ K) (hN : N ⊆ K)
    (d : Disjoint M N) :
    ∃ M' : Set V, M ⊆ M' ∧ M' ⊆ K ∧ (G.induce M').Connected ∧ Disjoint M' N ∧ E G M' N := by
  obtain ⟨m, hm⟩ := cM.nonempty
  obtain ⟨n, hn⟩ := cN.nonempty
  have hMK : M ⊆ K \ N := fun v hv => ⟨hM hv, Set.disjoint_left.1 d hv⟩
  refine ⟨Comp G (K \ N) m, sub_comp hm hMK cM, fun v hv => (comp_sub hv).1, comp_conn (hMK hm),
    Set.disjoint_left.2 (fun v hv => (comp_sub hv).2), ?_⟩
  by_contra hno
  have := reach_ind (cK ⟨m, hM hm⟩ ⟨n, hN hn⟩) (fun u => u ∈ Comp G (K \ N) m)
    (comp_self (hMK hm)) (by
      intro u v _ hv hu e
      exact comp_closed hu ⟨hv, fun h => hno ⟨u, hu, v, h, e⟩⟩ e)
  exact (comp_sub this).2 hn

/-- No single vertex separates `{x, z}` from `{y, w}` through a full component. -/
lemma reach_around {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmin : ∀ T : Finset V, T.card < 4 → (G.induce (T : Set V)ᶜ).Preconnected)
    (hdeg : ∀ v, 5 ≤ G.degree v) {K S : Set V} {x y z w : V}
    (hS : ∀ v, v ∈ S ↔ v = x ∨ v = y ∨ v = z ∨ v = w)
    (nxy : x ≠ y) (nzw : z ≠ w) (nzy : z ≠ y) (nwx : w ≠ x) (nxz : x ≠ z) (nyw : y ≠ w)
    (cK : (G.induce K).Connected) (aK : ∀ s ∈ S, E G {s} K)
    (kK : ∀ u ∈ K, ∀ v, G.Adj u v → v ∈ K ∨ v ∈ S) (dK : ∀ k ∈ K, k ∉ S) (s : V) :
    ∃ a b, (a = x ∨ a = z) ∧ (b = y ∨ b = w) ∧ b ∈ Comp (Local G K) {s}ᶜ a := by
  have hx : x ∈ S := (hS x).2 (Or.inl rfl)
  have hy : y ∈ S := (hS y).2 (Or.inr (Or.inl rfl))
  have hz : z ∈ S := (hS z).2 (Or.inr (Or.inr (Or.inl rfl)))
  have hw : w ∈ S := (hS w).2 (Or.inr (Or.inr (Or.inr rfl)))
  have ne' {v : V} (h : v ≠ s) : v ∈ ({s}ᶜ : Set V) := h
  by_cases hs : s ∈ K
  swap
  · obtain ⟨a, ha, has⟩ : ∃ a, (a = x ∨ a = z) ∧ a ≠ s := by
      by_cases h : x = s
      · exact ⟨z, Or.inr rfl, fun h' => nxz (h.trans h'.symm)⟩
      · exact ⟨x, Or.inl rfl, h⟩
    obtain ⟨b, hb, hbs⟩ : ∃ b, (b = y ∨ b = w) ∧ b ≠ s := by
      by_cases h : y = s
      · exact ⟨w, Or.inr rfl, fun h' => nyw (h.trans h'.symm)⟩
      · exact ⟨y, Or.inl rfl, h⟩
    have aS : a ∈ S := (hS a).2 (by tauto)
    have bS : b ∈ S := (hS b).2 (by tauto)
    obtain ⟨_, rfl, u, hu, eu⟩ := aK a aS
    obtain ⟨_, rfl, v, hv, ev⟩ := aK b bS
    have ks {k : V} (hk : k ∈ K) : k ≠ s := fun h => hs (h ▸ hk)
    refine ⟨_, _, ha, hb, ?_⟩
    have h1 := comp_closed (G := Local G K) (comp_self (ne' has)) (ne' (ks hu)) ⟨eu, Or.inr hu⟩
    have h2 := reach_ind (cK ⟨u, hu⟩ ⟨v, hv⟩) (fun t => t ∈ Comp (Local G K) {s}ᶜ _) h1
      (fun p q _ hq hp e => comp_closed hp (ne' (ks hq)) ⟨e, Or.inr hq⟩)
    exact comp_closed h2 (ne' hbs) ⟨ev.symm, Or.inl hv⟩
  by_contra hno
  push Not at hno
  have Sne {v : V} (hv : v ∈ S) : v ≠ s := fun h => dK s hs (h ▸ hv)
  have claim (p q r t : V) (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S)
      (all : ∀ v ∈ S, v = p ∨ v = q ∨ v = r ∨ v = t) (rp : r ≠ p) (rq : r ≠ q)
      (h1 : r ∉ Comp (Local G K) {s}ᶜ p) (h2 : t ∉ Comp (Local G K) {s}ᶜ p)
      (h3 : r ∉ Comp (Local G K) {s}ᶜ q) (h4 : t ∉ Comp (Local G K) {s}ᶜ q) :
      ∀ c ∈ K, c ≠ s → ¬ G.Adj c p ∧ ¬ G.Adj c q := by
    intro c hc hcs
    by_contra hcon
    have hcN : c ∈ Comp (Local G K) {s}ᶜ p ∨ c ∈ Comp (Local G K) {s}ᶜ q := by
      by_cases h : G.Adj c p
      · exact Or.inl (comp_closed (comp_self (ne' (Sne hp))) (ne' hcs) ⟨h.symm, Or.inr hc⟩)
      · have h' : G.Adj c q := by tauto
        exact Or.inr (comp_closed (comp_self (ne' (Sne hq))) (ne' hcs) ⟨h'.symm, Or.inr hc⟩)
    have hT : ({p, q, s} : Finset V).card < 4 := lt_of_le_of_lt Finset.card_le_three (by omega)
    have cT : c ∉ ({p, q, s} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h)
      exacts [dK c hc (h ▸ hp), dK c hc (h ▸ hq), hcs h]
    have rT : r ∉ ({p, q, s} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h)
      exacts [rp h, rq h, Sne hr h]
    have := no_small_cut (hmin _ hT) cT rT
      (fun u => u ∈ K ∧ (u ∈ Comp (Local G K) {s}ᶜ p ∨ u ∈ Comp (Local G K) {s}ᶜ q))
      ⟨hc, hcN⟩ (by
        rintro u v ⟨hu, hN⟩ hv e
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
        have hN' : v ∈ Comp (Local G K) {s}ᶜ p ∨ v ∈ Comp (Local G K) {s}ᶜ q :=
          hN.imp (fun h => comp_closed h (ne' hv.2.2) ⟨e, Or.inl hu⟩)
            (fun h => comp_closed h (ne' hv.2.2) ⟨e, Or.inl hu⟩)
        rcases kK u hu v e with h | h
        · exact ⟨h, hN'⟩
        · rcases all v h with rfl | rfl | rfl | rfl
          · exact absurd rfl hv.1
          · exact absurd rfl hv.2.1
          · exact absurd hN' (by tauto)
          · exact absurd hN' (by tauto))
    exact dK r this.1 hr
  have n1 := hno x y (Or.inl rfl) (Or.inl rfl)
  have n2 := hno x w (Or.inl rfl) (Or.inr rfl)
  have n3 := hno z y (Or.inr rfl) (Or.inl rfl)
  have n4 := hno z w (Or.inr rfl) (Or.inr rfl)
  have c1 := claim x z y w hx hz hy (fun v hv => by have := (hS v).1 hv; tauto) nxy.symm nzy.symm
    n1 n2 n3 n4
  have c2 := claim y w x z hy hw hx (fun v hv => by have := (hS v).1 hv; tauto) nxy nwx.symm
    (fun h => n1 (comp_symm h)) (fun h => n3 (comp_symm h))
    (fun h => n2 (comp_symm h)) (fun h => n4 (comp_symm h))
  have nadj : ∀ c ∈ K, c ≠ s → ∀ v ∈ S, ¬ G.Adj c v := by
    intro c hc hcs v hv
    rcases (hS v).1 hv with rfl | rfl | rfl | rfl
    exacts [(c1 c hc hcs).1, (c2 c hc hcs).1, (c1 c hc hcs).2, (c2 c hc hcs).2]
  have only : ∀ c ∈ K, c = s := by
    intro c hc
    by_contra hcs
    have := no_small_cut (T := {s}) (hmin _ (by simp)) (c := c) (v := x) (by simpa using hcs)
      (by simpa using Sne hx) (fun u => u ∈ K ∧ u ≠ s) ⟨hc, hcs⟩ (by
        rintro u v ⟨hu, hus⟩ hv e
        have hvs : v ≠ s := by simpa using hv
        rcases kK u hu v e with h | h
        · exact ⟨h, hvs⟩
        · exact absurd e (nadj u hu hus v h))
    exact dK x this.1 hx
  have hsub : G.neighborFinset s ⊆ {x, y, z, w} := by
    intro v hv
    have e : G.Adj s v := (G.mem_neighborFinset s v).1 hv
    rcases kK s hs v e with h | h
    · exact absurd (only v h).symm e.ne
    · simpa using (hS v).1 h
  have h5 := hdeg s
  have h4 := (Finset.card_le_card hsub).trans Finset.card_le_four
  rw [G.card_neighborFinset_eq_degree] at h4
  omega

lemma split_side {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmin : ∀ T : Finset V, T.card < 4 → (G.induce (T : Set V)ᶜ).Preconnected)
    (hdeg : ∀ v, 5 ≤ G.degree v) {K S : Set V} {x y z w : V}
    (hS : ∀ v, v ∈ S ↔ v = x ∨ v = y ∨ v = z ∨ v = w)
    (nxy : x ≠ y) (nzw : z ≠ w) (nzy : z ≠ y) (nwx : w ≠ x) (nxz : x ≠ z) (nyw : y ≠ w)
    (cK : (G.induce K).Connected) (aK : ∀ s ∈ S, E G {s} K)
    (kK : ∀ u ∈ K, ∀ v, G.Adj u v → v ∈ K ∨ v ∈ S) (dK : ∀ k ∈ K, k ∉ S) :
    ∃ M N : Set V, M ⊆ K ∧ N ⊆ K ∧ (Rung G x y z w M N ∨ Rung G x w z y M N) := by
  classical
  haveI : Nonempty V := ⟨x⟩
  obtain ⟨P, hP, hd⟩ := BondyK.menger_trim (G := Local G K) {x, z} {y, w} 2 (by
    intro T hT
    by_contra hlt
    obtain ⟨s, hs⟩ := Finset.card_le_one_iff_subset_singleton.1 (show T.card ≤ 1 by omega)
    obtain ⟨a, b, ha, hb, ⟨has, hbs, ⟨p⟩⟩⟩ :=
      reach_around hmin hdeg hS nxy nzw nzy nwx nxz nyw cK aK kK dK s
    let q := p.toPath
    obtain ⟨v, hv, hvT⟩ := hT (q.1.support.map Subtype.val) (by
      refine ⟨q.2.support_nodup.map Subtype.val_injective, ?_, ⟨a, by simpa using ha, ?_⟩,
        ⟨b, by simpa using hb, ?_⟩⟩
      · rw [List.isChain_map]
        exact q.1.isChain_adj_support
      · rw [List.head?_map, List.head?_eq_some_head (SimpleGraph.Walk.support_ne_nil _),
          SimpleGraph.Walk.head_support]
        rfl
      · rw [List.getLast?_map, List.getLast?_eq_some_getLast (SimpleGraph.Walk.support_ne_nil _),
          SimpleGraph.Walk.getLast_support]
        rfl)
    obtain ⟨u, _, rfl⟩ := List.mem_map.1 hv
    exact u.2 (Finset.mem_singleton.1 (hs hvT)))
  obtain ⟨a, b, M, ha, hb, al, bl, MK, Ml, cM, aM, bM⟩ :=
    piece hS nxy nzw nzy nwx kK dK (hP 0).1 (hP 0).2.1 (hP 0).2.2
  obtain ⟨a', b', N, ha', hb', al', bl', NK, Nl, cN, aN, bN⟩ :=
    piece hS nxy nzw nzy nwx kK dK (hP 1).1 (hP 1).2.1 (hP 1).2.2
  have d01 := hd 0 1 (by decide)
  have naa : a ≠ a' := fun h => d01 a al (h ▸ al')
  have nbb : b ≠ b' := fun h => d01 b bl (h ▸ bl')
  obtain ⟨M', hMM, MK', cM', dMN, eMN⟩ := grow cK cM cN MK NK
    (Set.disjoint_left.2 (fun v h1 h2 => d01 v (Ml v h1) (Nl v h2)))
  have aM' : E G {a} M' := aM.mono subset_rfl hMM
  have bM' : E G {b} M' := bM.mono subset_rfl hMM
  rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hb' with rfl | rfl <;> first
      | exact absurd rfl naa
      | exact absurd rfl nbb
      | exact ⟨M', N, MK', NK, Or.inl ⟨cM', cN, dMN, eMN, aM', bM', aN, bN⟩⟩
      | exact ⟨M', N, MK', NK, Or.inr ⟨cM', cN, dMN, eMN, aM', bM', aN, bN⟩⟩
      | exact ⟨N, M', NK, MK', Or.inl ⟨cN, cM', dMN.symm, eMN.symm, aN, bN, aM', bM'⟩⟩
      | exact ⟨N, M', NK, MK', Or.inr ⟨cN, cM', dMN.symm, eMN.symm, aN, bN, aM', bM'⟩⟩

lemma Cut.symm {V : Type} {G : SimpleGraph V} {S A B P Q : Set V} (c : Cut G S A B P Q) :
    Cut G S B A Q P :=
  ⟨fun v => by have := c.cov v; tauto, fun a ha b hb e => c.no b hb a ha e.symm, c.dAB.symm, c.dBS,
    c.dAS, c.sQ, c.sP, c.cQ, c.cP, c.aQ, c.aP, c.kQ, c.kP⟩

lemma four_cut {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : Admissible G) (hs : Smaller V)
    (hmin : ∀ T : Finset V, T.card < 4 → (G.induce (T : Set V)ᶜ).Preconnected)
    (hdeg : ∀ v, 5 ≤ G.degree v) {S A B P Q : Set V} {x y z w : V} (c : Cut G S A B P Q)
    (hS : ∀ v, v ∈ S ↔ v = x ∨ v = y ∨ v = z ∨ v = w)
    (nxy : x ≠ y) (nzw : z ≠ w) (nzy : z ≠ y) (nwx : w ≠ x)
    (hxz : G.Adj x z) (hyw : G.Adj y w) (hxy : ¬ G.Adj x y) (hzw : ¬ G.Adj z w)
    (dich : (G.Adj x w ∧ G.Adj z y) ∨ (¬ G.Adj x w ∧ ¬ G.Adj z y)) : G.Colorable 4 := by
  classical
  have hx : x ∈ S := (hS x).2 (Or.inl rfl)
  have hy : y ∈ S := (hS y).2 (Or.inr (Or.inl rfl))
  have hz : z ∈ S := (hS z).2 (Or.inr (Or.inr (Or.inl rfl)))
  have hw : w ∈ S := (hS w).2 (Or.inr (Or.inr (Or.inr rfl)))
  obtain ⟨M, N, hM, hN, r⟩ := split_side hmin hdeg hS nxy nzw nzy nwx hxz.ne hyw.ne c.cP c.aP c.kP
    (fun k hk h => c.outP k hk (Or.inr h))
  obtain ⟨M', N', hM', hN', r'⟩ := split_side hmin hdeg hS nxy nzw nzy nwx hxz.ne hyw.ne c.cQ c.aQ
    c.kQ (fun k hk h => c.outQ k hk (Or.inr h))
  rcases r with r | r <;> rcases r' with r' | r'
  · exact same_rungs hG hs c hS nxy nzw nzy nwx hxz hyw hxy hzw r hM hN r' hM' hN'
  · exact (mixed_rungs hG c.symm hx hy hz hw nxy nzw nzy nwx hxz hyw r' hM' hN' r hM hN).elim
  · exact (mixed_rungs hG c hx hy hz hw nxy nzw nzy nwx hxz hyw r hM hN r' hM' hN').elim
  · rcases dich with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (crossed_cycle hG c hx hy hz hw hxz hyw h1 h2 nxy nzw r hM hN).elim
    · exact same_rungs hG hs c (fun v => by rw [hS v]; tauto) nwx.symm nzy nzw nxy.symm hxz
        hyw.symm h1 h2 r hM hN r' hM' hN'

set_option maxHeartbeats 2000000 in
/-- A smallest graph that is not 4-colorable is 5-connected. -/
theorem five_connected {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : Admissible G) (hs : Smaller V)
    (hclq : ∀ S : Finset V, G.IsClique (S : Set V) → (G.induce (S : Set V)ᶜ).Preconnected)
    (hdeg : ∀ v, 5 ≤ G.degree v) (hnc : ¬ G.Colorable 4) :
    ∀ S : Finset V, S.card ≤ 4 → (G.induce (S : Set V)ᶜ).Preconnected := by
  classical
  intro S0 hS0
  by_contra hbad
  obtain ⟨S, hSb, hSm⟩ := Finset.exists_min_image
    (Finset.univ.filter (fun T : Finset V => ¬ (G.induce (T : Set V)ᶜ).Preconnected)) Finset.card
    ⟨S0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hbad⟩⟩
  have hS4 : S.card ≤ 4 :=
    (hSm S0 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hbad⟩)).trans hS0
  have hmin : ∀ T : Finset V, T.card < S.card → (G.induce (T : Set V)ᶜ).Preconnected := by
    intro T hT
    by_contra h
    exact absurd (hSm T (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)) (not_le.2 hT)
  have hSb := (Finset.mem_filter.1 hSb).2
  have hncl : ¬ G.IsClique (S : Set V) := fun h => hSb (hclq S h)
  simp only [SimpleGraph.Preconnected, not_forall] at hSb
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩ := hSb
  have haS : a ∉ S := fun h => ha (Finset.mem_coe.2 h)
  have hbS : b ∉ S := fun h => hb (Finset.mem_coe.2 h)
  have hbA : b ∉ Comp G (S : Set V)ᶜ a := fun h => hab h.2.2
  have closed {a u v : V} (hu : u ∈ Comp G (S : Set V)ᶜ a) (e : G.Adj u v) :
      v ∈ Comp G (S : Set V)ᶜ a ∨ v ∈ (S : Set V) := by
    by_cases h : v ∈ (S : Set V)
    · exact Or.inr h
    · exact Or.inl (comp_closed hu h e)
  have full {a b : V} (haS : a ∉ S) (hbS : b ∉ S) (h : b ∉ Comp G (S : Set V)ᶜ a) :
      ∀ s ∈ (S : Set V), E G {s} (Comp G (S : Set V)ᶜ a) := by
    intro s hs'
    have hs' := Finset.mem_coe.1 hs'
    by_contra hno
    have := no_small_cut (hmin (S.erase s) (Finset.card_erase_lt_of_mem hs')) (c := a) (v := b)
      (fun h => haS (Finset.mem_of_mem_erase h)) (fun h => hbS (Finset.mem_of_mem_erase h))
      (fun u => u ∈ Comp G (S : Set V)ᶜ a)
      (comp_self (fun h => haS (Finset.mem_coe.1 h))) (by
        intro u v hu hv e
        rcases closed hu e with h | h
        · exact h
        · have : v = s := by
            by_contra hvs
            exact hv (Finset.mem_erase.2 ⟨hvs, Finset.mem_coe.1 h⟩)
          subst this
          exact absurd ⟨v, rfl, u, hu, e.symm⟩ hno)
    exact h this
  have c : Cut G (S : Set V) (Comp G (S : Set V)ᶜ a) {v | v ∉ (S : Set V) ∧ v ∉ Comp G (S : Set V)ᶜ a}
      (Comp G (S : Set V)ᶜ a) (Comp G (S : Set V)ᶜ b) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, subset_rfl, ?_, comp_conn ha, comp_conn hb, full haS hbS hbA,
      full hbS haS (fun h => hbA (comp_symm h)), fun u hu v e => closed hu e,
      fun u hu v e => closed hu e⟩
    · intro v
      by_cases h : v ∈ (S : Set V)
      · exact Or.inr (Or.inr h)
      · by_cases h' : v ∈ Comp G (S : Set V)ᶜ a
        · exact Or.inl h'
        · exact Or.inr (Or.inl ⟨h, h'⟩)
    · intro u hu v hv e
      exact hv.2 (comp_closed hu hv.1 e)
    · exact Set.disjoint_left.2 (fun v h h' => h'.2 h)
    · exact Set.disjoint_left.2 (fun v h h' => comp_sub h h')
    · exact Set.disjoint_left.2 (fun v h h' => h.1 h')
    · intro v hv
      refine ⟨comp_sub hv, fun h => ?_⟩
      obtain ⟨h1, h2, r⟩ := comp_symm hv
      obtain ⟨h3, h4, r'⟩ := h
      exact hbA ⟨h3, h2, r'.trans r⟩
  have hT (T : Set V) (h1 : T ⊆ (S : Set V)) (h2 : T.Nonempty)
      (h3 : ∀ s ∈ T, ∀ t ∈ T, ¬ G.Adj s t) :
      ∃ s ∈ S, ∃ t ∈ S, s ∉ T ∧ t ∉ T ∧ s ≠ t ∧ ¬ G.Adj s t := by
    by_contra hno
    refine hnc (done_case hG hs c h1 h2 h3 (fun s hs t ht a b n => ?_))
    by_contra e
    exact hno ⟨s, Finset.mem_coe.1 hs, t, Finset.mem_coe.1 ht, a, b, n, e⟩
  have ind2 {x y : V} (h : ¬ G.Adj x y) : ∀ s ∈ ({x, y} : Set V), ∀ t ∈ ({x, y} : Set V),
      ¬ G.Adj s t := by
    rintro s (rfl | rfl) t (rfl | rfl)
    exacts [G.irrefl, h, fun e => h e.symm, G.irrefl]
  obtain ⟨x, hx, y, hy, nxy, hxy⟩ : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ¬ G.Adj x y := by
    by_contra hno
    refine hncl (fun x hx y hy n => ?_)
    by_contra e
    exact hno ⟨x, Finset.mem_coe.1 hx, y, Finset.mem_coe.1 hy, n, e⟩
  obtain ⟨z, hz, w, hw, zT, wT, nzw, hzw⟩ := hT {x, y}
    (by rintro v (rfl | rfl) <;> exact Finset.mem_coe.2 (by assumption)) ⟨x, Or.inl rfl⟩ (ind2 hxy)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at zT wT
  have hcard : ({x, y, z, w} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    · simpa using nzw
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => zT.2 h.symm, fun h => wT.2 h.symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨nxy, fun h => zT.1 h.symm, fun h => wT.1 h.symm⟩
  have hSeq : ({x, y, z, w} : Finset V) = S := by
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [hcard]; exact hS4)
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> assumption
  have hSm' : ∀ v, v ∈ S ↔ v = x ∨ v = y ∨ v = z ∨ v = w := by
    intro v; rw [← hSeq]; simp
  have hScard : S.card = 4 := by rw [← hSeq]; exact hcard
  have hmin4 : ∀ T : Finset V, T.card < 4 → (G.induce (T : Set V)ᶜ).Preconnected :=
    fun T h => hmin T (by rw [hScard]; exact h)
  -- opposite pairs of the separator are adjacent together
  have opp (p q r t : V) (hp : p ∈ S) (hq : q ∈ S)
      (all : ∀ v ∈ S, v = p ∨ v = q ∨ v = r ∨ v = t) (h : ¬ G.Adj p q) : ¬ G.Adj r t := by
    obtain ⟨u, hu, v, hv, uT, vT, nuv, huv⟩ := hT {p, q}
      (by rintro v (rfl | rfl) <;> exact Finset.mem_coe.2 (by assumption)) ⟨p, Or.inl rfl⟩ (ind2 h)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at uT vT
    rcases all u hu with rfl | rfl | rfl | rfl
    · exact absurd rfl uT.1
    · exact absurd rfl uT.2
    · rcases all v hv with rfl | rfl | rfl | rfl
      · exact absurd rfl vT.1
      · exact absurd rfl vT.2
      · exact absurd rfl nuv
      · exact huv
    · rcases all v hv with rfl | rfl | rfl | rfl
      · exact absurd rfl vT.1
      · exact absurd rfl vT.2
      · exact fun e => huv e.symm
      · exact absurd rfl nuv
  have o1 := opp x z y w hx hz (fun v hv => by have := (hSm' v).1 hv; tauto)
  have o2 := opp y w x z hy hw (fun v hv => by have := (hSm' v).1 hv; tauto)
  have o3 := opp x w z y hx hw (fun v hv => by have := (hSm' v).1 hv; tauto)
  have o4 := opp z y x w hz hy (fun v hv => by have := (hSm' v).1 hv; tauto)
  have tri : G.Adj x z ∨ G.Adj z y := by
    by_contra hno
    push Not at hno
    obtain ⟨u, hu, v, hv, uT, vT, nuv, huv⟩ := hT {x, y, z}
      (by rintro v (rfl | rfl | rfl) <;> exact Finset.mem_coe.2 (by assumption)) ⟨x, Or.inl rfl⟩ (by
        have n1 : ¬ G.Adj y x := fun e => hxy e.symm
        have n2 : ¬ G.Adj z x := fun e => hno.1 e.symm
        have n3 : ¬ G.Adj y z := fun e => hno.2 e.symm
        rintro s (rfl | rfl | rfl) t (rfl | rfl | rfl)
        exacts [G.irrefl, hxy, hno.1, n1, G.irrefl, n3, n2, hno.2, G.irrefl])
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at uT vT
    have h1 := (hSm' u).1 hu
    have h2 := (hSm' v).1 hv
    exact nuv ((show u = w by tauto).trans (show v = w by tauto).symm)
  have hSc : ∀ v, v ∈ (S : Set V) ↔ v = x ∨ v = y ∨ v = z ∨ v = w :=
    fun v => Finset.mem_coe.trans (hSm' v)
  have hzw' : ¬ G.Adj w z := fun e => hzw e.symm
  by_cases h1 : G.Adj x z
  · have h2 : G.Adj y w := by by_contra h; exact o2 h h1
    refine hnc (four_cut hG hs hmin4 hdeg c hSc nxy nzw zT.2 wT.1 h1 h2 hxy hzw ?_)
    by_cases h3 : G.Adj x w
    · exact Or.inl ⟨h3, by by_contra h; exact o4 h h3⟩
    · exact Or.inr ⟨h3, o3 h3⟩
  · have h2 := o1 h1
    have h3 : G.Adj z y := tri.resolve_left h1
    have h4 : G.Adj x w := by by_contra h; exact o3 h h3
    exact hnc (four_cut hG hs hmin4 hdeg c (fun v => by rw [hSc v]; tauto) nxy nzw.symm wT.2 zT.1 h4
      h3.symm hxy hzw' (Or.inr ⟨h1, fun e => h2 e.symm⟩))

/-- Birkhoff (1913): a smallest graph that is not 4-colorable has no 5-vertex separator with at
least two vertices on each side. -/
def H1 : Prop :=
  let admissible : {V : Type} → SimpleGraph V → Prop := fun {V} G =>
    (¬ OMA.S_arxiv_1809_05975.HasCompleteMinor G 5) ∧
    ¬ (∃ (A B : Fin 3 → Set V),
      (∀ i, (A i).Nonempty ∧ (G.induce (A i)).Connected) ∧
      (∀ j, (B j).Nonempty ∧ (G.induce (B j)).Connected) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ i j, Disjoint (A i) (B j)) ∧
      (∀ i j, ∃ u ∈ A i, ∃ v ∈ B j, G.Adj u v))
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Maximal admissible G →
    (∀ (W : Type) [Fintype W] (F : SimpleGraph W),
      Fintype.card W < Fintype.card V → admissible F → F.Colorable 4) →
    ¬ G.Colorable 4 →
    (∀ S : Finset V, S.card ≤ 4 → (G.induce (S : Set V)ᶜ).Preconnected) →
    (∀ x, 5 ≤ G.degree x) →
    ¬ ∃ (S : Finset V) (A B : Set V), S.card = 5 ∧ A.Nontrivial ∧ B.Nontrivial ∧ Disjoint A B ∧
      (∀ v, v ∉ S ↔ v ∈ A ∨ v ∈ B) ∧ ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b

/-- The internally 6-connected core: a smallest graph that is not 4-colorable cannot be
5-connected with only trivial 5-vertex separators. -/
def H2 : Prop :=
  let admissible : {V : Type} → SimpleGraph V → Prop := fun {V} G =>
    (¬ OMA.S_arxiv_1809_05975.HasCompleteMinor G 5) ∧
    ¬ (∃ (A B : Fin 3 → Set V),
      (∀ i, (A i).Nonempty ∧ (G.induce (A i)).Connected) ∧
      (∀ j, (B j).Nonempty ∧ (G.induce (B j)).Connected) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ i j, Disjoint (A i) (B j)) ∧
      (∀ i j, ∃ u ∈ A i, ∃ v ∈ B j, G.Adj u v))
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Maximal admissible G →
    (∀ (W : Type) [Fintype W] (F : SimpleGraph W),
      Fintype.card W < Fintype.card V → admissible F → F.Colorable 4) →
    (∀ S : Finset V, S.card ≤ 4 → (G.induce (S : Set V)ᶜ).Preconnected) →
    (¬ ∃ (S : Finset V) (A B : Set V), S.card = 5 ∧ A.Nontrivial ∧ B.Nontrivial ∧ Disjoint A B ∧
      (∀ v, v ∉ S ↔ v ∈ A ∨ v ∈ B) ∧ ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) →
    (∀ x, 5 ≤ G.degree x) →
    12 ≤ (Finset.univ.filter (fun x => G.degree x = 5)).card →
    G.Colorable 4

theorem main : H1 → H2 → OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro ring core
  dsimp only [OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2]
  intro V _ G _ hmax hsmall hclq hdeg hcount
  have hcol : G.Colorable 4 := by
    by_contra hnc
    have h5 := five_connected (G := G) hmax.prop hsmall hclq hdeg hnc
    exact hnc (core V G hmax hsmall h5 (ring V G hmax hsmall hnc h5 hdeg) hdeg hcount)
  obtain ⟨c⟩ := hcol
  obtain ⟨v, hv⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by decide : 0 < 12) hcount)
  exact ⟨v, (Finset.mem_filter.1 hv).2, c, fun x y e _ _ => c.valid e,
    Or.inl ⟨c v, fun x e => (c.valid e).symm⟩⟩

end OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
