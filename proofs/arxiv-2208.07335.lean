import OMAStatements.S_arxiv_2208_07335
import Mathlib

/-!
# Degree eight in a contraction-critical graph

We prove Theorem 2.5 of Rolek, Song and Thomas, arXiv:2208.07335.
The proof below has four parts.

* Mader's disjoint S-paths theorem, following Schrijver, using Mathlib's
  Tutte theorem for the case of singleton terminal classes.
* Local analysis of the neighborhood of a degree-eight vertex, via
  Kempe changes and a finite case analysis. This gives two disjoint
  four-cliques covering the neighborhood.
* The three-clique argument, using a direct count on Mader barriers.
  It forces every five-clique avoiding the center to contain one
  of the two four-cliques. The two possible positions of a second
  degree-eight vertex are then excluded.
* Seven-connectivity from the color lists of Lafferty, Liu, Rolek and
  Yu (arXiv:2509.07144, §3), with one shared spare color sufficing
  for separators of size at most six.

The path-packing proof was contributed by the p2 agent of this team.
Star contraction and the basic degree bound adapt mfmiami's lemmas
in #174925 (Apache-2.0).
-/
section

open SimpleGraph Finset

namespace MaderP2


variable {V : Type} [Fintype V] [DecidableEq V]

/-- A walk together with its ends. -/
structure PR (G : SimpleGraph V) where
  a : V
  b : V
  p : G.Walk a b

variable {G : SimpleGraph V}

/-- `P` is an S-path: a path with ends in `S` of different classes. -/
def IsSP {C : Type} (S : Finset V) (cl : V → C) (P : PR G) : Prop :=
  P.p.IsPath ∧ P.a ∈ S ∧ P.b ∈ S ∧ cl P.a ≠ cl P.b

/-- No internal vertex of `P` lies in `S`. -/
def Clean (S : Finset V) (P : PR G) : Prop :=
  ∀ x ∈ P.p.support, x ∈ S → x = P.a ∨ x = P.b

/-- Pairwise vertex-disjoint family. -/
def Disj {k : ℕ} (F : Fin k → PR G) : Prop :=
  ∀ i j, i ≠ j → ∀ x ∈ (F i).p.support, x ∉ (F j).p.support

def Pack (G : SimpleGraph V) {C : Type} (S : Finset V) (cl : V → C) (k : ℕ) : Prop :=
  ∃ F : Fin k → PR G, (∀ i, IsSP S cl (F i)) ∧ Disj F

/-- Edges of `G` outside `U0` joining different bags. -/
def crossGraph (G : SimpleGraph V) (U0 : Set V) {β : Type} (f : V → β) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∉ U0 ∧ y ∉ U0 ∧ f x ≠ f y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, Ne.symm h.2.2.2⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

omit [Fintype V] [DecidableEq V] in
@[simp] lemma crossGraph_adj {G : SimpleGraph V} {U0 : Set V} {β : Type} {f : V → β} {x y : V} :
    (crossGraph G U0 f).Adj x y ↔ G.Adj x y ∧ x ∉ U0 ∧ y ∉ U0 ∧ f x ≠ f y := Iff.rfl

/-- The set `B_i`. -/
def boundary (G : SimpleGraph V) (S : Set V) (U0 : Set V) {β : Type} (f : V → β) (i : β) :
    Set V :=
  {v | v ∉ U0 ∧ f v = i ∧ (v ∈ S ∨ ∃ w, w ∉ U0 ∧ f w ≠ i ∧ G.Adj v w)}

def Cert (G : SimpleGraph V) {C : Type} (S : Finset V) (cl : V → C) (k : ℕ) : Prop :=
  ∃ (U0 : Set V) (β : Type) (_ : Fintype β) (f : V → β),
    (∀ a b, a ∈ S → b ∈ S → a ∉ U0 → b ∉ U0 → cl a ≠ cl b →
      ¬ (crossGraph G U0 f).Reachable a b) ∧
    U0.ncard + ∑ i : β, (boundary G (↑S) U0 f i).ncard / 2 < k

lemma cert_mono {C C' : Type} {S S' : Finset V} {cl : V → C} {cl' : V → C'} {k : ℕ}
    (hS : S ⊆ S') (hcl : ∀ a b, a ∈ S → b ∈ S → cl a ≠ cl b → cl' a ≠ cl' b) :
    Cert G S' cl' k → Cert G S cl k := by
  rintro ⟨U0, β, hβ, f, hsep, hval⟩
  refine ⟨U0, β, hβ, f, fun a b ha hb hua hub hne =>
    hsep a b (hS ha) (hS hb) hua hub (hcl a b ha hb hne), lt_of_le_of_lt ?_ hval⟩
  refine Nat.add_le_add_left (Finset.sum_le_sum fun i _ => Nat.div_le_div_right ?_) _
  apply Set.ncard_le_ncard _ (Set.toFinite _)
  rintro v ⟨h1, h2, h3⟩
  exact ⟨h1, h2, h3.imp (fun h => by simpa using hS (by simpa using h)) id⟩

lemma reach_induct {H : SimpleGraph V} (P : V → Prop) (h : ∀ x y, H.Adj x y → P x → P y)
    {a b : V} (hr : H.Reachable a b) (ha : P a) : P b := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact ha
  | cons hadj _ ih => exact ih (h _ _ hadj ha)

lemma cert_of_delete {C : Type} {S : Finset V} {cl : V → C} {k : ℕ} {t1 t2 : V}
    (h1 : t1 ∈ S) (h2 : t2 ∈ S) (hc : cl t1 = cl t2) :
    Cert (G.deleteEdges {s(t1, t2)}) S cl k → Cert G S cl k := by
  rintro ⟨U0, β, hβ, f, hsep, hval⟩
  refine ⟨U0, β, hβ, f, ?_, lt_of_le_of_lt ?_ hval⟩
  · intro a b ha hb hua hub hne hr
    set R' := crossGraph (G.deleteEdges {s(t1, t2)}) U0 f
    have key := reach_induct (H := crossGraph G U0 f)
      (fun x => ∀ c, c ∈ S → c ∉ U0 → R'.Reachable x c → cl c = cl a) ?_ hr ?_
    · exact hne (key b hb hub (Reachable.refl _)).symm
    · intro x y hxy' hP c hc hcu hyc
      obtain ⟨hxy, hx, hy, hf⟩ := crossGraph_adj.mp hxy'
      by_cases he : s(x, y) = s(t1, t2)
      · have hxS : x ∈ S ∧ y ∈ S ∧ cl x = cl y := by
          rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨h1, h2, hc⟩
          · exact ⟨h2, h1, hc.symm⟩
        have e1 : cl x = cl a := hP x hxS.1 hx (Reachable.refl _)
        have e2 : cl c = cl y := by
          by_contra hne'
          exact hsep y c hxS.2.1 hc hy hcu (Ne.symm hne') hyc
        rw [e2, ← hxS.2.2, e1]
      · have hadj : R'.Adj x y := ⟨by simp [hxy, he], hx, hy, hf⟩
        exact hP c hc hcu (hadj.reachable.trans hyc)
    · intro c hc hcu hac
      by_contra hne'
      exact hsep a c ha hc hua hcu (Ne.symm hne') hac
  · refine Nat.add_le_add_left (Finset.sum_le_sum fun i _ => Nat.div_le_div_right ?_) _
    apply Set.ncard_le_ncard _ (Set.toFinite _)
    rintro v ⟨hv1, hv2, hv3 | ⟨w, hw1, hw2, hw3⟩⟩
    · exact ⟨hv1, hv2, Or.inl hv3⟩
    · by_cases he : s(v, w) = s(t1, t2)
      · refine ⟨hv1, hv2, Or.inl ?_⟩
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simpa
      · exact ⟨hv1, hv2, Or.inr ⟨w, hw1, hw2, by simp [hw3, he]⟩⟩

lemma pack_mono {C : Type} {S : Finset V} {cl : V → C} {k : ℕ} {G' : SimpleGraph V}
    (hle : G' ≤ G) : Pack G' S cl k → Pack G S cl k := by
  rintro ⟨F, hF, hD⟩
  refine ⟨fun i => ⟨(F i).a, (F i).b, (F i).p.mapLe hle⟩, fun i => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hF i
    exact ⟨by simpa [Walk.isPath_def, Walk.support_mapLe_eq_support] using h1, h2, h3, h4⟩
  · intro i j hij x hx
    simpa [Walk.support_mapLe_eq_support] using hD i j hij x (by simpa
      [Walk.support_mapLe_eq_support] using hx)

/-! ## Walk lemmas -/

lemma isPath_append_of {a w b : V} {q : G.Walk a w} {r : G.Walk w b} (hq : q.IsPath)
    (hr : r.IsPath) (h : ∀ x ∈ q.support, x ∈ r.support → x = w) : (q.append r).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
  have hr' := (Walk.isPath_def _).mp hr
  rw [Walk.support_eq_cons r, List.nodup_cons] at hr'
  refine ⟨(Walk.isPath_def _).mp hq, hr'.2, ?_⟩
  intro x hx y hy hxy
  subst hxy
  have : x = w := h x hx (by rw [Walk.support_eq_cons r]; exact List.mem_cons_of_mem _ hy)
  subst this
  exact hr'.1 hy

lemma append_inter {a w b : V} {q : G.Walk a w} {r : G.Walk w b} (h : (q.append r).IsPath) :
    ∀ x ∈ q.support, x ∈ r.support → x = w := by
  intro x hx hxr
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append] at h
  rw [Walk.support_eq_cons r] at hxr
  rcases List.mem_cons.mp hxr with h' | h'
  · exact h'
  · exact absurd rfl (h.2.2 x hx x h')

lemma append_edges_disj {a w b : V} {q : G.Walk a w} {r : G.Walk w b} (h : (q.append r).IsPath) :
    ∀ e ∈ q.edges, e ∉ r.edges := by
  intro e he her
  have := Walk.edges_nodup_of_support_nodup ((Walk.isPath_def _).mp h)
  rw [Walk.edges_append, List.nodup_append] at this
  exact this.2.2 e he e her rfl

lemma first_hit (X : V → Prop) : ∀ {a b : V} (p : G.Walk a b), (∃ x ∈ p.support, X x) →
    ∃ w, X w ∧ ∃ (q : G.Walk a w) (r : G.Walk w b), p = q.append r ∧
      ∀ y ∈ q.support, X y → y = w := by
  intro a b p
  induction p with
  | nil =>
    rintro ⟨x, hx, hX⟩
    simp only [Walk.support_nil, List.mem_singleton] at hx
    subst hx
    exact ⟨_, hX, Walk.nil, Walk.nil, rfl, by simp⟩
  | @cons a c b h p' ih =>
    intro hex
    by_cases ha : X a
    · exact ⟨a, ha, Walk.nil, Walk.cons h p', rfl, by simp⟩
    · obtain ⟨x, hx, hX⟩ := hex
      have hx' : x ∈ p'.support := by
        rw [Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact absurd hX ha
        · exact hx
      obtain ⟨w, hw, q, r, rfl, hq⟩ := ih ⟨x, hx', hX⟩
      refine ⟨w, hw, Walk.cons h q, r, rfl, ?_⟩
      intro y hy hXy
      rw [Walk.support_cons, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact absurd hXy ha
      · exact hq y hy hXy

lemma idx_edge : ∀ {a b : V} (R : G.Walk a b), R.IsPath → ∀ x y, s(x, y) ∈ R.edges →
    R.support.idxOf x + 1 = R.support.idxOf y ∨ R.support.idxOf y + 1 = R.support.idxOf x := by
  intro a b R
  induction R with
  | nil => simp
  | @cons a c b h R' ih =>
    intro hR x y hxy
    rw [Walk.cons_isPath_iff] at hR
    have hc : R'.support.idxOf c = 0 := by
      rw [Walk.support_eq_cons R']; exact List.idxOf_cons_self
    have hac : a ≠ c := h.ne
    rw [Walk.edges_cons, List.mem_cons] at hxy
    rw [Walk.support_cons]
    rcases hxy with he | he
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left
        rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hac, hc]
      · right
        rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hac, hc]
    · have hx := R'.fst_mem_support_of_mem_edges he
      have hy := R'.snd_mem_support_of_mem_edges he
      have hxa : a ≠ x := fun h' => hR.2 (h' ▸ hx)
      have hya : a ≠ y := fun h' => hR.2 (h' ▸ hy)
      rw [List.idxOf_cons_ne _ hxa, List.idxOf_cons_ne _ hya]
      rcases ih hR.1 x y he with h' | h'
      · left; omega
      · right; omega

lemma idx_end : ∀ {a b : V} (R : G.Walk a b), R.IsPath → R.support.idxOf b = R.length := by
  intro a b R
  induction R with
  | nil => simp
  | @cons a c b h R' ih =>
    intro hR
    rw [Walk.cons_isPath_iff] at hR
    have hb : a ≠ b := fun h' => hR.2 (h' ▸ R'.end_mem_support)
    rw [Walk.support_cons, List.idxOf_cons_ne _ hb, ih hR.1, Walk.length_cons]

lemma cover_aux {w b : V} (R : G.Walk w b) (hR : R.IsPath) : ∀ {c d : V} (B : G.Walk c d),
    d = b → (∀ e ∈ B.edges, e ∈ R.edges) → c ∈ R.support →
      ∀ j, R.support.idxOf c ≤ j → j ≤ R.support.idxOf b →
        ∃ x ∈ B.support, x ∈ R.support ∧ R.support.idxOf x = j := by
  intro c d B
  induction B with
  | nil =>
    intro hd _ hc j h1 h2
    subst hd
    exact ⟨_, Walk.start_mem_support _, hc, by omega⟩
  | @cons c c' d h B' ih =>
    intro hd hB hc j h1 h2
    have he : s(c, c') ∈ R.edges := hB _ (by simp)
    have hc' := R.snd_mem_support_of_mem_edges he
    by_cases hj : j = R.support.idxOf c
    · exact ⟨c, Walk.start_mem_support _, hc, hj.symm⟩
    · have hst := idx_edge R hR c c' he
      obtain ⟨x, hx, hxR, hxj⟩ := ih hd (fun e he' => hB e (by simp [he'])) hc' j
        (by omega) h2
      exact ⟨x, by simp [hx], hxR, hxj⟩

lemma path_cover {w b : V} (R : G.Walk w b) (hR : R.IsPath) (B : G.Walk w b)
    (hB : ∀ e ∈ B.edges, e ∈ R.edges) : ∀ x ∈ R.support, x ∈ B.support := by
  intro x hx
  obtain ⟨y, hy, hyR, hyx⟩ := cover_aux R hR B rfl hB R.start_mem_support (R.support.idxOf x)
    (by rw [Walk.support_eq_cons R, List.idxOf_cons_self]; omega)
    (by
      rw [idx_end R hR]
      have := List.idxOf_lt_length_of_mem hx
      rw [Walk.length_support] at this
      omega)
  rw [List.idxOf_inj hyR] at hyx
  exact hyx ▸ hy

lemma propagate {k : ℕ} (F : Fin k → PR G) (hF : Disj F) (jj : Fin k) :
    ∀ {c d : V} (q : G.Walk c d), c ∈ (F jj).p.support →
      (∀ e ∈ q.edges, ∃ i, e ∈ (F i).p.edges) →
      (∀ x ∈ q.support, x ∈ (F jj).p.support) ∧ (∀ e ∈ q.edges, e ∈ (F jj).p.edges) := by
  intro c d q
  induction q with
  | nil => intro hc _; exact ⟨by simpa using hc, by simp⟩
  | @cons c c' d h q' ih =>
    intro hc hq
    obtain ⟨i, hi⟩ := hq s(c, c') (by simp)
    have hij : i = jj := by
      by_contra hne
      exact hF i jj hne c ((F i).p.fst_mem_support_of_mem_edges hi) hc
    subst hij
    have hc' := (F i).p.snd_mem_support_of_mem_edges hi
    obtain ⟨ih1, ih2⟩ := ih hc' (fun e he => hq e (by simp [he]))
    refine ⟨fun x hx => ?_, fun e he => ?_⟩
    · rw [Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hc
      · exact ih1 x hx
    · rw [Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | he
      · exact hi
      · exact ih2 e he

/-- Shortening an S-path to a clean one inside its support. -/
lemma exists_clean {C : Type} {S : Finset V} {cl : V → C} :
    ∀ (n : ℕ) (P : PR G), P.p.length = n → IsSP S cl P →
      ∃ P' : PR G, IsSP S cl P' ∧ Clean S P' ∧ ∀ x ∈ P'.p.support, x ∈ P.p.support := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P hn hP
  by_cases hc : Clean S P
  · exact ⟨P, hP, hc, fun x hx => hx⟩
  · simp only [Clean, not_forall, not_or] at hc
    obtain ⟨x, hx, hxS, hxa, hxb⟩ := hc
    obtain ⟨q, r, hqr⟩ := Walk.mem_support_iff_exists_append.mp hx
    have hlen : P.p.length = q.length + r.length := by rw [hqr, Walk.length_append]
    have hq0 : q.length ≠ 0 := by
      intro h0; exact hxa (Walk.eq_of_length_eq_zero h0).symm
    have hr0 : r.length ≠ 0 := by
      intro h0; exact hxb (Walk.eq_of_length_eq_zero h0)
    have hsub_q : ∀ y ∈ q.support, y ∈ P.p.support := by
      intro y hy; rw [hqr, Walk.mem_support_append_iff]; exact Or.inl hy
    have hsub_r : ∀ y ∈ r.support, y ∈ P.p.support := by
      intro y hy; rw [hqr, Walk.mem_support_append_iff]; exact Or.inr hy
    by_cases hcx : cl P.a = cl x
    · obtain ⟨P', h1, h2, h3⟩ := ih r.length (by omega) ⟨x, P.b, r⟩ rfl
        ⟨(hqr ▸ hP.1 : (q.append r).IsPath).of_append_right, hxS, hP.2.2.1, hcx ▸ hP.2.2.2⟩
      exact ⟨P', h1, h2, fun y hy => hsub_r y (h3 y hy)⟩
    · obtain ⟨P', h1, h2, h3⟩ := ih q.length (by omega) ⟨P.a, x, q⟩ rfl
        ⟨(hqr ▸ hP.1 : (q.append r).IsPath).of_append_left, hP.2.1, hxS, hcx⟩
      exact ⟨P', h1, h2, fun y hy => hsub_q y (h3 y hy)⟩

end MaderP2

namespace MaderP2


variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

def pairs {C : Type} (S : Finset V) (cl : V → C) : Set (V × V) :=
  {p | p.1 ∈ S ∧ p.2 ∈ S ∧ cl p.1 ≠ cl p.2}

noncomputable def meas {C : Type} (G : SimpleGraph V) (S : Finset V) (cl : V → C) : ℕ :=
  G.edgeSet.ncard + (Nat.card (V × V) - (pairs S cl).ncard)

lemma pairs_le {C : Type} (S : Finset V) (cl : V → C) :
    (pairs S cl).ncard ≤ Nat.card (V × V) := by
  rw [← Set.ncard_univ]; exact Set.ncard_le_ncard (Set.subset_univ _)

lemma meas_lt_of_pairs {C C' : Type} {S S' : Finset V} {cl : V → C} {cl' : V → C'}
    (h : pairs S cl ⊂ pairs S' cl') : meas G S' cl' < meas G S cl := by
  unfold meas
  have h1 := Set.ncard_lt_ncard h (Set.toFinite _)
  have h2 := pairs_le S' cl'
  omega

lemma meas_lt_of_delete {C : Type} {S : Finset V} {cl : V → C} {e : Sym2 V}
    (he : e ∈ G.edgeSet) : meas (G.deleteEdges {e}) S cl < meas G S cl := by
  unfold meas
  rw [edgeSet_deleteEdges]
  have := Set.ncard_sdiff_singleton_lt_of_mem he (Set.toFinite _)
  omega

lemma pack_clean {C : Type} {S : Finset V} {cl : V → C} {k : ℕ} (h : Pack G S cl k) :
    ∃ F : Fin k → PR G, (∀ i, IsSP S cl (F i)) ∧ (∀ i, Clean S (F i)) ∧ Disj F := by
  obtain ⟨F, hF, hD⟩ := h
  choose F' hF' hC hsub using fun i => exists_clean (S := S) (cl := cl) _ (F i) rfl (hF i)
  exact ⟨F', hF', hC, fun i j hij x hx hx' => hD i j hij x (hsub i x hx) (hsub j x hx')⟩

lemma disj_update {k : ℕ} {Q : Fin k → PR G} (hQ : Disj Q) (i0 : Fin k) (X : PR G)
    (hX : ∀ i, i ≠ i0 → ∀ x ∈ X.p.support, x ∉ (Q i).p.support) :
    Disj (Function.update Q i0 X) := by
  intro i j hij x hx hx'
  by_cases hi : i = i0
  · subst hi
    rw [Function.update_self] at hx
    rw [Function.update_of_ne (Ne.symm hij)] at hx'
    exact hX j (Ne.symm hij) x hx hx'
  · rw [Function.update_of_ne hi] at hx
    by_cases hj : j = i0
    · subst hj
      rw [Function.update_self] at hx'
      exact hX i hi x hx' hx
    · rw [Function.update_of_ne hj] at hx'
      exact hQ i j hij x hx hx'

lemma orient (X : PR G) (v : V) (hv : v = X.a ∨ v = X.b) :
    ∃ (vb : V) (P : G.Walk v vb), (X.p.IsPath → P.IsPath) ∧
      (∀ x, x ∈ P.support ↔ x ∈ X.p.support) ∧
      (∀ e, e ∈ P.edges ↔ e ∈ X.p.edges) ∧ ((v = X.a ∧ vb = X.b) ∨ (v = X.b ∧ vb = X.a)) := by
  rcases hv with rfl | rfl
  · exact ⟨X.b, X.p, id, fun _ => Iff.rfl, fun _ => Iff.rfl, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨X.a, X.p.reverse, fun h => h.reverse, fun x => by simp, fun e => by simp,
      Or.inr ⟨rfl, rfl⟩⟩

lemma cert_zero {C : Type} {S : Finset V} {cl : V → C} {k : ℕ} (hk : 0 < k) (c0 : C)
    (hall : ∀ x ∈ S, cl x = c0) : Cert G S cl k := by
  refine ⟨∅, V, inferInstance, id, ?_, ?_⟩
  · intro a b ha hb _ _ hne
    exact absurd ((hall a ha).trans (hall b hb).symm) hne
  · have h0 : ∀ i : V, (boundary G (↑S) ∅ id i).ncard / 2 = 0 := by
      intro i
      have : (boundary G (↑S) ∅ id i).ncard ≤ 1 := by
        apply (Set.ncard_le_one (Set.toFinite _)).mpr
        rintro a ⟨_, ha, _⟩ b ⟨_, hb, _⟩
        simp only [id] at ha hb
        rw [ha, hb]
      omega
    simp [h0, hk]

/-- Edges of `Q` not used by `F`. -/
noncomputable def μ {k : ℕ} (F Q : Fin k → PR G) : ℕ :=
  ∑ i, ((Q i).p.edges.toFinset.filter (fun e => ∀ j, e ∉ (F j).p.edges)).card

theorem core {C : Type} {S S2 : Finset V} {cl : V → C} {cl2 : V → C} {s u : V} {k : ℕ}
    (hk : 0 < k) (hu : u ∉ S) (hS2 : ∀ x, x ∈ S2 ↔ x = u ∨ x ∈ S)
    (hcl2 : ∀ x ∈ S, cl2 x = cl x) (hcl2u : cl2 u = cl s)
    (F : Fin k → PR G) (j : Fin k)
    (hFpath : ∀ i, (F i).p.IsPath) (hFa : ∀ i, (F i).a ∈ S) (hFb : ∀ i, (F i).b ∈ S)
    (hFab : ∀ i, (F i).a ≠ (F i).b)
    (hFsp : ∀ i, i ≠ j → IsSP S cl (F i))
    (hFclean : ∀ i, Clean S (F i)) (hFdisj : Disj F)
    (hFja : cl (F j).a = cl s) (hFjb : cl (F j).b = cl s)
    (hu_in : u ∈ (F j).p.support)
    (Q : Fin k → PR G)
    (hQsp : ∀ i, IsSP S2 cl2 (Q i)) (hQclean : ∀ i, Clean S2 (Q i)) (hQdisj : Disj Q)
    (hQmin : ∀ Q' : Fin k → PR G, (∀ i, IsSP S2 cl2 (Q' i)) → (∀ i, Clean S2 (Q' i)) →
      Disj Q' → μ F Q ≤ μ F Q')
    (hnP : ¬ Pack G S cl k) : False := by
  classical
  -- Step 6: the path of Q through u
  obtain ⟨i0, hi0⟩ : ∃ i0, (Q i0).a = u ∨ (Q i0).b = u := by
    by_contra hno
    push Not at hno
    apply hnP
    refine ⟨Q, fun i => ?_, hQdisj⟩
    obtain ⟨hp, ha, hb, hc⟩ := hQsp i
    have ha' : (Q i).a ∈ S := ((hS2 _).mp ha).resolve_left (hno i).1
    have hb' : (Q i).b ∈ S := ((hS2 _).mp hb).resolve_left (hno i).2
    exact ⟨hp, ha', hb', by rwa [← hcl2 _ ha', ← hcl2 _ hb']⟩
  have hu_Q0 : u ∈ (Q i0).p.support := by
    rcases hi0 with h | h
    · rw [← h]; exact Walk.start_mem_support _
    · rw [← h]; exact Walk.end_mem_support _
  have hQS : ∀ i, i ≠ i0 → IsSP S cl (Q i) := by
    intro i hi
    obtain ⟨hp, ha, hb, hc⟩ := hQsp i
    have hau : (Q i).a ≠ u := fun h =>
      hQdisj i0 i (Ne.symm hi) u hu_Q0 (h ▸ Walk.start_mem_support _)
    have hbu : (Q i).b ≠ u := fun h =>
      hQdisj i0 i (Ne.symm hi) u hu_Q0 (h ▸ Walk.end_mem_support _)
    have ha' : (Q i).a ∈ S := ((hS2 _).mp ha).resolve_left hau
    have hb' : (Q i).b ∈ S := ((hS2 _).mp hb).resolve_left hbu
    exact ⟨hp, ha', hb', by rwa [← hcl2 _ ha', ← hcl2 _ hb']⟩
  -- Step 7: an end v of F which is not an end of Q
  set endsF : Finset V := Finset.univ.biUnion (fun i => ({(F i).a, (F i).b} : Finset V))
    with hendsF
  set endsQ : Finset V := Finset.univ.biUnion (fun i => ({(Q i).a, (Q i).b} : Finset V))
    with hendsQ
  have hcardF : endsF.card = 2 * k := by
    rw [hendsF, Finset.card_biUnion]
    · simp [Finset.card_pair (hFab _), mul_comm]
    · intro i _ i' _ hii'
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx hx'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
      have hxi : x ∈ (F i).p.support := by
        rcases hx with rfl | rfl
        · exact Walk.start_mem_support _
        · exact Walk.end_mem_support _
      have hxi' : x ∈ (F i').p.support := by
        rcases hx' with rfl | rfl
        · exact Walk.start_mem_support _
        · exact Walk.end_mem_support _
      exact hFdisj i i' hii' x hxi hxi'
  have hcardQ : endsQ.card ≤ 2 * k := by
    refine (Finset.card_biUnion_le).trans ?_
    calc ∑ i, ({(Q i).a, (Q i).b} : Finset V).card ≤ ∑ _i : Fin k, 2 :=
          Finset.sum_le_sum fun i _ => (Finset.card_insert_le _ _).trans (by simp)
      _ = 2 * k := by simp [mul_comm]
  have huQ : u ∈ endsQ := by
    rw [hendsQ, Finset.mem_biUnion]
    exact ⟨i0, Finset.mem_univ _, by rcases hi0 with h | h <;> simp [h]⟩
  have huF : u ∉ endsF := by
    rw [hendsF, Finset.mem_biUnion]
    rintro ⟨i, _, hi⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with h | h
    · exact hu (h ▸ hFa i)
    · exact hu (h ▸ hFb i)
  obtain ⟨v, hvF, hvQ⟩ : ∃ v ∈ endsF, v ∉ endsQ := by
    by_contra h
    push Not at h
    have hsub : endsF ⊆ endsQ.erase u := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h' => huF (h' ▸ hx), h x hx⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem huQ] at this
    omega
  obtain ⟨j1, hj1⟩ : ∃ j1, v = (F j1).a ∨ v = (F j1).b := by
    rw [hendsF, Finset.mem_biUnion] at hvF
    obtain ⟨i, _, hi⟩ := hvF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    exact ⟨i, hi⟩
  have hvS : v ∈ S := by
    rcases hj1 with rfl | rfl
    · exact hFa j1
    · exact hFb j1
  have hvS2 : v ∈ S2 := (hS2 v).mpr (Or.inr hvS)
  have hv_notQ : ∀ i, v ∉ (Q i).p.support := by
    intro i hvi
    apply hvQ
    rw [hendsQ, Finset.mem_biUnion]
    refine ⟨i, Finset.mem_univ _, ?_⟩
    rcases hQclean i v hvi hvS2 with h | h <;> simp [h]
  obtain ⟨vb, P, hPpath', hPsupp, hPedges, hPends⟩ := orient (F j1) v hj1
  have hPpath := hPpath' (hFpath j1)
  have hvbS : vb ∈ S := by
    rcases hPends with ⟨_, h⟩ | ⟨_, h⟩
    · exact h ▸ hFb j1
    · exact h ▸ hFa j1
  have hPclean : ∀ x ∈ P.support, x ∈ S → x = v ∨ x = vb := by
    intro x hx hxS
    rcases hFclean j1 x ((hPsupp x).mp hx) hxS with h | h <;>
      rcases hPends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
  -- facts on classes when j1 = j
  have hvcl : j1 = j → cl v = cl s ∧ cl vb = cl s := by
    rintro rfl
    rcases hPends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> simp [hFja, hFjb]
  -- Step 8
  by_cases hmiss : ∀ x ∈ P.support, ∀ i, x ∉ (Q i).p.support
  · have hj1j : j1 ≠ j := by
      rintro rfl
      exact hmiss u ((hPsupp u).mpr hu_in) i0 hu_Q0
    apply hnP
    refine ⟨Function.update Q i0 (F j1), fun i => ?_, disj_update hQdisj i0 _ ?_⟩
    · by_cases hi : i = i0
      · subst hi; rw [Function.update_self]; exact hFsp j1 hj1j
      · rw [Function.update_of_ne hi]; exact hQS i hi
    · intro i _ x hx; exact hmiss x ((hPsupp x).mpr hx) i
  push Not at hmiss
  obtain ⟨w, ⟨i1, hwi1⟩, Pv, R, hPR, hfirst⟩ :=
    first_hit (fun x => ∃ i, x ∈ (Q i).p.support) P
      (by obtain ⟨x, hx, i, hi⟩ := hmiss; exact ⟨x, hx, i, hi⟩)
  have hPRpath : (Pv.append R).IsPath := hPR ▸ hPpath
  have hPvpath : Pv.IsPath := hPRpath.of_append_left
  have hRpath : R.IsPath := hPRpath.of_append_right
  have hPv_sub : ∀ x ∈ Pv.support, x ∈ (F j1).p.support := by
    intro x hx
    rw [← hPsupp, hPR, Walk.mem_support_append_iff]; exact Or.inl hx
  have hPv_edges : ∀ e ∈ Pv.edges, ∃ j', e ∈ (F j').p.edges := by
    intro e he
    refine ⟨j1, (hPedges e).mp ?_⟩
    rw [hPR, Walk.edges_append]; exact List.mem_append_left _ he
  have hPv_clean : ∀ x ∈ Pv.support, x ∈ S2 → x = v ∨ x = w := by
    intro x hx hxS2
    rcases (hS2 x).mp hxS2 with rfl | hxS
    · exact Or.inr (hfirst x hx ⟨i0, hu_Q0⟩)
    · have hxP : x ∈ P.support := by
        rw [hPR, Walk.mem_support_append_iff]; exact Or.inl hx
      rcases hPclean x hxP hxS with h | h
      · exact Or.inl h
      · right
        subst h
        exact append_inter hPRpath x hx R.end_mem_support
  have hw_in_F : w ∈ (F j1).p.support := hPv_sub w Pv.end_mem_support
  -- the decomposition of Q i1
  obtain ⟨A, B, hAB⟩ := Walk.mem_support_iff_exists_append.mp hwi1
  -- rerouting claim
  have reroute : ∀ (y z : V) (A : G.Walk y w) (B : G.Walk w z), (A.append B).IsPath →
      (∀ x, x ∈ (Q i1).p.support ↔ x ∈ (A.append B).support) →
      (∀ e, e ∈ (Q i1).p.edges ↔ e ∈ (A.append B).edges) → z ∈ S2 →
      (∀ x ∈ (A.append B).support, x ∈ S2 → x = y ∨ x = z) → cl2 z ≠ cl2 v →
      ∀ e ∈ A.edges, ∃ j', e ∈ (F j').p.edges := by
    intro y z A B hAB hsupp hedge hz hclean hzv
    by_contra hcon
    push Not at hcon
    obtain ⟨e0, he0A, he0F⟩ := hcon
    have hApath := hAB.of_append_left
    have hBpath := hAB.of_append_right
    have hy_ne_w : y ≠ w := by
      rintro rfl
      have : A = Walk.nil := (Walk.isPath_iff_eq_nil).mp hApath
      subst this; simp at he0A
    have hB_Q : ∀ x ∈ B.support, x ∈ (Q i1).p.support := fun x hx =>
      (hsupp x).mpr ((Walk.mem_support_append_iff _ _).mpr (Or.inr hx))
    have hw_Q : w ∈ (Q i1).p.support := hB_Q w B.start_mem_support
    have hNpath : (Pv.append B).IsPath :=
      isPath_append_of hPvpath hBpath (fun x hx hxB => hfirst x hx ⟨i1, hB_Q x hxB⟩)
    have hNclean : Clean S2 (⟨v, z, Pv.append B⟩ : PR G) := by
      intro x hx hxS
      show x = v ∨ x = z
      rcases (Walk.mem_support_append_iff _ _).mp hx with hx | hx
      · rcases hPv_clean x hx hxS with h | h
        · exact Or.inl h
        · rw [h] at hxS ⊢
          rcases hclean w ((hsupp w).mp hw_Q) hxS with h' | h'
          · exact absurd h'.symm hy_ne_w
          · exact Or.inr h'
      · rcases hclean x ((Walk.mem_support_append_iff _ _).mpr (Or.inr hx)) hxS with h' | h'
        · subst h'
          exact absurd (append_inter hAB x A.start_mem_support hx) hy_ne_w
        · exact Or.inr h'
    set Q' := Function.update Q i1 (⟨v, z, Pv.append B⟩ : PR G) with hQ'
    have hQ'sp : ∀ i, IsSP S2 cl2 (Q' i) := by
      intro i
      by_cases hi : i = i1
      · subst hi; rw [hQ', Function.update_self]; exact ⟨hNpath, hvS2, hz, Ne.symm hzv⟩
      · rw [hQ', Function.update_of_ne hi]; exact hQsp i
    have hQ'clean : ∀ i, Clean S2 (Q' i) := by
      intro i
      by_cases hi : i = i1
      · subst hi; rw [hQ', Function.update_self]; exact hNclean
      · rw [hQ', Function.update_of_ne hi]; exact hQclean i
    have hQ'disj : Disj Q' := by
      apply disj_update hQdisj
      intro i hi x hx hxi
      rcases (Walk.mem_support_append_iff _ _).mp hx with hx | hx
      · have := hfirst x hx ⟨i, hxi⟩
        subst this
        exact hQdisj i1 i (Ne.symm hi) x hw_Q hxi
      · exact hQdisj i1 i (Ne.symm hi) x (hB_Q x hx) hxi
    have hle := hQmin Q' hQ'sp hQ'clean hQ'disj
    have hlt : μ F Q' < μ F Q := by
      unfold μ
      apply Finset.sum_lt_sum
      · intro i _
        by_cases hi : i = i1
        · subst hi
          rw [hQ', Function.update_self]
          apply Finset.card_le_card
          intro e he
          simp only [Finset.mem_filter, List.mem_toFinset] at he ⊢
          refine ⟨?_, he.2⟩
          rw [Walk.edges_append, List.mem_append] at he
          rcases he.1 with h | h
          · obtain ⟨j', hj'⟩ := hPv_edges e h
            exact absurd hj' (he.2 j')
          · exact (hedge e).mpr (by rw [Walk.edges_append]; exact List.mem_append_right _ h)
        · rw [hQ', Function.update_of_ne hi]
      · refine ⟨i1, Finset.mem_univ _, ?_⟩
        rw [hQ', Function.update_self]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨e0, ?_, ?_⟩
          · simp only [Finset.mem_filter, List.mem_toFinset]
            exact ⟨(hedge e0).mpr (by rw [Walk.edges_append]; exact List.mem_append_left _ he0A),
              fun j' h => he0F j' h⟩
          · simp only [Finset.mem_filter, List.mem_toFinset, not_and]
            intro h
            rw [Walk.edges_append, List.mem_append] at h
            rcases h with h | h
            · obtain ⟨j', hj'⟩ := hPv_edges e0 h
              exact absurd hj' (he0F j')
            · exact absurd h (append_edges_disj hAB e0 he0A)
        · intro e he
          simp only [Finset.mem_filter, List.mem_toFinset] at he ⊢
          refine ⟨?_, he.2⟩
          rw [Walk.edges_append, List.mem_append] at he
          rcases he.1 with h | h
          · obtain ⟨j', hj'⟩ := hPv_edges e h
            exact absurd hj' (he.2 j')
          · exact (hedge e).mpr (by rw [Walk.edges_append]; exact List.mem_append_right _ h)
    omega
  -- key fact on vertices of F j1 in S2
  have KF : ∀ x ∈ (F j1).p.support, x ∈ S2 → x = v ∨ x = vb ∨ (x = u ∧ j1 = j) := by
    intro x hx hxS2
    rcases (hS2 x).mp hxS2 with rfl | hxS
    · right; right
      refine ⟨rfl, ?_⟩
      by_contra hne
      exact hFdisj j1 j hne x hx hu_in
    · rcases hPclean x ((hPsupp x).mpr hx) hxS with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  have hclv : cl2 v = cl v := hcl2 v hvS
  -- the final contradiction
  have finish : ∀ (y z : V) (A : G.Walk y w) (B : G.Walk w z), (A.append B).IsPath →
      (∀ x, x ∈ (Q i1).p.support ↔ x ∈ (A.append B).support) →
      y ∈ S2 → z ∈ S2 →
      (∀ x ∈ (A.append B).support, x ∈ S2 → x = y ∨ x = z) → cl2 y ≠ cl2 z →
      cl2 y ≠ cl2 v → (∀ e ∈ B.edges, ∃ j', e ∈ (F j').p.edges) →
      ((∀ e ∈ A.edges, ∃ j', e ∈ (F j').p.edges) ∨ cl2 z = cl2 v) → False := by
    intro y z A B hAB hsupp hy hz hclean hyz hyv hBF hAF
    have hApath := hAB.of_append_left
    have hBpath := hAB.of_append_right
    have hA_Q : ∀ x ∈ A.support, x ∈ (Q i1).p.support := fun x hx =>
      (hsupp x).mpr ((Walk.mem_support_append_iff _ _).mpr (Or.inl hx))
    have hB_Q : ∀ x ∈ B.support, x ∈ (Q i1).p.support := fun x hx =>
      (hsupp x).mpr ((Walk.mem_support_append_iff _ _).mpr (Or.inr hx))
    obtain ⟨hBs, hBe⟩ := propagate F hFdisj j1 B hw_in_F hBF
    have hzF : z ∈ (F j1).p.support := hBs z B.end_mem_support
    have hzv : z ≠ v := fun h => hv_notQ i1 (h ▸ hB_Q z B.end_mem_support)
    have hyv' : y ≠ v := fun h => hv_notQ i1 (h ▸ hA_Q y A.start_mem_support)
    have hyz' : y ≠ z := fun h => hyz (h ▸ rfl)
    rcases hAF with hAF | hzU
    · obtain ⟨hAs, -⟩ := propagate F hFdisj j1 A.reverse hw_in_F
        (fun e he => hAF e (by simpa using he))
      have hyF : y ∈ (F j1).p.support := hAs y (by simp)
      rcases KF y hyF hy with h | h | ⟨h1, h2⟩
      · exact hyv' h
      · rcases KF z hzF hz with h' | h' | ⟨h1', h2'⟩
        · exact hzv h'
        · exact hyz' (h.trans h'.symm)
        · apply hyv
          rw [h, hcl2 vb hvbS, hclv, (hvcl h2').1, (hvcl h2').2]
      · apply hyv
        rw [h1, hcl2u, hclv, (hvcl h2).1]
    · rcases KF z hzF hz with h | h | ⟨h1, h2⟩
      · exact hzv h
      · -- z = vb: F j1 has both ends of one class, so j1 = j
        have hclzv : cl z = cl v := by
          rw [← hcl2 z (h ▸ hvbS), ← hclv]; exact hzU
        have hj1j : j1 = j := by
          by_contra hne
          have hsp := hFsp j1 hne
          apply hsp.2.2.2
          rcases hPends with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [← h1, ← h2, ← h]; exact hclzv.symm
          · rw [← h1, ← h2, ← h]; exact hclzv
        have hi1 : i1 ≠ i0 := by
          rintro rfl
          rcases hclean u ((hsupp u).mp hu_Q0) ((hS2 u).mpr (Or.inl rfl)) with h' | h'
          · apply hyv; rw [← h', hcl2u, hclv, (hvcl hj1j).1]
          · exact hu (h' ▸ h ▸ hvbS)
        have hu_notQ : u ∉ (Q i1).p.support := fun h' => hQdisj i0 i1 (Ne.symm hi1) u hu_Q0 h'
        subst h
        have hER : ∀ e ∈ B.edges, e ∈ R.edges := by
          intro e he
          have heP : e ∈ (Pv.append R).edges := by rw [← hPR]; exact (hPedges e).mpr (hBe e he)
          rw [Walk.edges_append, List.mem_append] at heP
          rcases heP with h' | h'
          · exfalso
            revert he h'
            induction e using Sym2.ind with
            | h a b =>
              intro he h'
              have ha := hfirst a (Pv.fst_mem_support_of_mem_edges h')
                ⟨i1, hB_Q a (B.fst_mem_support_of_mem_edges he)⟩
              have hb := hfirst b (Pv.snd_mem_support_of_mem_edges h')
                ⟨i1, hB_Q b (B.snd_mem_support_of_mem_edges he)⟩
              subst ha hb
              exact G.loopless.irrefl _ (B.adj_of_mem_edges he)
          · exact h'
        have hcov := path_cover R hRpath B hER
        have huP : u ∈ (Pv.append R).support := by rw [← hPR, hPsupp]; exact (hj1j ▸ hu_in)
        rcases (Walk.mem_support_append_iff _ _).mp huP with h' | h'
        · have := hfirst u h' ⟨i0, hu_Q0⟩
          exact hu_notQ (this ▸ hwi1)
        · exact hu_notQ (hB_Q u (hcov u h'))
      · -- z = u: reroute along P^v gives an S-packing
        have hi1 : i1 = i0 := by
          by_contra hne
          exact hQdisj i0 i1 (Ne.symm hne) u hu_Q0 (h1 ▸ hB_Q z B.end_mem_support)
        have hyS : y ∈ S := ((hS2 y).mp hy).resolve_left (fun h' => hyz' (h'.trans h1.symm))
        have hNpath : (Pv.append A.reverse).IsPath :=
          isPath_append_of hPvpath hApath.reverse
            (fun x hx hxA => hfirst x hx ⟨i1, hA_Q x (by simpa using hxA)⟩)
        apply hnP
        refine ⟨Function.update Q i1 (⟨v, y, Pv.append A.reverse⟩ : PR G), fun i => ?_,
          disj_update hQdisj i1 _ ?_⟩
        · by_cases hi : i = i1
          · subst hi
            rw [Function.update_self]
            refine ⟨hNpath, hvS, hyS, ?_⟩
            intro h'
            apply hyv
            rw [hcl2 y hyS, hclv, h']
          · rw [Function.update_of_ne hi]; exact hQS i (hi1 ▸ hi)
        · intro i hi x hx hxi
          rcases (Walk.mem_support_append_iff _ _).mp hx with hx | hx
          · have := hfirst x hx ⟨i, hxi⟩
            subst this
            exact hQdisj i1 i (Ne.symm hi) x hwi1 hxi
          · exact hQdisj i1 i (Ne.symm hi) x (hA_Q x (by simpa using hx)) hxi
  -- assemble
  have hsupp1 : ∀ x, x ∈ (Q i1).p.support ↔ x ∈ (A.append B).support := by
    intro x; rw [hAB]
  have hedge1 : ∀ e, e ∈ (Q i1).p.edges ↔ e ∈ (A.append B).edges := by
    intro e; rw [hAB]
  have hpath1 : (A.append B).IsPath := hAB ▸ (hQsp i1).1
  have hy1 : (Q i1).a ∈ S2 := (hQsp i1).2.1
  have hz1 : (Q i1).b ∈ S2 := (hQsp i1).2.2.1
  have hyz1 : cl2 (Q i1).a ≠ cl2 (Q i1).b := (hQsp i1).2.2.2
  have hclean1 : ∀ x ∈ (A.append B).support, x ∈ S2 → x = (Q i1).a ∨ x = (Q i1).b := by
    intro x hx hxS; exact hQclean i1 x ((hsupp1 x).mpr hx) hxS
  -- reversed data
  have hpath2 : (B.reverse.append A.reverse).IsPath := by
    rw [← Walk.reverse_append]; exact hpath1.reverse
  have hsupp2 : ∀ x, x ∈ (Q i1).p.support ↔ x ∈ (B.reverse.append A.reverse).support := by
    intro x; rw [← Walk.reverse_append, Walk.support_reverse, List.mem_reverse]; exact hsupp1 x
  have hedge2 : ∀ e, e ∈ (Q i1).p.edges ↔ e ∈ (B.reverse.append A.reverse).edges := by
    intro e; rw [← Walk.reverse_append, Walk.edges_reverse, List.mem_reverse]; exact hedge1 e
  have hclean2 : ∀ x ∈ (B.reverse.append A.reverse).support, x ∈ S2 →
      x = (Q i1).b ∨ x = (Q i1).a := by
    intro x hx hxS
    exact (hclean1 x ((hsupp1 x).mp ((hsupp2 x).mpr hx)) hxS).symm
  by_cases hyv : cl2 (Q i1).a = cl2 v
  · have hzv : cl2 (Q i1).b ≠ cl2 v := fun h => hyz1 (hyv.trans h.symm)
    have hAF := reroute _ _ A B hpath1 hsupp1 hedge1 hz1 hclean1 hzv
    exact finish _ _ B.reverse A.reverse hpath2 hsupp2 hz1 hy1 hclean2 (Ne.symm hyz1) hzv
      (fun e he => hAF e (by simpa using he)) (Or.inr hyv)
  · have hBF := reroute _ _ B.reverse A.reverse hpath2 hsupp2 hedge2 hy1 hclean2 hyv
    refine finish _ _ A B hpath1 hsupp1 hy1 hz1 hclean1 hyz1 hyv
      (fun e he => hBF e (by simpa using he)) ?_
    by_cases hzv : cl2 (Q i1).b = cl2 v
    · exact Or.inr hzv
    · exact Or.inl (reroute _ _ A B hpath1 hsupp1 hedge1 hz1 hclean1 hzv)

end MaderP2

namespace MaderP2


variable {V : Type} [Fintype V] [DecidableEq V]

theorem main_aux
    (partI : ∀ (G : SimpleGraph V) (C : Type) (S : Finset V) (cl : V → C),
      (∀ a b, a ∈ S → b ∈ S → cl a = cl b → a = b) → ∀ k, Pack G S cl k ∨ Cert G S cl k) :
    ∀ (n : ℕ) (G : SimpleGraph V) (S : Finset V) (C : Type) (cl : V → C),
      meas G S cl = n → ∀ k, Pack G S cl k ∨ Cert G S cl k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G S C cl hn k
  classical
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hnP, hnC⟩ := hcon
  -- Step 1: classes are independent
  have hind : ∀ t1 t2, t1 ∈ S → t2 ∈ S → cl t1 = cl t2 → ¬ G.Adj t1 t2 := by
    intro t1 t2 h1 h2 hc hadj
    have hlt : meas (G.deleteEdges {s(t1, t2)}) S cl < n := hn ▸ meas_lt_of_delete hadj
    rcases ih _ hlt _ S C cl rfl k with h | h
    · exact hnP (pack_mono (deleteEdges_le _) h)
    · exact hnC (cert_of_delete h1 h2 hc h)
  -- Step 2
  by_cases hinj : ∀ a b, a ∈ S → b ∈ S → cl a = cl b → a = b
  · rcases partI G C S cl hinj k with h | h
    · exact hnP h
    · exact hnC h
  push Not at hinj
  obtain ⟨s, t, hs, ht, hst, hne⟩ := hinj
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · exact absurd ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩ hnP
    · exact h
  by_cases hall : ∀ x ∈ S, cl x = cl s
  · exact hnC (cert_zero hk (cl s) hall)
  push Not at hall
  obtain ⟨x0, hx0, hx0c⟩ := hall
  -- Step 3: split s off
  let cl' : V → Option C := fun x => if x = s then none else some (cl x)
  have hcl' : ∀ a b, a ∈ S → b ∈ S → cl a ≠ cl b → cl' a ≠ cl' b := by
    intro a b ha hb hab
    simp only [cl']
    split_ifs with h1 h2 h2
    · exact absurd (by rw [h1, h2]) hab
    · simp
    · simp
    · simpa using hab
  have hlt' : meas G S cl' < n := by
    rw [← hn]; apply meas_lt_of_pairs
    rw [Set.ssubset_iff_of_subset]
    · refine ⟨(s, t), ⟨hs, ht, ?_⟩, fun h => h.2.2 hst⟩
      simp [cl', Ne.symm hne]
    · rintro ⟨a, b⟩ ⟨ha, hb, hab⟩; exact ⟨ha, hb, hcl' a b ha hb hab⟩
  rcases ih _ hlt' G S (Option C) cl' rfl k with hP' | hC'
  swap
  · exact hnC (cert_mono subset_rfl hcl' hC')
  obtain ⟨F, hFsp', hFclean, hFdisj⟩ := pack_clean hP'
  have hsplit : ∀ i, ¬ IsSP S cl (F i) → (F i).a = s ∨ (F i).b = s := by
    intro i hi
    by_contra h
    push Not at h
    obtain ⟨hp, ha, hb, hc⟩ := hFsp' i
    exact hi ⟨hp, ha, hb, fun h' => hc (by simp [cl', h.1, h.2, h'])⟩
  obtain ⟨j, hj⟩ : ∃ j, ¬ IsSP S cl (F j) := by
    by_contra h
    push Not at h
    exact hnP ⟨F, h, hFdisj⟩
  have hs_mem : ∀ i, ¬ IsSP S cl (F i) → s ∈ (F i).p.support := by
    intro i hi
    rcases hsplit i hi with h | h
    · rw [← h]; exact Walk.start_mem_support _
    · rw [← h]; exact Walk.end_mem_support _
  have hFsp : ∀ i, i ≠ j → IsSP S cl (F i) := by
    intro i hij
    by_contra hi
    exact hFdisj i j hij s (hs_mem i hi) (hs_mem j hj)
  have hFjcl : cl (F j).a = cl s ∧ cl (F j).b = cl s := by
    obtain ⟨hp, ha, hb, hc⟩ := hFsp' j
    have hcab : cl (F j).a = cl (F j).b := by
      by_contra h'
      exact hj ⟨hp, ha, hb, h'⟩
    rcases hsplit j hj with h | h
    · rw [h] at hcab ⊢; exact ⟨rfl, hcab.symm⟩
    · rw [h] at hcab ⊢; exact ⟨hcab, rfl⟩
  have hFab : ∀ i, (F i).a ≠ (F i).b := fun i h => (hFsp' i).2.2.2 (by rw [h])
  -- the internal vertex u of P0 next to s
  obtain ⟨u, hsu, hu_in, huS⟩ : ∃ u, G.Adj s u ∧ u ∈ (F j).p.support ∧ u ∉ S := by
    obtain ⟨vb, P, hPp, hPs, -, hPe⟩ := orient (F j) s
      (by rcases hsplit j hj with h | h
          · exact Or.inl h.symm
          · exact Or.inr h.symm)
    have hends : ∀ x, x = (F j).a ∨ x = (F j).b → x = s ∨ x = vb := by
      rintro x (rfl | rfl) <;> rcases hPe with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
    have hvb : vb = (F j).a ∨ vb = (F j).b := by
      rcases hPe with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact Or.inr h2
      · exact Or.inl h2
    have hvbS : vb ∈ S := by
      rcases hvb with h | h
      · exact h ▸ (hFsp' j).2.1
      · exact h ▸ (hFsp' j).2.2.1
    have hvbcl : cl vb = cl s := by
      rcases hvb with h | h
      · exact h ▸ hFjcl.1
      · exact h ▸ hFjcl.2
    have hsvb : s ≠ vb := by
      rcases hPe with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hFab j
      · rw [h1, h2]; exact (hFab j).symm
    have hnil : ¬ P.Nil := fun h => hsvb h.eq
    have hsnd : P.snd ∈ (F j).p.support := (hPs _).mp (P.getVert_mem_support 1)
    refine ⟨P.snd, P.adj_snd hnil, hsnd, fun hS => ?_⟩
    rcases hends _ (hFclean j _ hsnd hS) with h | h
    · have ha := P.adj_snd hnil
      rw [h] at ha
      exact G.loopless.irrefl s ha
    · have ha := P.adj_snd hnil
      rw [h] at ha
      exact hind s vb hs hvbS hvbcl.symm ha
  -- Step 4: merge u into the class of s
  let S2 : Finset V := insert u S
  let cl2 : V → C := Function.update cl u (cl s)
  have hS2 : ∀ x, x ∈ S2 ↔ x = u ∨ x ∈ S := fun x => Finset.mem_insert
  have hcl2 : ∀ x ∈ S, cl2 x = cl x := fun x hx =>
    Function.update_of_ne (fun h => huS (by rw [← h]; exact hx)) _ _
  have hcl2u : cl2 u = cl s := Function.update_self _ _ _
  have hlt2 : meas G S2 cl2 < n := by
    rw [← hn]; apply meas_lt_of_pairs
    rw [Set.ssubset_iff_of_subset]
    · refine ⟨(u, x0), ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hx0, ?_⟩,
        fun h => huS h.1⟩
      show cl2 u ≠ cl2 x0
      rw [hcl2u, hcl2 x0 hx0]; exact Ne.symm hx0c
    · rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
      exact ⟨Finset.mem_insert_of_mem ha, Finset.mem_insert_of_mem hb,
        by show cl2 a ≠ cl2 b; rwa [hcl2 a ha, hcl2 b hb]⟩
  have hcert2 : ∀ a b, a ∈ S → b ∈ S → cl a ≠ cl b → cl2 a ≠ cl2 b := by
    intro a b ha hb h; rwa [hcl2 a ha, hcl2 b hb]
  rcases ih _ hlt2 G S2 C cl2 rfl k with hP2 | hC2
  swap
  · exact hnC (cert_mono (Finset.subset_insert _ _) hcert2 hC2)
  obtain ⟨Q0, hQ0sp, hQ0clean, hQ0disj⟩ := pack_clean hP2
  have hex : ∃ m, ∃ Q : Fin k → PR G, (∀ i, IsSP S2 cl2 (Q i)) ∧ (∀ i, Clean S2 (Q i)) ∧
      Disj Q ∧ μ F Q = m := ⟨_, Q0, hQ0sp, hQ0clean, hQ0disj, rfl⟩
  obtain ⟨Q, hQsp, hQclean, hQdisj, hQm⟩ := Nat.find_spec hex
  exact core hk huS hS2 hcl2 hcl2u F j (fun i => (hFsp' i).1) (fun i => (hFsp' i).2.1)
    (fun i => (hFsp' i).2.2.1) hFab hFsp hFclean hFdisj hFjcl.1 hFjcl.2 hu_in Q hQsp hQclean
    hQdisj (fun Q' h1 h2 h3 => hQm ▸ Nat.find_min' hex ⟨Q', h1, h2, h3, rfl⟩) hnP

end MaderP2

namespace MaderP2


variable {V : Type} [Fintype V] [DecidableEq V]

section PartI

variable (G : SimpleGraph V) (S : Finset V) (d : ℕ)

/-- Vertices of `G` with the non-terminals doubled. -/
abbrev V2 := V ⊕ {v : V // v ∉ S}

/-- Plus a clique on `d` new vertices. -/
abbrev W := V2 S ⊕ Fin d

/-- projection to `V` -/
def pr : V2 S → V := Sum.elim id Subtype.val

def rel : W S d → W S d → Prop
  | Sum.inl p, Sum.inl q => pr S p = pr S q ∨ G.Adj (pr S p) (pr S q)
  | _, _ => True

/-- The auxiliary graph: non-terminals become true twins, plus a universal clique. -/
def Gh : SimpleGraph (W S d) := SimpleGraph.fromRel (rel G S d)

variable {G S d}

lemma gh_inl {p q : V2 S} : (Gh G S d).Adj (Sum.inl p) (Sum.inl q) ↔
    p ≠ q ∧ (pr S p = pr S q ∨ G.Adj (pr S p) (pr S q)) := by
  simp only [Gh, fromRel_adj, rel, ne_eq, Sum.inl.injEq]
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · exact ⟨h1, h2⟩
    · exact ⟨h1, h2.imp Eq.symm (fun h => h.symm)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, Or.inl h2⟩

lemma gh_inr {i : Fin d} {x : W S d} : (Gh G S d).Adj (Sum.inr i) x ↔ Sum.inr i ≠ x := by
  cases x <;> simp [Gh, fromRel_adj, rel]

lemma sum_sub (g : V → ℕ) :
    ∑ v' : {v : V // v ∉ S}, g v' = ∑ v, if v ∈ S then 0 else g v := by
  rw [← Finset.sum_subtype (Finset.univ.filter (fun v => v ∉ S)) (by simp) g, Finset.sum_filter]
  exact Finset.sum_congr rfl fun v _ => by by_cases h : v ∈ S <;> simp [h]

lemma card_V' : Fintype.card {v : V // v ∉ S} + S.card = Fintype.card V := by
  rw [Fintype.card_subtype]
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
    (fun v => v ∈ S)
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter] at this
  rw [Finset.card_univ] at this
  omega

lemma sum_S (f : V → ℕ) : ∑ v ∈ S, f v = ∑ v, if v ∈ S then f v else 0 := by
  rw [← Finset.sum_filter]; congr 1; ext v; simp

lemma sum_V2 (g : V → ℕ) :
    ∑ p : V2 S, g (pr S p) = ∑ v, g v + ∑ v, if v ∈ S then 0 else g v := by
  rw [Fintype.sum_sum_type]
  simp only [pr, Sum.elim_inl, Sum.elim_inr, id]
  rw [sum_sub]

lemma reach_of_mem_support {H : SimpleGraph V} {a b x : V} (p : H.Walk a b) (hx : x ∈ p.support) :
    H.connectedComponentMk x = H.connectedComponentMk a :=
  (ConnectedComponent.sound (p.takeUntil x hx).reachable).symm

/-- Part I (a): a perfect matching of the auxiliary graph gives `k` disjoint S-paths. -/
theorem pm_pack {C : Type} (cl : V → C) (hinj : ∀ a b, a ∈ S → b ∈ S → cl a = cl b → a = b)
    (k : ℕ) (hd : d + 2 * k = S.card) (M : (Gh G S d).Subgraph) (hM : M.IsPerfectMatching) :
    Pack G S cl k := by
  classical
  have hM' := Subgraph.isPerfectMatching_iff.mp hM
  choose mate hmate huniq using hM'
  have mate_mate : ∀ v, mate (mate v) = v := fun v => (huniq (mate v) v (hmate v).symm).symm
  have gadj : ∀ v, (Gh G S d).Adj v (mate v) := fun v => M.adj_sub (hmate v)
  have mate_inj : Function.Injective mate := fun x y h => by
    rw [← mate_mate x, h, mate_mate]
  -- partner inside the first summand
  let inY : V2 S → Prop := fun p => ∃ q, mate (Sum.inl p) = Sum.inl q
  let part : V2 S → V2 S := fun p => match mate (Sum.inl p) with
    | Sum.inl q => q
    | Sum.inr _ => p
  have part_spec : ∀ p, inY p → mate (Sum.inl p) = Sum.inl (part p) := by
    rintro p ⟨q, hq⟩
    simp only [part, hq]
  have part_inY : ∀ p, inY p → inY (part p) := fun p hp =>
    ⟨p, by rw [← part_spec p hp, mate_mate]⟩
  have part_part : ∀ p, inY p → part (part p) = p := by
    intro p hp
    have h := part_spec (part p) (part_inY p hp)
    rw [← part_spec p hp, mate_mate] at h
    exact (Sum.inl_injective h).symm
  have part_ne : ∀ p, inY p → part p ≠ p := by
    intro p hp h
    have := (gadj (Sum.inl p)).ne
    rw [part_spec p hp, h] at this
    exact this rfl
  have part_adj : ∀ p, inY p → p ≠ part p ∧
      (pr S p = pr S (part p) ∨ G.Adj (pr S p) (pr S (part p))) := by
    intro p hp
    have := gadj (Sum.inl p)
    rw [part_spec p hp] at this
    exact gh_inl.mp this
  -- the projected graph
  let H : SimpleGraph V := SimpleGraph.fromRel
    (fun x y => ∃ p, inY p ∧ pr S p = x ∧ pr S (part p) = y)
  have hHG : H ≤ G := by
    intro x y hxy
    rw [fromRel_adj] at hxy
    obtain ⟨hne, ⟨p, hp, rfl, rfl⟩ | ⟨p, hp, rfl, rfl⟩⟩ := hxy
    · exact ((part_adj p hp).2.resolve_left hne)
    · exact ((part_adj p hp).2.resolve_left (Ne.symm hne)).symm
  have mk_part : ∀ p, inY p →
      H.connectedComponentMk (pr S (part p)) = H.connectedComponentMk (pr S p) := by
    intro p hp
    by_cases h : pr S p = pr S (part p)
    · rw [h]
    · symm
      apply ConnectedComponent.connectedComponentMk_eq_of_adj
      rw [fromRel_adj]
      exact ⟨h, Or.inl ⟨p, hp, rfl, rfl⟩⟩
  -- per component quantities
  let t : H.ConnectedComponent → ℕ := fun c => (S.filter (fun v => H.connectedComponentMk v = c)).card
  let n : H.ConnectedComponent → ℕ := fun c =>
    (Finset.univ.filter (fun v => v ∉ S ∧ H.connectedComponentMk v = c)).card
  let Yc : H.ConnectedComponent → Finset (V2 S) := fun c =>
    Finset.univ.filter (fun p => inY p ∧ H.connectedComponentMk (pr S p) = c)
  let Pc : H.ConnectedComponent → Finset (Sym2 (V2 S)) := fun c =>
    (Yc c).image (fun p => s(p, part p))
  have hYP : ∀ c, (Yc c).card = 2 * (Pc c).card := by
    intro c
    rw [Finset.card_eq_sum_card_image (fun p => s(p, part p)) (Yc c)]
    rw [Finset.sum_const_nat (m := 2)]
    · ring
    intro e he
    obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp he
    have hp0' := (Finset.mem_filter.mp hp0).2
    have : (Yc c).filter (fun p => s(p, part p) = s(p0, part p0)) = {p0, part p0} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, h⟩
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inl h1
        · exact Or.inr h1
      · rintro (rfl | rfl)
        · exact ⟨hp0, rfl⟩
        · refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, part_inY _ hp0'.1, ?_⟩, ?_⟩
          · show H.connectedComponentMk (pr S (part p0)) = c
            rw [mk_part p0 hp0'.1]; exact hp0'.2
          · rw [part_part p0 hp0'.1, Sym2.eq_swap]
    rw [this, Finset.card_pair (part_ne p0 hp0'.1).symm]
  have hYle : ∀ c, (Yc c).card ≤ t c + 2 * n c := by
    intro c
    have hsub : Yc c ⊆ Finset.univ.filter (fun p => H.connectedComponentMk (pr S p) = c) := by
      intro p hp
      simp only [Yc, Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, hp.2.2⟩
    refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
    rw [Finset.card_filter]
    rw [sum_V2 (fun v => if H.connectedComponentMk v = c then 1 else 0)]
    simp only [t, n, Finset.card_filter]
    rw [sum_S (S := S), two_mul]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    by_cases h1 : v ∈ S <;> by_cases h2 : H.connectedComponentMk v = c <;> simp [h1, h2]
  have hsupp_card : ∀ c, Nat.card c.supp = t c + n c := by
    intro c
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
    have : c.supp.toFinset = Finset.univ.filter (fun v => H.connectedComponentMk v = c) := by
      ext v; simp [ConnectedComponent.mem_supp_iff]
    rw [this]
    simp only [t, n, Finset.card_filter]
    rw [sum_S (S := S)]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    by_cases h1 : v ∈ S <;> by_cases h2 : H.connectedComponentMk v = c <;> simp [h1, h2]
  have hedge : ∀ c, Nat.card c.toSimpleGraph.edgeSet ≤ (Pc c).card := by
    intro c
    rw [Nat.card_coe_set_eq]
    rw [← Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
    calc (Sym2.map Subtype.val '' c.toSimpleGraph.edgeSet).ncard
        ≤ (((Pc c).image (Sym2.map (pr S)) : Finset (Sym2 V)) : Set (Sym2 V)).ncard := by
          apply Set.ncard_le_ncard _ (Set.toFinite _)
          rintro _ ⟨e, he, rfl⟩
          induction e using Sym2.ind with
          | h x y =>
            have hxy : H.Adj x.val y.val := he
            have hx : H.connectedComponentMk x.val = c := x.prop
            have hy : H.connectedComponentMk y.val = c := y.prop
            rw [fromRel_adj] at hxy
            obtain ⟨_, ⟨p, hp, h1, h2⟩ | ⟨p, hp, h1, h2⟩⟩ := hxy
            · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
              refine ⟨s(p, part p), Finset.mem_image.mpr ⟨p, ?_, rfl⟩, ?_⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, h1 ▸ hx⟩
              · simp [h1, h2]
            · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
              refine ⟨s(p, part p), Finset.mem_image.mpr ⟨p, ?_, rfl⟩, ?_⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, h1 ▸ hy⟩
              · simp [h1, h2, Sym2.eq_swap]
      _ = ((Pc c).image (Sym2.map (pr S))).card := Set.ncard_coe_finset _
      _ ≤ (Pc c).card := Finset.card_image_le
  have hcomp : ∀ c, (Yc c).card ≤ 2 * n c + 2 * (if 2 ≤ t c then 1 else 0) := by
    intro c
    have h1 := (c.connected_toSimpleGraph).card_vert_le_card_edgeSet_add_one
    have h2 := hedge c
    have h3 := hYP c
    have h4 := hYle c
    have h5 := hsupp_card c
    have h1' : Nat.card c.supp ≤ Nat.card c.toSimpleGraph.edgeSet + 1 := h1
    split_ifs <;> omega
  -- global counts
  have hYsum : (Finset.univ.filter inY).card = ∑ c, (Yc c).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p => H.connectedComponentMk (pr S p)) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro c _
    congr 1
    ext p
    simp [Yc]
  have hnsum : ∑ c, n c = Fintype.card V - S.card := by
    have : (Finset.univ.filter (fun v : V => v ∉ S)).card = ∑ c, n c := by
      rw [Finset.card_eq_sum_card_fiberwise (f := H.connectedComponentMk) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl
      intro c _
      congr 1
      ext v
      simp
    rw [← this]
    have h := card_V' (S := S)
    rw [Fintype.card_subtype] at h
    omega
  have hYbig : 2 * (Fintype.card V - S.card) + 2 * k ≤ (Finset.univ.filter inY).card := by
    have hcompl : (Finset.univ.filter (fun p => ¬ inY p)).card ≤ d := by
      have hsub : (Finset.univ.filter (fun p => ¬ inY p)).image (fun p => mate (Sum.inl p)) ⊆
          (Finset.univ : Finset (Fin d)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
        intro w hw
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
        rcases h : mate (Sum.inl p) with q | j
        · exact absurd ⟨q, h⟩ hp
        · exact ⟨j, rfl⟩
      have := Finset.card_le_card hsub
      have hinj2 : Function.Injective (fun p : V2 S => mate (Sum.inl p)) :=
        fun x y h => Sum.inl_injective (mate_inj h)
      rw [Finset.card_image_of_injective _ hinj2,
        Finset.card_map, Finset.card_univ, Fintype.card_fin] at this
      exact this
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (V2 S)))
      inY
    rw [Finset.card_univ, Fintype.card_sum] at htot
    have h := card_V' (S := S)
    omega
  have hmany : k ≤ (Finset.univ.filter (fun c => 2 ≤ t c)).card := by
    have hle : ∑ c, (Yc c).card ≤ ∑ c, (2 * n c + 2 * (if 2 ≤ t c then 1 else 0)) :=
      Finset.sum_le_sum fun c _ => hcomp c
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hnsum,
      Finset.sum_boole] at hle
    simp only [Nat.cast_id] at hle
    omega
  -- choose k components and paths inside them
  set Cs := Finset.univ.filter (fun c => 2 ≤ t c) with hCs
  let emb : Fin k → H.ConnectedComponent := fun i => (Cs.equivFin.symm (Fin.castLE hmany i)).val
  have emb_mem : ∀ i, 2 ≤ t (emb i) := fun i => by
    have := (Cs.equivFin.symm (Fin.castLE hmany i)).prop
    exact (Finset.mem_filter.mp this).2
  have emb_inj : Function.Injective emb := by
    intro i j h
    have := Subtype.ext h
    rw [Equiv.apply_eq_iff_eq] at this
    exact Fin.castLE_injective _ this
  have hpair : ∀ i, ∃ a b, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ H.connectedComponentMk a = emb i ∧ H.connectedComponentMk b = emb i := by
    intro i
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (emb_mem i)
    simp only [Finset.mem_filter] at ha hb
    exact ⟨a, b, ha.1, hb.1, hab, ha.2, hb.2⟩
  choose a b ha hb hab hma hmb using hpair
  have hreach : ∀ i, H.Reachable (a i) (b i) := fun i =>
    ConnectedComponent.exact ((hma i).trans (hmb i).symm)
  let path : ∀ i, H.Path (a i) (b i) := fun i => (Classical.choice (hreach i)).toPath
  refine ⟨fun i => ⟨a i, b i, (path i).val.mapLe hHG⟩, fun i => ?_, ?_⟩
  · refine ⟨?_, ha i, hb i, fun h => hab i (hinj _ _ (ha i) (hb i) h)⟩
    show ((path i).val.mapLe hHG).IsPath
    rw [Walk.isPath_def, Walk.support_mapLe_eq_support]
    exact (Walk.isPath_def _).mp (path i).property
  · intro i j hij x hx hx'
    simp only [Walk.support_mapLe_eq_support] at hx hx'
    have h1 := reach_of_mem_support _ hx
    have h2 := reach_of_mem_support _ hx'
    apply hij
    apply emb_inj
    rw [← hma i, ← hma j, ← h1, ← h2]

end PartI

end MaderP2

namespace MaderP2


variable {V : Type} [Fintype V] [DecidableEq V]

section PartIb

variable {G : SimpleGraph V} {S : Finset V} {d : ℕ}

set_option maxHeartbeats 1000000 in
/-- Part I (b): a Tutte violator of the auxiliary graph gives a Mader certificate. -/
theorem viol_cert {C : Type} (cl : V → C) (k : ℕ) (hd : d + 2 * k = S.card)
    (U : Set (W S d)) (hU : (Gh G S d).IsTutteViolator U) : Cert G S cl k := by
  classical
  set Gd := Gh G S d with hGd
  set GU := ((⊤ : Gd.Subgraph).deleteVerts U).coe with hGU
  have memU : ∀ w, w ∉ U → w ∈ ((⊤ : Gd.Subgraph).deleteVerts U).verts := by
    intro w hw; simp [hw]
  have adjU : ∀ x y : ↥((⊤ : Gd.Subgraph).deleteVerts U).verts,
      GU.Adj x y ↔ Gd.Adj x.val y.val := by
    intro x y
    have hx : (x : W S d) ∉ U := by have := x.2; simp at this; exact this
    have hy : (y : W S d) ∉ U := by have := y.2; simp at this; exact this
    simp [hGU, hx, hy]
  unfold IsTutteViolator at hU
  have hU' : U.ncard < GU.oddComponents.ncard := hU
  clear_value GU
  have hevenW : Fintype.card (W S d) = 2 * (Fintype.card {v : V // v ∉ S} + d + k) := by
    have h := card_V' (S := S)
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  -- (i) the clique lies in U
  have hK : ∀ i : Fin d, (Sum.inr i : W S d) ∈ U := by
    intro i
    by_contra hi
    let x0 : ↥((⊤ : Gd.Subgraph).deleteVerts U).verts := ⟨Sum.inr i, memU _ hi⟩
    have hall : ∀ c : GU.ConnectedComponent, c = GU.connectedComponentMk x0 := by
      intro c
      induction c using ConnectedComponent.ind with
      | h x =>
        by_cases hx : x = x0
        · rw [hx]
        · symm
          apply ConnectedComponent.connectedComponentMk_eq_of_adj
          rw [adjU]
          exact gh_inr.mpr (fun h => hx (Subtype.ext h.symm))
    have hodd : GU.oddComponents.ncard ≤ 1 := by
      apply (Set.ncard_le_one (Set.toFinite _)).mpr
      intro a _ b _; rw [hall a, hall b]
    have hU0 : U = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp (by omega)
    obtain ⟨c, hc⟩ := Set.nonempty_of_ncard_ne_zero (s := GU.oddComponents) (by omega)
    have hsupp : c.supp = Set.univ := by
      ext x
      simp only [Set.mem_univ, iff_true, ConnectedComponent.mem_supp_iff]
      rw [hall c, hall (GU.connectedComponentMk x)]
    simp only [oddComponents, Set.mem_ofPred_eq, hsupp, Set.ncard_univ] at hc
    rw [Nat.card_coe_set_eq] at hc
    have hv : ((⊤ : Gd.Subgraph).deleteVerts U).verts = Set.univ := by ext w; simp [hU0]
    rw [hv, Set.ncard_univ, Nat.card_eq_fintype_card, hevenW] at hc
    exact (Nat.not_odd_iff_even.mpr (even_two_mul _)) hc
  -- (ii) the certificate
  let c1 : V → W S d := fun v => Sum.inl (Sum.inl v)
  let free1 : V → Prop := fun v => c1 v ∉ U
  let free2 : V → Prop := fun v => ∃ h : v ∉ S, (Sum.inl (Sum.inr ⟨v, h⟩) : W S d) ∉ U
  have free2_S : ∀ v, free2 v → v ∉ S := fun v h => h.1
  let U0 : Set V := {v | ¬ free1 v ∧ ¬ free2 v}
  let mkU := GU.connectedComponentMk
  let f : V → Option GU.ConnectedComponent := fun v =>
    if h1 : free1 v then some (mkU ⟨c1 v, memU _ h1⟩)
    else if h2 : free2 v then
      some (mkU ⟨Sum.inl (Sum.inr ⟨v, h2.choose⟩), memU _ h2.choose_spec⟩)
    else none
  have twin : ∀ p q : V2 S, pr S p = pr S q → ∀ (hp : (Sum.inl p : W S d) ∉ U)
      (hq : (Sum.inl q : W S d) ∉ U), mkU ⟨Sum.inl p, memU _ hp⟩ = mkU ⟨Sum.inl q, memU _ hq⟩ := by
    intro p q hpq hp hq
    by_cases h : p = q
    · subst h; rfl
    · apply ConnectedComponent.connectedComponentMk_eq_of_adj
      rw [adjU]; exact gh_inl.mpr ⟨h, Or.inl hpq⟩
  have fchar : ∀ (p : V2 S) (h : (Sum.inl p : W S d) ∉ U),
      f (pr S p) = some (mkU ⟨Sum.inl p, memU _ h⟩) := by
    intro p h
    simp only [f]
    split_ifs with h1 h2
    · congr 1; exact twin (Sum.inl (pr S p)) p rfl h1 h
    · congr 1; exact twin (Sum.inr ⟨pr S p, h2.choose⟩) p rfl h2.choose_spec h
    · exfalso
      rcases p with v | ⟨v, hv⟩
      · exact h1 h
      · exact h2 ⟨hv, h⟩
  have hfree : ∀ v, v ∉ U0 → ∃ p : V2 S, pr S p = v ∧ (Sum.inl p : W S d) ∉ U := by
    intro v hv
    simp only [U0, Set.mem_ofPred_eq, not_and_or, not_not] at hv
    rcases hv with h | ⟨h, h'⟩
    · exact ⟨Sum.inl v, rfl, h⟩
    · exact ⟨Sum.inr ⟨v, h⟩, rfl, h'⟩
  have adjsame : ∀ x y, x ∉ U0 → y ∉ U0 → G.Adj x y → f x = f y := by
    intro x y hx hy hxy
    obtain ⟨p, rfl, hp⟩ := hfree x hx
    obtain ⟨q, rfl, hq⟩ := hfree y hy
    rw [fchar p hp, fchar q hq]
    congr 1
    apply ConnectedComponent.connectedComponentMk_eq_of_adj
    rw [adjU]
    exact gh_inl.mpr ⟨fun h => hxy.ne (congrArg (pr S) h), Or.inr hxy⟩
  have fsome : ∀ v, v ∉ U0 → ∃ c, f v = some c := by
    intro v hv
    obtain ⟨p, rfl, hp⟩ := hfree v hv
    exact ⟨_, fchar p hp⟩
  have fnone : ∀ v, v ∈ U0 → f v = none := by
    intro v hv
    simp only [U0, Set.mem_ofPred_eq] at hv
    simp [f, hv.1, hv.2]
  haveI : Fintype GU.ConnectedComponent := Fintype.ofFinite _
  refine ⟨U0, Option GU.ConnectedComponent, inferInstance, f, ?_, ?_⟩
  · intro a b ha hb hua hub hne hr
    have hab : a = b := by
      obtain ⟨p⟩ := hr
      cases p with
      | nil => rfl
      | cons h _ =>
        obtain ⟨h1, h2, h3, h4⟩ := crossGraph_adj.mp h
        exact absurd (adjsame _ _ h2 h3 h1) h4
    exact hne (by rw [hab])
  -- counting
  have hU0card : U0.ncard = ∑ v, (if ¬ free1 v ∧ ¬ free2 v then 1 else 0) := by
    rw [Set.ncard_eq_toFinset_card', ← Finset.card_filter]
    congr 1; ext v; simp [U0]
  have hbnone : (boundary G (↑S) U0 f none).ncard = 0 := by
    rw [Set.ncard_eq_zero (Set.toFinite _)]
    ext v
    simp only [boundary, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hv hfv
    obtain ⟨c, hc⟩ := fsome v hv
    rw [hc] at hfv; exact absurd hfv (by simp)
  have hbsome : ∀ c, (boundary G (↑S) U0 f (some c)).ncard =
      ∑ v, (if v ∈ S ∧ free1 v ∧ f v = some c then 1 else 0) := by
    intro c
    rw [← Finset.card_filter, ← Set.ncard_coe_finset]
    congr 1
    ext v
    simp only [boundary, Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hv, hfv, hS | ⟨w, hw, hfw, hvw⟩⟩
      · refine ⟨hS, ?_, hfv⟩
        by_contra h1
        exact hv ⟨fun h => h h1, fun h2 => free2_S v h2 hS⟩
      · exact absurd ((adjsame v w hv hw hvw).symm.trans hfv) hfw
    · rintro ⟨hS, h1, hfv⟩
      exact ⟨fun h => h.1 h1, hfv, Or.inl hS⟩
  -- size of U
  have hUcard : U.ncard = ∑ v, ((if ¬ free1 v then 1 else 0) +
      (if v ∉ S ∧ ¬ free2 v then 1 else 0)) + d := by
    have hUf : U.toFinset = Finset.univ.filter (· ∈ U) := by ext; simp
    rw [Set.ncard_eq_toFinset_card', hUf, Finset.card_filter,
      Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hinr : ∑ i : Fin d, (if (Sum.inr i : W S d) ∈ U then 1 else 0) = d := by
      simp [hK]
    rw [hinr, Finset.sum_add_distrib]
    congr 2
    · apply Finset.sum_congr rfl; intro v _; simp [free1, c1]
    · rw [show (∑ v' : {v : V // v ∉ S}, if (Sum.inl (Sum.inr v') : W S d) ∈ U then 1 else 0) =
          ∑ v' : {v : V // v ∉ S}, (fun v => if v ∉ S ∧ ¬ free2 v then 1 else 0) (v' : V) from ?_]
      · rw [sum_sub (fun v => if v ∉ S ∧ ¬ free2 v then 1 else 0)]; apply Finset.sum_congr rfl; intro v _; by_cases hv : v ∈ S <;> simp [hv]
      · apply Finset.sum_congr rfl; rintro ⟨v, hv⟩ _; simp [free2, hv]
  -- size of a component
  have fchar1 : ∀ v (h : free1 v), f v = some (mkU ⟨c1 v, memU _ h⟩) :=
    fun v h => fchar (Sum.inl v) h
  have fchar2 : ∀ v (hv : v ∉ S) (h : (Sum.inl (Sum.inr ⟨v, hv⟩) : W S d) ∉ U),
      f v = some (mkU ⟨_, memU _ h⟩) := fun v hv h => fchar (Sum.inr ⟨v, hv⟩) h
  have hZ : ∀ c : GU.ConnectedComponent, c.supp.ncard =
      ∑ v, ((if free1 v ∧ f v = some c then 1 else 0) +
        (if free2 v ∧ f v = some c then 1 else 0)) := by
    intro c
    let F' : W S d → ℕ := fun w =>
      if h : w ∉ U then (if mkU ⟨w, memU w h⟩ = c then 1 else 0) else 0
    have h1 : c.supp.ncard =
        ∑ x : ↥((⊤ : Gd.Subgraph).deleteVerts U).verts, (if mkU x = c then 1 else 0) := by
      rw [Set.ncard_eq_toFinset_card', ← Finset.card_filter]
      congr 1; ext x; simp [ConnectedComponent.mem_supp_iff, mkU]
    have h2 : ∑ x : ↥((⊤ : Gd.Subgraph).deleteVerts U).verts, (if mkU x = c then 1 else 0) =
        ∑ w, F' w := by
      have hx : ∀ x : ↥((⊤ : Gd.Subgraph).deleteVerts U).verts, (x : W S d) ∉ U := by
        intro x; have := x.2; simp at this; exact this
      rw [Finset.sum_congr rfl (fun x _ => (show (if mkU x = c then 1 else 0) = F' x by
        simp only [F', dif_pos (hx x)]))]
      rw [← Finset.sum_subtype (Finset.univ.filter (fun w => w ∉ U)) (by intro w; simp) F']
      apply Finset.sum_filter_of_ne
      intro w _ hw
      by_contra hwU
      exact hw (by simp [F', hwU])
    rw [h1, h2, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hinr : ∑ i : Fin d, F' (Sum.inr i) = 0 := by
      apply Finset.sum_eq_zero; intro i _; simp [F', hK i]
    rw [hinr, add_zero, Finset.sum_add_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro v _
      by_cases h : free1 v
      · rw [fchar1 v h]
        simp only [F']
        rw [dif_pos h]
        simp [h]; rfl
      · have h' : (Sum.inl (Sum.inl v) : W S d) ∈ U := by simpa [free1, c1] using h
        simp [F', h', h]
    · rw [show (∑ v' : {v : V // v ∉ S}, F' (Sum.inl (Sum.inr v'))) =
          ∑ v' : {v : V // v ∉ S},
            (fun v => if free2 v ∧ f v = some c then 1 else 0) (v' : V) from ?_]
      · rw [sum_sub (fun v => if free2 v ∧ f v = some c then 1 else 0)]
        apply Finset.sum_congr rfl
        intro v _
        by_cases hv : v ∈ S
        · have : ¬ free2 v := fun h => free2_S v h hv
          simp [hv, this]
        · simp [hv]
      · apply Finset.sum_congr rfl
        rintro ⟨v, hv⟩ _
        by_cases h : (Sum.inl (Sum.inr ⟨v, hv⟩) : W S d) ∉ U
        · have hf2 : free2 v := ⟨hv, h⟩
          change F' _ = (if free2 v ∧ f v = some c then 1 else 0)
          rw [fchar2 v hv h]
          simp only [F']
          rw [dif_pos h]
          simp [hf2]
        · have hf2 : ¬ free2 v := by rintro ⟨_, h'⟩; exact h h'
          simp only [not_not] at h
          simp [F', h, hf2]
  -- per component bookkeeping
  let t : GU.ConnectedComponent → ℕ := fun c =>
    ∑ v, (if (v ∈ S ∧ free1 v) ∧ f v = some c then 1 else 0)
  let u : GU.ConnectedComponent → ℕ := fun c =>
    ∑ v, (if (v ∉ S ∧ (free1 v ↔ ¬ free2 v)) ∧ f v = some c then 1 else 0)
  let e : GU.ConnectedComponent → ℕ := fun c =>
    ∑ v, (if (v ∉ S ∧ free1 v ∧ free2 v) ∧ f v = some c then 1 else 0)
  have hZ' : ∀ c, c.supp.ncard = t c + u c + 2 * e c := by
    intro c
    rw [hZ c]
    simp only [t, u, e, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hS : v ∈ S
    · have h2 : ¬ free2 v := fun h => free2_S v h hS
      by_cases h1 : free1 v <;> by_cases h3 : f v = some c <;> simp [hS, h1, h2, h3]
    · by_cases h1 : free1 v <;> by_cases h2 : free2 v <;> by_cases h3 : f v = some c <;>
        simp [hS, h1, h2, h3]
  have hpc : ∀ c, 2 * (t c / 2) + (if Odd c.supp.ncard then 1 else 0) ≤ t c + u c := by
    intro c
    have := hZ' c
    split_ifs with ho
    · rw [Nat.odd_iff] at ho; omega
    · omega
  have hoddsum : GU.oddComponents.ncard = ∑ c : GU.ConnectedComponent, (if Odd c.supp.ncard then 1 else 0) := by
    rw [Set.ncard_eq_toFinset_card', ← Finset.card_filter]
    congr 1; ext c; simp [oddComponents]
  have htsum : ∑ c, t c = ∑ v, (if v ∈ S ∧ free1 v then 1 else 0) := by
    unfold t
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : v ∈ S ∧ free1 v
    · obtain ⟨c0,hc0⟩ := fsome v (fun h => h.1 hv.2)
      simp only [hv, true_and, hc0, Option.some.injEq, if_true]
      rw [Finset.sum_ite_eq]; simp
    · simp only [hv,false_and,if_false,Finset.sum_const_zero]
  have husum : ∑ c, u c = ∑ v, (if v ∉ S ∧ (free1 v ↔ ¬ free2 v) then 1 else 0) := by
    unfold u
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : v ∉ S ∧ (free1 v ↔ ¬ free2 v)
    · obtain ⟨c0,hc0⟩ := fsome v (fun h => h.1 (hv.2.mpr h.2))
      simp only [hv, not_false_eq_true, true_and, hc0, Option.some.injEq, if_true]
      rw [Finset.sum_ite_eq]; simp
    · simp only [hv,false_and,if_false,Finset.sum_const_zero]
  have hScard : S.card = ∑ v, (if v ∈ S then 1 else 0) := by
    rw [Finset.card_eq_sum_ones, sum_S (S := S) (fun _ => 1)]
  have hvert : 2 * U0.ncard + (∑ v, (if v ∈ S ∧ free1 v then 1 else 0)) +
      (∑ v, (if v ∉ S ∧ (free1 v ↔ ¬ free2 v) then 1 else 0)) =
      S.card + ∑ v, ((if ¬ free1 v then 1 else 0) + (if v ∉ S ∧ ¬ free2 v then 1 else 0)) := by
    rw [hU0card, hScard, Finset.mul_sum]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hS : v ∈ S
    · have h2 : ¬ free2 v := fun h => free2_S v h hS
      by_cases h1 : free1 v <;> simp [hS, h1, h2]
    · by_cases h1 : free1 v <;> by_cases h2 : free2 v <;> simp [hS, h1, h2]
  have hsumpc := Finset.sum_le_sum (s := Finset.univ) (fun (c : GU.ConnectedComponent) _ => hpc c)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← hoddsum, htsum,
    husum] at hsumpc
  rw [Fintype.sum_option, hbnone]
  have hbs : ∀ c, (boundary G (↑S) U0 f (some c)).ncard = t c := by
    intro c; rw [hbsome c]; simp only [t, and_assoc]
  simp only [hbs]
  omega

end PartIb

end MaderP2
end
open OMA.S_arxiv_2208_07335
namespace KSeven

variable {V : Type} {G : SimpleGraph V} {v x y : V}
def Good (G : SimpleGraph V) (v : V) (c : V → Fin 7) : Prop :=
  ∀ ⦃a b⦄, a ≠ v → b ≠ v → G.Adj a b → c a ≠ c b

lemma covers (hc : IsCritical8 G) {c : V → Fin 7} (cg : Good G v c)
    (k : Fin 7) : ∃ x, G.Adj v x ∧ c x = k := by
  classical
  by_contra h
  apply hc.1
  refine ⟨SimpleGraph.Coloring.mk (fun u => if u = v then k else c u) ?_⟩
  intro a b hab
  by_cases ha : a = v
  · subst a
    simpa [hab.ne.symm] using (show k ≠ c b from fun e => h ⟨b, hab, e.symm⟩)
  by_cases hb : b = v
  · subst b
    simpa [ha] using (show c a ≠ k from fun e => h ⟨a, hab.symm, e⟩)
  simpa [ha,hb] using cg ha hb hab

-- Adapted from mfmiami, reduction arxiv-2208.07335.R1 (Apache-2.0).
lemma starColor [Fintype V] (hcrit : IsCritical8 G) (v : V) (I : Finset V)
    (hI_sub : ∀ x ∈ I, G.Adj v x)
    (hI_indep : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hI_pos : 1 ≤ I.card) :
    ∃ c : V → Fin 7, Good G v c ∧ ∀ x ∈ I, c x = c v := by
  classical
  have hv_not_I : v ∉ I := fun hv => G.loopless.irrefl v (hI_sub v hv)
  let B : Set V := insert v (I : Set V)
  let W := Option {u : V // u ∉ B}
  let f : W → Set V := fun w =>
    match w with
    | none => B
    | some u => {u.val}
  let H : SimpleGraph W :=
    { Adj := fun a b => a ≠ b ∧ ∃ p ∈ f a, ∃ q ∈ f b, G.Adj p q
      symm := ⟨fun _ _ ⟨hne, p, hp, q, hq, hpq⟩ => ⟨hne.symm, q, hq, p, hp, hpq.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  have hminor : IsMinor H G := by
    refine ⟨f, ?_, ?_, ?_, ?_⟩
    · intro w
      cases w with
      | none => exact ⟨v, Or.inl rfl⟩
      | some u => exact ⟨u.val, rfl⟩
    · intro w
      cases w with
      | none =>
        refine { preconnected := fun a b => ?_, nonempty := ⟨⟨v, Or.inl rfl⟩⟩ }
        have hreach : ∀ x : B, (G.induce B).Reachable ⟨v, Or.inl rfl⟩ x := by
          intro ⟨x, hx⟩
          rcases hx with rfl | hxI
          · exact SimpleGraph.Reachable.refl _
          · exact SimpleGraph.Adj.reachable (hI_sub x hxI)
        exact (hreach a).symm.trans (hreach b)
      | some u =>
        refine { preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_, nonempty := ⟨⟨u.val, rfl⟩⟩ }
        simp only [f, Set.mem_singleton_iff] at ha hb
        subst ha; subst hb
        exact SimpleGraph.Reachable.refl _
    · intro a b hab
      cases a with
      | none =>
        cases b with
        | none => exact absurd rfl hab
        | some u =>
          rw [Set.disjoint_singleton_right]
          exact u.property
      | some u =>
        cases b with
        | none =>
          rw [Set.disjoint_singleton_left]
          exact u.property
        | some u' =>
          rw [Set.disjoint_singleton]
          intro h
          exact hab (congrArg some (Subtype.ext h))
    · intro a b hab
      exact hab.2
  have hnotiso : ¬ Nonempty (H ≃g G) := by
    rintro ⟨e⟩
    have hcard_eq : Fintype.card W = Fintype.card V := Fintype.card_congr e.toEquiv
    have hW_card : Fintype.card W = 1 + Fintype.card {u : V // u ∉ B} := by
      dsimp only [W]
      rw [Fintype.card_option, Nat.add_comm]
    have hB_fin : B.toFinset = insert v I := by
      ext u; simp [B]
    have hB_card : B.toFinset.card = I.card + 1 := by
      rw [hB_fin, Finset.card_insert_of_notMem hv_not_I]
    have hcomp_card : Fintype.card {u : V // u ∉ B} + B.toFinset.card = Fintype.card V := by
      have h1 : Fintype.card {u : V // u ∉ B} = (Finset.univ \ B.toFinset).card := by
        rw [Fintype.card_subtype]
        congr 1
        ext u; simp
      rw [h1, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
    omega
  obtain ⟨c⟩ := hcrit.2 W H hminor hnotiso
  let c' : V → Fin 7 := fun u => if hu : u ∈ B then c none else c (some ⟨u, hu⟩)
  refine ⟨c', ?_, ?_⟩
  · intro a b ha hb hab
    by_cases haB : a ∈ B <;> by_cases hbB : b ∈ B
    · have haI : a ∈ I := by
        rcases haB with rfl | h
        · exact absurd rfl ha
        · exact h
      have hbI : b ∈ I := by
        rcases hbB with rfl | h
        · exact absurd rfl hb
        · exact h
      exact absurd hab (hI_indep a haI b hbI)
    · simp only [c', haB, hbB, dite_true, dite_false]
      have hadjH : H.Adj none (some ⟨b, hbB⟩) :=
        ⟨by simp, a, haB, b, rfl, hab⟩
      exact c.valid hadjH
    · simp only [c', haB, hbB, dite_true, dite_false]
      have hadjH : H.Adj (some ⟨a, haB⟩) none :=
        ⟨by simp, a, rfl, b, hbB, hab⟩
      exact c.valid hadjH
    · simp only [c', haB, hbB, dite_false]
      have hne : (some ⟨a, haB⟩ : W) ≠ some ⟨b, hbB⟩ := by
        intro h
        have := congrArg Subtype.val (Option.some.inj h)
        exact hab.ne this
      have hadjH : H.Adj (some ⟨a, haB⟩) (some ⟨b, hbB⟩) :=
        ⟨hne, a, rfl, b, rfl, hab⟩
      exact c.valid hadjH
  · intro x hx
    have h : x ∈ B := Or.inr hx
    have h' : v ∈ B := Or.inl rfl
    simp [c', h, h']

lemma inject_rest [Fintype V] (hc : IsCritical8 G) (deg : (G.neighborSet v).ncard = 8)
    {c : V → Fin 7} (cg : Good G v c) {p q : V}
    (hp : G.Adj v p) (hq : G.Adj v q) (hne : p ≠ q) (he : c p = c q) :
    Set.InjOn c (G.neighborSet v \ {p}) := by
  classical
  have hs : Set.SurjOn c (G.neighborSet v \ {p}) Set.univ := by
    intro k _
    obtain ⟨t,ht,rfl⟩ := covers hc cg k
    by_cases ht' : t = p
    · subst t
      exact ⟨q, ⟨hq, hne.symm⟩, he.symm⟩
    exact ⟨t, ⟨ht, ht'⟩, rfl⟩
  have hn := Set.ncard_sdiff_singleton_of_mem (show p ∈ G.neighborSet v from hp)
  refine Set.injOn_of_ncard_image_eq ?_ (Set.toFinite _)
  rw [Set.eq_univ_of_forall (fun k => hs (Set.mem_univ k)), hn, deg]
  simp

lemma twoColor [Fintype V] (hc : IsCritical8 G) (deg : (G.neighborSet v).ncard = 8)
    {p q : V} (hp : G.Adj v p) (hq : G.Adj v q) (hne : p ≠ q) (he : ¬ G.Adj p q) :
    ∃ c : V → Fin 7, Good G v c ∧
      ∀ a, G.Adj v a → a ≠ p → a ≠ q →
        ∀ b, G.Adj v b → c b = c a → b = a := by
  classical
  obtain ⟨c, good, eq⟩ := starColor hc v {p,q} (by simp [hp,hq]) (by
    simp [he, show ¬G.Adj q p from fun e => he e.symm]) (by simp [hne])
  have h := (eq p (by simp)).trans (eq q (by simp)).symm
  have hi := inject_rest hc deg good hp hq hne h
  refine ⟨c,good,?_⟩
  intro a ha ap aq b hb hba
  by_cases bp : b = p
  · subst b
    exact (aq (hi ⟨ha, ap⟩ ⟨hq, hne.symm⟩ (hba.symm.trans h))).elim
  exact hi ⟨hb, bp⟩ ⟨ha, ap⟩ hba

def Span (G : SimpleGraph V) (S : Set V) (x : V) : Prop :=
  x ∈ S ∧ ∀ P : V → Prop, P x → (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → P a → P b) →
    ∀ a ∈ S, P a

lemma Span.connected {S : Set V} (h : Span G S x) : (G.induce S).Connected := by
  let u : S := ⟨x,h.1⟩
  have key : ∀ a ∈ S, ∃ ha : a ∈ S, (G.induce S).Reachable u ⟨a,ha⟩ := by
    refine h.2 _ ⟨h.1, SimpleGraph.Reachable.refl _⟩ ?_
    rintro a ha b hb e ⟨_,r⟩
    exact ⟨hb,r.trans (SimpleGraph.Adj.reachable e)⟩
  refine {preconnected := fun a b => ?_, nonempty := ⟨u⟩}
  exact (key a a.property).choose_spec.symm.trans (key b b.property).choose_spec

def Reach (G : SimpleGraph V) (S : Set V) (x : V) : Set V :=
  {y | ∀ P : V → Prop, P x → (∀ a, ∀ b ∈ S, G.Adj a b → P a → P b) → P y}

lemma reach_span {S : Set V} (hx : x ∈ S) :
    Span G (Reach G S x) x ∧ Reach G S x ⊆ S := by
  have hs : x ∈ Reach G S x := fun _ p _ => p
  have sub : Reach G S x ⊆ S := fun _ hy => hy (· ∈ S) hx (fun _ _ h _ _ => h)
  refine ⟨⟨hs, ?_⟩,sub⟩
  intro P px step y hy
  refine (hy (fun t => t ∈ Reach G S x ∧ P t) ⟨hs,px⟩ ?_).2
  rintro a b hb e ⟨ra,pa⟩
  have rb : b ∈ Reach G S x := fun Q qx f => f a b hb e (ra Q qx f)
  exact ⟨rb,step a ra b rb e pa⟩

lemma kempe (hc : IsCritical8 G) {c : V → Fin 7} (good : Good G v c)
    (hx : G.Adj v x) (hy : G.Adj v y) (hxy : x ≠ y)
    (ux : ∀ t, G.Adj v t → c t = c x → t = x)
    (uy : ∀ t, G.Adj v t → c t = c y → t = y) :
    ∃ S : Set V, Span G S x ∧ (∃ a ∈ S, G.Adj a y) ∧
      ∀ a ∈ S, a ≠ v ∧ a ≠ y ∧ (c a = c x ∨ c a = c y) ∧ (G.Adj v a → a = x) := by
  classical
  let A : Set V := {a | a ≠ v ∧ a ≠ y ∧ (c a = c x ∨ c a = c y)}
  let S := Reach G A x
  obtain ⟨sp, sub⟩ := reach_span (G := G) (x := x) (S := A) ⟨hx.ne.symm,hxy,.inl rfl⟩
  have prop : ∀ a ∈ S, a ≠ v ∧ a ≠ y ∧ (c a = c x ∨ c a = c y) ∧ (G.Adj v a → a = x) := by
    intro a ha
    obtain ⟨av,ay,p⟩ := sub ha
    exact ⟨av,ay,p,fun e => p.elim (ux a e) (fun h => (ay (uy a e h)).elim)⟩
  refine ⟨S,sp,?_,prop⟩
  by_contra h
  have outside : ∀ a ∈ S, ∀ b ∉ S, b ≠ v → G.Adj a b → c b ≠ c x ∧ c b ≠ c y := by
    intro a ha b hb bv e
    have by' : b ≠ y := by rintro rfl; exact h ⟨a,ha,e⟩
    have key : ¬ (c b = c x ∨ c b = c y) :=
      fun eq => hb (fun P px f => f a b ⟨bv,by',eq⟩ e (ha P px f))
    exact not_or.mp key
  let f := Equiv.swap (c x) (c y)
  let g := fun a => if a ∈ S then f (c a) else c a
  have cg : Good G v g := by
    intro a b av bv e
    have ne := good av bv e
    dsimp only [g]
    split_ifs with ha hb hb
    · exact f.injective.ne ne
    · obtain ⟨p,q⟩ := outside a ha b hb bv e
      rw [← (show f (c b) = c b from Equiv.swap_apply_of_ne_of_ne p q)]
      exact f.injective.ne ne
    · obtain ⟨p,q⟩ := outside b hb a ha av e.symm
      rw [← (show f (c a) = c a from Equiv.swap_apply_of_ne_of_ne p q)]
      exact f.injective.ne ne
    · exact ne
  obtain ⟨a,ha,e⟩ := covers hc cg (c x)
  by_cases ka : a ∈ S
  · have ax := (prop a ka).2.2.2 ha
    subst a
    have ce : c y = c x := by simpa [g,ka,f] using e
    exact hxy (ux y hy ce).symm
  · have ax := ux a ha (by simpa [g,ka] using e)
    exact ka (ax.symm ▸ sp.1)

def Touch (G : SimpleGraph V) (S T : Set V) : Prop := ∃ x ∈ S, ∃ y ∈ T, G.Adj x y

lemma Touch.symm {S T : Set V} (h : Touch G S T) : Touch G T S := by
  obtain ⟨x,hx,y,hy,e⟩ := h
  exact ⟨y,hy,x,hx,e.symm⟩

def Around (G : SimpleGraph V) (v : V) (e : Fin 8 → V) : Prop :=
  Function.Injective e ∧ ∀ i, G.Adj v (e i)

def Fan (p q : Fin 8) (R : Fin 8 → Fin 8 → Prop) : Prop :=
  (∀ i j, R i j → i ≠ j ∧ i ≠ p ∧ i ≠ q ∧ j ≠ p ∧ j ≠ q) ∧
  ∀ i j k l, R i j → R k l → i ≠ k → i ≠ l ∧ j ≠ k ∧ j ≠ l

lemma sprout [Fintype V] (hc : IsCritical8 G) (deg : (G.neighborSet v).ncard = 8)
    {e : Fin 8 → V} (he : Around G v e) {p q : Fin 8}
    (hp : p ≠ q) (hn : ¬ G.Adj (e p) (e q))
    {R : Fin 8 → Fin 8 → Prop} (f : Fan p q R) :
    ∃ S : Fin 8 → Set V, (∀ i, Span G (S i) (e i)) ∧ (∀ i, v ∉ S i) ∧
      (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧
      ∀ i j, G.Adj (e i) (e j) ∨ R i j ∨ R j i → Touch G (S i) (S j) := by
  classical
  obtain ⟨c,g,u⟩ := twoColor hc deg (he.2 p) (he.2 q) (he.1.ne hp) hn
  have uniq : ∀ i, i ≠ p → i ≠ q → ∀ t, G.Adj v t → c t = c (e i) → t = e i :=
    fun i a b => u _ (he.2 i) (he.1.ne a) (he.1.ne b)
  have paths : ∀ i j, R i j → ∃ S : Set V, Span G S (e i) ∧ (∃ a ∈ S, G.Adj a (e j)) ∧
      ∀ a ∈ S, a ≠ v ∧ a ≠ e j ∧ (c a = c (e i) ∨ c a = c (e j)) ∧
        (G.Adj v a → a = e i) := by
    intro i j r
    obtain ⟨ne,ip,iq,jp,jq⟩ := f.1 i j r
    exact kempe hc g (he.2 i) (he.2 j) (he.1.ne ne) (uniq i ip iq) (uniq j jp jq)
  choose T t using paths
  let S := fun i => {a | a = e i ∨ ∃ j, ∃ h : R i j, a ∈ T i j h}
  have root (i) : e i ∈ S i := Or.inl rfl
  have sub (i j) (r : R i j) : T i j r ⊆ S i := fun _ h => .inr ⟨j,r,h⟩
  have single (i j) (r : R i j) (a) (h : e a ∈ T i j r) : a = i :=
    he.1 ((t i j r).2.2 _ h |>.2.2.2 (he.2 a))
  have edge (i j) (r : R i j) : Touch G (S i) (S j) := by
    obtain ⟨a,ha,h⟩ := (t i j r).2.1
    exact ⟨a,sub i j r ha,_,root j,h⟩
  refine ⟨S,?_,?_,?_,?_⟩
  · intro i
    refine ⟨root i,?_⟩
    rintro P init step a (rfl|⟨j,r,h⟩)
    · exact init
    exact (t i j r).1.2 P init
      (fun x hx y hy => step x (sub i j r hx) y (sub i j r hy)) a h
  · rintro i (h|⟨j,r,h⟩)
    · exact (he.2 i).ne h
    exact ((t i j r).2.2 v h).1 rfl
  · intro i k ne
    rw [Set.disjoint_left]
    rintro a (rfl|⟨j,r,h⟩) (h'|⟨l,s,h'⟩)
    · exact ne (he.1 h')
    · exact ne (single _ _ s _ h')
    · subst a
      exact ne (single _ _ r _ h).symm
    obtain ⟨il,jk,jl⟩ := f.2 i j k l r s ne
    obtain ⟨_,ip,iq,jp,jq⟩ := f.1 i j r
    have h1 := uniq i ip iq
    have h2 := uniq j jp jq
    rcases ((t i j r).2.2 a h).2.2.1 with m|m <;>
      rcases ((t k l s).2.2 a h').2.2.1 with n|n
    · exact ne (he.1 (h1 _ (he.2 k) (n.symm.trans m))).symm
    · exact il (he.1 (h1 _ (he.2 l) (n.symm.trans m))).symm
    · exact jk (he.1 (h2 _ (he.2 k) (n.symm.trans m))).symm
    · exact jl (he.1 (h2 _ (he.2 l) (n.symm.trans m))).symm
  · rintro i j (h|h|h)
    · exact ⟨_,root i,_,root j,h⟩
    · exact edge i j h
    · exact (edge j i h).symm

lemma minor7 {ι : Type} [Fintype ι] (n : Fintype.card ι = 7)
    (S : ι → Set V) (sp : ∀ i, ∃ x, Span G (S i) x)
    (dis : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (touch : ∀ i j, i ≠ j → Touch G (S i) (S j)) :
    IsMinor (⊤ : SimpleGraph (Fin 7)) G := by
  let f := (Fintype.equivFinOfCardEq n).symm
  exact ⟨S ∘ f, fun i => ⟨_, (sp (f i)).choose_spec.1⟩,
    fun i => (sp (f i)).choose_spec.connected,
    fun i j h => dis _ _ (f.injective.ne h),
    fun i j h => touch _ _ (f.injective.ne h.ne)⟩

lemma span_one (G : SimpleGraph V) (v : V) : Span G {v} v := by
  exact ⟨rfl,fun _ px _ _ h => (Set.mem_singleton_iff.mp h).symm ▸ px⟩

lemma cone7 (S : Fin 6 → Set V) (sp : ∀ i, ∃ x, Span G (S i) x)
    (dis : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (touch : ∀ i j, i ≠ j → Touch G (S i) (S j))
    (out : ∀ i, v ∉ S i) (link : ∀ i, ∃ x ∈ S i, G.Adj v x) :
    IsMinor (⊤ : SimpleGraph (Fin 7)) G := by
  let T : Option (Fin 6) → Set V := fun i => i.elim {v} S
  apply minor7 (by simp) T
  · rintro (_|i)
    · exact ⟨v, span_one G v⟩
    · exact sp i
  · rintro (_|i) (_|j) h
    · exact (h rfl).elim
    · exact Set.disjoint_singleton_left.mpr (out j)
    · exact Set.disjoint_singleton_right.mpr (out i)
    · exact dis i j (fun e => h (congrArg some e))
  · have key (i) : Touch G {v} (S i) := ⟨v,rfl,link i⟩
    rintro (_|i) (_|j) h
    · exact (h rfl).elim
    · exact key j
    · exact (key i).symm
    · exact touch i j (fun e => h (congrArg some e))

def Model6 (A : Fin 8 → Fin 8 → Prop) (g : Fin 8 → Fin 6) (z : Fin 6 → Fin 8) : Prop :=
  (∀ i, g (z i) = i) ∧ (∀ j, z (g j) = j ∨ A (z (g j)) j) ∧
  ∀ i j, i ≠ j → ∃ a b, g a = i ∧ g b = j ∧ A a b

lemma local7 [Fintype V] (hc : IsCritical8 G) (deg : (G.neighborSet v).ncard = 8)
    {e : Fin 8 → V} (he : Around G v e) {p q : Fin 8}
    (hp : p ≠ q) (hn : ¬ G.Adj (e p) (e q))
    {R A : Fin 8 → Fin 8 → Prop} (f : Fan p q R) {g z} (model : Model6 A g z)
    (valid : ∀ a b, A a b → G.Adj (e a) (e b) ∨ R a b ∨ R b a) :
    IsMinor (⊤ : SimpleGraph (Fin 7)) G := by
  obtain ⟨S,sp,out,dis,touch⟩ := sprout hc deg he hp hn f
  let T := fun i => {a | ∃ j, g j = i ∧ a ∈ S j}
  have root (i) : e (z i) ∈ T i := ⟨_, model.1 i,(sp _).1⟩
  apply cone7 (v := v) T
  · intro i
    refine ⟨_,root i,?_⟩
    intro P init step
    have lift (j) (h : g j = i) (a) (ha : a ∈ S j) (pa : P a) : ∀ b ∈ S j, P b := by
      have st : ∀ a ∈ S j, ∀ b ∈ S j, G.Adj a b → P a → P b :=
        fun x hx y hy => step x ⟨j,h,hx⟩ y ⟨j,h,hy⟩
      have aux : P (e j) := by
        by_contra hm
        exact ((sp j).2 (fun t => ¬ P t) hm
          (fun x hx y hy r nx py => nx (st y hy x hx r.symm py)) a ha) pa
      exact (sp j).2 _ aux st
    have main := lift (z i) (model.1 i) _ (sp _).1 init
    rintro b ⟨j,h,hb⟩
    have alt := model.2.1 j
    rw [h] at alt
    rcases alt with rfl|alt
    · exact main b hb
    obtain ⟨a,ha,c,hc',ac⟩ := touch _ _ (valid _ _ alt)
    exact lift j h c hc' (step a ⟨_,model.1 i,ha⟩ c ⟨j,h,hc'⟩ ac (main a ha)) b hb
  · intro i j h
    rw [Set.disjoint_left]
    rintro a ⟨r,hr,ar⟩ ⟨s,hs,as'⟩
    exact Set.disjoint_left.mp (dis r s (by rintro rfl; exact h (hr.symm.trans hs))) ar as'
  · intro i j h
    obtain ⟨r,s,hr,hs,rs⟩ := model.2.2 i j h
    obtain ⟨a,ha,b,hb,ab⟩ := touch r s (valid r s rs)
    exact ⟨_,⟨_,hr,ha⟩,_,⟨_,hs,hb⟩,ab⟩
  · rintro i ⟨j,_,h⟩
    exact out j h
  · exact fun i => ⟨_,root i,he.2 _⟩

def Sorted8 (A : Fin 8 → Fin 8 → Prop) : Prop :=
  ∀ i j k, i < j → j < k → (∀ h, h < i → (A h j ↔ A h k)) → A i j → A i k

lemma arrange [Fintype V] (deg : (G.neighborSet v).ncard = 8) :
    ∃ e, Around G v e ∧ Sorted8 (fun i j => G.Adj (e i) (e j)) := by
  classical
  have hn : Fintype.card (G.neighborSet v) = 8 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact deg
  let f := (Fintype.equivFinOfCardEq hn).symm
  let edge (σ : Equiv.Perm (Fin 8)) (i j : Fin 8) := G.Adj (f (σ i)) (f (σ j))
  let score (σ : Equiv.Perm (Fin 8)) : Lex (Fin 8 → Lex (Fin 8 → Bool)) :=
    toLex fun i => toLex fun j => decide (edge σ i j)
  obtain ⟨σ,_,best⟩ := Finset.exists_min_image Finset.univ score Finset.univ_nonempty
  refine ⟨fun i => (f (σ i)).val, ⟨fun _ _ h => σ.injective (f.injective (Subtype.ext h)),
    fun i => (f (σ i)).property⟩, ?_⟩
  change Sorted8 (edge σ)
  intro i j k ij jk prev yes
  by_contra no
  let τ := (Equiv.swap j k).trans σ
  have away (h : Fin 8) (hh : h < j) : τ h = σ h := by
    simp [τ, Equiv.swap_apply_of_ne_of_ne hh.ne (hh.trans jk).ne]
  have sj : τ j = σ k := by simp [τ]
  have sk : τ k = σ j := by simp [τ]
  apply (not_lt.mpr (best τ (Finset.mem_univ _)))
  refine ⟨i,?_,j,?_,?_⟩
  · intro h hi
    apply toLex.injective
    funext b
    change decide (edge τ h b) = decide (edge σ h b)
    have eq := prev h hi
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    dsimp only [edge] at *
    rw [away h (hi.trans ij)]
    by_cases bj : b = j
    · rw [bj,sj]
      simp [eq]
    by_cases bk : b = k
    · rw [bk,sk]
      simp [eq]
    simp [τ,Equiv.swap_apply_of_ne_of_ne bj bk]
  · intro b bj
    change decide (edge τ i b) = decide (edge σ i b)
    simp [edge,away i ij,away b bj]
  · change decide (edge τ i j) < decide (edge σ i j)
    have nn : ¬edge τ i j := by simpa only [edge,away i ij,sj] using no
    simp [nn,yes]

def eightPaths (a b : Fin 8) : Prop := 
    (a = 2 ∧ b = 5) ∨
    (a = 1 ∧ b = 6) ∨
    (a = 4 ∧ b = 7)
def eightEdges (a b : Fin 8) : Prop :=
    (a = 0 ∧ b = 1) ∨
    (a = 0 ∧ b = 2) ∨
    (a = 0 ∧ b = 6) ∨
    (a = 0 ∧ b = 7) ∨
    (a = 1 ∧ b = 2) ∨
    (a = 1 ∧ b = 3) ∨
    (a = 1 ∧ b = 7) ∨
    (a = 2 ∧ b = 3) ∨
    (a = 2 ∧ b = 4) ∨
    (a = 3 ∧ b = 4) ∨
    (a = 3 ∧ b = 5) ∨
    (a = 4 ∧ b = 5) ∨
    (a = 4 ∧ b = 6) ∨
    (a = 5 ∧ b = 6) ∨
    (a = 5 ∧ b = 7) ∨
    (a = 6 ∧ b = 7) ∨
    (a = 2 ∧ b = 5) ∨
    (a = 1 ∧ b = 6) ∨
    (a = 4 ∧ b = 7) ∨
    (a = 1 ∧ b = 0) ∨
    (a = 2 ∧ b = 0) ∨
    (a = 6 ∧ b = 0) ∨
    (a = 7 ∧ b = 0) ∨
    (a = 2 ∧ b = 1) ∨
    (a = 3 ∧ b = 1) ∨
    (a = 7 ∧ b = 1) ∨
    (a = 3 ∧ b = 2) ∨
    (a = 4 ∧ b = 2) ∨
    (a = 4 ∧ b = 3) ∨
    (a = 5 ∧ b = 3) ∨
    (a = 5 ∧ b = 4) ∨
    (a = 6 ∧ b = 4) ∨
    (a = 6 ∧ b = 5) ∨
    (a = 7 ∧ b = 5) ∨
    (a = 7 ∧ b = 6) ∨
    (a = 5 ∧ b = 2) ∨
    (a = 6 ∧ b = 1) ∨
    (a = 7 ∧ b = 4)
set_option synthInstance.maxSize 4096 in
local instance (a b : Fin 8) : Decidable (eightEdges a b) := by unfold eightEdges; infer_instance
local instance (a b : Fin 8) : Decidable (eightPaths a b) := by unfold eightPaths; infer_instance

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 4096 in
lemma eightCert : Fan 0 3 eightPaths ∧
    Model6 eightEdges ![0,1,0,1,2,3,4,5] ![0,1,4,5,6,7] := by
  unfold Fan Model6
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩ <;> decide +kernel

lemma eight [Fintype V] (hc : IsCritical8 G) (deg : (G.neighborSet v).ncard = 8)
    (hn : ¬ IsMinor (⊤ : SimpleGraph (Fin 7)) G)
    {e : Fin 8 → V} (he : Around G v e)
    (non : ¬ G.Adj (e 0) (e 3))
    (h01 : G.Adj (e 0) (e 1))
    (h02 : G.Adj (e 0) (e 2))
    (h06 : G.Adj (e 0) (e 6))
    (h07 : G.Adj (e 0) (e 7))
    (h12 : G.Adj (e 1) (e 2))
    (h13 : G.Adj (e 1) (e 3))
    (h17 : G.Adj (e 1) (e 7))
    (h23 : G.Adj (e 2) (e 3))
    (h24 : G.Adj (e 2) (e 4))
    (h34 : G.Adj (e 3) (e 4))
    (h35 : G.Adj (e 3) (e 5))
    (h45 : G.Adj (e 4) (e 5))
    (h46 : G.Adj (e 4) (e 6))
    (h56 : G.Adj (e 5) (e 6))
    (h57 : G.Adj (e 5) (e 7))
    (h67 : G.Adj (e 6) (e 7))
    : False := by
  apply hn
  apply local7 hc deg he (by decide : (0 : Fin 8) ≠ 3) non eightCert.1 eightCert.2
  intro a b h
  simp only [eightEdges] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl h01
  · exact .inl h02
  · exact .inl h06
  · exact .inl h07
  · exact .inl h12
  · exact .inl h13
  · exact .inl h17
  · exact .inl h23
  · exact .inl h24
  · exact .inl h34
  · exact .inl h35
  · exact .inl h45
  · exact .inl h46
  · exact .inl h56
  · exact .inl h57
  · exact .inl h67
  · exact .inr (.inl (by unfold eightPaths; decide))
  · exact .inr (.inl (by unfold eightPaths; decide))
  · exact .inr (.inl (by unfold eightPaths; decide))
  · exact .inl h01.symm
  · exact .inl h02.symm
  · exact .inl h06.symm
  · exact .inl h07.symm
  · exact .inl h12.symm
  · exact .inl h13.symm
  · exact .inl h17.symm
  · exact .inl h23.symm
  · exact .inl h24.symm
  · exact .inl h34.symm
  · exact .inl h35.symm
  · exact .inl h45.symm
  · exact .inl h46.symm
  · exact .inl h56.symm
  · exact .inl h57.symm
  · exact .inl h67.symm
  · exact .inr (.inr (by unfold eightPaths; decide))
  · exact .inr (.inr (by unfold eightPaths; decide))
  · exact .inr (.inr (by unfold eightPaths; decide))

lemma triple [Fintype V] (hc : IsCritical8 G) (deg : (G.neighborSet v).ncard = 8)
    {e : Fin 8 → V} (he : Around G v e)
    (i j k : Fin 8) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    G.Adj (e i) (e j) ∨ G.Adj (e i) (e k) ∨ G.Adj (e j) (e k) := by
  classical
  by_contra! h
  obtain ⟨a,b,c⟩ := h
  have a' : ¬G.Adj (e j) (e i) := fun s => a s.symm
  have b' : ¬G.Adj (e k) (e i) := fun s => b s.symm
  have c' : ¬G.Adj (e k) (e j) := fun s => c s.symm
  obtain ⟨d,g,m⟩ := starColor hc v {e i,e j,e k} (by simp [he.2])
    (by simp [a,b,c,a',b',c']) (by simp [he.1.ne ij,he.1.ne ik,he.1.ne jk])
  have h1 := m (e i) (by simp)
  have h2 := m (e j) (by simp)
  have h3 := m (e k) (by simp)
  exact he.1.ne jk (inject_rest hc deg g (he.2 i) (he.2 j) (he.1.ne ij)
    (h1.trans h2.symm) ⟨he.2 j, he.1.ne ij.symm⟩ ⟨he.2 k, he.1.ne ik.symm⟩ (h2.trans h3.symm))

lemma Around.reindex {e : Fin 8 → V} (he : Around G v e)
    (p : Fin 8 → Fin 8) (h : ∀ i j, p i = p j → i = j) : Around G v (e ∘ p) :=
  ⟨fun i j eq => h i j (he.1 eq), fun _ => he.2 _⟩

def Four (G : SimpleGraph V) (e : Fin 8 → V) : Prop :=
  G.Adj (e 0) (e 1) ∧ G.Adj (e 0) (e 2) ∧ G.Adj (e 0) (e 3) ∧
  G.Adj (e 1) (e 2) ∧ G.Adj (e 1) (e 3) ∧ G.Adj (e 2) (e 3)
lemma Four.adj {e : Fin 8 → V} (f : Four G e) {a b : Fin 8}
    (ha : a < 4) (hb : b < 4) (ne : a ≠ b) : G.Adj (e a) (e b) := by
  obtain ⟨h01,h02,h03,h12,h13,h23⟩ := f
  have sub : ∀ i : Fin 8, i < 4 → i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases sub a ha with rfl|rfl|rfl|rfl <;>
    rcases sub b hb with rfl|rfl|rfl|rfl <;> first | exact (ne rfl).elim | assumption | apply SimpleGraph.Adj.symm; assumption


/-
The variables are the 28 possible edges in the ordered neighborhood.
The hypotheses exclude independent triples and four-cliques, impose
the consequences of lexicographic minimality, and rule out the exceptional
eight-vertex configuration by the preceding minor construction. The proof
is a case tree on individual edges. Only the hypotheses used by the tree
are included.
-/
set_option maxHeartbeats 5000000 in
lemma ramsey_check (a01 a02 a03 a04 a05 a06 a07 a12 a13 a14 a15 a16 a17 a23 a24 a25 a26 a27 a34 a35 a36 a37 a45 a46 a47 a56 a57 a67 : Prop)
    (t012 : a01 ∨ a02 ∨ a12)
    (t023 : a02 ∨ a03 ∨ a23)
    (t034 : a03 ∨ a04 ∨ a34)
    (t123 : a12 ∨ a13 ∨ a23)
    (t134 : a13 ∨ a14 ∨ a34)
    (t135 : a13 ∨ a15 ∨ a35)
    (t145 : a14 ∨ a15 ∨ a45)
    (t146 : a14 ∨ a16 ∨ a46)
    (t156 : a15 ∨ a16 ∨ a56)
    (t234 : a23 ∨ a24 ∨ a34)
    (t235 : a23 ∨ a25 ∨ a35)
    (t245 : a24 ∨ a25 ∨ a45)
    (t246 : a24 ∨ a26 ∨ a46)
    (t247 : a24 ∨ a27 ∨ a47)
    (t256 : a25 ∨ a26 ∨ a56)
    (t257 : a25 ∨ a27 ∨ a57)
    (t267 : a26 ∨ a27 ∨ a67)
    (t345 : a34 ∨ a35 ∨ a45)
    (t346 : a34 ∨ a36 ∨ a46)
    (t347 : a34 ∨ a37 ∨ a47)
    (t356 : a35 ∨ a36 ∨ a56)
    (t357 : a35 ∨ a37 ∨ a57)
    (t367 : a36 ∨ a37 ∨ a67)
    (t456 : a45 ∨ a46 ∨ a56)
    (t457 : a45 ∨ a47 ∨ a57)
    (t467 : a46 ∨ a47 ∨ a67)
    (t567 : a56 ∨ a57 ∨ a67)
    (c0123 : a01 → a02 → a03 → a12 → a13 → a23 → False)
    (c0124 : a01 → a02 → a04 → a12 → a14 → a24 → False)
    (c0134 : a01 → a03 → a04 → a13 → a14 → a34 → False)
    (c0135 : a01 → a03 → a05 → a13 → a15 → a35 → False)
    (c0145 : a01 → a04 → a05 → a14 → a15 → a45 → False)
    (c0146 : a01 → a04 → a06 → a14 → a16 → a46 → False)
    (c0156 : a01 → a05 → a06 → a15 → a16 → a56 → False)
    (c0234 : a02 → a03 → a04 → a23 → a24 → a34 → False)
    (c0235 : a02 → a03 → a05 → a23 → a25 → a35 → False)
    (c0236 : a02 → a03 → a06 → a23 → a26 → a36 → False)
    (c0237 : a02 → a03 → a07 → a23 → a27 → a37 → False)
    (c0245 : a02 → a04 → a05 → a24 → a25 → a45 → False)
    (c0246 : a02 → a04 → a06 → a24 → a26 → a46 → False)
    (c0256 : a02 → a05 → a06 → a25 → a26 → a56 → False)
    (c0257 : a02 → a05 → a07 → a25 → a27 → a57 → False)
    (c0267 : a02 → a06 → a07 → a26 → a27 → a67 → False)
    (c0345 : a03 → a04 → a05 → a34 → a35 → a45 → False)
    (c0346 : a03 → a04 → a06 → a34 → a36 → a46 → False)
    (c0347 : a03 → a04 → a07 → a34 → a37 → a47 → False)
    (c0356 : a03 → a05 → a06 → a35 → a36 → a56 → False)
    (c0357 : a03 → a05 → a07 → a35 → a37 → a57 → False)
    (c0367 : a03 → a06 → a07 → a36 → a37 → a67 → False)
    (c0456 : a04 → a05 → a06 → a45 → a46 → a56 → False)
    (c0457 : a04 → a05 → a07 → a45 → a47 → a57 → False)
    (c0467 : a04 → a06 → a07 → a46 → a47 → a67 → False)
    (c0567 : a05 → a06 → a07 → a56 → a57 → a67 → False)
    (c1234 : a12 → a13 → a14 → a23 → a24 → a34 → False)
    (c1235 : a12 → a13 → a15 → a23 → a25 → a35 → False)
    (c1236 : a12 → a13 → a16 → a23 → a26 → a36 → False)
    (c1237 : a12 → a13 → a17 → a23 → a27 → a37 → False)
    (c1245 : a12 → a14 → a15 → a24 → a25 → a45 → False)
    (c1246 : a12 → a14 → a16 → a24 → a26 → a46 → False)
    (c1256 : a12 → a15 → a16 → a25 → a26 → a56 → False)
    (c1257 : a12 → a15 → a17 → a25 → a27 → a57 → False)
    (c1267 : a12 → a16 → a17 → a26 → a27 → a67 → False)
    (c1356 : a13 → a15 → a16 → a35 → a36 → a56 → False)
    (c1367 : a13 → a16 → a17 → a36 → a37 → a67 → False)
    (c2345 : a23 → a24 → a25 → a34 → a35 → a45 → False)
    (s01 : a01 → a02)
    (s02 : a02 → a03)
    (s03 : a03 → a04)
    (s04 : a04 → a05)
    (s05 : a05 → a06)
    (s06 : a06 → a07)
    (s12 : (a02 ↔ a03) → a12 → a13)
    (s13 : (a03 ↔ a04) → a13 → a14)
    (s14 : (a04 ↔ a05) → a14 → a15)
    (s15 : (a05 ↔ a06) → a15 → a16)
    (s16 : (a06 ↔ a07) → a16 → a17)
    (s23 : (a03 ↔ a04) → (a13 ↔ a14) → a23 → a24)
    (s24 : (a04 ↔ a05) → (a14 ↔ a15) → a24 → a25)
    (s25 : (a05 ↔ a06) → (a15 ↔ a16) → a25 → a26)
    (s26 : (a06 ↔ a07) → (a16 ↔ a17) → a26 → a27)
    (s34 : (a04 ↔ a05) → (a14 ↔ a15) → (a24 ↔ a25) → a34 → a35)
    (s35 : (a05 ↔ a06) → (a15 ↔ a16) → (a25 ↔ a26) → a35 → a36)
    (s36 : (a06 ↔ a07) → (a16 ↔ a17) → (a26 ↔ a27) → a36 → a37)
    (s45 : (a05 ↔ a06) → (a15 ↔ a16) → (a25 ↔ a26) → (a35 ↔ a36) → a45 → a46)
    (s46 : (a06 ↔ a07) → (a16 ↔ a17) → (a26 ↔ a27) → (a36 ↔ a37) → a46 → a47)
    (h0 : ¬ a03 → a04 → a05 → a07 → a06 → a45 → a34 → a46 → a35 → a25 → a23 → a13 → a12 → a27 → a17 → a16 → a67 → False)
    (h1 : ¬ a03 → a04 → a06 → a07 → a05 → a46 → a34 → a45 → a36 → a16 → a13 → a23 → a12 → a17 → a27 → a25 → a57 → False)
    (h2 : ¬ a02 → a04 → a03 → a05 → a06 → a34 → a24 → a46 → a23 → a37 → a27 → a12 → a17 → a57 → a15 → a16 → a56 → False)
    (h3 : ¬ a02 → a04 → a05 → a06 → a07 → a45 → a24 → a47 → a25 → a35 → a23 → a12 → a13 → a36 → a16 → a17 → a67 → False)
    (h4 : ¬ a02 → a04 → a05 → a07 → a06 → a45 → a24 → a46 → a25 → a35 → a23 → a12 → a13 → a37 → a17 → a16 → a67 → False)
    (h5 : ¬ a01 → a05 → a06 → a04 → a07 → a56 → a15 → a57 → a16 → a36 → a13 → a12 → a23 → a34 → a24 → a27 → a47 → False)
    (h6 : ¬ a02 → a03 → a04 → a05 → a06 → a34 → a23 → a36 → a24 → a47 → a27 → a12 → a17 → a57 → a15 → a16 → a56 → False)
    (h7 : ¬ a01 → a04 → a05 → a03 → a07 → a45 → a14 → a47 → a15 → a56 → a16 → a12 → a26 → a36 → a23 → a27 → a37 → False)
    (h8 : ¬ a02 → a04 → a07 → a06 → a05 → a47 → a24 → a45 → a27 → a17 → a12 → a23 → a13 → a16 → a36 → a35 → a56 → False)
    (h9 : ¬ a01 → a05 → a07 → a04 → a06 → a57 → a15 → a56 → a17 → a27 → a12 → a13 → a23 → a24 → a34 → a36 → a46 → False)
    : False := by
  rcases Classical.em a01 with y01|n01
  ·
    have y02 : a02 := Classical.byContradiction (fun n02 => (n02 (s01 y01)))
    have y03 : a03 := Classical.byContradiction (fun n03 => (n03 (s02 y02)))
    have y04 : a04 := Classical.byContradiction (fun n04 => (n04 (s03 y03)))
    have y05 : a05 := Classical.byContradiction (fun n05 => (n05 (s04 y04)))
    have y06 : a06 := Classical.byContradiction (fun n06 => (n06 (s05 y05)))
    have y07 : a07 := Classical.byContradiction (fun n07 => (n07 (s06 y06)))
    rcases Classical.em a12 with y12|n12
    ·
      have y13 : a13 := Classical.byContradiction (fun n13 => (n13 (s12 (iff_of_true y02 y03) y12)))
      have n23 : ¬ a23 := fun y23 => (c0123 y01 y02 y03 y12 y13 y23)
      have y14 : a14 := Classical.byContradiction (fun n14 => (n14 (s13 (iff_of_true y03 y04) y13)))
      have n24 : ¬ a24 := fun y24 => (c0124 y01 y02 y04 y12 y14 y24)
      have n34 : ¬ a34 := fun y34 => (c0134 y01 y03 y04 y13 y14 y34)
      exact (t234.elim n23 (fun o => o.elim n24 n34))
    ·
      rcases Classical.em a13 with y13|n13
      ·
        have y14 : a14 := Classical.byContradiction (fun n14 => (n14 (s13 (iff_of_true y03 y04) y13)))
        have n34 : ¬ a34 := fun y34 => (c0134 y01 y03 y04 y13 y14 y34)
        have y15 : a15 := Classical.byContradiction (fun n15 => (n15 (s14 (iff_of_true y04 y05) y14)))
        have n35 : ¬ a35 := fun y35 => (c0135 y01 y03 y05 y13 y15 y35)
        have n45 : ¬ a45 := fun y45 => (c0145 y01 y04 y05 y14 y15 y45)
        exact (t345.elim n34 (fun o => o.elim n35 n45))
      ·
        have y23 : a23 := Classical.byContradiction (fun n23 => (t123.elim n12 (fun o => o.elim n13 n23)))
        rcases Classical.em a14 with y14|n14
        ·
          have y15 : a15 := Classical.byContradiction (fun n15 => (n15 (s14 (iff_of_true y04 y05) y14)))
          have n45 : ¬ a45 := fun y45 => (c0145 y01 y04 y05 y14 y15 y45)
          have y16 : a16 := Classical.byContradiction (fun n16 => (n16 (s15 (iff_of_true y05 y06) y15)))
          have n46 : ¬ a46 := fun y46 => (c0146 y01 y04 y06 y14 y16 y46)
          have n56 : ¬ a56 := fun y56 => (c0156 y01 y05 y06 y15 y16 y56)
          exact (t456.elim n45 (fun o => o.elim n46 n56))
        ·
          have y24 : a24 := Classical.byContradiction (fun n24 => (n24 (s23 (iff_of_true y03 y04) (iff_of_false n13 n14) y23)))
          have n34 : ¬ a34 := fun y34 => (c0234 y02 y03 y04 y23 y24 y34)
          exact (t134.elim n13 (fun o => o.elim n14 n34))
  ·
    rcases Classical.em a02 with y02|n02
    ·
      have y03 : a03 := Classical.byContradiction (fun n03 => (n03 (s02 y02)))
      have y04 : a04 := Classical.byContradiction (fun n04 => (n04 (s03 y03)))
      have y05 : a05 := Classical.byContradiction (fun n05 => (n05 (s04 y04)))
      have y06 : a06 := Classical.byContradiction (fun n06 => (n06 (s05 y05)))
      have y07 : a07 := Classical.byContradiction (fun n07 => (n07 (s06 y06)))
      rcases Classical.em a12 with y12|n12
      ·
        have y13 : a13 := Classical.byContradiction (fun n13 => (n13 (s12 (iff_of_true y02 y03) y12)))
        have y14 : a14 := Classical.byContradiction (fun n14 => (n14 (s13 (iff_of_true y03 y04) y13)))
        have y15 : a15 := Classical.byContradiction (fun n15 => (n15 (s14 (iff_of_true y04 y05) y14)))
        have y16 : a16 := Classical.byContradiction (fun n16 => (n16 (s15 (iff_of_true y05 y06) y15)))
        have y17 : a17 := Classical.byContradiction (fun n17 => (n17 (s16 (iff_of_true y06 y07) y16)))
        rcases Classical.em a23 with y23|n23
        ·
          have y24 : a24 := Classical.byContradiction (fun n24 => (n24 (s23 (iff_of_true y03 y04) (iff_of_true y13 y14) y23)))
          have n34 : ¬ a34 := fun y34 => (c0234 y02 y03 y04 y23 y24 y34)
          have y25 : a25 := Classical.byContradiction (fun n25 => (n25 (s24 (iff_of_true y04 y05) (iff_of_true y14 y15) y24)))
          have n35 : ¬ a35 := fun y35 => (c0235 y02 y03 y05 y23 y25 y35)
          have n45 : ¬ a45 := fun y45 => (c0245 y02 y04 y05 y24 y25 y45)
          exact (t345.elim n34 (fun o => o.elim n35 n45))
        ·
          rcases Classical.em a24 with y24|n24
          ·
            have y25 : a25 := Classical.byContradiction (fun n25 => (n25 (s24 (iff_of_true y04 y05) (iff_of_true y14 y15) y24)))
            have n45 : ¬ a45 := fun y45 => (c0245 y02 y04 y05 y24 y25 y45)
            have y26 : a26 := Classical.byContradiction (fun n26 => (n26 (s25 (iff_of_true y05 y06) (iff_of_true y15 y16) y25)))
            have n46 : ¬ a46 := fun y46 => (c0246 y02 y04 y06 y24 y26 y46)
            have n56 : ¬ a56 := fun y56 => (c0256 y02 y05 y06 y25 y26 y56)
            exact (t456.elim n45 (fun o => o.elim n46 n56))
          ·
            have y34 : a34 := Classical.byContradiction (fun n34 => (t234.elim n23 (fun o => o.elim n24 n34)))
            rcases Classical.em a25 with y25|n25
            ·
              have y26 : a26 := Classical.byContradiction (fun n26 => (n26 (s25 (iff_of_true y05 y06) (iff_of_true y15 y16) y25)))
              have n56 : ¬ a56 := fun y56 => (c0256 y02 y05 y06 y25 y26 y56)
              have y27 : a27 := Classical.byContradiction (fun n27 => (n27 (s26 (iff_of_true y06 y07) (iff_of_true y16 y17) y26)))
              have n57 : ¬ a57 := fun y57 => (c0257 y02 y05 y07 y25 y27 y57)
              have n67 : ¬ a67 := fun y67 => (c0267 y02 y06 y07 y26 y27 y67)
              exact (t567.elim n56 (fun o => o.elim n57 n67))
            ·
              have y35 : a35 := Classical.byContradiction (fun n35 => (n35 (s34 (iff_of_true y04 y05) (iff_of_true y14 y15) (iff_of_false n24 n25) y34)))
              have n45 : ¬ a45 := fun y45 => (c0345 y03 y04 y05 y34 y35 y45)
              exact (t245.elim n24 (fun o => o.elim n25 n45))
      ·
        rcases Classical.em a13 with y13|n13
        ·
          have y14 : a14 := Classical.byContradiction (fun n14 => (n14 (s13 (iff_of_true y03 y04) y13)))
          have y15 : a15 := Classical.byContradiction (fun n15 => (n15 (s14 (iff_of_true y04 y05) y14)))
          have y16 : a16 := Classical.byContradiction (fun n16 => (n16 (s15 (iff_of_true y05 y06) y15)))
          have y17 : a17 := Classical.byContradiction (fun n17 => (n17 (s16 (iff_of_true y06 y07) y16)))
          rcases Classical.em a23 with y23|n23
          ·
            have y24 : a24 := Classical.byContradiction (fun n24 => (n24 (s23 (iff_of_true y03 y04) (iff_of_true y13 y14) y23)))
            have n34 : ¬ a34 := fun y34 => (c0234 y02 y03 y04 y23 y24 y34)
            have y25 : a25 := Classical.byContradiction (fun n25 => (n25 (s24 (iff_of_true y04 y05) (iff_of_true y14 y15) y24)))
            have n35 : ¬ a35 := fun y35 => (c0235 y02 y03 y05 y23 y25 y35)
            have n45 : ¬ a45 := fun y45 => (c0245 y02 y04 y05 y24 y25 y45)
            exact (t345.elim n34 (fun o => o.elim n35 n45))
          ·
            rcases Classical.em a24 with y24|n24
            ·
              have y25 : a25 := Classical.byContradiction (fun n25 => (n25 (s24 (iff_of_true y04 y05) (iff_of_true y14 y15) y24)))
              have n45 : ¬ a45 := fun y45 => (c0245 y02 y04 y05 y24 y25 y45)
              have y26 : a26 := Classical.byContradiction (fun n26 => (n26 (s25 (iff_of_true y05 y06) (iff_of_true y15 y16) y25)))
              have n46 : ¬ a46 := fun y46 => (c0246 y02 y04 y06 y24 y26 y46)
              have n56 : ¬ a56 := fun y56 => (c0256 y02 y05 y06 y25 y26 y56)
              exact (t456.elim n45 (fun o => o.elim n46 n56))
            ·
              have y34 : a34 := Classical.byContradiction (fun n34 => (t234.elim n23 (fun o => o.elim n24 n34)))
              rcases Classical.em a25 with y25|n25
              ·
                have y26 : a26 := Classical.byContradiction (fun n26 => (n26 (s25 (iff_of_true y05 y06) (iff_of_true y15 y16) y25)))
                have n56 : ¬ a56 := fun y56 => (c0256 y02 y05 y06 y25 y26 y56)
                have y27 : a27 := Classical.byContradiction (fun n27 => (n27 (s26 (iff_of_true y06 y07) (iff_of_true y16 y17) y26)))
                have n57 : ¬ a57 := fun y57 => (c0257 y02 y05 y07 y25 y27 y57)
                have n67 : ¬ a67 := fun y67 => (c0267 y02 y06 y07 y26 y27 y67)
                exact (t567.elim n56 (fun o => o.elim n57 n67))
              ·
                have y35 : a35 := Classical.byContradiction (fun n35 => (n35 (s34 (iff_of_true y04 y05) (iff_of_true y14 y15) (iff_of_false n24 n25) y34)))
                have n45 : ¬ a45 := fun y45 => (c0345 y03 y04 y05 y34 y35 y45)
                exact (t245.elim n24 (fun o => o.elim n25 n45))
        ·
          have y23 : a23 := Classical.byContradiction (fun n23 => (t123.elim n12 (fun o => o.elim n13 n23)))
          rcases Classical.em a14 with y14|n14
          ·
            have y15 : a15 := Classical.byContradiction (fun n15 => (n15 (s14 (iff_of_true y04 y05) y14)))
            have y16 : a16 := Classical.byContradiction (fun n16 => (n16 (s15 (iff_of_true y05 y06) y15)))
            have y17 : a17 := Classical.byContradiction (fun n17 => (n17 (s16 (iff_of_true y06 y07) y16)))
            rcases Classical.em a24 with y24|n24
            ·
              have n34 : ¬ a34 := fun y34 => (c0234 y02 y03 y04 y23 y24 y34)
              have y25 : a25 := Classical.byContradiction (fun n25 => (n25 (s24 (iff_of_true y04 y05) (iff_of_true y14 y15) y24)))
              have n35 : ¬ a35 := fun y35 => (c0235 y02 y03 y05 y23 y25 y35)
              have n45 : ¬ a45 := fun y45 => (c0245 y02 y04 y05 y24 y25 y45)
              exact (t345.elim n34 (fun o => o.elim n35 n45))
            ·
              rcases Classical.em a25 with y25|n25
              ·
                have n35 : ¬ a35 := fun y35 => (c0235 y02 y03 y05 y23 y25 y35)
                have y26 : a26 := Classical.byContradiction (fun n26 => (n26 (s25 (iff_of_true y05 y06) (iff_of_true y15 y16) y25)))
                have n36 : ¬ a36 := fun y36 => (c0236 y02 y03 y06 y23 y26 y36)
                have n56 : ¬ a56 := fun y56 => (c0256 y02 y05 y06 y25 y26 y56)
                exact (t356.elim n35 (fun o => o.elim n36 n56))
              ·
                have y45 : a45 := Classical.byContradiction (fun n45 => (t245.elim n24 (fun o => o.elim n25 n45)))
                rcases Classical.em a26 with y26|n26
                ·
                  have n36 : ¬ a36 := fun y36 => (c0236 y02 y03 y06 y23 y26 y36)
                  have y27 : a27 := Classical.byContradiction (fun n27 => (n27 (s26 (iff_of_true y06 y07) (iff_of_true y16 y17) y26)))
                  have n37 : ¬ a37 := fun y37 => (c0237 y02 y03 y07 y23 y27 y37)
                  have n67 : ¬ a67 := fun y67 => (c0267 y02 y06 y07 y26 y27 y67)
                  exact (t367.elim n36 (fun o => o.elim n37 n67))
                ·
                  have y46 : a46 := Classical.byContradiction (fun n46 => (t246.elim n24 (fun o => o.elim n26 n46)))
                  have n56 : ¬ a56 := fun y56 => (c0456 y04 y05 y06 y45 y46 y56)
                  exact (t256.elim n25 (fun o => o.elim n26 n56))
          ·
            have y24 : a24 := Classical.byContradiction (fun n24 => (n24 (s23 (iff_of_true y03 y04) (iff_of_false n13 n14) y23)))
            have n34 : ¬ a34 := fun y34 => (c0234 y02 y03 y04 y23 y24 y34)
            exact (t134.elim n13 (fun o => o.elim n14 n34))
    ·
      have y12 : a12 := Classical.byContradiction (fun n12 => (t012.elim n01 (fun o => o.elim n02 n12)))
      rcases Classical.em a03 with y03|n03
      ·
        have y04 : a04 := Classical.byContradiction (fun n04 => (n04 (s03 y03)))
        have y05 : a05 := Classical.byContradiction (fun n05 => (n05 (s04 y04)))
        have y06 : a06 := Classical.byContradiction (fun n06 => (n06 (s05 y05)))
        have y07 : a07 := Classical.byContradiction (fun n07 => (n07 (s06 y06)))
        rcases Classical.em a13 with y13|n13
        ·
          have y14 : a14 := Classical.byContradiction (fun n14 => (n14 (s13 (iff_of_true y03 y04) y13)))
          have y15 : a15 := Classical.byContradiction (fun n15 => (n15 (s14 (iff_of_true y04 y05) y14)))
          have y16 : a16 := Classical.byContradiction (fun n16 => (n16 (s15 (iff_of_true y05 y06) y15)))
          have y17 : a17 := Classical.byContradiction (fun n17 => (n17 (s16 (iff_of_true y06 y07) y16)))
          rcases Classical.em a23 with y23|n23
          ·
            have y24 : a24 := Classical.byContradiction (fun n24 => (n24 (s23 (iff_of_true y03 y04) (iff_of_true y13 y14) y23)))
            have n34 : ¬ a34 := fun y34 => (c1234 y12 y13 y14 y23 y24 y34)
            have y25 : a25 := Classical.byContradiction (fun n25 => (n25 (s24 (iff_of_true y04 y05) (iff_of_true y14 y15) y24)))
            have n35 : ¬ a35 := fun y35 => (c1235 y12 y13 y15 y23 y25 y35)
            have n45 : ¬ a45 := fun y45 => (c1245 y12 y14 y15 y24 y25 y45)
            exact (t345.elim n34 (fun o => o.elim n35 n45))
          ·
            rcases Classical.em a24 with y24|n24
            ·
              have y25 : a25 := Classical.byContradiction (fun n25 => (n25 (s24 (iff_of_true y04 y05) (iff_of_true y14 y15) y24)))
              have n45 : ¬ a45 := fun y45 => (c1245 y12 y14 y15 y24 y25 y45)
              have y26 : a26 := Classical.byContradiction (fun n26 => (n26 (s25 (iff_of_true y05 y06) (iff_of_true y15 y16) y25)))
              have n46 : ¬ a46 := fun y46 => (c1246 y12 y14 y16 y24 y26 y46)
              have n56 : ¬ a56 := fun y56 => (c1256 y12 y15 y16 y25 y26 y56)
              exact (t456.elim n45 (fun o => o.elim n46 n56))
            ·
              have y34 : a34 := Classical.byContradiction (fun n34 => (t234.elim n23 (fun o => o.elim n24 n34)))
              rcases Classical.em a25 with y25|n25
              ·
                have y26 : a26 := Classical.byContradiction (fun n26 => (n26 (s25 (iff_of_true y05 y06) (iff_of_true y15 y16) y25)))
                have n56 : ¬ a56 := fun y56 => (c1256 y12 y15 y16 y25 y26 y56)
                have y27 : a27 := Classical.byContradiction (fun n27 => (n27 (s26 (iff_of_true y06 y07) (iff_of_true y16 y17) y26)))
                have n57 : ¬ a57 := fun y57 => (c1257 y12 y15 y17 y25 y27 y57)
                have n67 : ¬ a67 := fun y67 => (c1267 y12 y16 y17 y26 y27 y67)
                exact (t567.elim n56 (fun o => o.elim n57 n67))
              ·
                have y35 : a35 := Classical.byContradiction (fun n35 => (n35 (s34 (iff_of_true y04 y05) (iff_of_true y14 y15) (iff_of_false n24 n25) y34)))
                have n45 : ¬ a45 := fun y45 => (c0345 y03 y04 y05 y34 y35 y45)
                exact (t245.elim n24 (fun o => o.elim n25 n45))
        ·
          rcases Classical.em a14 with y14|n14
          ·
            have y15 : a15 := Classical.byContradiction (fun n15 => (n15 (s14 (iff_of_true y04 y05) y14)))
            have y16 : a16 := Classical.byContradiction (fun n16 => (n16 (s15 (iff_of_true y05 y06) y15)))
            have y17 : a17 := Classical.byContradiction (fun n17 => (n17 (s16 (iff_of_true y06 y07) y16)))
            rcases Classical.em a23 with y23|n23
            ·
              rcases Classical.em a24 with y24|n24
              ·
                have y25 : a25 := Classical.byContradiction (fun n25 => (n25 (s24 (iff_of_true y04 y05) (iff_of_true y14 y15) y24)))
                have n45 : ¬ a45 := fun y45 => (c1245 y12 y14 y15 y24 y25 y45)
                have y26 : a26 := Classical.byContradiction (fun n26 => (n26 (s25 (iff_of_true y05 y06) (iff_of_true y15 y16) y25)))
                have n46 : ¬ a46 := fun y46 => (c1246 y12 y14 y16 y24 y26 y46)
                have n56 : ¬ a56 := fun y56 => (c1256 y12 y15 y16 y25 y26 y56)
                exact (t456.elim n45 (fun o => o.elim n46 n56))
              ·
                rcases Classical.em a25 with y25|n25
                ·
                  have y26 : a26 := Classical.byContradiction (fun n26 => (n26 (s25 (iff_of_true y05 y06) (iff_of_true y15 y16) y25)))
                  have n56 : ¬ a56 := fun y56 => (c1256 y12 y15 y16 y25 y26 y56)
                  have y27 : a27 := Classical.byContradiction (fun n27 => (n27 (s26 (iff_of_true y06 y07) (iff_of_true y16 y17) y26)))
                  have n57 : ¬ a57 := fun y57 => (c1257 y12 y15 y17 y25 y27 y57)
                  have n67 : ¬ a67 := fun y67 => (c1267 y12 y16 y17 y26 y27 y67)
                  exact (t567.elim n56 (fun o => o.elim n57 n67))
                ·
                  have y45 : a45 := Classical.byContradiction (fun n45 => (t245.elim n24 (fun o => o.elim n25 n45)))
                  rcases Classical.em a26 with y26|n26
                  ·
                    have y27 : a27 := Classical.byContradiction (fun n27 => (n27 (s26 (iff_of_true y06 y07) (iff_of_true y16 y17) y26)))
                    have n67 : ¬ a67 := fun y67 => (c1267 y12 y16 y17 y26 y27 y67)
                    rcases Classical.em a34 with y34|n34
                    ·
                      have n35 : ¬ a35 := fun y35 => (c0345 y03 y04 y05 y34 y35 y45)
                      exact (n35 (s34 (iff_of_true y04 y05) (iff_of_true y14 y15) (iff_of_false n24 n25) y34))
                    ·
                      rcases Classical.em a35 with y35|n35
                      ·
                        rcases Classical.em a36 with y36|n36
                        ·
                          have n56 : ¬ a56 := fun y56 => (c0356 y03 y05 y06 y35 y36 y56)
                          have y37 : a37 := Classical.byContradiction (fun n37 => (n37 (s36 (iff_of_true y06 y07) (iff_of_true y16 y17) (iff_of_true y26 y27) y36)))
                          have n57 : ¬ a57 := fun y57 => (c0357 y03 y05 y07 y35 y37 y57)
                          exact (t567.elim n56 (fun o => o.elim n57 n67))
                        ·
                          have y46 : a46 := Classical.byContradiction (fun n46 => (t346.elim n34 (fun o => o.elim n36 n46)))
                          have n56 : ¬ a56 := fun y56 => (c0456 y04 y05 y06 y45 y46 y56)
                          have y37 : a37 := Classical.byContradiction (fun n37 => (t367.elim n36 (fun o => o.elim n37 n67)))
                          have n57 : ¬ a57 := fun y57 => (c0357 y03 y05 y07 y35 y37 y57)
                          exact (t567.elim n56 (fun o => o.elim n57 n67))
                      ·
                        rcases Classical.em a36 with y36|n36
                        ·
                          have y37 : a37 := Classical.byContradiction (fun n37 => (n37 (s36 (iff_of_true y06 y07) (iff_of_true y16 y17) (iff_of_true y26 y27) y36)))
                          rcases Classical.em a46 with y46|n46
                          ·
                            have n56 : ¬ a56 := fun y56 => (c0456 y04 y05 y06 y45 y46 y56)
                            have y47 : a47 := Classical.byContradiction (fun n47 => (n47 (s46 (iff_of_true y06 y07) (iff_of_true y16 y17) (iff_of_true y26 y27) (iff_of_true y36 y37) y46)))
                            have n57 : ¬ a57 := fun y57 => (c0457 y04 y05 y07 y45 y47 y57)
                            exact (t567.elim n56 (fun o => o.elim n57 n67))
                          ·
                            have y47 : a47 := Classical.byContradiction (fun n47 => (t467.elim n46 (fun o => o.elim n47 n67)))
                            have n57 : ¬ a57 := fun y57 => (c0457 y04 y05 y07 y45 y47 y57)
                            have n56 : ¬ a56 := fun y56 => (h7 n01 y04 y05 y03 y07 y45 y14 y47 y15 y56 y16 y12 y26 y36 y23 y27 y37)
                            exact (t567.elim n56 (fun o => o.elim n57 n67))
                        ·
                          have y46 : a46 := Classical.byContradiction (fun n46 => (t346.elim n34 (fun o => o.elim n36 n46)))
                          have n56 : ¬ a56 := fun y56 => (c0456 y04 y05 y06 y45 y46 y56)
                          exact (t356.elim n35 (fun o => o.elim n36 n56))
                  ·
                    have y46 : a46 := Classical.byContradiction (fun n46 => (t246.elim n24 (fun o => o.elim n26 n46)))
                    have n56 : ¬ a56 := fun y56 => (c0456 y04 y05 y06 y45 y46 y56)
                    exact (t256.elim n25 (fun o => o.elim n26 n56))
            ·
              rcases Classical.em a24 with y24|n24
              ·
                have y25 : a25 := Classical.byContradiction (fun n25 => (n25 (s24 (iff_of_true y04 y05) (iff_of_true y14 y15) y24)))
                have n45 : ¬ a45 := fun y45 => (c1245 y12 y14 y15 y24 y25 y45)
                have y26 : a26 := Classical.byContradiction (fun n26 => (n26 (s25 (iff_of_true y05 y06) (iff_of_true y15 y16) y25)))
                have n46 : ¬ a46 := fun y46 => (c1246 y12 y14 y16 y24 y26 y46)
                have n56 : ¬ a56 := fun y56 => (c1256 y12 y15 y16 y25 y26 y56)
                exact (t456.elim n45 (fun o => o.elim n46 n56))
              ·
                have y34 : a34 := Classical.byContradiction (fun n34 => (t234.elim n23 (fun o => o.elim n24 n34)))
                rcases Classical.em a25 with y25|n25
                ·
                  have y26 : a26 := Classical.byContradiction (fun n26 => (n26 (s25 (iff_of_true y05 y06) (iff_of_true y15 y16) y25)))
                  have n56 : ¬ a56 := fun y56 => (c1256 y12 y15 y16 y25 y26 y56)
                  have y27 : a27 := Classical.byContradiction (fun n27 => (n27 (s26 (iff_of_true y06 y07) (iff_of_true y16 y17) y26)))
                  have n57 : ¬ a57 := fun y57 => (c1257 y12 y15 y17 y25 y27 y57)
                  have n67 : ¬ a67 := fun y67 => (c1267 y12 y16 y17 y26 y27 y67)
                  exact (t567.elim n56 (fun o => o.elim n57 n67))
                ·
                  have y35 : a35 := Classical.byContradiction (fun n35 => (n35 (s34 (iff_of_true y04 y05) (iff_of_true y14 y15) (iff_of_false n24 n25) y34)))
                  have n45 : ¬ a45 := fun y45 => (c0345 y03 y04 y05 y34 y35 y45)
                  exact (t245.elim n24 (fun o => o.elim n25 n45))
          ·
            have y34 : a34 := Classical.byContradiction (fun n34 => (t134.elim n13 (fun o => o.elim n14 n34)))
            rcases Classical.em a15 with y15|n15
            ·
              have y16 : a16 := Classical.byContradiction (fun n16 => (n16 (s15 (iff_of_true y05 y06) y15)))
              have y17 : a17 := Classical.byContradiction (fun n17 => (n17 (s16 (iff_of_true y06 y07) y16)))
              rcases Classical.em a23 with y23|n23
              ·
                have y24 : a24 := Classical.byContradiction (fun n24 => (n24 (s23 (iff_of_true y03 y04) (iff_of_false n13 n14) y23)))
                rcases Classical.em a25 with y25|n25
                ·
                  have y26 : a26 := Classical.byContradiction (fun n26 => (n26 (s25 (iff_of_true y05 y06) (iff_of_true y15 y16) y25)))
                  have n56 : ¬ a56 := fun y56 => (c1256 y12 y15 y16 y25 y26 y56)
                  have y27 : a27 := Classical.byContradiction (fun n27 => (n27 (s26 (iff_of_true y06 y07) (iff_of_true y16 y17) y26)))
                  have n57 : ¬ a57 := fun y57 => (c1257 y12 y15 y17 y25 y27 y57)
                  have n67 : ¬ a67 := fun y67 => (c1267 y12 y16 y17 y26 y27 y67)
                  exact (t567.elim n56 (fun o => o.elim n57 n67))
                ·
                  rcases Classical.em a26 with y26|n26
                  ·
                    have y27 : a27 := Classical.byContradiction (fun n27 => (n27 (s26 (iff_of_true y06 y07) (iff_of_true y16 y17) y26)))
                    have n67 : ¬ a67 := fun y67 => (c1267 y12 y16 y17 y26 y27 y67)
                    rcases Classical.em a35 with y35|n35
                    ·
                      have n45 : ¬ a45 := fun y45 => (c0345 y03 y04 y05 y34 y35 y45)
                      rcases Classical.em a36 with y36|n36
                      ·
                        have n46 : ¬ a46 := fun y46 => (c0346 y03 y04 y06 y34 y36 y46)
                        have n56 : ¬ a56 := fun y56 => (c0356 y03 y05 y06 y35 y36 y56)
                        exact (t456.elim n45 (fun o => o.elim n46 n56))
                      ·
                        have y37 : a37 := Classical.byContradiction (fun n37 => (t367.elim n36 (fun o => o.elim n37 n67)))
                        have n47 : ¬ a47 := fun y47 => (c0347 y03 y04 y07 y34 y37 y47)
                        have n57 : ¬ a57 := fun y57 => (c0357 y03 y05 y07 y35 y37 y57)
                        exact (t457.elim n45 (fun o => o.elim n47 n57))
                    ·
                      rcases Classical.em a36 with y36|n36
                      ·
                        have n46 : ¬ a46 := fun y46 => (c0346 y03 y04 y06 y34 y36 y46)
                        have y37 : a37 := Classical.byContradiction (fun n37 => (n37 (s36 (iff_of_true y06 y07) (iff_of_true y16 y17) (iff_of_true y26 y27) y36)))
                        have n47 : ¬ a47 := fun y47 => (c0347 y03 y04 y07 y34 y37 y47)
                        exact (t467.elim n46 (fun o => o.elim n47 n67))
                      ·
                        have y56 : a56 := Classical.byContradiction (fun n56 => (t356.elim n35 (fun o => o.elim n36 n56)))
                        have y37 : a37 := Classical.byContradiction (fun n37 => (t367.elim n36 (fun o => o.elim n37 n67)))
                        have n47 : ¬ a47 := fun y47 => (c0347 y03 y04 y07 y34 y37 y47)
                        have y46 : a46 := Classical.byContradiction (fun n46 => (t467.elim n46 (fun o => o.elim n47 n67)))
                        have n45 : ¬ a45 := fun y45 => (c0456 y04 y05 y06 y45 y46 y56)
                        have n57 : ¬ a57 := fun y57 => (h2 n02 y04 y03 y05 y06 y34 y24 y46 y23 y37 y27 y12 y17 y57 y15 y16 y56)
                        exact (t457.elim n45 (fun o => o.elim n47 n57))
                  ·
                    have y56 : a56 := Classical.byContradiction (fun n56 => (t256.elim n25 (fun o => o.elim n26 n56)))
                    rcases Classical.em a27 with y27|n27
                    ·
                      rcases Classical.em a35 with y35|n35
                      ·
                        have n45 : ¬ a45 := fun y45 => (c0345 y03 y04 y05 y34 y35 y45)
                        have n36 : ¬ a36 := fun y36 => (c0356 y03 y05 y06 y35 y36 y56)
                        exact (n36 (s35 (iff_of_true y05 y06) (iff_of_true y15 y16) (iff_of_false n25 n26) y35))
                      ·
                        rcases Classical.em a36 with y36|n36
                        ·
                          have n46 : ¬ a46 := fun y46 => (c0346 y03 y04 y06 y34 y36 y46)
                          rcases Classical.em a37 with y37|n37
                          ·
                            have n47 : ¬ a47 := fun y47 => (c0347 y03 y04 y07 y34 y37 y47)
                            have n67 : ¬ a67 := fun y67 => (c0367 y03 y06 y07 y36 y37 y67)
                            exact (t467.elim n46 (fun o => o.elim n47 n67))
                          ·
                            have y57 : a57 := Classical.byContradiction (fun n57 => (t357.elim n35 (fun o => o.elim n37 n57)))
                            have n67 : ¬ a67 := fun y67 => (c0567 y05 y06 y07 y56 y57 y67)
                            have n47 : ¬ a47 := fun y47 => (h6 n02 y03 y04 y05 y06 y34 y23 y36 y24 y47 y27 y12 y17 y57 y15 y16 y56)
                            exact (t467.elim n46 (fun o => o.elim n47 n67))
                        ·
                          rcases Classical.em a37 with y37|n37
                          ·
                            have n47 : ¬ a47 := fun y47 => (c0347 y03 y04 y07 y34 y37 y47)
                            rcases Classical.em a45 with y45|n45
                            ·
                              have n46 : ¬ a46 := fun y46 => (c0456 y04 y05 y06 y45 y46 y56)
                              exact (n46 (s45 (iff_of_true y05 y06) (iff_of_true y15 y16) (iff_of_false n25 n26) (iff_of_false n35 n36) y45))
                            ·
                              have y57 : a57 := Classical.byContradiction (fun n57 => (t457.elim n45 (fun o => o.elim n47 n57)))
                              have n67 : ¬ a67 := fun y67 => (c0567 y05 y06 y07 y56 y57 y67)
                              have n46 : ¬ a46 := fun y46 => (h2 n02 y04 y03 y05 y06 y34 y24 y46 y23 y37 y27 y12 y17 y57 y15 y16 y56)
                              exact (t467.elim n46 (fun o => o.elim n47 n67))
                          ·
                            have y57 : a57 := Classical.byContradiction (fun n57 => (t357.elim n35 (fun o => o.elim n37 n57)))
                            have n67 : ¬ a67 := fun y67 => (c0567 y05 y06 y07 y56 y57 y67)
                            exact (t367.elim n36 (fun o => o.elim n37 n67))
                    ·
                      have y57 : a57 := Classical.byContradiction (fun n57 => (t257.elim n25 (fun o => o.elim n27 n57)))
                      have n67 : ¬ a67 := fun y67 => (c0567 y05 y06 y07 y56 y57 y67)
                      exact (t267.elim n26 (fun o => o.elim n27 n67))
              ·
                rcases Classical.em a24 with y24|n24
                ·
                  rcases Classical.em a25 with y25|n25
                  ·
                    have y26 : a26 := Classical.byContradiction (fun n26 => (n26 (s25 (iff_of_true y05 y06) (iff_of_true y15 y16) y25)))
                    have n56 : ¬ a56 := fun y56 => (c1256 y12 y15 y16 y25 y26 y56)
                    have y27 : a27 := Classical.byContradiction (fun n27 => (n27 (s26 (iff_of_true y06 y07) (iff_of_true y16 y17) y26)))
                    have n57 : ¬ a57 := fun y57 => (c1257 y12 y15 y17 y25 y27 y57)
                    have n67 : ¬ a67 := fun y67 => (c1267 y12 y16 y17 y26 y27 y67)
                    exact (t567.elim n56 (fun o => o.elim n57 n67))
                  ·
                    have y35 : a35 := Classical.byContradiction (fun n35 => (t235.elim n23 (fun o => o.elim n25 n35)))
                    have n45 : ¬ a45 := fun y45 => (c0345 y03 y04 y05 y34 y35 y45)
                    rcases Classical.em a26 with y26|n26
                    ·
                      have y27 : a27 := Classical.byContradiction (fun n27 => (n27 (s26 (iff_of_true y06 y07) (iff_of_true y16 y17) y26)))
                      have n67 : ¬ a67 := fun y67 => (c1267 y12 y16 y17 y26 y27 y67)
                      rcases Classical.em a36 with y36|n36
                      ·
                        have n46 : ¬ a46 := fun y46 => (c0346 y03 y04 y06 y34 y36 y46)
                        have n56 : ¬ a56 := fun y56 => (c0356 y03 y05 y06 y35 y36 y56)
                        exact (t456.elim n45 (fun o => o.elim n46 n56))
                      ·
                        have y37 : a37 := Classical.byContradiction (fun n37 => (t367.elim n36 (fun o => o.elim n37 n67)))
                        have n47 : ¬ a47 := fun y47 => (c0347 y03 y04 y07 y34 y37 y47)
                        have n57 : ¬ a57 := fun y57 => (c0357 y03 y05 y07 y35 y37 y57)
                        exact (t457.elim n45 (fun o => o.elim n47 n57))
                    ·
                      have y36 : a36 := Classical.byContradiction (fun n36 => (n36 (s35 (iff_of_true y05 y06) (iff_of_true y15 y16) (iff_of_false n25 n26) y35)))
                      have n46 : ¬ a46 := fun y46 => (c0346 y03 y04 y06 y34 y36 y46)
                      have n56 : ¬ a56 := fun y56 => (c0356 y03 y05 y06 y35 y36 y56)
                      exact (t256.elim n25 (fun o => o.elim n26 n56))
                ·
                  rcases Classical.em a25 with y25|n25
                  ·
                    have y26 : a26 := Classical.byContradiction (fun n26 => (n26 (s25 (iff_of_true y05 y06) (iff_of_true y15 y16) y25)))
                    have n56 : ¬ a56 := fun y56 => (c1256 y12 y15 y16 y25 y26 y56)
                    have y27 : a27 := Classical.byContradiction (fun n27 => (n27 (s26 (iff_of_true y06 y07) (iff_of_true y16 y17) y26)))
                    have n57 : ¬ a57 := fun y57 => (c1257 y12 y15 y17 y25 y27 y57)
                    have n67 : ¬ a67 := fun y67 => (c1267 y12 y16 y17 y26 y27 y67)
                    exact (t567.elim n56 (fun o => o.elim n57 n67))
                  ·
                    have y35 : a35 := Classical.byContradiction (fun n35 => (t235.elim n23 (fun o => o.elim n25 n35)))
                    have n45 : ¬ a45 := fun y45 => (c0345 y03 y04 y05 y34 y35 y45)
                    exact (t245.elim n24 (fun o => o.elim n25 n45))
            ·
              have y35 : a35 := Classical.byContradiction (fun n35 => (t135.elim n13 (fun o => o.elim n15 n35)))
              have n45 : ¬ a45 := fun y45 => (c0345 y03 y04 y05 y34 y35 y45)
              exact (t145.elim n14 (fun o => o.elim n15 n45))
      ·
        have y13 : a13 := Classical.byContradiction (fun n13 => (n13 (s12 (iff_of_false n02 n03) y12)))
        have y23 : a23 := Classical.byContradiction (fun n23 => (t023.elim n02 (fun o => o.elim n03 n23)))
        rcases Classical.em a04 with y04|n04
        ·
          have y05 : a05 := Classical.byContradiction (fun n05 => (n05 (s04 y04)))
          have y06 : a06 := Classical.byContradiction (fun n06 => (n06 (s05 y05)))
          have y07 : a07 := Classical.byContradiction (fun n07 => (n07 (s06 y06)))
          rcases Classical.em a14 with y14|n14
          ·
            have y15 : a15 := Classical.byContradiction (fun n15 => (n15 (s14 (iff_of_true y04 y05) y14)))
            have y16 : a16 := Classical.byContradiction (fun n16 => (n16 (s15 (iff_of_true y05 y06) y15)))
            have y17 : a17 := Classical.byContradiction (fun n17 => (n17 (s16 (iff_of_true y06 y07) y16)))
            rcases Classical.em a24 with y24|n24
            ·
              have n34 : ¬ a34 := fun y34 => (c1234 y12 y13 y14 y23 y24 y34)
              have y25 : a25 := Classical.byContradiction (fun n25 => (n25 (s24 (iff_of_true y04 y05) (iff_of_true y14 y15) y24)))
              have n35 : ¬ a35 := fun y35 => (c1235 y12 y13 y15 y23 y25 y35)
              have n45 : ¬ a45 := fun y45 => (c1245 y12 y14 y15 y24 y25 y45)
              exact (t345.elim n34 (fun o => o.elim n35 n45))
            ·
              rcases Classical.em a25 with y25|n25
              ·
                have n35 : ¬ a35 := fun y35 => (c1235 y12 y13 y15 y23 y25 y35)
                have y26 : a26 := Classical.byContradiction (fun n26 => (n26 (s25 (iff_of_true y05 y06) (iff_of_true y15 y16) y25)))
                have n36 : ¬ a36 := fun y36 => (c1236 y12 y13 y16 y23 y26 y36)
                have n56 : ¬ a56 := fun y56 => (c1256 y12 y15 y16 y25 y26 y56)
                exact (t356.elim n35 (fun o => o.elim n36 n56))
              ·
                have y45 : a45 := Classical.byContradiction (fun n45 => (t245.elim n24 (fun o => o.elim n25 n45)))
                rcases Classical.em a26 with y26|n26
                ·
                  have n36 : ¬ a36 := fun y36 => (c1236 y12 y13 y16 y23 y26 y36)
                  have y27 : a27 := Classical.byContradiction (fun n27 => (n27 (s26 (iff_of_true y06 y07) (iff_of_true y16 y17) y26)))
                  have n37 : ¬ a37 := fun y37 => (c1237 y12 y13 y17 y23 y27 y37)
                  have n67 : ¬ a67 := fun y67 => (c1267 y12 y16 y17 y26 y27 y67)
                  exact (t367.elim n36 (fun o => o.elim n37 n67))
                ·
                  have y46 : a46 := Classical.byContradiction (fun n46 => (t246.elim n24 (fun o => o.elim n26 n46)))
                  have n56 : ¬ a56 := fun y56 => (c0456 y04 y05 y06 y45 y46 y56)
                  exact (t256.elim n25 (fun o => o.elim n26 n56))
          ·
            rcases Classical.em a15 with y15|n15
            ·
              have y16 : a16 := Classical.byContradiction (fun n16 => (n16 (s15 (iff_of_true y05 y06) y15)))
              have y17 : a17 := Classical.byContradiction (fun n17 => (n17 (s16 (iff_of_true y06 y07) y16)))
              rcases Classical.em a24 with y24|n24
              ·
                rcases Classical.em a25 with y25|n25
                ·
                  have n35 : ¬ a35 := fun y35 => (c1235 y12 y13 y15 y23 y25 y35)
                  have y26 : a26 := Classical.byContradiction (fun n26 => (n26 (s25 (iff_of_true y05 y06) (iff_of_true y15 y16) y25)))
                  have n36 : ¬ a36 := fun y36 => (c1236 y12 y13 y16 y23 y26 y36)
                  have n56 : ¬ a56 := fun y56 => (c1256 y12 y15 y16 y25 y26 y56)
                  exact (t356.elim n35 (fun o => o.elim n36 n56))
                ·
                  rcases Classical.em a26 with y26|n26
                  ·
                    have n36 : ¬ a36 := fun y36 => (c1236 y12 y13 y16 y23 y26 y36)
                    have y27 : a27 := Classical.byContradiction (fun n27 => (n27 (s26 (iff_of_true y06 y07) (iff_of_true y16 y17) y26)))
                    have n37 : ¬ a37 := fun y37 => (c1237 y12 y13 y17 y23 y27 y37)
                    have n67 : ¬ a67 := fun y67 => (c1267 y12 y16 y17 y26 y27 y67)
                    exact (t367.elim n36 (fun o => o.elim n37 n67))
                  ·
                    have y56 : a56 := Classical.byContradiction (fun n56 => (t256.elim n25 (fun o => o.elim n26 n56)))
                    rcases Classical.em a27 with y27|n27
                    ·
                      have n37 : ¬ a37 := fun y37 => (c1237 y12 y13 y17 y23 y27 y37)
                      rcases Classical.em a34 with y34|n34
                      ·
                        rcases Classical.em a35 with y35|n35
                        ·
                          have n36 : ¬ a36 := fun y36 => (c1356 y13 y15 y16 y35 y36 y56)
                          exact (n36 (s35 (iff_of_true y05 y06) (iff_of_true y15 y16) (iff_of_false n25 n26) y35))
                        ·
                          have y57 : a57 := Classical.byContradiction (fun n57 => (t357.elim n35 (fun o => o.elim n37 n57)))
                          have n67 : ¬ a67 := fun y67 => (c0567 y05 y06 y07 y56 y57 y67)
                          have y36 : a36 := Classical.byContradiction (fun n36 => (t367.elim n36 (fun o => o.elim n37 n67)))
                          have n47 : ¬ a47 := fun y47 => (h5 n01 y05 y06 y04 y07 y56 y15 y57 y16 y36 y13 y12 y23 y34 y24 y27 y47)
                          have n46 : ¬ a46 := fun y46 => (h9 n01 y05 y07 y04 y06 y57 y15 y56 y17 y27 y12 y13 y23 y24 y34 y36 y46)
                          exact (t467.elim n46 (fun o => o.elim n47 n67))
                      ·
                        have y47 : a47 := Classical.byContradiction (fun n47 => (t347.elim n34 (fun o => o.elim n37 n47)))
                        rcases Classical.em a35 with y35|n35
                        ·
                          have n36 : ¬ a36 := fun y36 => (c1356 y13 y15 y16 y35 y36 y56)
                          exact (n36 (s35 (iff_of_true y05 y06) (iff_of_true y15 y16) (iff_of_false n25 n26) y35))
                        ·
                          have y45 : a45 := Classical.byContradiction (fun n45 => (t345.elim n34 (fun o => o.elim n35 n45)))
                          have n46 : ¬ a46 := fun y46 => (c0456 y04 y05 y06 y45 y46 y56)
                          have n57 : ¬ a57 := fun y57 => (c0457 y04 y05 y07 y45 y47 y57)
                          exact (t357.elim n35 (fun o => o.elim n37 n57))
                    ·
                      have y57 : a57 := Classical.byContradiction (fun n57 => (t257.elim n25 (fun o => o.elim n27 n57)))
                      have n67 : ¬ a67 := fun y67 => (c0567 y05 y06 y07 y56 y57 y67)
                      exact (t267.elim n26 (fun o => o.elim n27 n67))
              ·
                rcases Classical.em a25 with y25|n25
                ·
                  have n35 : ¬ a35 := fun y35 => (c1235 y12 y13 y15 y23 y25 y35)
                  have y26 : a26 := Classical.byContradiction (fun n26 => (n26 (s25 (iff_of_true y05 y06) (iff_of_true y15 y16) y25)))
                  have n36 : ¬ a36 := fun y36 => (c1236 y12 y13 y16 y23 y26 y36)
                  have n56 : ¬ a56 := fun y56 => (c1256 y12 y15 y16 y25 y26 y56)
                  exact (t356.elim n35 (fun o => o.elim n36 n56))
                ·
                  have y45 : a45 := Classical.byContradiction (fun n45 => (t245.elim n24 (fun o => o.elim n25 n45)))
                  rcases Classical.em a26 with y26|n26
                  ·
                    have n36 : ¬ a36 := fun y36 => (c1236 y12 y13 y16 y23 y26 y36)
                    have y27 : a27 := Classical.byContradiction (fun n27 => (n27 (s26 (iff_of_true y06 y07) (iff_of_true y16 y17) y26)))
                    have n37 : ¬ a37 := fun y37 => (c1237 y12 y13 y17 y23 y27 y37)
                    have n67 : ¬ a67 := fun y67 => (c1267 y12 y16 y17 y26 y27 y67)
                    exact (t367.elim n36 (fun o => o.elim n37 n67))
                  ·
                    have y46 : a46 := Classical.byContradiction (fun n46 => (t246.elim n24 (fun o => o.elim n26 n46)))
                    have n56 : ¬ a56 := fun y56 => (c0456 y04 y05 y06 y45 y46 y56)
                    exact (t256.elim n25 (fun o => o.elim n26 n56))
            ·
              have y45 : a45 := Classical.byContradiction (fun n45 => (t145.elim n14 (fun o => o.elim n15 n45)))
              rcases Classical.em a16 with y16|n16
              ·
                have y17 : a17 := Classical.byContradiction (fun n17 => (n17 (s16 (iff_of_true y06 y07) y16)))
                rcases Classical.em a24 with y24|n24
                ·
                  have y25 : a25 := Classical.byContradiction (fun n25 => (n25 (s24 (iff_of_true y04 y05) (iff_of_false n14 n15) y24)))
                  rcases Classical.em a26 with y26|n26
                  ·
                    have n36 : ¬ a36 := fun y36 => (c1236 y12 y13 y16 y23 y26 y36)
                    have y27 : a27 := Classical.byContradiction (fun n27 => (n27 (s26 (iff_of_true y06 y07) (iff_of_true y16 y17) y26)))
                    have n37 : ¬ a37 := fun y37 => (c1237 y12 y13 y17 y23 y27 y37)
                    have n67 : ¬ a67 := fun y67 => (c1267 y12 y16 y17 y26 y27 y67)
                    exact (t367.elim n36 (fun o => o.elim n37 n67))
                  ·
                    rcases Classical.em a27 with y27|n27
                    ·
                      have n37 : ¬ a37 := fun y37 => (c1237 y12 y13 y17 y23 y27 y37)
                      rcases Classical.em a34 with y34|n34
                      ·
                        have n35 : ¬ a35 := fun y35 => (c2345 y23 y24 y25 y34 y35 y45)
                        exact (n35 (s34 (iff_of_true y04 y05) (iff_of_false n14 n15) (iff_of_true y24 y25) y34))
                      ·
                        have y47 : a47 := Classical.byContradiction (fun n47 => (t347.elim n34 (fun o => o.elim n37 n47)))
                        have n57 : ¬ a57 := fun y57 => (c0457 y04 y05 y07 y45 y47 y57)
                        have y35 : a35 := Classical.byContradiction (fun n35 => (t357.elim n35 (fun o => o.elim n37 n57)))
                        rcases Classical.em a36 with y36|n36
                        ·
                          have n67 : ¬ a67 := fun y67 => (h3 n02 y04 y05 y06 y07 y45 y24 y47 y25 y35 y23 y12 y13 y36 y16 y17 y67)
                          have n56 : ¬ a56 := fun y56 => (h8 n02 y04 y07 y06 y05 y47 y24 y45 y27 y17 y12 y23 y13 y16 y36 y35 y56)
                          exact (t567.elim n56 (fun o => o.elim n57 n67))
                        ·
                          have y46 : a46 := Classical.byContradiction (fun n46 => (t346.elim n34 (fun o => o.elim n36 n46)))
                          have n56 : ¬ a56 := fun y56 => (c0456 y04 y05 y06 y45 y46 y56)
                          have n67 : ¬ a67 := fun y67 => (c0467 y04 y06 y07 y46 y47 y67)
                          exact (t367.elim n36 (fun o => o.elim n37 n67))
                    ·
                      have y67 : a67 := Classical.byContradiction (fun n67 => (t267.elim n26 (fun o => o.elim n27 n67)))
                      rcases Classical.em a34 with y34|n34
                      ·
                        have n35 : ¬ a35 := fun y35 => (c2345 y23 y24 y25 y34 y35 y45)
                        exact (n35 (s34 (iff_of_true y04 y05) (iff_of_false n14 n15) (iff_of_true y24 y25) y34))
                      ·
                        rcases Classical.em a35 with y35|n35
                        ·
                          rcases Classical.em a36 with y36|n36
                          ·
                            have n37 : ¬ a37 := fun y37 => (c1367 y13 y16 y17 y36 y37 y67)
                            exact (n37 (s36 (iff_of_true y06 y07) (iff_of_true y16 y17) (iff_of_false n26 n27) y36))
                          ·
                            have y46 : a46 := Classical.byContradiction (fun n46 => (t346.elim n34 (fun o => o.elim n36 n46)))
                            have n56 : ¬ a56 := fun y56 => (c0456 y04 y05 y06 y45 y46 y56)
                            have n47 : ¬ a47 := fun y47 => (c0467 y04 y06 y07 y46 y47 y67)
                            have n37 : ¬ a37 := fun y37 => (h4 n02 y04 y05 y07 y06 y45 y24 y46 y25 y35 y23 y12 y13 y37 y17 y16 y67)
                            exact (n47 (s46 (iff_of_true y06 y07) (iff_of_true y16 y17) (iff_of_false n26 n27) (iff_of_false n36 n37) y46))
                        ·
                          rcases Classical.em a36 with y36|n36
                          ·
                            have n37 : ¬ a37 := fun y37 => (c1367 y13 y16 y17 y36 y37 y67)
                            exact (n37 (s36 (iff_of_true y06 y07) (iff_of_true y16 y17) (iff_of_false n26 n27) y36))
                          ·
                            have y46 : a46 := Classical.byContradiction (fun n46 => (t346.elim n34 (fun o => o.elim n36 n46)))
                            have n56 : ¬ a56 := fun y56 => (c0456 y04 y05 y06 y45 y46 y56)
                            exact (t356.elim n35 (fun o => o.elim n36 n56))
                ·
                  rcases Classical.em a25 with y25|n25
                  ·
                    rcases Classical.em a26 with y26|n26
                    ·
                      have n36 : ¬ a36 := fun y36 => (c1236 y12 y13 y16 y23 y26 y36)
                      have y27 : a27 := Classical.byContradiction (fun n27 => (n27 (s26 (iff_of_true y06 y07) (iff_of_true y16 y17) y26)))
                      have n37 : ¬ a37 := fun y37 => (c1237 y12 y13 y17 y23 y27 y37)
                      have n67 : ¬ a67 := fun y67 => (c1267 y12 y16 y17 y26 y27 y67)
                      exact (t367.elim n36 (fun o => o.elim n37 n67))
                    ·
                      have y46 : a46 := Classical.byContradiction (fun n46 => (t246.elim n24 (fun o => o.elim n26 n46)))
                      have n56 : ¬ a56 := fun y56 => (c0456 y04 y05 y06 y45 y46 y56)
                      rcases Classical.em a27 with y27|n27
                      ·
                        have n37 : ¬ a37 := fun y37 => (c1237 y12 y13 y17 y23 y27 y37)
                        rcases Classical.em a34 with y34|n34
                        ·
                          rcases Classical.em a35 with y35|n35
                          ·
                            have n67 : ¬ a67 := fun y67 => (h0 n03 y04 y05 y07 y06 y45 y34 y46 y35 y25 y23 y13 y12 y27 y17 y16 y67)
                            have y36 : a36 := Classical.byContradiction (fun n36 => (t367.elim n36 (fun o => o.elim n37 n67)))
                            have n57 : ¬ a57 := fun y57 => (h1 n03 y04 y06 y07 y05 y46 y34 y45 y36 y16 y13 y23 y12 y17 y27 y25 y57)
                            exact (t567.elim n56 (fun o => o.elim n57 n67))
                          ·
                            have y36 : a36 := Classical.byContradiction (fun n36 => (t356.elim n35 (fun o => o.elim n36 n56)))
                            have n57 : ¬ a57 := fun y57 => (h1 n03 y04 y06 y07 y05 y46 y34 y45 y36 y16 y13 y23 y12 y17 y27 y25 y57)
                            exact (t357.elim n35 (fun o => o.elim n37 n57))
                        ·
                          have y47 : a47 := Classical.byContradiction (fun n47 => (t347.elim n34 (fun o => o.elim n37 n47)))
                          have n57 : ¬ a57 := fun y57 => (c0457 y04 y05 y07 y45 y47 y57)
                          have n67 : ¬ a67 := fun y67 => (c0467 y04 y06 y07 y46 y47 y67)
                          exact (t567.elim n56 (fun o => o.elim n57 n67))
                      ·
                        have y47 : a47 := Classical.byContradiction (fun n47 => (t247.elim n24 (fun o => o.elim n27 n47)))
                        have n57 : ¬ a57 := fun y57 => (c0457 y04 y05 y07 y45 y47 y57)
                        have n67 : ¬ a67 := fun y67 => (c0467 y04 y06 y07 y46 y47 y67)
                        exact (t267.elim n26 (fun o => o.elim n27 n67))
                  ·
                    rcases Classical.em a26 with y26|n26
                    ·
                      have n36 : ¬ a36 := fun y36 => (c1236 y12 y13 y16 y23 y26 y36)
                      have y27 : a27 := Classical.byContradiction (fun n27 => (n27 (s26 (iff_of_true y06 y07) (iff_of_true y16 y17) y26)))
                      have n37 : ¬ a37 := fun y37 => (c1237 y12 y13 y17 y23 y27 y37)
                      have n67 : ¬ a67 := fun y67 => (c1267 y12 y16 y17 y26 y27 y67)
                      exact (t367.elim n36 (fun o => o.elim n37 n67))
                    ·
                      have y46 : a46 := Classical.byContradiction (fun n46 => (t246.elim n24 (fun o => o.elim n26 n46)))
                      have n56 : ¬ a56 := fun y56 => (c0456 y04 y05 y06 y45 y46 y56)
                      exact (t256.elim n25 (fun o => o.elim n26 n56))
              ·
                have y46 : a46 := Classical.byContradiction (fun n46 => (t146.elim n14 (fun o => o.elim n16 n46)))
                have n56 : ¬ a56 := fun y56 => (c0456 y04 y05 y06 y45 y46 y56)
                exact (t156.elim n15 (fun o => o.elim n16 n56))
        ·
          have y14 : a14 := Classical.byContradiction (fun n14 => (n14 (s13 (iff_of_false n03 n04) y13)))
          have y24 : a24 := Classical.byContradiction (fun n24 => (n24 (s23 (iff_of_false n03 n04) (iff_of_true y13 y14) y23)))
          have n34 : ¬ a34 := fun y34 => (c1234 y12 y13 y14 y23 y24 y34)
          exact (t034.elim n03 (fun o => o.elim n04 n34))

set_option maxHeartbeats 5000000 in
lemma four_exists [Fintype V] (hc : IsCritical8 G) (deg : (G.neighborSet v).ncard = 8)
    (hn : ¬ IsMinor (⊤ : SimpleGraph (Fin 7)) G) : ∃ e, Around G v e ∧ Four G e := by
  classical
  obtain ⟨e,he,hs⟩ := arrange deg
  by_contra bad
  apply ramsey_check
    (G.Adj (e 0) (e 1)) (G.Adj (e 0) (e 2)) (G.Adj (e 0) (e 3)) (G.Adj (e 0) (e 4)) (G.Adj (e 0) (e 5)) (G.Adj (e 0) (e 6)) (G.Adj (e 0) (e 7))
    (G.Adj (e 1) (e 2)) (G.Adj (e 1) (e 3)) (G.Adj (e 1) (e 4)) (G.Adj (e 1) (e 5)) (G.Adj (e 1) (e 6)) (G.Adj (e 1) (e 7))
    (G.Adj (e 2) (e 3)) (G.Adj (e 2) (e 4)) (G.Adj (e 2) (e 5)) (G.Adj (e 2) (e 6)) (G.Adj (e 2) (e 7))
    (G.Adj (e 3) (e 4)) (G.Adj (e 3) (e 5)) (G.Adj (e 3) (e 6)) (G.Adj (e 3) (e 7))
    (G.Adj (e 4) (e 5)) (G.Adj (e 4) (e 6)) (G.Adj (e 4) (e 7))
    (G.Adj (e 5) (e 6)) (G.Adj (e 5) (e 7))
    (G.Adj (e 6) (e 7))
  · exact triple hc deg he 0 1 2 (by decide) (by decide) (by decide)
  · exact triple hc deg he 0 2 3 (by decide) (by decide) (by decide)
  · exact triple hc deg he 0 3 4 (by decide) (by decide) (by decide)
  · exact triple hc deg he 1 2 3 (by decide) (by decide) (by decide)
  · exact triple hc deg he 1 3 4 (by decide) (by decide) (by decide)
  · exact triple hc deg he 1 3 5 (by decide) (by decide) (by decide)
  · exact triple hc deg he 1 4 5 (by decide) (by decide) (by decide)
  · exact triple hc deg he 1 4 6 (by decide) (by decide) (by decide)
  · exact triple hc deg he 1 5 6 (by decide) (by decide) (by decide)
  · exact triple hc deg he 2 3 4 (by decide) (by decide) (by decide)
  · exact triple hc deg he 2 3 5 (by decide) (by decide) (by decide)
  · exact triple hc deg he 2 4 5 (by decide) (by decide) (by decide)
  · exact triple hc deg he 2 4 6 (by decide) (by decide) (by decide)
  · exact triple hc deg he 2 4 7 (by decide) (by decide) (by decide)
  · exact triple hc deg he 2 5 6 (by decide) (by decide) (by decide)
  · exact triple hc deg he 2 5 7 (by decide) (by decide) (by decide)
  · exact triple hc deg he 2 6 7 (by decide) (by decide) (by decide)
  · exact triple hc deg he 3 4 5 (by decide) (by decide) (by decide)
  · exact triple hc deg he 3 4 6 (by decide) (by decide) (by decide)
  · exact triple hc deg he 3 4 7 (by decide) (by decide) (by decide)
  · exact triple hc deg he 3 5 6 (by decide) (by decide) (by decide)
  · exact triple hc deg he 3 5 7 (by decide) (by decide) (by decide)
  · exact triple hc deg he 3 6 7 (by decide) (by decide) (by decide)
  · exact triple hc deg he 4 5 6 (by decide) (by decide) (by decide)
  · exact triple hc deg he 4 5 7 (by decide) (by decide) (by decide)
  · exact triple hc deg he 4 6 7 (by decide) (by decide) (by decide)
  · exact triple hc deg he 5 6 7 (by decide) (by decide) (by decide)
  · exact fun q w a s d f => bad ⟨_, (he.reindex ![0,1,2,3,4,5,6,7] (by decide)), q,w,a,s,d,f⟩
  · exact fun q w a s d f => bad ⟨_, (he.reindex ![0,1,2,4,3,5,6,7] (by decide)), q,w,a,s,d,f⟩
  · exact fun q w a s d f => bad ⟨_, (he.reindex ![0,1,3,4,2,5,6,7] (by decide)), q,w,a,s,d,f⟩
  · exact fun q w a s d f => bad ⟨_, (he.reindex ![0,1,3,5,2,4,6,7] (by decide)), q,w,a,s,d,f⟩
  · exact fun q w a s d f => bad ⟨_, (he.reindex ![0,1,4,5,2,3,6,7] (by decide)), q,w,a,s,d,f⟩
  · exact fun q w a s d f => bad ⟨_, (he.reindex ![0,1,4,6,2,3,5,7] (by decide)), q,w,a,s,d,f⟩
  · exact fun q w a s d f => bad ⟨_, (he.reindex ![0,1,5,6,2,3,4,7] (by decide)), q,w,a,s,d,f⟩
  · exact fun q w a s d f => bad ⟨_, (he.reindex ![0,2,3,4,1,5,6,7] (by decide)), q,w,a,s,d,f⟩
  · exact fun q w a s d f => bad ⟨_, (he.reindex ![0,2,3,5,1,4,6,7] (by decide)), q,w,a,s,d,f⟩
  · exact fun q w a s d f => bad ⟨_, (he.reindex ![0,2,3,6,1,4,5,7] (by decide)), q,w,a,s,d,f⟩
  · exact fun q w a s d f => bad ⟨_, (he.reindex ![0,2,3,7,1,4,5,6] (by decide)), q,w,a,s,d,f⟩
  · exact fun q w a s d f => bad ⟨_, (he.reindex ![0,2,4,5,1,3,6,7] (by decide)), q,w,a,s,d,f⟩
  · exact fun q w a s d f => bad ⟨_, (he.reindex ![0,2,4,6,1,3,5,7] (by decide)), q,w,a,s,d,f⟩
  · exact fun q w a s d f => bad ⟨_, (he.reindex ![0,2,5,6,1,3,4,7] (by decide)), q,w,a,s,d,f⟩
  · exact fun q w a s d f => bad ⟨_, (he.reindex ![0,2,5,7,1,3,4,6] (by decide)), q,w,a,s,d,f⟩
  · exact fun q w a s d f => bad ⟨_, (he.reindex ![0,2,6,7,1,3,4,5] (by decide)), q,w,a,s,d,f⟩
  · exact fun q w a s d f => bad ⟨_, (he.reindex ![0,3,4,5,1,2,6,7] (by decide)), q,w,a,s,d,f⟩
  · exact fun q w a s d f => bad ⟨_, (he.reindex ![0,3,4,6,1,2,5,7] (by decide)), q,w,a,s,d,f⟩
  · exact fun q w a s d f => bad ⟨_, (he.reindex ![0,3,4,7,1,2,5,6] (by decide)), q,w,a,s,d,f⟩
  · exact fun q w a s d f => bad ⟨_, (he.reindex ![0,3,5,6,1,2,4,7] (by decide)), q,w,a,s,d,f⟩
  · exact fun q w a s d f => bad ⟨_, (he.reindex ![0,3,5,7,1,2,4,6] (by decide)), q,w,a,s,d,f⟩
  · exact fun q w a s d f => bad ⟨_, (he.reindex ![0,3,6,7,1,2,4,5] (by decide)), q,w,a,s,d,f⟩
  · exact fun q w a s d f => bad ⟨_, (he.reindex ![0,4,5,6,1,2,3,7] (by decide)), q,w,a,s,d,f⟩
  · exact fun q w a s d f => bad ⟨_, (he.reindex ![0,4,5,7,1,2,3,6] (by decide)), q,w,a,s,d,f⟩
  · exact fun q w a s d f => bad ⟨_, (he.reindex ![0,4,6,7,1,2,3,5] (by decide)), q,w,a,s,d,f⟩
  · exact fun q w a s d f => bad ⟨_, (he.reindex ![0,5,6,7,1,2,3,4] (by decide)), q,w,a,s,d,f⟩
  · exact fun q w a s d f => bad ⟨_, (he.reindex ![1,2,3,4,0,5,6,7] (by decide)), q,w,a,s,d,f⟩
  · exact fun q w a s d f => bad ⟨_, (he.reindex ![1,2,3,5,0,4,6,7] (by decide)), q,w,a,s,d,f⟩
  · exact fun q w a s d f => bad ⟨_, (he.reindex ![1,2,3,6,0,4,5,7] (by decide)), q,w,a,s,d,f⟩
  · exact fun q w a s d f => bad ⟨_, (he.reindex ![1,2,3,7,0,4,5,6] (by decide)), q,w,a,s,d,f⟩
  · exact fun q w a s d f => bad ⟨_, (he.reindex ![1,2,4,5,0,3,6,7] (by decide)), q,w,a,s,d,f⟩
  · exact fun q w a s d f => bad ⟨_, (he.reindex ![1,2,4,6,0,3,5,7] (by decide)), q,w,a,s,d,f⟩
  · exact fun q w a s d f => bad ⟨_, (he.reindex ![1,2,5,6,0,3,4,7] (by decide)), q,w,a,s,d,f⟩
  · exact fun q w a s d f => bad ⟨_, (he.reindex ![1,2,5,7,0,3,4,6] (by decide)), q,w,a,s,d,f⟩
  · exact fun q w a s d f => bad ⟨_, (he.reindex ![1,2,6,7,0,3,4,5] (by decide)), q,w,a,s,d,f⟩
  · exact fun q w a s d f => bad ⟨_, (he.reindex ![1,3,5,6,0,2,4,7] (by decide)), q,w,a,s,d,f⟩
  · exact fun q w a s d f => bad ⟨_, (he.reindex ![1,3,6,7,0,2,4,5] (by decide)), q,w,a,s,d,f⟩
  · exact fun q w a s d f => bad ⟨_, (he.reindex ![2,3,4,5,0,1,6,7] (by decide)), q,w,a,s,d,f⟩
  · apply hs 0 1 2 (by decide) (by decide)
    intro t ht
    fin_cases t <;> first | exact absurd ht (by decide)
  · apply hs 0 2 3 (by decide) (by decide)
    intro t ht
    fin_cases t <;> first | exact absurd ht (by decide)
  · apply hs 0 3 4 (by decide) (by decide)
    intro t ht
    fin_cases t <;> first | exact absurd ht (by decide)
  · apply hs 0 4 5 (by decide) (by decide)
    intro t ht
    fin_cases t <;> first | exact absurd ht (by decide)
  · apply hs 0 5 6 (by decide) (by decide)
    intro t ht
    fin_cases t <;> first | exact absurd ht (by decide)
  · apply hs 0 6 7 (by decide) (by decide)
    intro t ht
    fin_cases t <;> first | exact absurd ht (by decide)
  · intro u0
    apply hs 1 2 3 (by decide) (by decide)
    intro t ht
    fin_cases t <;> first | exact absurd ht (by decide) | assumption
  · intro u0
    apply hs 1 3 4 (by decide) (by decide)
    intro t ht
    fin_cases t <;> first | exact absurd ht (by decide) | assumption
  · intro u0
    apply hs 1 4 5 (by decide) (by decide)
    intro t ht
    fin_cases t <;> first | exact absurd ht (by decide) | assumption
  · intro u0
    apply hs 1 5 6 (by decide) (by decide)
    intro t ht
    fin_cases t <;> first | exact absurd ht (by decide) | assumption
  · intro u0
    apply hs 1 6 7 (by decide) (by decide)
    intro t ht
    fin_cases t <;> first | exact absurd ht (by decide) | assumption
  · intro u0 u1
    apply hs 2 3 4 (by decide) (by decide)
    intro t ht
    fin_cases t <;> first | exact absurd ht (by decide) | assumption
  · intro u0 u1
    apply hs 2 4 5 (by decide) (by decide)
    intro t ht
    fin_cases t <;> first | exact absurd ht (by decide) | assumption
  · intro u0 u1
    apply hs 2 5 6 (by decide) (by decide)
    intro t ht
    fin_cases t <;> first | exact absurd ht (by decide) | assumption
  · intro u0 u1
    apply hs 2 6 7 (by decide) (by decide)
    intro t ht
    fin_cases t <;> first | exact absurd ht (by decide) | assumption
  · intro u0 u1 u2
    apply hs 3 4 5 (by decide) (by decide)
    intro t ht
    fin_cases t <;> first | exact absurd ht (by decide) | assumption
  · intro u0 u1 u2
    apply hs 3 5 6 (by decide) (by decide)
    intro t ht
    fin_cases t <;> first | exact absurd ht (by decide) | assumption
  · intro u0 u1 u2
    apply hs 3 6 7 (by decide) (by decide)
    intro t ht
    fin_cases t <;> first | exact absurd ht (by decide) | assumption
  · intro u0 u1 u2 u3
    apply hs 4 5 6 (by decide) (by decide)
    intro t ht
    fin_cases t <;> first | exact absurd ht (by decide) | assumption
  · intro u0 u1 u2 u3
    apply hs 4 6 7 (by decide) (by decide)
    intro t ht
    fin_cases t <;> first | exact absurd ht (by decide) | assumption
  · intro n g01 g02 g06 g07 g12 g13 g17 g23 g24 g34 g35 g45 g46 g56 g57 g67
    exact eight hc deg hn (he.reindex ![0,4,5,3,2,1,7,6] (by decide)) n
      g01 g02 g06 g07 g12 g13.symm g17 g23.symm g24.symm g34.symm g35.symm g45.symm g46 g56 g57 g67.symm
  · intro n g01 g02 g06 g07 g12 g13 g17 g23 g24 g34 g35 g45 g46 g56 g57 g67
    exact eight hc deg hn (he.reindex ![0,4,6,3,1,2,7,5] (by decide)) n
      g01 g02 g06 g07 g12 g13.symm g17 g23.symm g24.symm g34.symm g35.symm g45 g46 g56 g57 g67.symm
  · intro n g01 g02 g06 g07 g12 g13 g17 g23 g24 g34 g35 g45 g46 g56 g57 g67
    exact eight hc deg hn (he.reindex ![0,4,3,2,7,1,5,6] (by decide)) n
      g01 g02 g06 g07 g12.symm g13.symm g17 g23.symm g24 g34 g35.symm g45.symm g46.symm g56 g57 g67
  · intro n g01 g02 g06 g07 g12 g13 g17 g23 g24 g34 g35 g45 g46 g56 g57 g67
    exact eight hc deg hn (he.reindex ![0,4,5,2,3,1,6,7] (by decide)) n
      g01 g02 g06 g07 g12 g13.symm g17 g23.symm g24.symm g34 g35.symm g45.symm g46 g56 g57 g67
  · intro n g01 g02 g06 g07 g12 g13 g17 g23 g24 g34 g35 g45 g46 g56 g57 g67
    exact eight hc deg hn (he.reindex ![0,4,5,2,3,1,7,6] (by decide)) n
      g01 g02 g06 g07 g12 g13.symm g17 g23.symm g24.symm g34 g35.symm g45.symm g46 g56 g57 g67.symm
  · intro n g01 g02 g06 g07 g12 g13 g17 g23 g24 g34 g35 g45 g46 g56 g57 g67
    exact eight hc deg hn (he.reindex ![0,5,6,1,3,2,4,7] (by decide)) n
      g01 g02 g06 g07 g12 g13.symm g17 g23.symm g24.symm g34 g35 g45.symm g46 g56 g57 g67
  · intro n g01 g02 g06 g07 g12 g13 g17 g23 g24 g34 g35 g45 g46 g56 g57 g67
    exact eight hc deg hn (he.reindex ![0,3,4,2,7,1,5,6] (by decide)) n
      g01 g02 g06 g07 g12 g13.symm g17 g23.symm g24 g34 g35.symm g45.symm g46.symm g56 g57 g67
  · intro n g01 g02 g06 g07 g12 g13 g17 g23 g24 g34 g35 g45 g46 g56 g57 g67
    exact eight hc deg hn (he.reindex ![0,4,5,1,6,2,3,7] (by decide)) n
      g01 g02 g06 g07 g12 g13.symm g17 g23.symm g24 g34 g35 g45.symm g46.symm g56 g57 g67
  · intro n g01 g02 g06 g07 g12 g13 g17 g23 g24 g34 g35 g45 g46 g56 g57 g67
    exact eight hc deg hn (he.reindex ![0,4,7,2,1,3,6,5] (by decide)) n
      g01 g02 g06 g07 g12 g13.symm g17 g23.symm g24.symm g34.symm g35 g45 g46 g56 g57 g67.symm
  · intro n g01 g02 g06 g07 g12 g13 g17 g23 g24 g34 g35 g45 g46 g56 g57 g67
    exact eight hc deg hn (he.reindex ![0,5,7,1,2,3,4,6] (by decide)) n
      g01 g02 g06 g07 g12 g13.symm g17 g23.symm g24.symm g34 g35 g45 g46 g56 g57 g67

def spokes (i j : Fin 8) : Prop := i = 7 ∧ j < 4

def pEdges (t : Fin 8 → Fin 8) (i j : Fin 8) : Prop :=
  (i < 4 ∧ j < 4 ∧ i ≠ j) ∨ (i = 5 ∧ (j = 4 ∨ j = 6)) ∨
  (i = 7 ∧ j < 4) ∨ (j = 7 ∧ i < 4) ∨
  ((i < 4 ∨ i = 7) ∧ j = t i) ∨ ((j < 4 ∨ j = 7) ∧ i = t j)

lemma pathCert (t : Fin 8 → Fin 8) (ht : ∀ i, t i = 4 ∨ t i = 6) :
    Model6 (pEdges t) ![0,1,2,3,4,4,4,5] ![0,1,2,3,5,7] := by
  let g : Fin 8 → Fin 6 := ![0,1,2,3,4,4,4,5]
  let z : Fin 6 → Fin 8 := ![0,1,2,3,5,7]
  have eq : ∀ i, g (z i) = i := by decide
  have f : ∀ i, g (t i) = 4 := by
    intro i
    rcases ht i with h|h <;> rw [h] <;> rfl
  have a : ∀ i, i ≠ 4 → z i < 4 ∨ z i = 7 := by decide
  have b : ∀ i j, i ≠ j → i ≠ 4 → j ≠ 4 →
      (z i < 4 ∧ z j < 4 ∧ z i ≠ z j) ∨ (z i = 7 ∧ z j < 4) ∨ (z j = 7 ∧ z i < 4) := by
    decide
  refine ⟨eq,?_,?_⟩
  · intro j
    have aux : ∀ j, z (g j) = j ∨ (z (g j) = 5 ∧ (j = 4 ∨ j = 6)) := by decide
    exact (aux j).imp_right fun h => .inr (.inl h)
  intro i j h
  by_cases hi : i = 4
  · subst i
    exact ⟨_,_,f (z j),eq j,.inr (.inr (.inr (.inr (.inr ⟨a j h.symm,rfl⟩))))⟩
  by_cases hj : j = 4
  · subst j
    exact ⟨_,_,eq i,f (z i),.inr (.inr (.inr (.inr (.inl ⟨a i h,rfl⟩))))⟩
  refine ⟨_,_,eq i,eq j,?_⟩
  rcases b i j h hi hj with u|u|u
  · exact .inl u
  · exact .inr (.inr (.inl u))
  · exact .inr (.inr (.inr (.inl u)))

lemma no_P3 [Fintype V] (hc : IsCritical8 G) (deg : (G.neighborSet v).ncard = 8)
    (hn : ¬ IsMinor (⊤ : SimpleGraph (Fin 7)) G) {e : Fin 8 → V}
    (he : Around G v e) (f : Four G e)
    (l : G.Adj (e 4) (e 5)) (r : G.Adj (e 5) (e 6)) : G.Adj (e 4) (e 6) := by
  classical
  by_contra no
  let t := fun i => if G.Adj (e i) (e 4) then (4 : Fin 8) else 6
  have ht : ∀ i, t i = 4 ∨ t i = 6 := by intro i; unfold t; split <;> simp
  have key (i) (h : i < (4 : Fin 8) ∨ i = 7) : G.Adj (e i) (e (t i)) := by
    dsimp only [t]
    split
    · assumption
    · rename_i n
      exact ((triple hc deg he i 4 6 (by omega) (by omega) (by decide)).resolve_left n).resolve_right no
  have fan : Fan 4 6 spokes := by unfold Fan spokes; constructor <;> decide
  apply hn
  apply local7 hc deg he (by decide : (4 : Fin 8) ≠ 6) no fan (pathCert t ht)
  intro i j h
  rcases h with h|⟨rfl,rfl|rfl⟩|h|h|⟨h,rfl⟩|⟨h,rfl⟩
  · exact .inl (f.adj h.1 h.2.1 h.2.2)
  · exact .inl l.symm
  · exact .inl r
  · exact .inr (.inl h)
  · exact .inr (.inr h)
  · exact .inl (key i h)
  · exact .inl (key j h).symm

-- mfmiami, #174925, reduction arxiv-2208.07335.R1.
/-- Any proper induced subgraph of `G` is a proper minor of `G`. -/
private lemma isMinor_induce {V : Type} (G : SimpleGraph V) (S : Set V) :
    IsMinor (G.induce S) G := by
  refine ⟨fun x => {x.val}, fun x => ⟨x.val, rfl⟩, ?_, ?_, ?_⟩
  · intro x
    refine { preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_, nonempty := ⟨⟨x.val, rfl⟩⟩ }
    simp only [Set.mem_singleton_iff] at ha hb
    subst ha; subst hb
    exact SimpleGraph.Reachable.refl _
  · intro a b hab
    rw [Set.disjoint_singleton]
    exact fun h => hab (Subtype.ext h)
  · intro a b hab
    exact ⟨a.val, rfl, b.val, rfl, hab⟩

/-- Every vertex in an 8-contraction-critical finite graph has degree at least 7. -/
private lemma critical8_min_degree_ge_7 {V : Type} [Fintype V] {G : SimpleGraph V}
    (hcrit : IsCritical8 G) (v : V) : 7 ≤ (G.neighborSet v).ncard := by
  classical
  by_contra hlt
  push Not at hlt
  let S : Set V := {u : V | u ≠ v}
  have hminor : IsMinor (G.induce S) G := isMinor_induce G S
  have hnotiso : ¬ Nonempty ((G.induce S) ≃g G) := by
    rintro ⟨e⟩
    have hcard_eq : Fintype.card S = Fintype.card V := Fintype.card_congr e.toEquiv
    have hS_lt : Fintype.card S < Fintype.card V := by
      have h1 : Fintype.card S = S.toFinset.card := by simp
      rw [h1]
      have h2 : S.toFinset = Finset.univ.erase v := by
        ext u; simp [S]
      rw [h2, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
      have : Nonempty V := ⟨v⟩
      have := Fintype.card_pos (α := V)
      omega
    omega
  obtain ⟨c⟩ := hcrit.2 S (G.induce S) hminor hnotiso
  let used : Finset (Fin 7) :=
    (G.neighborSet v).toFinset.attach.image (fun ⟨u, hu⟩ =>
      c ⟨u, (G.ne_of_adj (Set.mem_toFinset.mp hu)).symm⟩)
  have hcard_used : used.card ≤ (G.neighborSet v).ncard := by
    calc used.card
        ≤ (G.neighborSet v).toFinset.attach.card := Finset.card_image_le
      _ = (G.neighborSet v).toFinset.card := Finset.card_attach
      _ = (G.neighborSet v).ncard := (Set.ncard_eq_toFinset_card' _).symm
  have hfree : ∃ k : Fin 7, k ∉ used := by
    by_contra hall
    push Not at hall
    have huniv : Finset.univ ⊆ used := fun k _ => hall k
    have h7 : 7 ≤ used.card := by
      have := Finset.card_le_card huniv
      simpa using this
    omega
  obtain ⟨k, hk⟩ := hfree
  have hcolG : G.Colorable 7 := by
    refine ⟨SimpleGraph.Coloring.mk (fun u => if hu : u = v then k else c ⟨u, hu⟩) ?_⟩
    intro a b hab
    by_cases ha : a = v
    · subst ha
      have hb : b ≠ a := hab.ne.symm
      simp only [dite_true, hb, dite_false]
      intro hkeq
      apply hk
      rw [hkeq]
      refine Finset.mem_image.mpr ⟨⟨b, Set.mem_toFinset.mpr hab⟩, Finset.mem_attach _ _, rfl⟩
    · by_cases hb : b = v
      · subst hb
        simp only [ha, dite_false, dite_true]
        intro hkeq
        apply hk
        rw [← hkeq]
        refine Finset.mem_image.mpr ⟨⟨a, Set.mem_toFinset.mpr hab.symm⟩, Finset.mem_attach _ _, rfl⟩
      · simp only [ha, hb, dite_false]
        exact c.valid hab
  exact hcrit.1 hcolG

lemma min8 [Fintype V] (hc : IsCritical8 G) (hn : ¬ IsMinor (⊤ : SimpleGraph (Fin 7)) G)
    (v : V) : 8 ≤ (G.neighborSet v).ncard := by
  classical
  have lower := critical8_min_degree_ge_7 hc v
  by_contra! upper
  have sz : (G.neighborSet v).ncard = 7 := by omega
  have cl : ∀ p ∈ G.neighborSet v, ∀ q ∈ G.neighborSet v, p ≠ q → G.Adj p q := by
    intro p hp q hq ne
    by_contra no
    have a : G.Adj v p := hp
    have b : G.Adj v q := hq
    obtain ⟨c,good,h⟩ := starColor hc v {p,q} (by simp [a,b])
      (by simp [no, show ¬ G.Adj q p from fun s => no s.symm]) (by simp [ne])
    have full : c '' (G.neighborSet v) = Set.univ :=
      Set.eq_univ_of_forall fun k => covers hc good k
    have inj : Set.InjOn c (G.neighborSet v) :=
      Set.injOn_of_ncard_image_eq (by rw [full,sz]; simp)
    exact ne (inj hp hq ((h p (by simp)).trans (h q (by simp)).symm))
  have ns : Fintype.card (G.neighborSet v) = 7 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, sz]
  exact hn (minor7 ns (fun a : G.neighborSet v => {a.val})
    (fun _ => ⟨_,span_one G _⟩)
    (fun _ _ ne => Set.disjoint_singleton.mpr fun h => ne (Subtype.ext h))
    (fun a b ne => ⟨_,rfl,_,rfl,cl _ a.property _ b.property (fun h => ne (Subtype.ext h))⟩))

def Seven (G : SimpleGraph V) : Prop := ∀ S : Set V, S.ncard ≤ 6 → (G.induce Sᶜ).Preconnected

lemma no6 [Fintype V] (hc : IsCritical8 G) (hn : ¬ IsMinor (⊤ : SimpleGraph (Fin 7)) G)
    (sv : Seven G) (f : Fin 6 → V) (cl : ∀ i j, i ≠ j → G.Adj (f i) (f j)) : False := by
  classical
  have inj : Function.Injective f := fun i j e => by
    by_contra n
    exact (cl i j n).ne e
  let R := Set.range f
  have rc : R.ncard = 6 := by rw [Set.ncard_range_of_injective inj]; simp
  have link : ∀ i, ∃ x ∈ Rᶜ, G.Adj (f i) x := by
    intro i
    by_contra! fail
    have h : G.neighborSet (f i) ⊆ R := by
      intro a ha
      by_contra k
      exact fail a k ha
    have := (min8 hc hn _).trans (Set.ncard_le_ncard h)
    omega
  obtain ⟨x,hx,_⟩ := link 0
  let T := fun i : Option (Fin 6) => i.elim Rᶜ (fun j => {f j})
  let e := (Fintype.equivFinOfCardEq (α := Option (Fin 6)) (n := 7) (by simp)).symm
  apply hn
  refine ⟨T ∘ e, ?_,?_,?_,?_⟩
  · intro i
    change (T (e i)).Nonempty
    cases e i with
    | none => exact ⟨x,hx⟩
    | some j => exact ⟨_,rfl⟩
  · intro i
    change (G.induce (T (e i))).Connected
    cases e i with
    | none => exact {preconnected := sv R rc.le, nonempty := ⟨⟨x,hx⟩⟩}
    | some j => exact (span_one G (f j)).connected
  · suffices d : ∀ i j, i ≠ j → Disjoint (T i) (T j) from fun i j n => d _ _ (e.injective.ne n)
    rintro (_|i) (_|j) h
    · exact (h rfl).elim
    · exact Set.disjoint_singleton_right.mpr fun z => z ⟨j,rfl⟩
    · exact Set.disjoint_singleton_left.mpr fun z => z ⟨i,rfl⟩
    · exact Set.disjoint_singleton.mpr fun z => h (congrArg some (inj z))
  · suffices d : ∀ i j, i ≠ j → Touch G (T i) (T j) from fun i j n => d _ _ (e.injective.ne n.ne)
    have aux (i) : Touch G {f i} Rᶜ := ⟨_,rfl,link i⟩
    rintro (_|i) (_|j) h
    · exact (h rfl).elim
    · exact (aux j).symm
    · exact aux i
    · exact ⟨_,rfl,_,rfl,cl i j (fun z => h (congrArg some z))⟩

def Last (G : SimpleGraph V) (e : Fin 8 → V) : Prop :=
  G.Adj (e 4) (e 5) ∧ G.Adj (e 4) (e 6) ∧ G.Adj (e 4) (e 7) ∧
  G.Adj (e 5) (e 6) ∧ G.Adj (e 5) (e 7) ∧ G.Adj (e 6) (e 7)

def Quartets (G : SimpleGraph V) (v : V) : Prop :=
  ∃ e, Around G v e ∧ Four G e ∧ Last G e

lemma five [Fintype V] (hc : IsCritical8 G) (hn : ¬ IsMinor (⊤ : SimpleGraph (Fin 7)) G)
    (sv : Seven G) {e : Fin 8 → V} (he : Around G v e) (a b c d z : Fin 8)
    (ab : G.Adj (e a) (e b)) (ac : G.Adj (e a) (e c)) (ad : G.Adj (e a) (e d))
    (az : G.Adj (e a) (e z)) (bc : G.Adj (e b) (e c)) (bd : G.Adj (e b) (e d))
    (bz : G.Adj (e b) (e z)) (cd : G.Adj (e c) (e d)) (cz : G.Adj (e c) (e z))
    (dz : G.Adj (e d) (e z)) : False := by
  have va := he.2 a
  have vb := he.2 b
  have vc := he.2 c
  have vd := he.2 d
  have vz := he.2 z
  apply no6 hc hn sv ![v, e a,e b,e c,e d,e z]
  intro i j ne
  fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | assumption | apply SimpleGraph.Adj.symm; assumption

lemma exchange [Fintype V] (hc : IsCritical8 G) (deg : (G.neighborSet v).ncard = 8)
    (hn : ¬ IsMinor (⊤ : SimpleGraph (Fin 7)) G) (sv : Seven G)
    {e : Fin 8 → V} (he : Around G v e) (f : Four G e)
    (h45 : G.Adj (e 4) (e 5)) (h46 : G.Adj (e 4) (e 6)) (h56 : G.Adj (e 5) (e 6))
    (n47 : ¬ G.Adj (e 4) (e 7)) (n57 : ¬ G.Adj (e 5) (e 7)) (n67 : ¬ G.Adj (e 6) (e 7)) :
    Quartets G v := by
  have hits (i : Fin 8) (hi : i < 4) (n : ¬ G.Adj (e i) (e 7)) :
      G.Adj (e i) (e 4) ∧ G.Adj (e i) (e 5) ∧ G.Adj (e i) (e 6) := by
    exact ⟨((triple hc deg he i 4 7 (by omega) (by omega) (by decide)).resolve_right
      (not_or.mpr ⟨n,n47⟩)),
      ((triple hc deg he i 5 7 (by omega) (by omega) (by decide)).resolve_right
      (not_or.mpr ⟨n,n57⟩)),
      ((triple hc deg he i 6 7 (by omega) (by omega) (by decide)).resolve_right
      (not_or.mpr ⟨n,n67⟩))⟩
  have only (i : Fin 8) (hi : i < 4) (n : ¬ G.Adj (e i) (e 7))
      (j : Fin 8) (hj : j < 4) (ne : i ≠ j) : G.Adj (e j) (e 7) := by
    by_contra n'
    obtain ⟨a,b,c⟩ := hits i hi n
    obtain ⟨d,g,h⟩ := hits j hj n'
    exact five hc hn sv he i j 4 5 6 (f.adj hi hj ne) a b c d g h h45 h46 h56
  obtain ⟨h01,h02,h03,h12,h13,h23⟩ := f
  by_cases h07 : G.Adj (e 0) (e 7)
  case neg =>
    obtain ⟨a,b,c⟩ := hits 0 (by decide) h07
    have g1 := only 0 (by decide) h07 1 (by decide) (by decide)
    have g2 := only 0 (by decide) h07 2 (by decide) (by decide)
    have g3 := only 0 (by decide) h07 3 (by decide) (by decide)
    exact ⟨_,he.reindex ![1,2,3,7,0,4,5,6] (by decide), ⟨h12,h13,g1,h23,g2,g3⟩, a,b,c,h45,h46,h56⟩
  by_cases h17 : G.Adj (e 1) (e 7)
  case neg =>
    obtain ⟨a,b,c⟩ := hits 1 (by decide) h17
    have g0 := only 1 (by decide) h17 0 (by decide) (by decide)
    have g2 := only 1 (by decide) h17 2 (by decide) (by decide)
    have g3 := only 1 (by decide) h17 3 (by decide) (by decide)
    exact ⟨_,he.reindex ![0,2,3,7,1,4,5,6] (by decide), ⟨h02,h03,g0,h23,g2,g3⟩, a,b,c,h45,h46,h56⟩
  by_cases h27 : G.Adj (e 2) (e 7)
  case neg =>
    obtain ⟨a,b,c⟩ := hits 2 (by decide) h27
    have g0 := only 2 (by decide) h27 0 (by decide) (by decide)
    have g1 := only 2 (by decide) h27 1 (by decide) (by decide)
    have g3 := only 2 (by decide) h27 3 (by decide) (by decide)
    exact ⟨_,he.reindex ![0,1,3,7,2,4,5,6] (by decide), ⟨h01,h03,g0,h13,g1,g3⟩, a,b,c,h45,h46,h56⟩
  by_cases h37 : G.Adj (e 3) (e 7)
  case neg =>
    obtain ⟨a,b,c⟩ := hits 3 (by decide) h37
    have g0 := only 3 (by decide) h37 0 (by decide) (by decide)
    have g1 := only 3 (by decide) h37 1 (by decide) (by decide)
    have g2 := only 3 (by decide) h37 2 (by decide) (by decide)
    exact ⟨_,he.reindex ![0,1,2,7,3,4,5,6] (by decide), ⟨h01,h02,g0,h12,g1,g2⟩, a,b,c,h45,h46,h56⟩
  exact (five hc hn sv he 0 1 2 3 7 h01 h02 h03 h07 h12 h13 h17 h23 h27 h37).elim

lemma pairs_case [Fintype V] (hc : IsCritical8 G) (deg : (G.neighborSet v).ncard = 8)
    (hn : ¬ IsMinor (⊤ : SimpleGraph (Fin 7)) G) (sv : Seven G)
    {e : Fin 8 → V} (he : Around G v e) (f : Four G e)
    (h45 : G.Adj (e 4) (e 5)) (h67 : G.Adj (e 6) (e 7))
    (n46 : ¬ G.Adj (e 4) (e 6)) (n47 : ¬ G.Adj (e 4) (e 7))
    (n56 : ¬ G.Adj (e 5) (e 6)) (n57 : ¬ G.Adj (e 5) (e 7)) :
    Quartets G v := by
  have split (i : Fin 8) (h : i < 4) :
      (G.Adj (e i) (e 4) ∧ G.Adj (e i) (e 5)) ∨ (G.Adj (e i) (e 6) ∧ G.Adj (e i) (e 7)) := by
    have q (a b : Fin 8) (ia : i < a) (ab : a < b) (n : ¬ G.Adj (e a) (e b)) :=
      (triple hc deg he i a b ia.ne (ia.trans ab).ne ab.ne).imp_right (fun o => o.resolve_right n)
    have a := q 4 6 h (by decide) n46
    have b := q 4 7 h (by decide) n47
    have c := q 5 6 (by omega) (by decide) n56
    have d := q 5 7 (by omega) (by decide) n57
    tauto
  obtain ⟨h01,h02,h03,h12,h13,h23⟩ := f
  rcases split 0 (by decide) with ⟨g04,g05⟩|⟨g06,g07⟩
  all_goals rcases split 1 (by decide) with ⟨g14,g15⟩|⟨g16,g17⟩
  all_goals rcases split 2 (by decide) with ⟨g24,g25⟩|⟨g26,g27⟩
  all_goals rcases split 3 (by decide) with ⟨g34,g35⟩|⟨g36,g37⟩
  · exact (five hc hn sv he 0 1 2 4 5 h01 h02 g04 g05 h12 g14 g15 g24 g25 h45).elim
  · exact (five hc hn sv he 0 1 2 4 5 h01 h02 g04 g05 h12 g14 g15 g24 g25 h45).elim
  · exact (five hc hn sv he 0 1 3 4 5 h01 h03 g04 g05 h13 g14 g15 g34 g35 h45).elim
  · exact ⟨_,he.reindex ![0,1,4,5,2,3,6,7] (by decide),
      ⟨h01,g04,g05,g14,g15,h45⟩,h23,g26,g27,g36,g37,h67⟩
  · exact (five hc hn sv he 0 2 3 4 5 h02 h03 g04 g05 h23 g24 g25 g34 g35 h45).elim
  · exact ⟨_,he.reindex ![0,2,4,5,1,3,6,7] (by decide),
      ⟨h02,g04,g05,g24,g25,h45⟩,h13,g16,g17,g36,g37,h67⟩
  · exact ⟨_,he.reindex ![0,3,4,5,1,2,6,7] (by decide),
      ⟨h03,g04,g05,g34,g35,h45⟩,h12,g16,g17,g26,g27,h67⟩
  · exact (five hc hn sv he 1 2 3 6 7 h12 h13 g16 g17 h23 g26 g27 g36 g37 h67).elim
  · exact (five hc hn sv he 1 2 3 4 5 h12 h13 g14 g15 h23 g24 g25 g34 g35 h45).elim
  · exact ⟨_,he.reindex ![1,2,4,5,0,3,6,7] (by decide),
      ⟨h12,g14,g15,g24,g25,h45⟩,h03,g06,g07,g36,g37,h67⟩
  · exact ⟨_,he.reindex ![1,3,4,5,0,2,6,7] (by decide),
      ⟨h13,g14,g15,g34,g35,h45⟩,h02,g06,g07,g26,g27,h67⟩
  · exact (five hc hn sv he 0 2 3 6 7 h02 h03 g06 g07 h23 g26 g27 g36 g37 h67).elim
  · exact ⟨_,he.reindex ![2,3,4,5,0,1,6,7] (by decide),
      ⟨h23,g24,g25,g34,g35,h45⟩,h01,g06,g07,g16,g17,h67⟩
  · exact (five hc hn sv he 0 1 3 6 7 h01 h03 g06 g07 h13 g16 g17 g36 g37 h67).elim
  · exact (five hc hn sv he 0 1 2 6 7 h01 h02 g06 g07 h12 g16 g17 g26 g27 h67).elim
  · exact (five hc hn sv he 0 1 2 6 7 h01 h02 g06 g07 h12 g16 g17 g26 g27 h67).elim

lemma split_cases (a45 a46 a47 a56 a57 a67 : Prop)
    (h0 : a45 ∨ a46 ∨ a56)
    (h1 : a45 ∨ a47 ∨ a57)
    (h2 : a46 ∨ a47 ∨ a67)
    (h3 : a56 ∨ a57 ∨ a67)
    (h4 : a45 → a46 → a56)
    (h5 : a45 → a47 → a57)
    (h6 : a46 → a47 → a67)
    (h7 : a45 → a56 → a46)
    (h8 : a45 → a57 → a47)
    (h9 : a56 → a57 → a67)
    (h10 : a46 → a56 → a45)
    (h11 : a46 → a67 → a47)
    (h12 : a56 → a67 → a57)
    (h13 : a47 → a57 → a45)
    (h14 : a47 → a67 → a46)
    (h15 : a57 → a67 → a56)
    (h16 : a56 → a57 → a67 → ¬ a45 → ¬ a46 → ¬ a47 → False)
    (h17 : a46 → a47 → a67 → ¬ a45 → ¬ a56 → ¬ a57 → False)
    (h18 : a45 → a47 → a57 → ¬ a46 → ¬ a56 → ¬ a67 → False)
    (h19 : a45 → a46 → a56 → ¬ a47 → ¬ a57 → ¬ a67 → False)
    (h20 : a45 → a67 → ¬ a46 → ¬ a47 → ¬ a56 → ¬ a57 → False)
    (h21 : a46 → a57 → ¬ a45 → ¬ a47 → ¬ a56 → ¬ a67 → False)
    (h22 : a47 → a56 → ¬ a45 → ¬ a46 → ¬ a57 → ¬ a67 → False)
    : a45 ∧ a46 ∧ a47 ∧ a56 ∧ a57 ∧ a67 := by
  grind only

set_option maxHeartbeats 2000000 in
lemma split_four [Fintype V] (hc : IsCritical8 G) (deg : (G.neighborSet v).ncard = 8)
    (hn : ¬ IsMinor (⊤ : SimpleGraph (Fin 7)) G) (sv : Seven G) :
    Quartets G v := by
  obtain ⟨e,he,f⟩ := four_exists hc deg hn
  by_contra bad
  apply bad
  refine ⟨e,he,f,?_⟩
  unfold Last
  apply split_cases
  · exact triple hc deg he 4 5 6 (by decide) (by decide) (by decide)
  · exact triple hc deg he 4 5 7 (by decide) (by decide) (by decide)
  · exact triple hc deg he 4 6 7 (by decide) (by decide) (by decide)
  · exact triple hc deg he 5 6 7 (by decide) (by decide) (by decide)
  · exact fun s t => no_P3 (e := e ∘ ![0,1,2,3,5,4,6,7]) hc deg hn (he.reindex ![0,1,2,3,5,4,6,7] (by decide)) f s.symm t
  · exact fun s t => no_P3 (e := e ∘ ![0,1,2,3,5,4,7,6]) hc deg hn (he.reindex ![0,1,2,3,5,4,7,6] (by decide)) f s.symm t
  · exact fun s t => no_P3 (e := e ∘ ![0,1,2,3,6,4,7,5]) hc deg hn (he.reindex ![0,1,2,3,6,4,7,5] (by decide)) f s.symm t
  · exact fun s t => no_P3 (e := e ∘ ![0,1,2,3,4,5,6,7]) hc deg hn (he.reindex ![0,1,2,3,4,5,6,7] (by decide)) f s t
  · exact fun s t => no_P3 (e := e ∘ ![0,1,2,3,4,5,7,6]) hc deg hn (he.reindex ![0,1,2,3,4,5,7,6] (by decide)) f s t
  · exact fun s t => no_P3 (e := e ∘ ![0,1,2,3,6,5,7,4]) hc deg hn (he.reindex ![0,1,2,3,6,5,7,4] (by decide)) f s.symm t
  · exact fun s t => no_P3 (e := e ∘ ![0,1,2,3,4,6,5,7]) hc deg hn (he.reindex ![0,1,2,3,4,6,5,7] (by decide)) f s t.symm
  · exact fun s t => no_P3 (e := e ∘ ![0,1,2,3,4,6,7,5]) hc deg hn (he.reindex ![0,1,2,3,4,6,7,5] (by decide)) f s t
  · exact fun s t => no_P3 (e := e ∘ ![0,1,2,3,5,6,7,4]) hc deg hn (he.reindex ![0,1,2,3,5,6,7,4] (by decide)) f s t
  · exact fun s t => no_P3 (e := e ∘ ![0,1,2,3,4,7,5,6]) hc deg hn (he.reindex ![0,1,2,3,4,7,5,6] (by decide)) f s t.symm
  · exact fun s t => no_P3 (e := e ∘ ![0,1,2,3,4,7,6,5]) hc deg hn (he.reindex ![0,1,2,3,4,7,6,5] (by decide)) f s t.symm
  · exact fun s t => no_P3 (e := e ∘ ![0,1,2,3,5,7,6,4]) hc deg hn (he.reindex ![0,1,2,3,5,7,6,4] (by decide)) f s t.symm
  · exact fun s t u x y z => bad (exchange hc deg hn sv (he.reindex ![0,1,2,3,5,6,7,4] (by decide)) f s t u (fun h => x h.symm) (fun h => y h.symm) (fun h => z h.symm))
  · exact fun s t u x y z => bad (exchange hc deg hn sv (he.reindex ![0,1,2,3,4,6,7,5] (by decide)) f s t u x (fun h => y h.symm) (fun h => z h.symm))
  · exact fun s t u x y z => bad (exchange hc deg hn sv (he.reindex ![0,1,2,3,4,5,7,6] (by decide)) f s t u x y (fun h => z h.symm))
  · exact fun s t u x y z => bad (exchange hc deg hn sv (he.reindex ![0,1,2,3,4,5,6,7] (by decide)) f s t u x y z)
  · exact fun s t w x y z => bad (pairs_case hc deg hn sv (he.reindex ![0,1,2,3,4,5,6,7] (by decide)) f s t w x y z)
  · exact fun s t w x y z => bad (pairs_case hc deg hn sv (he.reindex ![0,1,2,3,4,6,5,7] (by decide)) f s t w x (fun h => y h.symm) z)
  · exact fun s t w x y z => bad (pairs_case hc deg hn sv (he.reindex ![0,1,2,3,4,7,5,6] (by decide)) f s t w x (fun h => y h.symm) (fun h => z h.symm))

/-
In a barrier, delete Z and split the remaining vertices into bags
indexed by f. The rim consists of terminals and ends of edges between
bags. The labeling c extends the terminal labels and is constant on
each component of the graph of edges between bags.
-/

def Rim {ι : Type} (G : SimpleGraph V) (Z T : Set V) (f : V → ι) : Set V :=
  {a | a ∉ Z ∧ (a ∈ T ∨ ∃ b ∉ Z, G.Adj a b ∧ f a ≠ f b)}

def fiber {ι : Type} (T : Set V) (f : V → ι) (i : ι) : Set V := {a | a ∈ T ∧ f a = i}

def Barrier {L : Type} [Fintype V] (G : SimpleGraph V) (X T : Set V) (l : V → L) (k : ℕ) : Prop :=
  ∃ (Z : Set V) (ι : Type) (_ : Fintype ι) (f : V → ι) (c : V → L),
    X ⊆ Z ∧ (∀ a ∈ T, a ∉ Z → c a = l a) ∧
    (∀ a ∉ Z, ∀ b ∉ Z, G.Adj a b → f a ≠ f b → c a = c b) ∧
    (Z \ X).ncard + ∑ i : ι, (fiber (Rim G Z T f) f i).ncard / 2 < k

def Pack {L : Type} (G : SimpleGraph V) (X T : Set V) (l : V → L) (k : ℕ) : Prop :=
  ∃ S : Fin k → Set V, (∀ i, ∃ x, Span G (S i) x) ∧
    (∀ i, Disjoint (S i) X) ∧ (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧
    ∀ i, ∃ a ∈ S i ∩ T, ∃ b ∈ S i ∩ T, l a ≠ l b

def Mader [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ (X T : Set V) (l : V → Fin 3) (k : ℕ), Disjoint T X →
    Pack G X T l k ∨ Barrier G X T l k

lemma nsum [Fintype V] {ι : Type} [Fintype ι] (S : Set V) (f : V → ι) :
    S.ncard = ∑ i, (fiber S f i).ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card', Finset.card_eq_sum_card_fiberwise
    (f := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Set.ncard_eq_toFinset_card']
  congr 1
  ext x
  rw [Finset.mem_filter, Set.mem_toFinset, Set.mem_toFinset]
  rfl

lemma constantOff {Z : Set V} (sv : Seven G) (z : Z.ncard ≤ 6)
    (p : V → Prop) (h : ∀ a ∉ Z, ∀ b ∉ Z, G.Adj a b → p a → p b)
    {a b : V} (ha : a ∉ Z) (hb : b ∉ Z) : p a → p b := by
  have r := (SimpleGraph.reachable_iff_reflTransGen _ _).mp
    (sv Z z ⟨a,ha⟩ ⟨b,hb⟩)
  suffices ∀ x y : ↥Zᶜ, Relation.ReflTransGen (G.induce Zᶜ).Adj x y → p x → p y from
    this _ _ r
  intro x y walk
  induction walk with
  | refl => exact id
  | @tail j k _ e ih => exact fun q => h j j.property k k.property e (ih q)

lemma existsOutside [Fintype V] {S T : Set V} (h : T.ncard < S.ncard) : ∃ a ∈ S, a ∉ T := by
  by_contra! n
  exact h.not_ge (Set.ncard_le_ncard n)

lemma trim {ι : Type} [Fintype ι] [Fintype V] (B : Set V) (f : V → ι) (p : V → Prop) :
    ∃ g : ι → Prop, {a | a ∈ B ∧ ¬ (p a ↔ g (f a))}.ncard ≤
      ∑ i : ι, (fiber B f i).ncard / 2 := by
  classical
  let U := fun i => {a | a ∈ fiber B f i ∧ p a}
  let g := fun i => (fiber B f i).ncard / 2 < (U i).ncard
  refine ⟨g, ?_⟩
  rw [nsum _ f]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : g i
  · have part : fiber {a | a ∈ B ∧ ¬ (p a ↔ g (f a))} f i = fiber B f i \ U i := by
      ext x
      simp only [U,fiber,Set.mem_ofPred_eq,Set.mem_sdiff]
      by_cases e : f x = i <;> simp [e,h]
      exact fun t => Or.inl t
    rw [part]
    have sum := Set.ncard_sdiff_add_ncard_of_subset (show U i ⊆ fiber B f i from fun _ a => a.1)
    unfold g at h
    omega
  · have part : fiber {a | a ∈ B ∧ ¬ (p a ↔ g (f a))} f i = U i := by
      ext x
      simp only [U,fiber,Set.mem_ofPred_eq]
      by_cases e : f x = i <;> simp [e,h]
    rw [part]
    exact le_of_not_gt h

/-
In each bag split its rim according to whether the label equals i.
Removing a smaller part in every bag leaves a graph on which this
binary distinction is constant by seven-connectivity. Enough terminals
of other labels survive to determine the constant.
-/

lemma fewOfColor {ι : Type} [Fintype ι] [Fintype V] (sv : Seven G) (Z T : Set V) (f : V → ι) (c : V → Fin 3)
    (sep : ∀ a ∉ Z, ∀ b ∉ Z, G.Adj a b → f a ≠ f b → c a = c b)
    (m : ℕ) (ml : m ≤ 6) (cost : Z.ncard + ∑ i : ι, (fiber (Rim G Z T f) f i).ncard / 2 ≤ m)
    (i : Fin 3) (enough : m < Z.ncard + {a | a ∈ T \ Z ∧ c a ≠ i}.ncard) :
    Z.ncard + (fiber (Rim G Z T f) c i).ncard ≤ m := by
  classical
  let B := Rim G Z T f
  obtain ⟨g,h⟩ := trim B f (fun x => c x = i)
  let D := {x | x ∈ B ∧ ¬ (c x = i ↔ g (f x))}
  have dh : Z.ncard + D.ncard ≤ m := (Nat.add_le_add_left h _).trans cost
  have small := (Set.ncard_union_le Z D).trans dh
  obtain ⟨a,⟨⟨at',az⟩,ac⟩,ad⟩ := existsOutside
    (S := {a | a ∈ T \ Z ∧ c a ≠ i}) (T := D) (by omega)
  have keep : ∀ x ∉ Z ∪ D, x ∈ B → (c x = i ↔ g (f x)) :=
    fun x hx b => Classical.byContradiction fun n => hx (.inr ⟨b,n⟩)
  have sub : fiber B c i ⊆ D := by
    rintro b ⟨hb,bi⟩
    by_contra bd
    have bo : b ∉ Z ∪ D := fun t => t.elim hb.1 bd
    have ao : a ∉ Z ∪ D := fun t => t.elim az ad
    apply ac
    apply (keep a ao ⟨az,Or.inl at'⟩).mpr
    refine constantOff sv (small.trans ml) (fun x => g (f x)) ?_ bo ao ((keep b bo hb).mp bi)
    intro x hx y hy xy gx
    by_cases e : f x = f y
    · exact e ▸ gx
    have xz : x ∉ Z := fun k => hx (.inl k)
    have yz : y ∉ Z := fun k => hy (.inl k)
    have xc := (keep x hx ⟨xz,.inr ⟨y,yz,xy,e⟩⟩).mpr gx
    exact (keep y hy ⟨yz,.inr ⟨x,xz,xy.symm,Ne.symm e⟩⟩).mp ((sep x xz y yz xy e).symm.trans xc)
  exact (Nat.add_le_add_left (Set.ncard_le_ncard sub) _).trans dh

lemma bigRim {ι : Type} [Fintype ι] [Fintype V] (sv : Seven G) (md : ∀ a, 8 ≤ (G.neighborSet a).ncard)
    (Z T : Set V) (f : V → ι) (c : V → Fin 3)
    (sep : ∀ a ∉ Z, ∀ b ∉ Z, G.Adj a b → f a ≠ f b → c a = c b)
    (small : ∀ i, Z.ncard + (fiber (Rim G Z T f) c i).ncard ≤ 6)
    (z : Z.ncard ≤ 3) (num : 6 < (T \ Z).ncard)
    (a : V) (ta : a ∈ T \ Z) :
    4 ≤ (fiber (Rim G Z T f) f (f a)).ncard := by
  let B := Rim G Z T f
  let Y := fiber B f (f a)
  by_contra! low
  have yz : (Z ∪ Y).ncard ≤ 6 :=
    (Set.ncard_union_le _ _).trans (by change _ + (fiber (Rim G Z T f) f (f a)).ncard ≤ 6; omega)
  obtain ⟨b,⟨bt,bz⟩,bo⟩ := existsOutside (yz.trans_lt num)
  have bn : f b ≠ f a := fun eq => bo (.inr ⟨⟨bz,.inl bt⟩,eq⟩)
  have whole : ∀ x ∉ Z, f x = f a → x ∈ Y := by
    intro x xz xe
    by_contra xt
    apply bn
    refine constantOff sv yz (fun j => f j = f a) ?_ (fun h => h.elim xz xt) bo xe
    intro i hi j hj ij ie
    by_contra je
    exact hi (.inr ⟨⟨fun t => hi (.inl t),.inr ⟨j,fun t => hj (.inl t),ij,
      fun e => je (e.symm.trans ie)⟩⟩,ie⟩)
  let K := fiber B c (c a)
  have ak : a ∈ K := ⟨⟨ta.2,.inl ta.1⟩, rfl⟩
  have ay : a ∈ Y := ⟨ak.1,rfl⟩
  have cover : G.neighborSet a ⊆ Z ∪ (K \ {a}) ∪ (Y \ {a}) := by
    intro x hx
    have e : G.Adj a x := hx
    by_cases xz : x ∈ Z
    · exact .inl (.inl xz)
    by_cases eq : f x = f a
    · exact .inr ⟨whole x xz eq,e.ne.symm⟩
    exact .inl (.inr ⟨⟨⟨xz,.inr ⟨a,ta.2,e.symm,eq⟩⟩,sep x xz a ta.2 e.symm eq⟩,e.ne.symm⟩)
  have bound := ((md a).trans (Set.ncard_le_ncard cover)).trans (Set.ncard_union_le _ _)
  have upper := Set.ncard_union_le Z (K \ {a})
  rw [Set.ncard_sdiff_singleton_of_mem ay] at bound
  rw [Set.ncard_sdiff_singleton_of_mem ak] at upper
  have sz : Z.ncard + K.ncard ≤ 6 := small _
  change Y.ncard < 4 at low
  omega

/-
A barrier of cost at most six including X leaves room for at most
r = 6 − |Z| vertices per rim label. Counting three labels forces r ≥ 3.
Every bag meeting a remaining terminal then needs at least four rim
vertices by connectivity and the degree bound. For such sizes b we
have 2b ≤ 5⌊b/2⌋, which makes the barrier too expensive.
-/

lemma manyPaths [Fintype V] (sv : Seven G) (md : ∀ a, 8 ≤ (G.neighborSet a).ncard)
    (mad : Mader G) (X T : Set V) (l : V → Fin 3)
    (xpos : 1 ≤ X.ncard) (dis : Disjoint T X) (num : 15 ≤ 2 * X.ncard + T.ncard)
    (others : ∀ i, 7 ≤ X.ncard + {a | a ∈ T ∧ l a ≠ i}.ncard) :
    Pack G X T l (7 - X.ncard) := by
  classical
  rcases mad X T l _ dis with h|⟨Z,ι,fi,f,c,xz,ag,sep,low⟩
  · exact h
  exfalso
  let B := Rim G Z T f
  have xle := Set.ncard_le_ncard xz
  have zz := Set.ncard_sdiff_add_ncard_of_subset xz
  have cost : Z.ncard + ∑ i : ι, (fiber B f i).ncard / 2 ≤ 6 := by
    unfold B
    omega
  have keep (S : Set V) (st : S ⊆ T) : S.ncard ≤ (S \ Z).ncard + (Z \ X).ncard := by
    have sub : S ⊆ (S \ Z) ∪ (Z \ X) := by
      intro a ha
      by_cases h : a ∈ Z
      · exact .inr ⟨h,Set.disjoint_left.mp dis (st ha)⟩
      exact .inl ⟨ha,h⟩
    exact (Set.ncard_le_ncard sub).trans (Set.ncard_union_le _ _)
  have bound : ∀ i, Z.ncard + (fiber B c i).ncard ≤ 6 := by
    intro i
    apply fewOfColor sv Z T f c sep 6 le_rfl cost
    have sub : {a | a ∈ T ∧ l a ≠ i} \ Z ⊆ {a | a ∈ T \ Z ∧ c a ≠ i} := by
      rintro a ⟨⟨at',al⟩,az⟩
      exact ⟨⟨at',az⟩,fun e => al ((ag a at' az).symm.trans e)⟩
    have aa := Set.ncard_le_ncard sub
    have bb := keep {a | a ∈ T ∧ l a ≠ i} (fun _ h => h.1)
    have dd := others i
    omega
  have sub : T \ Z ⊆ B := fun a h => ⟨h.2,.inl h.1⟩
  have lower : 15 ≤ 2 * Z.ncard + (T \ Z).ncard := by
    have aux := keep T (Set.Subset.refl _)
    omega
  have z : Z.ncard ≤ 3 := by
    have b := Set.ncard_le_ncard sub
    rw [nsum B c, Fin.sum_univ_three] at b
    have b0 := bound 0
    have b1 := bound 1
    have b2 := bound 2
    omega
  have big : 6 < (T \ Z).ncard := by omega
  have ub : 2 * (T \ Z).ncard ≤ 5 * ∑ i : ι, (fiber B f i).ncard / 2 := by
    rw [nsum (T \ Z) f, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases h : (fiber (T \ Z) f i).Nonempty
    · obtain ⟨a,ha,rfl⟩ := h
      have le := Set.ncard_le_ncard (show fiber (T \ Z) f (f a) ⊆ fiber B f (f a) from
        fun _ e => ⟨sub e.1,e.2⟩)
      have n : 4 ≤ (fiber B f (f a)).ncard := bigRim sv md Z T f c sep bound z big a ha
      omega
    · simp [Set.not_nonempty_iff_eq_empty.mp h]
  omega

def Cl (G : SimpleGraph V) (A : Set V) : Prop := ∀ ⦃a⦄, a ∈ A → ∀ ⦃b⦄, b ∈ A → a ≠ b → G.Adj a b

def Hits (L : Fin 3 → Set V) (S : Set V) : Prop :=
  ∃ i j, i ≠ j ∧ (S ∩ L i).Nonempty ∧ (S ∩ L j).Nonempty

lemma Hits.touch {L : Fin 3 → Set V} (cl : ∀ i, Cl G (L i)) {S T : Set V}
    (s : Hits L S) (t : Hits L T) (h : Disjoint S T) : Touch G S T := by
  obtain ⟨a,b,ab,sa,sb⟩ := s
  obtain ⟨c,d,cd,tc,td⟩ := t
  have key (i j) (si : (S ∩ L i).Nonempty) (tj : (T ∩ L j).Nonempty) (e : i = j) :
      Touch G S T := by
    subst j
    obtain ⟨x,hx,xi⟩ := si
    obtain ⟨y,hy,yi⟩ := tj
    exact ⟨x,hx,y,hy,cl i xi yi (fun eq => Set.disjoint_left.mp h hx (eq.symm ▸ hy))⟩
  have choices : a = c ∨ a = d ∨ b = c ∨ b = d := by omega
  exact choices.elim (key _ _ sa tc) (fun z =>
    z.elim (key _ _ sa td) (fun u => u.elim (key _ _ sb tc) (key _ _ sb td)))

lemma usePacking [Fintype V] {L : Fin 3 → Set V} (cl : ∀ i, Cl G (L i))
    {X T : Set V} {l : V → Fin 3} (h : X.ncard ≤ 7)
    (xhit : ∀ x ∈ X, Hits L {x}) (thit : ∀ x ∈ T, x ∈ L (l x))
    (pack : Pack G X T l (7-X.ncard)) : IsMinor (⊤ : SimpleGraph (Fin 7)) G := by
  classical
  obtain ⟨S,sp,dis,pw,ends⟩ := pack
  let W := Sum (↥X) (Fin (7-X.ncard))
  let U : W → Set V := Sum.elim (fun x => {x.val}) S
  have n : Fintype.card W = 7 := by
    simp only [W,Fintype.card_sum,Fintype.card_fin,← Nat.card_eq_fintype_card (α := ↥X),
      Nat.card_coe_set_eq]
    omega
  have pair : ∀ i j, i ≠ j → Disjoint (U i) (U j) := by
    rintro (x|i) (y|j) ne
    · exact Set.disjoint_singleton.mpr fun e => ne (congrArg Sum.inl (Subtype.ext e))
    · exact Set.disjoint_singleton_left.mpr fun m => Set.disjoint_left.mp (dis j) m x.property
    · exact Set.disjoint_singleton_right.mpr fun m => Set.disjoint_left.mp (dis i) m y.property
    · exact pw _ _ (fun e => ne (congrArg Sum.inr e))
  have hit : ∀ i, Hits L (U i) := by
    rintro (x|i)
    · exact xhit _ x.property
    obtain ⟨a,⟨ai,at'⟩,b,⟨bi,bt⟩,ne⟩ := ends i
    exact ⟨_,_,ne,⟨a,ai,thit _ at'⟩,⟨b,bi,thit _ bt⟩⟩
  refine minor7 n U ?_ pair (fun i j ij => (hit i).touch cl (hit j) (pair i j ij))
  rintro (x|i)
  · exact ⟨_,span_one G _⟩
  · exact sp i

lemma Span.change {S : Set V} (sp : Span G S x) (hy : y ∈ S) : Span G S y := by
  refine ⟨hy,?_⟩
  intro P py step
  apply sp.2 P _ step
  by_contra nx
  exact sp.2 (fun t => ¬P t) nx (fun a ha b hb e h p => h (step b hb a ha e.symm p)) y hy py
section

/-
Consider a five-clique missing v. Set aside v and all vertices in the
intersection of the five-clique with the two four-cliques. Disjoint paths
joining different remaining cliques give mutually adjacent branch sets,
since any two pairs of the three clique labels have a label in common.
-/

structure Context (G : SimpleGraph V) [Fintype V] : Prop where
  hc : IsCritical8 G
  hn : ¬ IsMinor (⊤ : SimpleGraph (Fin 7)) G
  sv : Seven G
  mad : Mader G

structure Parts (G : SimpleGraph V) (v : V) (A B : Set V) : Prop where
  ac : A.ncard = 4
  bc : B.ncard = 4
  ab : Disjoint A B
  un : A ∪ B = G.neighborSet v
  ca : Cl G A
  cb : Cl G B

variable [Fintype V] {A B C : Set V}

lemma Parts.flip (h : Parts G v A B) : Parts G v B A :=
  ⟨h.bc,h.ac,h.ab.symm,(Set.union_comm _ _).trans h.un,h.cb,h.ca⟩

lemma Parts.out (h : Parts G v A B) : v ∉ A ∪ B := by
  rw [h.un]
  exact G.loopless.irrefl v

lemma Parts.av (h : Parts G v A B) {a} (ha : a ∈ A) : G.Adj v a :=
  show a ∈ G.neighborSet v from h.un ▸ (show a ∈ A ∪ B from .inl ha)

lemma Parts.big (h : Parts G v A B) : Cl G (insert v A) := by
  rintro a (rfl|ha) b (rfl|hb) ne
  · exact (ne rfl).elim
  · exact h.av hb
  · exact (h.av ha).symm
  · exact h.ca ha hb ne

lemma forced (ctx : Context G) (h : Parts G v A B)
    (cc : C.ncard = 5) (cl : Cl G C) (vc : v ∉ C) : A ⊆ C ∨ B ⊆ C := by
  classical
  by_contra! bad
  let N := A ∪ B
  let X := insert v (N ∩ C)
  let T := (N ∪ C) \ X
  let L : Fin 3 → Set V := ![insert v A,insert v B,C]
  let l := fun a => if a ∈ A then (0 : Fin 3) else if a ∈ B then 1 else 2
  have lc : ∀ i, Cl G (L i) := by
    intro i
    fin_cases i
    · exact h.big
    · exact h.flip.big
    · exact cl
  have xh : ∀ a ∈ X, Hits L {a} := by
    rintro a (rfl|⟨ha,hc⟩)
    · exact ⟨0,1,by decide,⟨_,rfl,.inl rfl⟩,⟨_,rfl,.inl rfl⟩⟩
    rcases ha with ha|ha
    · exact ⟨0,2,by decide,⟨_,rfl,.inr ha⟩,⟨_,rfl,hc⟩⟩
    · exact ⟨1,2,by decide,⟨_,rfl,.inr ha⟩,⟨_,rfl,hc⟩⟩
  have th : ∀ a ∈ T, a ∈ L (l a) := by
    rintro a ⟨ha,_⟩
    dsimp only [l]
    split_ifs with aa bb
    · exact (show a ∈ insert v A from .inr aa)
    · exact (show a ∈ insert v B from .inr bb)
    · exact (show a ∈ C from ha.resolve_left (not_or.mpr ⟨aa,bb⟩))
  have nn : N.ncard = 8 := by rw [show N = A ∪ B from rfl,Set.ncard_union_eq h.ab,h.ac,h.bc]
  have vo : v ∉ N ∪ C := not_or.mpr ⟨h.out,vc⟩
  have xn : X.ncard = (N ∩ C).ncard + 1 :=
    Set.ncard_insert_of_notMem (fun hv => vc hv.2)
  have xu : X ∪ T = insert v (N ∪ C) := by
    ext a
    simp only [T,X,Set.mem_union,Set.mem_sdiff,Set.mem_insert_iff,Set.mem_inter_iff]
    tauto
  have dt : Disjoint T X := Set.disjoint_left.mpr fun _ ht => ht.2
  have sum := Set.ncard_union_add_ncard_inter N C
  have total := Set.ncard_union_eq dt.symm
  rw [xu,Set.ncard_insert_of_notMem vo] at total
  have xm := Set.ncard_le_ncard (Set.inter_subset_right (s := N) (t := C))
  have large (i : Fin 3) : 7 ≤ X.ncard + {a | a ∈ T ∧ l a ≠ i}.ncard := by
    have miss (D : Set V) (s : D ⊆ N) (nc : ¬ D ⊆ C) : 6 ≤ (D ∪ C).ncard := by
      have lt := Set.ncard_lt_ncard (show C ⊂ D ∪ C from
        ⟨Set.subset_union_right,fun m => nc (Set.subset_union_left.trans m)⟩)
      omega
    have ma := miss A Set.subset_union_left bad.1
    have mb := miss B Set.subset_union_right bad.2
    let D := if i = 0 then B ∪ C else if i = 1 then A ∪ C else N
    have dn : 6 ≤ D.ncard := by unfold D; split_ifs <;> omega
    have ds : D ⊆ N ∪ C := by
      unfold D N
      split_ifs <;> intro a ha <;> simp only [Set.mem_union] at * <;> tauto
    have vd : v ∉ D := fun e => vo (ds e)
    have sub : insert v D ⊆ X ∪ {a | a ∈ T ∧ l a ≠ i} := by
      rintro a (rfl|ha)
      · exact .inl (.inl rfl)
      by_cases ax : a ∈ X
      · exact .inl ax
      refine .inr ⟨⟨ds ha,ax⟩,?_⟩
      have n : ¬ (a ∈ N ∧ a ∈ C) := fun p => ax (.inr p)
      have nab : ¬(a ∈ A ∧ a ∈ B) := fun p => Set.disjoint_left.mp h.ab p.1 p.2
      simp only [D,N,Set.mem_union] at ha n
      unfold l
      split_ifs at * <;> simp only [Set.mem_union] at * <;> grind
    have le := (Set.ncard_le_ncard sub).trans (Set.ncard_union_le _ _)
    rw [Set.ncard_insert_of_notMem vd] at le
    omega
  apply ctx.hn
  refine usePacking lc (l := l) (T := T) (by omega : X.ncard ≤ 7) xh th ?_
  exact manyPaths ctx.sv (min8 ctx.hc ctx.hn) ctx.mad X T l (by omega) dt (by omega) large

lemma layout (ctx : Context G) (deg : (G.neighborSet v).ncard = 8) :
    ∃ A B, Parts G v A B := by
  classical
  obtain ⟨e,he,f,g⟩ := split_four ctx.hc deg ctx.hn ctx.sv
  let p : Fin 4 → Fin 8 := ![0,1,2,3]
  let q : Fin 4 → Fin 8 := ![4,5,6,7]
  let A := Set.range (e ∘ p)
  let B := Set.range (e ∘ q)
  have ac : A.ncard = 4 := by
    have hp : Function.Injective p := by unfold Function.Injective; decide
    unfold A; rw [Set.ncard_range_of_injective (he.1.comp hp)]
    simp
  have bc : B.ncard = 4 := by
    have hq : Function.Injective q := by unfold Function.Injective; decide
    unfold B; rw [Set.ncard_range_of_injective (he.1.comp hq)]
    simp
  have d : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro _ ⟨i,rfl⟩ ⟨j,h⟩
    exact (show ∀ i j, q j ≠ p i by decide) i j (he.1 h)
  refine ⟨A,B,ac,bc,d,?_,?_,?_⟩
  · have sub : A ∪ B ⊆ G.neighborSet v := by
      rintro _ (⟨i,rfl⟩|⟨i,rfl⟩) <;> exact he.2 _
    exact Set.eq_of_subset_of_ncard_le sub (by rw [Set.ncard_union_eq d,ac,bc,deg])
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne
    have h : ∀ i, p i < 4 := by decide
    exact f.adj (h i) (h j) (fun e' => ne (congrArg e e'))
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne
    obtain ⟨a,b,c,d',g',l⟩ := g
    fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | assumption | apply SimpleGraph.Adj.symm; assumption

lemma linkFour (ctx : Context G) {D X : Set V} (xs : X.ncard = 2)
    (bc : B.ncard = 4) (dc : D.ncard = 4)
    (bd : Disjoint B D) (dx : Disjoint (B ∪ D) X) :
    ∃ S : Fin 4 → Set V, (∀ i, ∃ x, Span G (S i) x) ∧
      (∀ i, Disjoint (S i) X) ∧ (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧
      (∀ i, ∃ b ∈ S i, b ∈ B) ∧ ∀ i, ∃ d ∈ S i, d ∈ D := by
  classical
  let l := fun a => if a ∈ B then (0 : Fin 3) else 1
  rcases ctx.mad X (B ∪ D) l 4 dx with ⟨S,sp,out,pw,ends⟩|⟨Z,ι,fi,f,c,xz,ag,sep,low⟩
  · refine ⟨S,sp,out,pw,?_,?_⟩
    · intro i
      obtain ⟨a,⟨ha,ta⟩,b,⟨hb,tb⟩,ne⟩ := ends i
      by_cases aa : a ∈ B
      · exact ⟨_,ha,aa⟩
      by_cases bb : b ∈ B
      · exact ⟨_,hb,bb⟩
      simp [l,aa,bb] at ne
    · intro i
      obtain ⟨a,⟨ha,ta⟩,b,⟨hb,tb⟩,ne⟩ := ends i
      rcases ta with aa|aa
      · rcases tb with bb|bb
        · simp [l,aa,bb] at ne
        · exact ⟨_,hb,bb⟩
      · exact ⟨_,ha,aa⟩
  exfalso
  have zz := Set.ncard_sdiff_add_ncard_of_subset xz
  have sz (Y : Set V) (h : Y ⊆ B ∪ D) (n : Y.ncard = 4) : 5 < Z.ncard + (Y \ Z).ncard := by
    have sub : Y ⊆ Y \ Z ∪ (Z \ X) := by
      intro a ha
      by_cases az : a ∈ Z
      · exact .inr ⟨az,Set.disjoint_left.mp dx (h ha)⟩
      exact .inl ⟨ha,az⟩
    have le := (Set.ncard_le_ncard sub).trans (Set.ncard_union_le _ _)
    omega
  have a := sz D Set.subset_union_right dc
  have b := sz B Set.subset_union_left bc
  have big : 5 < Z.ncard + {a | a ∈ (B ∪ D) \ Z ∧ c a ≠ 0}.ncard := by
    refine lt_of_lt_of_le a (Nat.add_le_add_left (Set.ncard_le_ncard ?_) _)
    rintro t ⟨td,tz⟩
    refine ⟨⟨.inr td,tz⟩,?_⟩
    rw [ag t (.inr td) tz]
    simp [l,Set.disjoint_right.mp bd td]
  have small := fewOfColor ctx.sv Z (B ∪ D) f c sep 5 (by decide) (by omega) 0 big
  have sub : B \ Z ⊆ fiber (Rim G Z (B ∪ D) f) c 0 := by
    rintro t ⟨tb,tz⟩
    exact ⟨⟨tz,.inl (.inl tb)⟩,(ag t (.inl tb) tz).trans (if_pos tb)⟩
  have := Set.ncard_le_ncard sub
  omega

lemma outside (ctx : Context G) {u : V} {D : Set V}
    (h : Parts G u A B) (g : Parts G v C D) (uv : ¬ G.Adj u v) (ne : u ≠ v) :
    C ⊆ G.neighborSet u := by
  have uc : u ∉ C := fun k => uv (g.av k).symm
  have vc : v ∉ C := fun k => g.out (.inl k)
  have sz : (insert v C).ncard = 5 := by rw [Set.ncard_insert_of_notMem vc,g.ac]
  have vn : v ∉ A ∪ B := by rw [h.un]; exact uv
  have eq (E : Set V) (sub : E ⊆ A ∪ B) (size : E.ncard = 4) (incl : E ⊆ insert v C) :
      C ⊆ G.neighborSet u := by
    have s : E ⊆ C := fun a ha => (incl ha).resolve_left (fun e => vn (e ▸ sub ha))
    have e := Set.eq_of_subset_of_ncard_le s (le_of_eq (g.ac.trans size.symm))
    rw [← h.un,← e]
    exact sub
  exact (forced ctx h sz g.big (not_or.mpr ⟨ne,uc⟩)).elim
    (eq A Set.subset_union_left h.ac) (eq B Set.subset_union_right h.bc)

lemma adjacent (ctx : Context G) {u : V} {D : Set V}
    (h : Parts G u A B) (g : Parts G v C D) (ne : u ≠ v) : G.Adj u v := by
  classical
  by_contra uv
  have sub : G.neighborSet v ⊆ G.neighborSet u := by
    rw [← g.un]
    exact Set.union_subset (outside ctx h g uv ne) (outside ctx h g.flip uv ne)
  obtain ⟨x,hx⟩ := Set.nonempty_of_ncard_ne_zero (show C.ncard ≠ 0 by rw [g.ac]; decide)
  obtain ⟨c,good,_⟩ := starColor ctx.hc v {x} (by simp [g.av hx]) (by simp) (by simp)
  obtain ⟨a,ha,e⟩ := covers ctx.hc good (c u)
  exact good ne ha.ne.symm (sub ha) e.symm

lemma noCross (ctx : Context G) {u : V} (h : Parts G u A B)
    (va : v ∈ A) (allB : ∀ b ∈ B, G.Adj v b) : False := by
  classical
  have vb : v ∉ B := Set.disjoint_left.mp h.ab va
  have ub : u ∉ B := fun t => h.out (.inr t)
  let S := insert u (insert v B)
  have sc : S.ncard = 6 := by
    have o : u ∉ insert v B := not_or.mpr ⟨(h.av va).ne,ub⟩
    rw [show S = insert u (insert v B) from rfl, Set.ncard_insert_of_notMem o,
      Set.ncard_insert_of_notMem vb,h.bc]
  have inner : Cl G (insert v B) := by
    rintro a (rfl|aa) b (rfl|bb) n
    · exact (n rfl).elim
    · exact allB b bb
    · exact (allB a aa).symm
    · exact h.cb aa bb n
  have star : ∀ x ∈ insert v B, G.Adj u x := by
    rintro x (rfl|t)
    · exact h.av va
    · exact h.flip.av t
  have outer : Cl G S := by
    rintro a (rfl|aa) b (rfl|bb) n
    · exact (n rfl).elim
    · exact star b bb
    · exact (star a aa).symm
    · exact inner aa bb n
  let e := (Fintype.equivFinOfCardEq (α := ↥S) (n := 6)
    (by rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,sc])).symm
  exact no6 ctx.hc ctx.hn ctx.sv (fun i => e i) fun i j n =>
    outer (e i).property (e j).property (fun eq => n (e.injective (Subtype.ext eq)))

lemma opposite (ctx : Context G) {u : V} {D : Set V}
    (h : Parts G u A B) (g : Parts G v C D) (va : v ∈ A) (uc : u ∈ C) :
    A ⊆ insert v D ∧ Disjoint B D := by
  have vd : v ∉ D := fun k => g.out (.inr k)
  have size : (insert v D).ncard = 5 := by rw [Set.ncard_insert_of_notMem vd,g.bc]
  have small := forced ctx h size g.flip.big
    (not_or.mpr ⟨(h.av va).ne,Set.disjoint_left.mp g.ab uc⟩)
  have vb := Set.disjoint_left.mp h.ab va
  have wi : ∃ x ∈ D, x ∉ A ∪ B := by
    by_contra! k
    exact noCross ctx g uc fun b hb => show b ∈ G.neighborSet u from h.un ▸ k b hb
  obtain ⟨z,zd,zn⟩ := wi
  have us : A ⊆ insert v D := small.resolve_right fun t =>
    noCross ctx h va fun b hb => g.flip.av ((t hb).resolve_left (fun e => vb (e ▸ hb)))
  refine ⟨us,?_⟩
  have za : z ∉ A := fun t => zn (.inl t)
  have eq := Set.eq_of_subset_of_ncard_le (show insert z A ⊆ insert v D from
    Set.insert_subset (.inr zd) us) (by rw [size, Set.ncard_insert_of_notMem za,h.ac])
  rw [Set.disjoint_left]
  intro x xb xd
  have e : x ∈ insert z A := eq.symm ▸ (show x ∈ insert v D from .inr xd)
  exact e.elim (fun ex => zn (.inr (ex ▸ xb))) (fun xa => Set.disjoint_left.mp h.ab xa xb)

lemma Span.split {S : Set V} (sp : Span G S x) (hy : y ∈ S) (ne : y ≠ x) :
    ∃ T ⊆ S, Span G T y ∧ x ∉ T ∧ ∃ a ∈ T, G.Adj x a := by
  obtain ⟨h,s⟩ := reach_span (G := G) (S := S \ {x}) (x := y) ⟨hy,ne⟩
  refine ⟨_,fun _ t => (s t).1,h,fun t => (s t).2 rfl,?_⟩
  by_contra! fail
  have r := (sp.change hy).2 (· ∈ Reach G (S \ {x}) y) h.1
    (fun a _ b hb e ha => by
      have bx : b ≠ x := by rintro rfl; exact fail a ha e.symm
      exact fun P py f => f a b ⟨hb,bx⟩ e (ha P py f)) x sp.1
  exact (s r).2 rfl

lemma span_minor {ι : Type} [Fintype ι] (n : Fintype.card ι = 4)
    (U : ι → Set V) (sp : ∀ i, ∃ x, Span G (U i) x)
    (dis : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (cl : ∀ i j, i ≠ j → Touch G (U i) (U j))
    (r : Fin 3 → V) (cr : ∀ i j, i ≠ j → G.Adj (r i) (r j))
    (out : ∀ i j, r i ∉ U j) (each : ∀ i j, ∃ a ∈ U j, G.Adj (r i) a) :
    IsMinor (⊤ : SimpleGraph (Fin 7)) G := by
  let F : Fin 3 ⊕ ι → Set V := Sum.elim (fun i => {r i}) U
  apply minor7 (by simp [n]) F
  · rintro (i|i)
    · exact ⟨_,span_one G _⟩
    · exact sp i
  · rintro (i|i) (j|j) ne
    · exact Set.disjoint_singleton.mpr (cr i j (fun e => ne (congrArg Sum.inl e))).ne
    · exact Set.disjoint_singleton_left.mpr (out i j)
    · exact Set.disjoint_singleton_right.mpr (out j i)
    · exact dis i j (fun e => ne (congrArg Sum.inr e))
  · have link (i j) : Touch G {r i} (U j) := ⟨_,rfl,each i j⟩
    rintro (i|i) (j|j) ne
    · exact ⟨_,rfl,_,rfl,cr i j (fun e => ne (congrArg Sum.inl e))⟩
    · exact link i j
    · exact (link j i).symm
    · exact cl i j (fun e => ne (congrArg Sum.inr e))

lemma threeGood {a : Fin 4 → V} {u : V} (inj : Function.Injective a)
    (sub : ∀ i, a i ∈ B) (ex : C ⊆ insert u B) (sz : B.ncard = 4) (cz : C.ncard = 4)
    :
    3 ≤ {i | a i ∈ C}.ncard := by
  have eq : Set.range a = B := Set.eq_of_subset_of_ncard_le
    (Set.range_subset_iff.mpr sub) (by rw [Set.ncard_range_of_injective inj,sz];simp)
  have incl : C ⊆ insert u (a '' {i | a i ∈ C}) := by
    intro x hx
    rcases ex hx with e|e
    · exact .inl e
    rw [← eq] at e
    obtain ⟨i,rfl⟩ := e
    exact .inr ⟨i,hx,rfl⟩
  have h := Set.ncard_le_ncard incl
  have b := Set.ncard_insert_le u (a '' {i | a i ∈ C})
  rw [Set.ncard_image_of_injective _ inj] at b
  omega

lemma adjBad (ctx : Context G) {u : V} {D : Set V} (h : Parts G u A B)
    (g : Parts G v C D) (va : v ∈ A) (uc : u ∈ C) : False := by
  classical
  obtain ⟨ad,bd⟩ := opposite ctx h g va uc
  obtain ⟨cb,_⟩ := opposite ctx g h uc va
  have uv := h.av va
  have dx : Disjoint (B ∪ D) ({u,v} : Set V) := by
    rw [Set.disjoint_left]
    rintro a (ab|dd) (rfl|eq)
    · exact h.out (.inr ab)
    · exact Set.disjoint_left.mp h.ab va (Set.mem_singleton_iff.mp eq ▸ ab)
    · exact Set.disjoint_left.mp g.ab uc dd
    · exact g.out (.inr (Set.mem_singleton_iff.mp eq ▸ dd))
  obtain ⟨S,sp,out,pw,hitB,hitD⟩ := linkFour ctx (Set.ncard_pair uv.ne) h.bc g.bc bd dx
  choose b bi bb using hitB
  choose d di dd using hitD
  have inj {f : Fin 4 → V} (mem : ∀ i, f i ∈ S i) : Function.Injective f := by
    intro i j e
    by_contra n
    exact Set.disjoint_left.mp (pw i j n) (mem i) (e.symm ▸ mem j)
  have good : ∃ i, b i ∈ C ∧ d i ∈ A := by
    by_contra! fail
    have dis : Disjoint {i | b i ∈ C} {i | d i ∈ A} :=
      Set.disjoint_left.mpr fun i => fail i
    have bound := Set.ncard_le_ncard (Set.subset_univ ({i | b i ∈ C} ∪ {i | d i ∈ A}))
    rw [Set.ncard_union_eq dis] at bound
    have x := threeGood (inj bi) bb cb h.bc g.ac
    have y := threeGood (inj di) dd ad g.bc h.ac
    have z : (Set.univ : Set (Fin 4)).ncard = 4 := by simp
    omega
  obtain ⟨t,bt,dt⟩ := good
  have db : d t ≠ b t := fun e => Set.disjoint_left.mp bd (bb t) (e ▸ dd t)
  obtain ⟨Y,ys,sy,yn,l⟩ := ((sp t).choose_spec.change (bi t)).split (di t) db
  let U := fun i => if i = t then Y else S i
  have sub : ∀ i, U i ⊆ S i := by
    intro i
    by_cases e : i = t
    · subst i; simpa [U] using ys
    · simp [U,e]
  have dm : ∀ i, d i ∈ U i := by
    intro i
    by_cases e : i = t
    · subst i; simpa [U] using sy.1
    · simpa [U,e] using di i
  have bm : ∀ i, i ≠ t → b i ∈ U i := fun i n => by simpa [U,n] using bi i
  have ub := h.flip.av (bb t)
  have vb := g.av bt
  let r : Fin 3 → V := ![u,v,b t]
  apply ctx.hn
  refine span_minor (by simp) U ?_ ?_ ?_ r ?_ ?_ ?_
  · intro i
    by_cases e : i = t
    · subst i; exact ⟨_,by simpa [U] using sy⟩
    · simpa [U,e] using sp i
  · exact fun i j n => (pw i j n).mono (sub i) (sub j)
  · exact fun i j n => ⟨_,dm i,_,dm j,g.cb (dd i) (dd j) ((inj di).ne n)⟩
  · intro i j n
    fin_cases i <;> fin_cases j <;> first | exact (n rfl).elim | assumption | apply SimpleGraph.Adj.symm; assumption
  · intro i j
    fin_cases i
    · exact fun m => Set.disjoint_left.mp (out j) (sub j m) (.inl rfl)
    · exact fun m => Set.disjoint_left.mp (out j) (sub j m) (.inr rfl)
    · by_cases e : j = t
      · subst j
        change b t ∉ U t
        simpa [U] using yn
      exact fun m => Set.disjoint_left.mp (pw j t e) (sub j m) (bi t)
  · intro i j
    fin_cases i
    · by_cases e : j = t
      · subst j; exact ⟨_,dm t,h.av dt⟩
      exact ⟨_,bm j e,h.flip.av (bb j)⟩
    · exact ⟨_,dm j,g.flip.av (dd j)⟩
    · by_cases e : j = t
      · subst j
        change ∃ a ∈ U t, G.Adj (b t) a
        simpa [U] using l
      exact ⟨_,bm j e,h.cb (bb t) (bb j) ((inj bi).ne (Ne.symm e))⟩

theorem target (ctx : Context G) : {v : V | (G.neighborSet v).ncard = 8}.ncard ≤ 1 := by
  apply Set.ncard_le_one_iff_subsingleton.mpr
  intro u hu v hv
  by_contra ne
  obtain ⟨A,B,h⟩ := layout ctx hu
  obtain ⟨C,D,g⟩ := layout ctx hv
  have uv := adjacent ctx h g ne
  have va : v ∈ A ∪ B := h.un.symm ▸ (show v ∈ G.neighborSet u from uv)
  have uc : u ∈ C ∪ D := g.un.symm ▸ (show u ∈ G.neighborSet v from uv.symm)
  rcases va with va|vb <;> rcases uc with uc|ud
  · exact adjBad ctx h g va uc
  · exact adjBad ctx h g.flip va ud
  · exact adjBad ctx h.flip g vb uc
  · exact adjBad ctx h.flip g.flip vb ud
end

-- Seven-connectivity. We use the list argument of Lafferty, Liu, Rolek
-- and Yu (§3), economizing on shared colors for separators of size six.
namespace Walls
abbrev Col := Fin 7
variable {S A B U W : Set V}

def Proper (G : SimpleGraph V) (A : Set V) (c : V → Col) : Prop :=
  ∀ ⦃a b⦄, a ∈ A → b ∈ A → G.Adj a b → c a ≠ c b

def Full (G : SimpleGraph V) (S A : Set V) : Prop :=
  ∃ T ⊆ A \ S, (∃ x, Span G T x) ∧ ∀ a ∈ S, ∃ b ∈ T, G.Adj a b

structure Wall (G : SimpleGraph V) (S A B : Set V) : Prop where
  meet : ∀ a, a ∈ S ↔ a ∈ A ∧ a ∈ B
  cover : ∀ a b, G.Adj a b → (a ∈ A ∧ b ∈ A) ∨ (a ∈ B ∧ b ∈ B)
  left : Full G S A
  right : Full G S B

lemma Wall.symm (h : Wall G S A B) : Wall G S B A :=
  ⟨fun a => (h.meet a).trans and_comm, fun a b e => (h.cover a b e).symm,h.right,h.left⟩

lemma closeReach {a b : V} (ha : a ∈ Reach G S x) (hb : b ∈ S) (e : G.Adj a b) :
    b ∈ Reach G S x := fun P p f => f a b hb e (ha P p f)

lemma reach_eq {z : V} (hx : x ∈ S) (hy : y ∈ S) (p : z ∈ Reach G S x)
    (q : z ∈ Reach G S y) : Reach G S x = Reach G S y := by
  have aux {a b : V} (ha : a ∈ S) (u : z ∈ Reach G S a) (v : z ∈ Reach G S b) :
      Reach G S a ⊆ Reach G S b :=
    let sp := ((reach_span (G := G) ha).1.change u)
    sp.2 (· ∈ Reach G S b) v fun _ _ _ hb e t => closeReach t ((reach_span ha).2 hb) e
  exact Set.Subset.antisymm (aux hx p q) (aux hy q p)

def Cut (G : SimpleGraph V) (S : Set V) :=
  ∃ x ∉ S, ∃ y ∉ S, y ∉ Reach G Sᶜ x

lemma wall_of_cut [Fintype V] (bad : ¬ Seven G) :
    ∃ S A B : Set V, S.ncard ≤ 6 ∧ Wall G S A B := by
  classical
  unfold Seven at bad
  push Not at bad
  obtain ⟨T,sz,fail⟩ := bad
  have ct : Cut G T := by
    by_contra! no
    apply fail
    intro a b
    have sub : Reach G Tᶜ a.val = Tᶜ := by
      apply Set.Subset.antisymm (reach_span a.property).2
      intro z hz
      exact of_not_not fun h => no ⟨a,a.property,z,hz,h⟩
    have sp := (reach_span (G := G) a.property).1
    rw [sub] at sp
    exact sp.connected.preconnected a b
  obtain ⟨S,cs,mn⟩ := {s | Cut G s}.exists_min_image Set.ncard (Set.toFinite _) ⟨T,ct⟩
  have small := (mn T ct).trans sz
  obtain ⟨a,ha,b,hb,no⟩ := cs
  let R (x : V) := Reach G Sᶜ x
  have full : ∀ x ∉ S, ∀ y ∉ S, y ∉ R x → ∀ s ∈ S, ∃ z ∈ R x, G.Adj s z := by
    intro x hx y hy out s hs
    by_contra! none
    have sub : Reach G (S \ {s})ᶜ x ⊆ R x := by
      intro z hz
      refine hz (· ∈ R x) ((reach_span (G := G) (S := Sᶜ) hx).1.1) ?_
      intro u v hv e hu
      refine closeReach hu (fun h => hv ⟨h,?_⟩) e
      rintro rfl
      exact none u hu e.symm
    have diff := mn (S \ {s}) ⟨x,fun h => hx h.1,y,fun h => hy h.1,fun h => out (sub h)⟩
    exact diff.not_gt (Set.ncard_lt_ncard ⟨Set.sdiff_subset,fun e => (e hs).2 rfl⟩)
  have sa := reach_span (G := G) (S := Sᶜ) ha
  have sb := reach_span (G := G) (S := Sᶜ) hb
  have dis : ∀ z ∈ R b, z ∉ R a := by
    intro z hz u
    exact no ((reach_eq (S := Sᶜ) hb ha hz u) ▸ sb.1.1)
  refine ⟨S,S ∪ R a,(R a)ᶜ,small,?_,?_,?_,?_⟩
  · intro z
    exact ⟨fun hz => ⟨.inl hz,fun q => sa.2 q hz⟩,fun h => h.1.resolve_right h.2⟩
  · intro u v e
    by_cases hu : u ∈ R a
    · exact .inl ⟨.inr hu,or_iff_not_imp_left.mpr fun hv => closeReach hu hv e⟩
    by_cases hv : v ∈ R a
    · exact .inl ⟨or_iff_not_imp_left.mpr fun t => closeReach hv t e.symm,.inr hv⟩
    exact .inr ⟨hu,hv⟩
  · exact ⟨R a,fun _ h => ⟨.inr h,sa.2 h⟩,⟨a,sa.1⟩,full a ha b hb no⟩
  · have out : a ∉ R b := fun h => dis _ h sa.1.1
    exact ⟨R b,fun z h => ⟨dis z h,sb.2 h⟩,⟨b,sb.1⟩,full b hb a ha out⟩

lemma glue (h : Wall G S A B) (hc : IsCritical8 G) {c d : V → Col}
    (ca : Proper G A c) (db : Proper G B d)
    (same : ∀ a ∈ S, ∀ b ∈ S, c a = c b ↔ d a = d b) : False := by
  classical
  have ex (i : ↥(c '' S)) : ∃ x ∈ S, c x = i.val := i.property
  choose f fs fc using ex
  have inj : Function.Injective (fun i => d (f i)) := by
    intro i j e
    exact Subtype.ext ((fc i).symm.trans (((same _ (fs i) _ (fs j)).mpr e).trans (fc j)))
  obtain ⟨σ,p⟩ := Equiv.Perm.exists_extending_pair _ _ (Subtype.val_injective (p := (· ∈ c '' S))) inj
  let k (x : V) := if x ∈ A then σ (c x) else d x
  have la : ∀ x ∈ A, k x = σ (c x) := fun _ ha => if_pos ha
  have lb : ∀ x ∈ B, k x = d x := by
    intro x hb
    by_cases ha : x ∈ A
    · have hs := (h.meet x).mpr ⟨ha,hb⟩
      let i : ↥(c '' S) := ⟨_,x,hs,rfl⟩
      exact (la x ha).trans ((p i).trans ((same _ (fs i) x hs).mp (fc i)))
    · exact if_neg ha
  apply hc.1
  refine ⟨SimpleGraph.Coloring.mk k ?_⟩
  intro a b e
  rcases h.cover a b e with u|u
  · rw [la _ u.1,la _ u.2]
    exact σ.injective.ne (ca u.1 u.2 e)
  · rw [lb _ u.1,lb _ u.2]
    exact db u.1 u.2 e

structure System (G : SimpleGraph V) (S A : Set V) (t : V → Set V) : Prop where
  span : ∀ x ∈ S, Span G (t x) x
  inside : ∀ x ∈ S, t x ⊆ A
  partition : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ t x, z ∈ t y → t x = t y
  compat : ∀ x ∈ S, ∀ y ∈ S, t x = t y → ¬ G.Adj x y

lemma contract [Fintype V] (h : Wall G S A B) (hc : IsCritical8 G)
    {t : V → Set V} (sys : System G S A t) :
    ∃ d : V → Col, Proper G B d ∧
      (∀ x ∈ S, ∀ y ∈ S, t x = t y → d x = d y) ∧
      ∀ x ∈ S, ∀ y ∈ S, Touch G (t x) (t y) → t x ≠ t y → d x ≠ d y := by
  classical
  let f (x : V) := if x ∈ S then t x else {x}
  have sp : ∀ x, Span G (f x) x := by
    intro x
    unfold f
    split
    · exact sys.span x ‹_›
    · exact span_one G x
  have part : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ f x, z ∈ f y → f x = f y := by
    intro x hx y hy z hz hw
    by_cases a : x ∈ S <;> by_cases b : y ∈ S <;>
      simp only [f,a,b,if_true,if_false,Set.mem_singleton_iff] at hz hw ⊢
    · exact sys.partition x a y b z hz hw
    · subst z
      exact (b ((h.meet y).mpr ⟨sys.inside x a hz,hy⟩)).elim
    · subst z
      exact (a ((h.meet x).mpr ⟨sys.inside y b hw,hx⟩)).elim
    · rw [← hz,← hw]
  let D := f '' B
  let H : SimpleGraph D := {
    Adj := fun x y => x ≠ y ∧ Touch G x.val y.val
    symm := ⟨fun _ _ q => ⟨q.1.symm,q.2.symm⟩⟩
    loopless := ⟨fun _ e => e.1 rfl⟩ }
  have all : ∀ i : D, ∃ x ∈ B, f x = i.val := fun i => i.property
  have mi : IsMinor H G := by
    refine ⟨Subtype.val,?_,?_,?_,fun _ _ e => e.2⟩
    · rintro ⟨_,x,hx,rfl⟩
      exact ⟨x,(sp x).1⟩
    · rintro ⟨_,x,hx,rfl⟩
      exact (sp x).connected
    · rintro ⟨_,x,hx,rfl⟩ ⟨_,y,hy,rfl⟩ ne
      exact Set.disjoint_left.mpr fun z p q => ne (Subtype.ext (part x hx y hy z p q))
  have lt : D.ncard < (Set.univ : Set V).ncard := by
    obtain ⟨T,sub,⟨x,u⟩,_⟩ := h.left
    have nb : x ∉ B := fun hb => (sub u.1).2 ((h.meet x).mpr ⟨(sub u.1).1,hb⟩)
    exact lt_of_le_of_lt Set.ncard_image_le (Set.ncard_lt_ncard
      ⟨Set.subset_univ _,fun e => nb (e (Set.mem_univ _))⟩)
  have no : ¬ Nonempty (H ≃g G) := by
    rintro ⟨e⟩
    rw [Set.ncard_univ,← Nat.card_coe_set_eq, Nat.card_congr e.toEquiv] at lt
    exact lt.false
  obtain ⟨m⟩ := hc.2 D H mi no
  let d (x : V) := if hx : x ∈ B then m ⟨f x,x,hx,rfl⟩ else 0
  have neq : ∀ x ∈ B, ∀ y ∈ B, Touch G (f x) (f y) → f x ≠ f y → d x ≠ d y := by
    intro x hx y hy touch ne
    simp only [d,dif_pos hx,dif_pos hy]
    exact m.valid ⟨fun e => ne (congrArg Subtype.val e),touch⟩
  refine ⟨d,?_,?_,?_⟩
  · intro x y hx hy e
    refine neq x hx y hy ⟨x,(sp x).1,y,(sp y).1,e⟩ ?_
    intro eq
    by_cases a : x ∈ S <;> by_cases b : y ∈ S
    · exact sys.compat x a y b (by simpa [f,a,b] using eq) e
    · have mem := (sp x).1
      rw [eq,show f y = {y} from if_neg b] at mem
      exact e.ne mem
    all_goals
      have mem := (sp y).1
      rw [← eq,show f x = {x} from if_neg a] at mem
      exact e.ne.symm mem
  · intro x hx y hy eq
    simp only [d,dif_pos ((h.meet _).mp hx).2,dif_pos ((h.meet _).mp hy).2]
    exact congrArg m (Subtype.ext (by simpa [f,hx,hy] using eq))
  · intro x hx y hy
    simpa only [f,if_pos hx,if_pos hy] using neq x ((h.meet _).mp hx).2 y ((h.meet _).mp hy).2

def Indep (G : SimpleGraph V) (U : Set V) := ∀ a ∈ U, ∀ b ∈ U, ¬ G.Adj a b

structure Split (G : SimpleGraph V) (S U W : Set V) : Prop where
  small : S.ncard ≤ 6
  cover : S = U ∪ W
  dis : Disjoint U W
  ind : Indep G U
  max : ∀ T ⊆ S, Indep G T → T.ncard ≤ U.ncard

lemma Split.l (s : Split G S U W) : U ⊆ S := s.cover.symm ▸ Set.subset_union_left
lemma Split.r (s : Split G S U W) : W ⊆ S := s.cover.symm ▸ Set.subset_union_right

lemma Split.sum [Fintype V] (s : Split G S U W) : U.ncard + W.ncard ≤ 6 := by
  rw [← Set.ncard_union_eq s.dis,← s.cover]
  exact s.small

structure Mono (G : SimpleGraph V) (A U W : Set V) (c : V → Col) (r : Col) : Prop where
  proper : Proper G A c
  constU : ∀ x ∈ U, c x = r
  avoid : r ∉ c '' W

lemma initial [Fintype V] (h : Wall G S A B) (hc : IsCritical8 G) (s : Split G S U W) :
    ∃ c r, Mono G B U W c r := by
  classical
  obtain ⟨T,sub,⟨z,sp⟩,link⟩ := h.left
  let t (a : V) := if a ∈ U then T ∪ U else {a}
  have li : ∀ a ∈ U, t a = T ∪ U := fun _ ha => if_pos ha
  have ri : ∀ a ∉ U, t a = {a} := fun _ ha => if_neg ha
  have miss : ∀ a ∈ S, a ∉ U → a ∉ T ∪ U :=
    fun a ha hu hx => hu (hx.resolve_left fun p => (sub p).2 ha)
  have sys : System G S A t := by
    constructor
    · intro x hx
      by_cases k : x ∈ U
      · rw [li x k]
        refine Span.change (x := z) ⟨.inl sp.1,?_⟩ (.inr k)
        intro P p f a ha
        have q := sp.2 P p (fun u hu v hv => f u (.inl hu) v (.inl hv))
        rcases ha with ht|hu
        · exact q a ht
        obtain ⟨b,hb,e⟩ := link a (s.l hu)
        exact f b (.inl hb) a (.inr hu) e.symm (q _ hb)
      rw [ri x k]
      exact span_one G x
    · intro x hx
      by_cases k : x ∈ U
      · rw [li x k]
        exact Set.union_subset (fun _ ht => (sub ht).1) fun _ hu => ((h.meet _).mp (s.l hu)).1
      rw [ri x k]
      exact Set.singleton_subset_iff.mpr ((h.meet _).mp hx).1
    · intro x hx y hy a ha hb
      by_cases k : x ∈ U <;> by_cases j : y ∈ U <;>
        simp only [t,k,j,if_true,if_false,Set.mem_singleton_iff] at ha hb ⊢
      · exact (miss y hy j (hb ▸ ha)).elim
      · exact (miss x hx k (ha ▸ hb)).elim
      · rw [← ha,← hb]
    · intro x hx y hy eq e
      by_cases k : x ∈ U <;> by_cases j : y ∈ U
      · exact s.ind x k y j e
      · rw [li x k,ri y j] at eq
        exact miss y hy j (eq.symm ▸ (show y ∈ ({y} : Set V) from rfl))
      · rw [ri x k,li y j] at eq
        exact miss x hx k (eq ▸ (show x ∈ ({x} : Set V) from rfl))
      rw [ri x k,ri y j] at eq
      exact e.ne (by simpa using eq)
  obtain ⟨c,ok,eq,ne⟩ := contract h hc sys
  by_cases emp : U.Nonempty
  · obtain ⟨x,hx⟩ := emp
    refine ⟨c,c x,ok,fun a ha => eq a (s.l ha) x (s.l hx) (by rw [li _ ha,li _ hx]),?_⟩
    rintro ⟨a,ha,e⟩
    have au := Set.disjoint_right.mp s.dis ha
    obtain ⟨b,hb,edge⟩ := link a (s.r ha)
    refine ne a (s.r ha) x (s.l hx) ?_ ?_ e
    · rw [ri _ au,li _ hx]
      exact ⟨a,rfl,b,.inl hb,edge⟩
    rw [ri _ au,li _ hx]
    intro u
    exact miss a (s.r ha) au (u ▸ (show a ∈ ({a} : Set V) from rfl))
  · have n : (c '' W).ncard < (Set.univ : Set Col).ncard := by
      have a := s.sum
      have b : (c '' W).ncard ≤ W.ncard := Set.ncard_image_le
      simp [Col]
      omega
    obtain ⟨r,_,nr⟩ := existsOutside n
    exact ⟨c,r,ok,fun x hx => (emp ⟨x,hx⟩).elim,nr⟩

def Best (G : SimpleGraph V) (A U W : Set V) (c : V → Col) (r : Col) :=
  Mono G A U W c r ∧ ∀ d, Mono G A U W d r → (d '' W).ncard ≤ (c '' W).ncard

lemma chooseBest [Fintype V] (h : Wall G S A B) (hc : IsCritical8 G) (s : Split G S U W) :
    ∃ c r, Best G B U W c r := by
  classical
  obtain ⟨c,r,hc⟩ := initial h hc s
  obtain ⟨d,hd,m⟩ := {d | Mono G B U W d r}.exists_max_image
    (fun d => (d '' W).ncard) (Set.toFinite _) ⟨c,hc⟩
  exact ⟨d,r,hd,m⟩

lemma rainbow {c : V → Col} {r : Col} (s : Split G S U W)
    (m : Mono G A U W c r) (i : Set.InjOn c W) :
    ∀ a ∈ S, ∀ b ∈ S, c a = c b ↔ a = b ∨ a ∈ U ∧ b ∈ U := by
  rw [s.cover]
  intro a ha b hb
  refine ⟨fun eq => ?_,?_⟩
  · rcases ha with ha|ha <;> rcases hb with hb|hb
    · exact .inr ⟨ha,hb⟩
    · exact (m.avoid ⟨b,hb,eq.symm.trans (m.constU _ ha)⟩).elim
    · exact (m.avoid ⟨a,ha,eq.trans (m.constU _ hb)⟩).elim
    · exact .inl (i ha hb eq)
  rintro (rfl|⟨u,v⟩)
  · rfl
  exact (m.constU _ u).trans (m.constU _ v).symm

/-
Only classes that can merge in the coloring of the opposite side
need the shared color. When U has size two, a nonsingleton class
cannot merge with another class. When U has size at least three,
at most two colors occur on W. In both cases Flex has size at most two.
-/

variable {c : V → Col} {r : Col}

lemma fit (D E : Set Col) (le : D.ncard ≤ E.ncard) :
    ∃ f : Col → Col, Set.InjOn f D ∧ ∀ x ∈ D, f x ∈ E := by
  classical
  have card : Fintype.card D ≤ Fintype.card E := by
    simpa only [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] using
      (show Nat.card D ≤ Nat.card E by simpa only [Nat.card_coe_set_eq] using le)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le card
  refine ⟨fun i => if h : i ∈ D then (f ⟨i,h⟩).val else 0,?_,?_⟩
  · intro x hx y hy e
    simp only [dif_pos hx,dif_pos hy] at e
    exact congrArg Subtype.val (f.injective (Subtype.ext e))
  · intro x hx
    simp only [dif_pos hx]
    exact (f _).property

def Big (W : Set V) (c : V → Col) : Set Col := {i | 2 ≤ (fiber W c i).ncard}
def Flex (U W : Set V) (c : V → Col) : Set Col :=
  {i | i ∈ c '' W ∧ (3 ≤ U.ncard ∨ i ∉ Big W c)}

lemma nbig [Fintype V] (W : Set V) (c : V → Col) :
    (c '' W).ncard + (Big W c).ncard ≤ W.ncard := by
  classical
  have cnt (T : Set Col) : T.ncard = ∑ i : Col, if i ∈ T then 1 else 0 := by
    rw [Set.ncard_eq_toFinset_card',Finset.sum_boole]
    simp
  rw [cnt,cnt,← Finset.sum_add_distrib,nsum W c]
  refine Finset.sum_le_sum fun i _ => ?_
  have pos (h : i ∈ c '' W) : 1 ≤ (fiber W c i).ncard := by
    obtain ⟨x,hx,e⟩ := h
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨x,hx,e⟩
  by_cases m : i ∈ c '' W <;> by_cases k : i ∈ Big W c <;> simp only [m,k,if_true,if_false] <;> unfold Big at k <;> simp only [Set.mem_ofPred_eq] at k <;> first | exact pos m | omega

lemma big_sub [Fintype V] : Big W c ⊆ c '' W := by
  intro i hi
  obtain ⟨x,hx,e⟩ := (Set.ncard_pos (Set.toFinite _)).mp (lt_of_lt_of_le (by decide : 0 < 2)
    (show 2 ≤ (fiber W c i).ncard from hi))
  exact ⟨x,hx,e⟩

lemma mono_bound [Fintype V] (s : Split G S U W) (h : Wall G S A B)
    (m : Mono G A U W c r) (i : Col) : (fiber W c i).ncard ≤ U.ncard := by
  refine s.max _ (fun _ a => s.r a.1) ?_
  rintro x ⟨hx,ex⟩ y ⟨hy,ey⟩ e
  exact m.proper ((h.meet _).mp (s.r hx)).1 ((h.meet _).mp (s.r hy)).1 e (ex.trans ey.symm)

lemma low [Fintype V] (s : Split G S U W) (h : Wall G S A B)
    (m : Mono G A U W c r) (fail : ¬ Set.InjOn c W) :
    (Flex U W c).ncard ≤ 2 ∧ 2 ≤ U.ncard := by
  classical
  obtain ⟨x,hx,y,hy,e,n⟩ : ∃ x ∈ W, ∃ y ∈ W, c x = c y ∧ x ≠ y := by
    by_contra! f
    exact fail fun a ha b hb eq => f a ha b hb eq
  have b : c x ∈ Big W c := by
    change 2 ≤ (fiber W c (c x)).ncard
    rw [← Set.ncard_pair n]
    exact Set.ncard_le_ncard (Set.insert_subset ⟨hx,rfl⟩ (Set.singleton_subset_iff.mpr ⟨hy,e.symm⟩))
  have u := le_trans (show 2 ≤ (fiber W c (c x)).ncard from b) (mono_bound s h m _)
  have nb := nbig W c
  have pos : 0 < (Big W c).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨_,b⟩
  have su := s.sum
  refine ⟨?_,u⟩
  by_cases a : 3 ≤ U.ncard
  · have := Set.ncard_le_ncard (show Flex U W c ⊆ c '' W from fun _ p => p.1)
    omega
  have := Set.ncard_le_ncard (show Flex U W c ⊆ c '' W \ Big W c from
    fun _ p => ⟨p.1,p.2.resolve_left a⟩)
  have := Set.ncard_sdiff_add_ncard_of_subset (big_sub (W := W) (c := c))
  omega

structure Palette (U W : Set V) (c : V → Col) (r : Col) where
  L : Col → Set Col
  D : Set Col
  z : Col
  room : U.ncard ≤ Dᶜ.ncard
  away : r ∉ D
  inside : ∀ i ∈ c '' W, L i ⊆ D
  self : ∀ i ∈ c '' W, i ∈ L i
  priv : ∀ i ∈ c '' W, ∀ j ∈ c '' W, i ∈ L j → i = j
  share : ∀ i ∈ c '' W, z ∈ L i ↔ i ∈ Flex U W c
  fresh : z ∉ c '' W
  pad : ∀ i ∈ Big W c, ∃ f ∈ L i, f ∉ c '' W ∧ ∀ j ∈ c '' W, f ∈ L j → i = j

lemma palette [Fintype V] (s : Split G S U W)
    (m : Mono G A U W c r) (u : 2 ≤ U.ncard) : Nonempty (Palette U W c r) := by
  classical
  let I := c '' W
  let J := Big W c
  have cnt : I.ncard + J.ncard ≤ W.ncard := nbig _ _
  have a := s.sum
  have n : J.ncard ≤ (insert r I)ᶜ.ncard := by
    rw [Set.ncard_compl,Set.ncard_insert_of_notMem m.avoid]
    simp only [Col, Nat.card_eq_fintype_card,Fintype.card_fin]
    change (Big W c).ncard ≤ 7 - (I.ncard + 1)
    unfold J at cnt
    omega
  obtain ⟨f,inj,out⟩ := fit _ _ n
  have neq (i) (hi : i ∈ J) : f i ≠ r ∧ f i ∉ I := by
    simpa [Set.mem_compl_iff] using out i hi
  let D := I ∪ (f '' J)
  have bd : D.ncard ≤ W.ncard :=
    (Set.ncard_union_le _ _).trans ((Nat.add_le_add_left Set.ncard_image_le _).trans cnt)
  have nr : r ∉ D := by
    rintro (w|⟨i,hi,e⟩)
    · exact m.avoid w
    · exact (neq i hi).1 e
  have small : (insert r D).ncard < (Set.univ : Set Col).ncard := by
    rw [Set.ncard_insert_of_notMem nr]
    simp only [Set.ncard_univ,Col,Nat.card_eq_fintype_card,Fintype.card_fin]
    omega
  obtain ⟨z,_,zn⟩ := existsOutside small
  have zu : z ≠ r ∧ z ∉ D := by simpa using zn
  have zi : z ∉ I := fun k => zu.2 (.inl k)
  let L (i : Col) : Set Col := {x | x = i ∨ (i ∈ J ∧ x = f i) ∨ (i ∈ Flex U W c ∧ x = z)}
  refine ⟨L,insert z D,z,?_,?_,?_,?_,?_,?_,zi,?_⟩
  · rw [Set.ncard_compl,Set.ncard_insert_of_notMem zu.2]
    simp only [Col,Nat.card_eq_fintype_card,Fintype.card_fin]
    omega
  · exact fun h => nr (h.resolve_left zu.1.symm)
  · rintro i hi t (rfl|⟨j,rfl⟩|⟨_,rfl⟩)
    · exact .inr (.inl hi)
    · exact .inr (.inr ⟨i,j,rfl⟩)
    · exact .inl rfl
  · exact fun _ _ => .inl rfl
  · rintro i hi j hj (e|⟨k,e⟩|⟨_,e⟩)
    · exact e
    · exact ((neq j k).2 (e ▸ hi)).elim
    · exact (zi (e ▸ hi)).elim
  · intro i hi
    refine ⟨?_,fun k => .inr (.inr ⟨k,rfl⟩)⟩
    rintro (e|⟨k,e⟩|⟨k,_⟩)
    · exact (zi (e.symm ▸ hi)).elim
    · exact (zu.2 (.inr ⟨i,k,e.symm⟩)).elim
    · exact k
  · intro i hi
    refine ⟨f i,.inr (.inl ⟨hi,rfl⟩),(neq i hi).2,?_⟩
    rintro j hj (e|⟨k,e⟩|⟨_,e⟩)
    · exact ((neq i hi).2 (e.symm ▸ hj)).elim
    · exact inj hi k e
    · exact (zu.2 (.inr ⟨i,hi,e⟩)).elim

lemma kempeFull [Fintype V] (s : Split G S U W) (h : Wall G S A B)
    (m : Best G A U W c r) {i f : Col} (hi : i ∈ c '' W) (nf : f ∉ c '' W)
    (fr : f ≠ r) {x : V} (hx : x ∈ W) (ex : c x = i) :
    fiber W c i ⊆ Reach G {a | a ∈ A ∧ (c a = i ∨ c a = f)} x := by
  classical
  let D : Set V := {a | a ∈ A ∧ (c a = i ∨ c a = f)}
  let T := Reach G D x
  obtain ⟨sp,sub⟩ := reach_span (G := G) (S := D) (x := x)
    ⟨((h.meet _).mp (s.r hx)).1,.inl ex⟩
  rintro y ⟨hy,ey⟩
  by_contra no
  let d (a : V) := if a ∈ T then Equiv.swap i f (c a) else c a
  have step (a b) (p : a ∈ T) (q : b ∉ T) (hb : b ∈ A) (e : G.Adj a b) : d a ≠ d b := by
    have bi : c b ≠ i := fun k => q (closeReach p ⟨hb,.inl k⟩ e)
    have bf : c b ≠ f := fun k => q (closeReach p ⟨hb,.inr k⟩ e)
    simp only [d,if_pos p,if_neg q]
    rw [← (Equiv.swap_apply_of_ne_of_ne bi bf)]
    exact (Equiv.swap i f).injective.ne (m.1.proper (sub p).1 hb e)
  have du (a) (ha : a ∈ U) : d a = r := by
    have ir : i ≠ r := fun k => m.1.avoid (k ▸ hi)
    simp [d,m.1.constU _ ha,Equiv.swap_apply_of_ne_of_ne ir.symm fr.symm]
  have ok : Mono G A U W d r := by
    refine ⟨?_,du,?_⟩
    · intro a b ha hb e
      by_cases p : a ∈ T <;> by_cases q : b ∈ T
      · simp only [d,if_pos p,if_pos q]
        exact (Equiv.swap i f).injective.ne (m.1.proper ha hb e)
      · exact step a b p q hb e
      · exact (step b a q p ha e.symm).symm
      · simpa [d,p,q] using m.1.proper ha hb e
    · rintro ⟨a,ha,e⟩
      by_cases p : a ∈ T
      · have ai := (sub p).2.resolve_right fun eq => nf ⟨a,ha,eq⟩
        exact fr (by simpa [d,p,ai] using e)
      exact m.1.avoid ⟨a,ha,by simpa [d,p] using e⟩
  apply (m.2 d ok).not_gt
  refine Set.ncard_lt_ncard ?_
  constructor
  · rintro j ⟨a,ha,rfl⟩
    by_cases p : a ∈ T
    · have ai := (sub p).2.resolve_right fun eq => nf ⟨a,ha,eq⟩
      exact ⟨y,hy,by simpa only [d,if_neg (show y ∉ T from no)] using ey.trans ai.symm⟩
    exact ⟨a,ha,if_neg p⟩
  · intro u
    exact nf (u ⟨x,hx,by simp [d,show x ∈ T from sp.1,ex]⟩)

variable {P : Palette U W c r} {t : Col → Set V}

structure Cores (G : SimpleGraph V) (A W : Set V) (c : V → Col) (L : Col → Set Col)
    (t : Col → Set V) : Prop where
  root : ∀ x ∈ W, x ∈ t (c x)
  span : ∀ i ∈ c '' W, ∃ x, Span G (t i) x
  loc : ∀ i ∈ c '' W, ∀ x ∈ t i, x ∈ A ∧ c x ∈ L i
  dis : ∀ i ∈ c '' W, ∀ j ∈ c '' W, ∀ x ∈ t i, x ∈ t j → i = j

lemma seeds [Fintype V] (s : Split G S U W) (h : Wall G S A B)
    (m : Best G A U W c r) (P : Palette U W c r) : ∃ t, Cores G A W c P.L t := by
  classical
  have one (i : Col) : ∃ T : Set V, i ∈ c '' W →
      fiber W c i ⊆ T ∧ (∃ x, Span G T x) ∧
      ∀ a ∈ T, (a ∈ A ∧ c a ∈ P.L i) ∧ ∀ j ∈ c '' W, c a ∈ P.L j → i = j := by
    by_cases hi : i ∈ c '' W
    swap
    · exact ⟨∅,fun k => (hi k).elim⟩
    obtain ⟨x,hx,ex⟩ := show ∃ x ∈ W, c x = i from hi
    have ax := ((h.meet _).mp (s.r hx)).1
    by_cases b : i ∈ Big W c
    · obtain ⟨f,hf,nf,pf⟩ := P.pad i b
      have fr : f ≠ r := fun e => P.away (e ▸ P.inside i hi hf)
      obtain ⟨sp,sub⟩ := reach_span (G := G) (S := {a | a ∈ A ∧ (c a = i ∨ c a = f)})
        (x := x) ⟨ax,.inl ex⟩
      refine ⟨_,fun _ => ⟨kempeFull s h m hi nf fr hx ex,⟨x,sp⟩,?_⟩⟩
      intro a ha
      obtain ⟨p,q⟩ := sub ha
      rcases q with e|e
      · rw [e]
        exact ⟨⟨p,P.self i hi⟩,P.priv i hi⟩
      rw [e]
      exact ⟨⟨p,hf⟩,pf⟩
    refine ⟨{x},fun _ => ⟨?_,⟨x,span_one G x⟩,?_⟩⟩
    · rintro a ⟨ha,ea⟩
      change a = x
      by_contra e
      apply b
      change 2 ≤ (fiber W c i).ncard
      rw [← Set.ncard_pair e]
      exact Set.ncard_le_ncard (Set.insert_subset ⟨ha,ea⟩ (Set.singleton_subset_iff.mpr ⟨hx,ex⟩))
    · rintro a rfl
      rw [ex]
      exact ⟨⟨ax,P.self i hi⟩,P.priv i hi⟩
  choose t ht using one
  exact ⟨t,fun x hx => (ht _ ⟨x,hx,rfl⟩).1 ⟨hx,rfl⟩,
    fun i hi => (ht i hi).2.1,fun i hi a ha => ((ht i hi).2.2 a ha).1,
    fun i hi j hj a ha hb => ((ht i hi).2.2 a ha).2 j hj ((ht j hj).2.2 a hb).1.2⟩

/-
Maximize the union of the cores inside their allowed color lists.
A vertex left outside a core and all the other cores cannot have a
color in its list if it has a neighbor in it.
-/

def Rest (A W : Set V) (c : V → Col) (t : Col → Set V) :=
  {x | x ∈ A ∧ ∀ i ∈ c '' W, x ∉ t i}

def ClosedC (G : SimpleGraph V) (A W : Set V) (c : V → Col) (L : Col → Set Col)
    (t : Col → Set V) :=
  ∀ i ∈ c '' W, ∀ x ∈ t i, ∀ y ∈ Rest A W c t, G.Adj x y → c y ∉ L i

lemma grow [Fintype V] (s : Split G S U W) (h : Wall G S A B)
    (m : Best G A U W c r) (P : Palette U W c r) :
    ∃ t, Cores G A W c P.L t ∧ ClosedC G A W c P.L t := by
  classical
  obtain ⟨u,hu⟩ := seeds s h m P
  obtain ⟨t,ht,mn⟩ := {t | Cores G A W c P.L t}.exists_min_image
    (fun t => (Rest A W c t).ncard) (Set.toFinite _) ⟨u,hu⟩
  change Cores G A W c P.L t at ht
  refine ⟨t,ht,?_⟩
  intro i hi x hx y hy e k
  let f (j) := if j = i then insert y (t j) else t j
  have inc (j) : t j ⊆ f j := by
    unfold f
    split
    · exact Set.subset_insert _ _
    exact Set.Subset.rfl
  have mem (j a) (ha : a ∈ f j) : a ∈ t j ∨ a = y ∧ j = i := by
    by_cases eq : j = i
    · rw [show f j = insert y (t j) from if_pos eq] at ha
      exact ha.elim (fun p => .inr ⟨p,eq⟩) Or.inl
    exact .inl (by simpa [f,eq] using ha)
  have hf : Cores G A W c P.L f := by
    refine ⟨fun a ha => inc _ (ht.root a ha),?_,?_,?_⟩
    · intro j hj
      obtain ⟨a,q⟩ := ht.span _ hj
      by_cases eq : j = i
      · subst j
        rw [show f i = insert y (t i) from if_pos rfl]
        refine ⟨a,.inr q.1,?_⟩
        intro R init step b hb
        have p := q.2 R init (fun v hv w hw => step v (.inr hv) w (.inr hw))
        rcases hb with rfl|hb
        · exact step x (.inr hx) _ (.inl rfl) e (p _ hx)
        exact p _ hb
      exact ⟨a,by simpa [f,eq] using q⟩
    · intro j hj a ha
      rcases mem j a ha with p|⟨rfl,rfl⟩
      · exact ht.loc _ hj _ p
      exact ⟨hy.1,k⟩
    · intro j hj l hl a ha hb
      rcases mem j a ha with p|⟨rfl,p⟩ <;> rcases mem l _ hb with q|⟨eqy,q⟩
      · exact ht.dis _ hj _ hl _ p q
      · exact (hy.2 _ hj (eqy ▸ p)).elim
      · exact (hy.2 _ hl q).elim
      · exact p.trans q.symm
  apply (mn f hf).not_gt
  refine Set.ncard_lt_ncard ?_
  refine ⟨fun a ha => ⟨ha.1,fun j hj p => ha.2 j hj (inc j p)⟩,fun sub => ?_⟩
  exact (sub hy).2 _ hi (by simp [f])

def Pieces (W R : Set V) (G : SimpleGraph V) (c : V → Col) (t : Col → Set V) (x : V) : Set V :=
  open Classical in if x ∈ W then t (c x) else Reach G R x

lemma inRest (h : Wall G S A B) (s : Split G S U W)
    (m : Mono G A U W c r) (q : Cores G A W c P.L t) :
    U ⊆ Rest A W c t := by
  refine fun a ha => ⟨((h.meet _).mp (s.l ha)).1,?_⟩
  intro i hi k
  exact P.away ((m.constU _ ha) ▸ P.inside _ hi (q.loc _ hi _ k).2)

lemma pieces (h : Wall G S A B) (s : Split G S U W)
    (m : Mono G A U W c r) (q : Cores G A W c P.L t) :
    System G S A (Pieces W (Rest A W c t) G c t) := by
  classical
  let R := Rest A W c t
  have rst := inRest h s m q
  have wa (x) (hx : x ∈ W) : c x ∈ c '' W := ⟨_,hx,rfl⟩
  have nw (x) (hx : x ∈ U) := Set.disjoint_left.mp s.dis hx
  have sp : ∀ x ∈ S, Span G (Pieces W R G c t x) x := by
    rw [s.cover]
    rintro x (u|w)
    · simpa [Pieces,nw x u,R] using (reach_span (G := G) (rst u)).1
    obtain ⟨_,v⟩ := q.span _ (wa x w)
    simpa [Pieces,w] using v.change (q.root x w)
  refine ⟨sp,?_,?_,?_⟩
  · rw [s.cover]
    rintro x (u|w)
    · simp only [Pieces,if_neg (nw _ u)]
      exact fun _ ha => ((reach_span (G := G) (rst u)).2 ha).1
    simp only [Pieces,if_pos w]
    exact fun _ ha => (q.loc _ (wa _ w) _ ha).1
  · rw [s.cover]
    rintro x (a|a) y (b|b) z p v
    · simp only [Pieces,if_neg (nw _ a),if_neg (nw _ b)] at p v ⊢
      exact reach_eq (rst a) (rst b) p v
    · simp only [Pieces,if_neg (nw _ a),if_pos b] at p v
      exact (((reach_span (G := G) (rst a)).2 p).2 _ (wa _ b) v).elim
    · simp only [Pieces,if_pos a,if_neg (nw _ b)] at p v
      exact (((reach_span (G := G) (rst b)).2 v).2 _ (wa _ a) p).elim
    · simp only [Pieces,if_pos a,if_pos b] at p v ⊢
      rw [q.dis _ (wa _ a) _ (wa _ b) z p v]
  · intro x hx y hy eq e
    have p := (sp _ hx).1
    have v := (sp _ hy).1
    rw [show Pieces W R G c t x = _ from eq] at p
    refine m.proper ((h.meet _).mp hx).1 ((h.meet _).mp hy).1 e ?_
    rw [s.cover] at hx hy
    rcases hx with a|a <;> rcases hy with b|b
    · exact (m.constU _ a).trans (m.constU _ b).symm
    · simp only [Pieces,if_pos b] at p
      exact ((rst a).2 _ (wa _ b) p).elim
    · simp only [Pieces,if_neg (nw _ b)] at p
      exact (((reach_span (G := G) (rst b)).2 p).2 _ (wa _ a) (q.root _ a)).elim
    · simp only [Pieces,if_pos b] at p
      exact q.dis _ (wa _ a) _ (wa _ b) _ (q.root x a) p

def Shared (W : Set V) (c d : V → Col) (x : V) :=
  ∃ y ∈ W, d y = d x ∧ c y ≠ c x

lemma flexible [Fintype V] (s : Split G S U W) (h : Wall G S A B)
    {d : V → Col} (db : Proper G B d)
    (unif : ∀ a ∈ W, ∀ b ∈ W, c a = c b → d a = d b)
    (x : V) (hx : x ∈ W) (big : Shared W c d x) : c x ∈ Flex U W c := by
  obtain ⟨y,hy,e,n⟩ := big
  refine ⟨⟨_,hx,rfl⟩,or_iff_not_imp_right.mpr fun nn => ?_⟩
  have b : 2 ≤ (fiber W c (c x)).ncard := of_not_not nn
  have sub : insert y (fiber W c (c x)) ⊆ fiber W d (d x) := by
    rintro a (rfl|⟨ha,k⟩)
    · exact ⟨hy,e⟩
    exact ⟨ha,unif a ha x hx k⟩
  have up : (fiber W d (d x)).ncard ≤ U.ncard := by
    refine s.max _ (fun _ p => s.r p.1) ?_
    rintro a ⟨ha,p⟩ v ⟨hv,q⟩ edge
    exact db ((h.meet _).mp (s.r ha)).2 ((h.meet _).mp (s.r hv)).2 edge (p.trans q.symm)
  have := (Set.ncard_le_ncard sub).trans up
  rw [Set.ncard_insert_of_notMem (fun k => n k.2)] at this
  omega

structure Code (S W : Set V) (c d : V → Col) (L : Col → Set Col) (f : Col → Col) : Prop where
  inj : Set.InjOn f (d '' S)
  val : ∀ x ∈ W, f (d x) ∈ L (c x)
  hit : ∀ y ∈ S, ∀ x ∈ W, f (d y) ∈ L (c x) → d y = d x

lemma coding [Fintype V] (s : Split G S U W) (h : Wall G S A B)
    (card : (Flex U W c).ncard ≤ 2) (P : Palette U W c r)
    {d : V → Col} (db : Proper G B d)
    (unif : ∀ a ∈ W, ∀ b ∈ W, c a = c b → d a = d b) :
    ∃ f, Code S W c d P.L f := by
  classical
  have get (i : Col) : ∃ x : Option V, i ∈ d '' W →
      ∃ a ∈ W, d a = i ∧ x = some a := by
    by_cases hi : i ∈ d '' W
    · obtain ⟨a,ha,rfl⟩ := hi
      exact ⟨some a,fun _ => ⟨a,ha,rfl,rfl⟩⟩
    exact ⟨none,fun m => (hi m).elim⟩
  choose w hw using get
  obtain ⟨g,gi,go⟩ := fit (d '' U) P.Dᶜ (le_trans Set.ncard_image_le P.room)
  let col (a : V) := if Shared W c d a then P.z else c a
  let f (i : Col) := if i ∈ d '' W then (w i).elim 0 col else g i
  have cw (x) (hx : x ∈ W) : f (d x) = col x := by
    have mem : d x ∈ d '' W := ⟨_,hx,rfl⟩
    obtain ⟨a,ha,e,k⟩ := hw _ mem
    simp only [f,if_pos mem,k,Option.elim_some]
    by_cases u : c x = c a
    · have iff : Shared W c d a ↔ Shared W c d x := by unfold Shared; rw [e,u]
      simp only [col,iff,u]
    have v : Shared W c d a := ⟨_,hx,e.symm,u⟩
    have t : Shared W c d x := ⟨_,ha,e,Ne.symm u⟩
    simp [col,v,t]
  have val (x) (hx : x ∈ W) : f (d x) ∈ P.L (c x) := by
    rw [cw _ hx]
    unfold col
    split
    · exact (P.share _ ⟨x,hx,rfl⟩).mpr (flexible s h db unif x hx ‹_›)
    exact P.self _ ⟨x,hx,rfl⟩
  have hit : ∀ y ∈ S, ∀ x ∈ W, f (d y) ∈ P.L (c x) → d y = d x := by
    intro y hy x hx mem
    have cx : c x ∈ c '' W := ⟨_,hx,rfl⟩
    by_cases wy : d y ∈ d '' W
    · obtain ⟨a,ha,e⟩ := wy
      rw [← e,cw _ ha] at mem
      rw [← e]
      unfold col at mem
      split at mem
      next t =>
        have fa := flexible s h db unif a ha t
        obtain ⟨b,hb,eq,n⟩ := t
        have fb := flexible s h db unif b hb ⟨_,ha,eq.symm,n.symm⟩
        have all : ({c b,c a} : Set Col) = Flex U W c :=
          Set.eq_of_subset_of_ncard_le (Set.insert_subset fb (Set.singleton_subset_iff.mpr fa))
            (by rw [Set.ncard_pair n]; exact card)
        have v := (P.share _ cx).mp mem
        rw [← all] at v
        rcases v with l|l
        · exact eq.symm.trans (unif b hb x hx (Eq.symm l))
        exact unif a ha x hx (Eq.symm (show c x = c a from l))
      exact unif a ha x hx (P.priv _ ⟨a,ha,rfl⟩ _ cx mem)
    have yu : y ∈ U := by rw [s.cover] at hy; exact hy.resolve_right fun q => wy ⟨_,q,rfl⟩
    rw [show f (d y) = g (d y) from if_neg wy] at mem
    exact (go _ ⟨_,yu,rfl⟩ (P.inside _ cx mem)).elim
  refine ⟨f,?_,val,hit⟩
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ e
  by_cases x : d a ∈ d '' W
  · obtain ⟨u,hu,k⟩ := x
    exact k.symm.trans (hit b hb u hu (by rw [e.symm,← k]; exact val _ hu)).symm
  by_cases y : d b ∈ d '' W
  · obtain ⟨u,hu,k⟩ := y
    exact (hit a ha u hu (by rw [e,← k]; exact val _ hu)).trans k
  rw [s.cover] at ha hb
  have au := ha.resolve_right fun q => x ⟨_,q,rfl⟩
  have bu := hb.resolve_right fun q => y ⟨_,q,rfl⟩
  exact gi ⟨_,au,rfl⟩ ⟨_,bu,rfl⟩ (by simpa only [f,if_neg x,if_neg y] using e)

/-
A core swaps its boundary color with the assigned target. Each
remaining component meeting U swaps the color of U with its target.
The code and maximality ensure that these swaps respect all edges.
-/

lemma stay {a b z : Col} {E : Set Col} (ha : a ∈ E) (hb : b ∈ E) (hz : z ∈ E) :
    Equiv.swap a b z ∈ E := by
  by_cases za : z = a
  · simpa [za] using hb
  by_cases zb : z = b
  · simpa [zb] using ha
  rwa [Equiv.swap_apply_of_ne_of_ne za zb]

lemma swap_ok (s : Split G S U W) (h : Wall G S A B) (m : Mono G A U W c r)
    (q : Cores G A W c P.L t) (cl : ClosedC G A W c P.L t)
    {d : V → Col} {f : Col → Col} (code : Code S W c d P.L f)
    (eq : ∀ x ∈ S, ∀ y ∈ S,
      Pieces W (Rest A W c t) G c t x = Pieces W (Rest A W c t) G c t y → d x = d y)
    (ne : ∀ x ∈ S, ∀ y ∈ S,
      Touch G (Pieces W (Rest A W c t) G c t x) (Pieces W (Rest A W c t) G c t y) →
      Pieces W (Rest A W c t) G c t x ≠ Pieces W (Rest A W c t) G c t y → d x ≠ d y) :
    ∃ g, Proper G A g ∧ ∀ x ∈ S, g x = f (d x) := by
  classical
  let R := Rest A W c t
  let b := Pieces W R G c t
  have sys : System G S A b := pieces h s m q
  have byU (x) (hx : x ∈ U) : b x = Reach G R x := if_neg (Set.disjoint_left.mp s.dis hx)
  have byW (x) (hx : x ∈ W) : b x = t (c x) := if_pos hx
  have rst : U ⊆ R := inRest h s m q
  have locU (x) (hx : x ∈ U) : b x ⊆ R := by
    rw [byU x hx]
    exact (reach_span (rst hx)).2
  have ci (x) (hx : x ∈ W) : c x ∈ c '' W := ⟨_,hx,rfl⟩
  have mono : ∀ x ∈ S, ∀ y ∈ S, b x = b y → c x = c y := by
    rw [s.cover]
    rintro x (a|a) y (j|j) k
    · exact (m.constU _ a).trans (m.constU _ j).symm
    · rw [byW y j] at k
      exact ((locU _ a (k.symm ▸ q.root _ j)).2 _ (ci _ j) (q.root _ j)).elim
    · rw [byW x a] at k
      exact ((locU _ j (k ▸ q.root _ a)).2 _ (ci _ a) (q.root _ a)).elim
    rw [byW x a,byW y j] at k
    exact q.dis _ (ci _ a) _ (ci _ j) _ (q.root _ a) (k ▸ q.root _ a)
  let pick (a : V) := ∃ x ∈ S, a ∈ b x
  let g (a : V) := if ha : pick a then
      Equiv.swap (c ha.choose) (f (d ha.choose)) (c a) else c a
  have rule (x) (hx : x ∈ S) (a) (ha : a ∈ b x) :
      g a = Equiv.swap (c x) (f (d x)) (c a) := by
    have pa : pick a := ⟨_,hx,ha⟩
    have same := sys.partition _ pa.choose_spec.1 _ hx _ pa.choose_spec.2 ha
    simp only [g,dif_pos pa,mono _ pa.choose_spec.1 _ hx same,eq _ pa.choose_spec.1 _ hx same]
  have vals (x) (hx : x ∈ W) (a) (ha : a ∈ b x) : g a ∈ P.L (c x) := by
    rw [rule _ (s.r hx) _ ha]
    rw [byW x hx] at ha
    exact stay (P.self _ (ci _ hx)) (code.val _ hx) (q.loc _ (ci _ hx) _ ha).2
  have both (x) (hx : x ∈ S) (a) (ha : a ∈ b x) (v) (hv : v ∈ b x)
      (e : G.Adj a v) : g a ≠ g v := by
    rw [rule x hx a ha,rule x hx v hv]
    exact (Equiv.swap _ _).injective.ne (m.proper (sys.inside x hx ha) (sys.inside x hx hv) e)
  have key (x) (hx : x ∈ W) (a) (ha : a ∈ b x) (v) (hv : v ∈ A) (e : G.Adj a v) :
      g a ≠ g v := by
    by_cases kv : v ∈ b x
    · exact both x (s.r hx) a ha v kv e
    have ex : ∀ y ∈ S, v ∈ b y → f (d y) ∉ P.L (c x) := by
      intro y hy k t'
      exact ne x (s.r hx) y hy ⟨a,ha,v,k,e⟩ (fun u => kv ((show b x = b y from u).symm ▸ k))
        (code.hit y hy x hx t').symm
    have away : ∀ y ∈ W, v ∈ b y → c y ∉ P.L (c x) := by
      intro y hy k p
      have eqc := P.priv _ (ci y hy) _ (ci x hx) p
      rw [byW y hy,eqc] at k
      rw [byW x hx] at kv
      exact kv k
    have rv : v ∈ R ∨ ∃ y ∈ W, v ∈ b y := by
      by_cases r' : v ∈ R
      · exact .inl r'
      right
      by_contra! miss
      refine r' ⟨hv,?_⟩
      rintro _ ⟨y,hy,rfl⟩
      rw [← byW y hy]
      exact miss y hy
    rcases rv with rv|⟨y,hy,k⟩
    · have out := cl _ (ci _ hx) _ (by rwa [← byW x hx]) _ rv e
      intro gg
      have mv : g v ∈ P.L (c x) := gg ▸ vals _ hx _ ha
      by_cases p : pick v
      · obtain ⟨y,hy,k⟩ := p
        rw [rule y hy v k] at mv
        have cy : c y ∉ P.L (c x) := by
          have u := hy
          rw [s.cover] at u
          rcases u with u|u
          · rw [m.constU _ u]
            exact fun w => P.away (P.inside _ (ci _ hx) w)
          exact away _ u k
        by_cases z : c v = c y
        · exact ex _ hy k (by simpa [z] using mv)
        by_cases l : c v = f (d y)
        · exact cy (by simpa [l] using mv)
        exact out (by rwa [Equiv.swap_apply_of_ne_of_ne z l] at mv)
      exact out (by simpa [g,p] using mv)
    -- A shared spare can survive both swaps. Equal results would then
    -- already have been equal before the swaps.
    have de := ne x (s.r hx) y (s.r hy) ⟨a,ha,v,k,e⟩
      (fun u => kv ((show b x = b y from u).symm ▸ k))
    have ce : c x ≠ c y := by
      intro l
      rw [byW y hy,← l,← byW x hx] at k
      exact kv k
    have avoid1 : g v ≠ c x := fun l => ce (P.priv _ (ci x hx) _ (ci y hy) (l ▸ vals _ hy _ k))
    have avoid2 : g v ≠ f (d x) :=
      fun l => de (code.hit _ (s.r hx) _ hy (l ▸ vals _ hy _ k))
    have avoid3 : g a ≠ c y := fun l => away y hy k (l ▸ vals _ hx _ ha)
    have avoid4 : g a ≠ f (d y) := fun l => ex y (s.r hy) k (l ▸ vals _ hx _ ha)
    intro gg
    have ea : c a = g v := by
      apply (Equiv.swap (c x) (f (d x))).injective
      rw [← rule _ (s.r hx) _ ha,Equiv.swap_apply_of_ne_of_ne avoid1 avoid2,gg]
    have ev : c v = g a := by
      apply (Equiv.swap (c y) (f (d y))).injective
      rw [← rule _ (s.r hy) _ k,Equiv.swap_apply_of_ne_of_ne avoid3 avoid4,gg]
    exact m.proper (sys.inside _ (s.r hx) ha) hv e (ea.trans (gg.symm.trans ev.symm))
  have rest (x) (hx : x ∈ S) (a) (ha : a ∈ b x) (v) (hv : v ∈ A)
      (e : G.Adj a v) : g a ≠ g v := by
    have u := hx
    rw [s.cover] at u
    rcases u with u|u
    · by_cases k : v ∈ R
      · refine both _ hx _ ha _ ?_ e
        rw [byU x u] at ha ⊢
        exact closeReach ha k e
      have p : ∃ y ∈ W, v ∈ b y := by
        by_contra! no
        refine k ⟨hv,?_⟩
        rintro _ ⟨y,hy,rfl⟩
        rw [← byW y hy]
        exact no y hy
      obtain ⟨y,hy,p⟩ := p
      exact (key y hy v p a (sys.inside _ hx ha) e.symm).symm
    exact key x u a ha v hv e
  refine ⟨g,?_,?_⟩
  · intro a v ha hv e
    by_cases p : pick a
    · obtain ⟨x,hx,k⟩ := p
      exact rest x hx a k v hv e
    by_cases l : pick v
    · obtain ⟨x,hx,k⟩ := l
      exact (rest x hx v k a ha e.symm).symm
    simpa [g,p,l] using m.proper ha hv e
  · intro x hx
    rw [rule x hx x (sys.span _ hx).1,Equiv.swap_apply_left]

lemma optimal [Fintype V] (s : Split G S U W) (h : Wall G S A B) (hc : IsCritical8 G)
    (m : Best G A U W c r) : Set.InjOn c W := by
  classical
  by_contra fail
  obtain ⟨size,u⟩ := low s h m.1 fail
  obtain ⟨P⟩ := palette s m.1 u
  obtain ⟨t,q,cl⟩ := grow s h m P
  obtain ⟨d,db,eq,ne⟩ := contract h hc (pieces h s m.1 q)
  have unif : ∀ a ∈ W, ∀ b ∈ W, c a = c b → d a = d b := by
    intro a ha b hb k
    exact eq a (s.r ha) b (s.r hb) (by simp [Pieces,ha,hb,k])
  obtain ⟨f,code⟩ := coding s h size P db unif
  obtain ⟨g,ga,val⟩ := swap_ok s h m.1 q cl code eq ne
  refine glue h hc ga db ?_
  intro a ha b hb
  rw [val a ha,val b hb]
  exact ⟨fun e => code.inj ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ e,congrArg f⟩

theorem seven [Fintype V] (hc : IsCritical8 G) : Seven G := by
  classical
  by_contra fail
  obtain ⟨S,A,B,n,h⟩ := wall_of_cut fail
  have emp : ∅ ∈ {T : Set V | T ⊆ S ∧ Indep G T} :=
    ⟨Set.empty_subset _,fun _ hx => hx.elim⟩
  obtain ⟨U,⟨sub,ind⟩,best⟩ := {T : Set V | T ⊆ S ∧ Indep G T}.exists_max_image
    Set.ncard (Set.toFinite _) ⟨_,emp⟩
  have s : Split G S U (S \ U) :=
    ⟨n,(Set.union_sdiff_cancel sub).symm,Set.disjoint_sdiff_right,ind,
      fun T p q => best T ⟨p,q⟩⟩
  obtain ⟨c,r,m⟩ := chooseBest h.symm hc s
  obtain ⟨d,k,l⟩ := chooseBest h hc s
  exact glue h hc m.1.proper l.1.proper fun a ha b hb =>
    (rainbow s m.1 (optimal s h hc m) _ ha _ hb).trans
      (rainbow s l.1 (optimal s h.symm hc l) _ ha _ hb).symm
end Walls

namespace Routing
variable {X T : Set V} {l : V → Fin 3} {k : ℕ}

lemma walk_span {a b : V} (p : (MaderP2.crossGraph G X id).Walk a b) (ha : a ∉ X) :
    Span G {v | v ∈ p.support} a ∧ Disjoint {v | v ∈ p.support} X := by
  induction p with
  | @nil a =>
    simpa using And.intro (span_one G a) (Set.disjoint_singleton_left.mpr ha)
  | @cons x y z e q ih =>
    obtain ⟨sp,d⟩ := ih e.2.2.1
    have sub : ∀ v ∈ q.support, v ∈ (SimpleGraph.Walk.cons e q).support :=
      fun v h => List.mem_cons_of_mem _ h
    constructor
    · refine ⟨SimpleGraph.Walk.start_mem_support _,?_⟩
      intro P px step v hv
      have py := step _ (SimpleGraph.Walk.start_mem_support _) _
        (sub y q.start_mem_support) e.1 px
      rcases List.mem_cons.mp hv with rfl|v'
      · exact px
      exact sp.2 P py (fun a p b q' => step a (sub a p) b (sub b q')) v v'
    · refine Set.disjoint_left.mpr ?_
      intro v hv
      rcases List.mem_cons.mp hv with rfl|v'
      · exact ha
      exact Set.disjoint_left.mp d v'

lemma fromPack [Fintype ↥T] [DecidableEq V] (dis : Disjoint T X)
    (p : MaderP2.Pack (MaderP2.crossGraph G X id) T.toFinset l k) :
    Pack G X T l k := by
  obtain ⟨F,good,pw⟩ := p
  have st (i) : (F i).a ∈ T := Set.mem_toFinset.mp (good i).2.1
  have ws (i) := walk_span (F i).p (Set.disjoint_left.mp dis (st i))
  refine ⟨fun i => {v | v ∈ (F i).p.support},fun i => ⟨_,(ws i).1⟩,fun i => (ws i).2,
    fun i j n => Set.disjoint_left.mpr (pw i j n),?_⟩
  intro i
  exact ⟨_,⟨(F i).p.start_mem_support,st i⟩,_,⟨(F i).p.end_mem_support,
    Set.mem_toFinset.mp (good i).2.2.1⟩,(good i).2.2.2⟩

lemma fromCert [Fintype V] [Fintype ↥T] [DecidableEq V]
    (p : MaderP2.Cert (MaderP2.crossGraph G X id) T.toFinset l k) :
    Barrier G X T l k := by
  classical
  obtain ⟨U,β,fi,f,sep,lt⟩ := p
  let H := MaderP2.crossGraph G X id
  let J := MaderP2.crossGraph H U f
  let Z := X ∪ U
  let see (a : V) := ∃ b ∈ T, b ∉ Z ∧ J.Reachable a b
  let c (a : V) : Fin 3 := if h : see a then l h.choose else 0
  have matchC (a b) (hb : b ∈ T) (nb : b ∉ Z) (r : J.Reachable a b) : c a = l b := by
    have h : see a := ⟨b,hb,nb,r⟩
    rw [show c a = l h.choose from dif_pos h]
    by_contra n
    exact sep _ _ (Set.mem_toFinset.mpr h.choose_spec.1) (Set.mem_toFinset.mpr hb)
      (fun z => h.choose_spec.2.1 (.inr z)) (fun z => nb (.inr z)) n
      (h.choose_spec.2.2.symm.trans r)
  refine ⟨Z,β,fi,f,c,Set.subset_union_left,fun a ha na => matchC a a ha na (.refl _),?_,?_⟩
  · intro a na b nb e d
    have r : J.Reachable a b := SimpleGraph.Adj.reachable
      (show J.Adj a b from ⟨⟨e,fun z => na (.inl z),fun z => nb (.inl z),e.ne⟩,
        fun z => na (.inr z),fun z => nb (.inr z),d⟩)
    by_cases y : see b
    · obtain ⟨u,hu,nu,t⟩ := y
      exact (matchC a u hu nu (r.trans t)).trans (matchC b u hu nu t).symm
    have x : ¬see a := by
      rintro ⟨u,hu,nu,t⟩
      exact y ⟨u,hu,nu,r.symm.trans t⟩
    simp [c,x,y]
  · apply lt_of_le_of_lt _ lt
    refine Nat.add_le_add (Set.ncard_le_ncard ?_) (Finset.sum_le_sum fun i _ =>
      Nat.div_le_div_right (Set.ncard_le_ncard ?_))
    · exact fun _ p => p.1.resolve_left p.2
    · rintro a ⟨⟨ha,h⟩,eq⟩
      refine ⟨fun q => ha (.inr q),eq,?_⟩
      rcases h with h|⟨b,hb,e,n⟩
      · exact .inl (Set.mem_toFinset.mpr h)
      exact .inr ⟨b,fun z => hb (.inr z),fun v => n (eq.trans v.symm),e,
        fun z => ha (.inl z),fun z => hb (.inl z),e.ne⟩
end Routing

open MaderP2 in
lemma singletonPacking [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (C : Type) (S : Finset V) (cl : V → C)
    (hinj : ∀ a b, a ∈ S → b ∈ S → cl a = cl b → a = b) (k : ℕ) :
    MaderP2.Pack G S cl k ∨ Cert G S cl k := by
  classical
  by_cases count : 2 * k ≤ S.card
  · let d := S.card - 2 * k
    have hd : d + 2 * k = S.card := Nat.sub_add_cancel count
    by_cases matched : ∃ M : (Gh G S d).Subgraph, M.IsPerfectMatching
    · obtain ⟨M,hm⟩ := matched
      exact .inl (pm_pack cl hinj k hd M hm)
    rw [SimpleGraph.tutte] at matched
    push Not at matched
    obtain ⟨U,bad⟩ := matched
    exact .inr (viol_cert cl k hd U bad)
  let f : V → Unit := fun _ => ()
  refine .inr ⟨∅,Unit,inferInstance,f,?_,?_⟩
  · intro a b _ _ _ _ n r
    exact n (reach_induct (H := crossGraph G ∅ f) (fun x => cl a = cl x) (fun x y e => (e.2.2.2 rfl).elim) r rfl)
  · have eq : boundary G (↑S) ∅ f () = ↑S := by
      ext
      simp [boundary,f]
    simp only [Fintype.sum_unique,eq,Set.ncard_empty,
      zero_add,Set.ncard_coe_finset]
    omega

lemma routing [Fintype V] (G : SimpleGraph V) : Mader G := by
  classical
  intro X T l k dis
  rcases MaderP2.main_aux singletonPacking _ (MaderP2.crossGraph G X id)
    T.toFinset (Fin 3) l rfl k with p|p
  · exact .inl (Routing.fromPack dis p)
  · exact .inr (Routing.fromCert p)
end KSeven

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_07335.main := by
  intro V inst G hc hn
  exact KSeven.target (G := G) ⟨hc, hn, KSeven.Walls.seven hc, KSeven.routing G⟩
