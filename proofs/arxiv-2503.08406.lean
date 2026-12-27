import OMAStatements.S_arxiv_2503_08406

/-!
# Resilient triple systems

Exchange and labelled missing triples follow the 18 December 2026 desk note
by @mariebks. We use local column and transversal inequalities, with a
separate count for blocks having a large exterior link.
-/

open Finset
open OMA.S_arxiv_2503_08406

namespace ResilientTriples

abbrev Block (n : ℕ) := Finset (Fin n)
abbrev Family (n : ℕ) := Finset (Block n)

variable {n : ℕ}

def supp (M : Family n) : Block n := M.biUnion id

lemma mem_supp {M : Family n} {x : Fin n} :
    x ∈ supp M ↔ ∃ A ∈ M, x ∈ A := by
  simp [supp]

lemma sub_supp {M : Family n} {A : Block n} (h : A ∈ M) : A ⊆ supp M :=
  fun _ hx => mem_supp.mpr ⟨A, h, hx⟩

lemma supp_mono {M N : Family n} (h : M ⊆ N) : supp M ⊆ supp N := by
  intro x hx
  obtain ⟨A, ha, hx⟩ := mem_supp.mp hx
  exact sub_supp (h ha) hx

lemma supp_sep {M : Family n} {D : Block n} :
    Disjoint (supp M) D ↔ ∀ A ∈ M, Disjoint A D := by
  constructor
  · exact fun h _ ha => disjoint_of_subset_left (sub_supp ha) h
  · intro h
    refine disjoint_left.mpr ?_
    intro x hx
    obtain ⟨A, ha, hxa⟩ := mem_supp.mp hx
    exact disjoint_left.mp (h A ha) hxa

lemma pairwise_match {E M : Family n} (hm : IsMatching E M) :
    (↑M : Set (Block n)).PairwiseDisjoint id := by
  intro A ha B hb ne
  exact hm.2 A ha B hb ne

lemma sum_supp {E M : Family n} (hm : IsMatching E M) (f : Fin n → ℤ) :
    ∑ x ∈ supp M, f x = ∑ A ∈ M, ∑ x ∈ A, f x :=
  sum_biUnion (pairwise_match hm)

lemma supp_size {E M : Family n} (he : ∀ A ∈ E, A.card = 3) (hm : IsMatching E M) :
    (supp M).card = 3 * M.card := by
  unfold supp
  rw [card_biUnion (pairwise_match hm)]
  calc
    _ = ∑ _A ∈ M, 3 := sum_congr rfl fun A h => he A (hm.1 h)
    _ = _ := by simp [Nat.mul_comm]

lemma matching_sub {E M N : Family n} (hm : IsMatching E M) (h : N ⊆ M) :
    IsMatching E N :=
  ⟨Subset.trans h hm.1, fun A ha B hb => hm.2 A (h ha) B (h hb)⟩

lemma match_add {E M : Family n} {A : Block n} (hm : IsMatching E M)
    (ha : A ∈ E) (hd : Disjoint A (supp M)) : IsMatching E (insert A M) := by
  have h := supp_sep.mp hd.symm
  refine ⟨insert_subset ha hm.1, ?_⟩
  intro B hb C hc hne
  rw [mem_insert] at hb hc
  rcases hb with rfl | hBM
  · rcases hc with rfl | hCM
    · exact (hne rfl).elim
    · exact (h C hCM).symm
  · rcases hc with rfl | hCM
    · exact h B hBM
    · exact hm.2 B hBM C hCM hne

lemma outside_match {M : Family n} {A : Block n} (ha : A.card = 3)
    (hd : Disjoint A (supp M)) : A ∉ M := by
  intro h
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < A.card by omega)
  exact disjoint_left.mp hd hx (sub_supp h hx)

lemma match_join {E M N : Family n} (he : ∀ A ∈ E, A.card = 3)
    (hm : IsMatching E M) (hn : IsMatching E N) (hd : Disjoint (supp M) (supp N)) :
    IsMatching E (M ∪ N) ∧ (M ∪ N).card = M.card + N.card := by
  have sep : ∀ A ∈ M, ∀ B ∈ N, Disjoint A B :=
    fun _ ha _ hb => disjoint_of_subset_right (sub_supp hb)
      (disjoint_of_subset_left (sub_supp ha) hd)
  have d : Disjoint M N := by
    refine disjoint_left.mpr ?_
    intro A ha
    exact outside_match (he _ (hm.1 ha)) (disjoint_of_subset_left (sub_supp ha) hd)
  refine ⟨⟨union_subset hm.1 hn.1, ?_⟩, card_union_of_disjoint d⟩
  intro A ha B hb ne
  rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
  · exact hm.2 _ ha _ hb ne
  · exact sep _ ha _ hb
  · exact (sep _ hb _ ha).symm
  · exact hn.2 _ ha _ hb ne

def nbr (E : Family n) (P : Block n) : Block n :=
  univ.filter fun z => insert z P ∈ E

lemma mem_nbr {E : Family n} {P : Block n} {z : Fin n} :
    z ∈ nbr E P ↔ insert z P ∈ E := by simp [nbr]

structure Game (n : ℕ) where
  E : Family n
  M : Family n
  s : ℕ
  P : Block n
  uniform : ∀ A ∈ E, A.card = 3
  matchM : IsMatching E M
  sizeM : M.card = s
  limit : ∀ N, IsMatching E N → N.card ≤ s
  resil : IsResilient E s
  pairP : P.card = 2
  avoidP : Disjoint (supp M) P
  peak : ∀ Q : Block n, Q.card = 2 → (nbr E Q).card ≤ (nbr E P).card

namespace Game

variable (G : Game n)

abbrev W := supp G.M
def U : Block n := univ \ G.W
def D := (nbr G.E G.P).card
def ext (Q : Block n) := G.U.filter fun u => insert u Q ∈ G.E
def q (Q : Block n) := (G.ext Q).card
def links (x : Fin n) : Family n :=
  (G.U.powersetCard 2).filter fun T => insert x T ∈ G.E
def l (x : Fin n) := (G.links x).card
def act (A : Block n) := A.filter fun x => 0 < G.l x
def g (A : Block n) := (G.act A).card
def r (A : Block n) (x : Fin n) := G.q (A.erase x)

variable {G} {A B C Q T : Block n} {x y z : Fin n}

lemma mem_U : x ∈ G.U ↔ x ∉ G.W := by simp [U]

lemma mem_ext : x ∈ G.ext Q ↔ x ∈ G.U ∧ insert x Q ∈ G.E :=
  mem_filter

lemma mem_links : T ∈ G.links x ↔ (T ⊆ G.U ∧ T.card = 2) ∧ insert x T ∈ G.E := by
  rw [links, mem_filter, mem_powersetCard]

lemma mem_act : x ∈ G.act A ↔ x ∈ A ∧ 0 < G.l x :=
  mem_filter

lemma size (ha : A ∈ G.M) : A.card = 3 := G.uniform A (G.matchM.1 ha)

lemma sep (ha : A ∈ G.M) (hb : B ∈ G.M) (h : A ≠ B) : Disjoint A B :=
  G.matchM.2 _ ha _ hb h

lemma diff (ha : A ∈ G.M) (hb : B ∈ G.M) (h : A ≠ B)
    (hx : x ∈ A) (hy : y ∈ B) : x ≠ y :=
  fun e => disjoint_left.mp (sep ha hb h) hx (e.symm ▸ hy)

lemma sizeW (G : Game n) : G.W.card = 3 * G.s := by
  rw [W, supp_size G.uniform G.matchM, G.sizeM]

lemma sepWU (G : Game n) : Disjoint G.W G.U :=
  disjoint_left.mpr fun _ hx hu => mem_U.mp hu hx

lemma g_le (ha : A ∈ G.M) : G.g A ≤ 3 := by
  rw [← size ha]
  exact card_filter_le _ _

lemma act_all (ha : A ∈ G.M) (h : G.g A = 3) (hx : x ∈ A) : 0 < G.l x := by
  have e : G.act A = A :=
    eq_of_subset_of_card_le (filter_subset _ _) (by rw [size ha]; exact h.ge)
  exact (mem_act.mp (e.symm ▸ hx : x ∈ G.act A)).2

lemma hits (G : Game n) {N : Family n} (hn : IsMatching G.E N)
    (hs : N.card = G.s) (he : A ∈ G.E) : ¬ Disjoint A (supp N) := by
  intro hd
  have h := G.limit _ (match_add hn he hd)
  rw [card_insert_of_notMem (outside_match (G.uniform _ he) hd), hs] at h
  omega

lemma meets (G : Game n) (he : A ∈ G.E) : ¬ Disjoint A G.W :=
  G.hits G.matchM G.sizeM he

lemma D_le (G : Game n) : G.D ≤ ∑ A ∈ G.M, G.g A := by
  have sub : nbr G.E G.P ⊆ G.M.biUnion G.act := by
    intro x hx
    have e := mem_nbr.mp hx
    have w : x ∈ G.W := by
      by_contra h
      exact G.meets e (disjoint_insert_left.mpr ⟨h, G.avoidP.symm⟩)
    obtain ⟨A, ha, hxa⟩ := mem_supp.mp w
    have hp : G.P ⊆ G.U :=
      fun _ hu => mem_U.mpr (disjoint_left.mp G.avoidP.symm hu)
    have t : G.P ∈ G.links x := mem_links.mpr ⟨⟨hp, G.pairP⟩, e⟩
    exact mem_biUnion.mpr ⟨A, ha, mem_act.mpr ⟨hxa, card_pos.mpr ⟨_, t⟩⟩⟩
  exact (card_le_card sub).trans card_biUnion_le

/- A maximum matching avoiding a small set with the most old blocks retained. -/
variable {N K : Family n}

def Avoids (G : Game n) (Q : Block n) (N : Family n) : Prop :=
  IsMatching G.E N ∧ N.card = G.s ∧ Disjoint (supp N) Q

def Best (G : Game n) (Q : Block n) (N : Family n) : Prop :=
  G.Avoids Q N ∧ ∀ R, G.Avoids Q R → (R ∩ G.M).card ≤ (N ∩ G.M).card

lemma get_best (G : Game n) (h : Q.card ≤ 2) : ∃ N, G.Best Q N := by
  classical
  let L : Finset (Family n) := G.E.powerset.filter (G.Avoids Q)
  have mem (R : Family n) : R ∈ L ↔ G.Avoids Q R := by
    dsimp only [L]
    rw [mem_filter, mem_powerset]
    exact ⟨And.right, fun hr => ⟨hr.1.1, hr⟩⟩
  obtain ⟨R, hr, hs, hd⟩ := G.resil Q h
  have ne : L.Nonempty := ⟨R, (mem R).mpr ⟨hr, hs, supp_sep.mpr hd⟩⟩
  obtain ⟨N, hn, mx⟩ := exists_max_image L (fun R => (R ∩ G.M).card) ne
  exact ⟨N, (mem N).mp hn, fun R hr => mx R ((mem R).mpr hr)⟩

lemma Best.two (h : G.Best Q N) (ha : A ∈ G.M) (hd : Disjoint A Q) :
    2 ≤ (A ∩ supp N).card := by
  obtain ⟨⟨hn, hs, hq⟩, hmax⟩ := h
  by_contra! lt
  have one : ∀ {x y}, x ∈ A ∩ supp N → y ∈ A ∩ supp N → x = y :=
    card_le_one_iff.mp (show (A ∩ supp N).card ≤ 1 by omega)
  obtain ⟨x, hx, hxN⟩ := not_disjoint_iff.mp (G.hits hn hs (G.matchM.1 ha))
  obtain ⟨B, hb, hxb⟩ := mem_supp.mp hxN
  have an : A ∉ N := by
    intro a
    rw [inter_eq_left.mpr (sub_supp a), size ha] at lt
    omega
  have bm : B ∉ G.M := by
    intro b
    have ab : A ≠ B := fun e => an (e.symm ▸ hb)
    exact disjoint_left.mp (sep ha b ab) hx hxb
  have d : Disjoint A (supp (N.erase B)) := by
    refine disjoint_left.mpr ?_
    intro y hy hye
    obtain ⟨C, hc, hyc⟩ := mem_supp.mp hye
    obtain ⟨cb, cn⟩ := mem_erase.mp hc
    have e : y = x := one (mem_inter.mpr ⟨hy, sub_supp cn hyc⟩)
      (mem_inter.mpr ⟨hx, sub_supp hb hxb⟩)
    exact disjoint_left.mp (hn.2 _ cn _ hb cb) hyc (e.symm ▸ hxb)
  have na : A ∉ N.erase B := fun h => an (mem_of_mem_erase h)
  have hnew : G.Avoids Q (insert A (N.erase B)) := by
    refine ⟨match_add (matching_sub hn (erase_subset B N)) (G.matchM.1 ha) d,
      ?_, supp_sep.mpr ?_⟩
    · rw [card_insert_of_notMem na, card_erase_add_one hb, hs]
    · intro C hc
      rcases mem_insert.mp hc with rfl | hc
      · exact hd
      · exact supp_sep.mp hq _ (mem_of_mem_erase hc)
  have inc : insert A (N ∩ G.M) ⊆ insert A (N.erase B) ∩ G.M := by
    intro C hc
    rcases mem_insert.mp hc with rfl | hc
    · exact mem_inter.mpr ⟨mem_insert_self _ _, ha⟩
    obtain ⟨cn, cm⟩ := mem_inter.mp hc
    have cb : C ≠ B := fun e => bm (e ▸ cm)
    exact mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨cb, cn⟩), cm⟩
  have hi := (card_le_card inc).trans (hmax _ hnew)
  rw [card_insert_of_notMem (show A ∉ N ∩ G.M from fun a => an (mem_inter.mp a).1)] at hi
  omega

lemma exchange (G : Game n) (h : Q.card ≤ 2) (K : Family n)
    (hk : ∀ A ∈ G.M, A ∉ K → Disjoint A Q) :
    ∃ N, G.Avoids Q N ∧ (supp N ∩ G.U).card ≤ G.s + K.card := by
  obtain ⟨N, hn⟩ := G.get_best h
  refine ⟨N, hn.1, ?_⟩
  have eq : supp N ∩ G.U = supp N \ G.W := by
    ext x
    rw [mem_inter, mem_U, mem_sdiff]
  have sn : (supp N).card = G.W.card := by
    rw [supp_size G.uniform hn.1.1, hn.1.2.1, G.sizeW]
  have sub : G.W \ supp N ⊆ G.M.biUnion (fun A => A \ supp N) := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hx
    obtain ⟨A, ha, hxa⟩ := mem_supp.mp h1
    exact mem_biUnion.mpr ⟨A, ha, mem_sdiff.mpr ⟨hxa, h2⟩⟩
  have bound (A : Block n) (ha : A ∈ G.M) :
      (A \ supp N).card ≤ 1 + if A ∈ K then 1 else 0 := by
    rw [card_sdiff, inter_comm (supp N) A, size ha]
    by_cases a : A ∈ K
    · obtain ⟨x, hx, hy⟩ := not_disjoint_iff.mp (G.hits hn.1.1 hn.1.2.1 (G.matchM.1 ha))
      have pos := card_pos.mpr (show (A ∩ supp N).Nonempty from ⟨x, mem_inter.mpr ⟨hx, hy⟩⟩)
      rw [if_pos a]
      omega
    · have two := hn.two ha (hk A ha a)
      rw [if_neg a]
      omega
  rw [eq, card_sdiff, sn, inter_comm, ← card_sdiff]
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ ∑ A ∈ G.M, (A \ supp N).card := card_biUnion_le
    _ ≤ ∑ A ∈ G.M, (1 + if A ∈ K then 1 else 0) := sum_le_sum bound
    _ ≤ G.s + K.card := by
      rw [sum_add_distrib, ← card_filter]
      have hsub : G.M.filter (fun A => A ∈ K) ⊆ K := fun _ a => (mem_filter.mp a).2
      simpa [G.sizeM] using Nat.add_le_add_left (card_le_card hsub) G.s

lemma q_bound (G : Game n) (h : Q.card ≤ 2) (K : Family n)
    (hk : ∀ A ∈ G.M, A ∉ K → Disjoint A Q) : G.q Q ≤ G.s + K.card := by
  obtain ⟨N, ⟨hn, hs, hd⟩, hc⟩ := G.exchange h K hk
  refine le_trans (card_le_card ?_) hc
  intro u hu
  obtain ⟨hu, he⟩ := mem_ext.mp hu
  exact mem_inter.mpr ⟨by
    by_contra h
    exact G.hits hn hs he (disjoint_insert_left.mpr ⟨h, hd.symm⟩), hu⟩

lemma q_inside (ha : A ∈ G.M) (hQ : Q ⊆ A) (h : Q.card ≤ 2) :
    G.q Q ≤ G.s + 1 := by
  have k := G.q_bound h {A} (by
    intro B hb b
    exact disjoint_of_subset_right hQ (sep hb ha (mt mem_singleton.mpr b)))
  simpa using k

lemma q_cross (ha : A ∈ G.M) (hb : B ∈ G.M) (hx : x ∈ A) (hy : y ∈ B) :
    G.q {x,y} ≤ G.s + 2 := by
  have h : ({x,y} : Block n).card ≤ 2 := card_le_two
  have k := G.q_bound h {A,B} (by
    intro C hc c
    simp only [mem_insert, mem_singleton, not_or] at c
    have nx := disjoint_left.mp (sep ha hc (Ne.symm c.1)) hx
    have ny := disjoint_left.mp (sep hb hc (Ne.symm c.2)) hy
    exact (disjoint_insert_left.mpr ⟨nx, disjoint_singleton_left.mpr ny⟩).symm)
  have h' : ({A,B} : Family n).card ≤ 2 := card_le_two
  omega

def star (G : Game n) (x u : Fin n) := (G.links x).filter fun T => u ∈ T

lemma mem_star {u : Fin n} : T ∈ G.star x u ↔ T ∈ G.links x ∧ u ∈ T :=
  mem_filter

lemma pair_split (h : T.card = 2) (hu : x ∈ T) : ∃ v, v ≠ x ∧ T = {x,v} := by
  obtain ⟨a,b,hne,rfl⟩ := card_eq_two.mp h
  rcases mem_insert.mp hu with rfl | hb
  · exact ⟨_, hne.symm, rfl⟩
  rw [mem_singleton] at hb
  subst x
  exact ⟨a, hne, pair_comm _ _⟩

lemma star_q (G : Game n) (x u : Fin n) :
    (G.star x u).card ≤ G.q {x,u} := by
  refine le_trans (card_le_card (t := (G.ext {x,u}).image (fun v => ({u,v} : Block n))) ?_)
    card_image_le
  intro T ht
  obtain ⟨ht, hu⟩ := mem_star.mp ht
  obtain ⟨⟨hs, h2⟩, he⟩ := mem_links.mp ht
  obtain ⟨v, _, rfl⟩ := pair_split h2 hu
  have ev : insert v ({x,u} : Block n) ∈ G.E := by
    rw [show insert v ({x,u} : Block n) = {x,u,v} by ext; simp <;> tauto]
    exact he
  exact mem_image.mpr ⟨v, mem_ext.mpr ⟨hs (by simp), ev⟩, rfl⟩

lemma star_le (hx : x ∈ G.W) (u : Fin n) : (G.star x u).card ≤ G.s + 1 := by
  by_cases hu : u ∈ G.U
  · obtain ⟨A,ha,hx⟩ := mem_supp.mp hx
    have nx : x ≠ u := fun e => mem_U.mp hu (e ▸ sub_supp ha hx)
    have h2 := card_pair_eq_two_iff.mpr nx
    have k := G.q_bound h2.le {A} (by
      intro B hb b
      have ax := disjoint_left.mp (sep ha hb (Ne.symm (mt mem_singleton.mpr b))) hx
      have bu : u ∉ B := fun h => mem_U.mp hu (sub_supp hb h)
      exact (disjoint_insert_left.mpr ⟨ax, disjoint_singleton_left.mpr bu⟩).symm)
    exact (G.star_q x u).trans (by simpa using k)
  · have e : G.star x u = ∅ := by
      apply eq_empty_of_forall_notMem
      intro T ht
      exact hu ((mem_links.mp (mem_star.mp ht).1).1.1 (mem_star.mp ht).2)
    simp [e]

lemma star_peak (hx : x ∈ G.W) (u : Fin n) : (G.star x u).card ≤ G.D := by
  by_cases hu : u ∈ G.U
  · have nx : x ≠ u := fun e => mem_U.mp hu (e ▸ hx)
    refine (G.star_q x u).trans ((card_le_card ?_).trans (G.peak _ (card_pair_eq_two_iff.mpr nx)))
    exact fun _ h => mem_nbr.mpr (mem_ext.mp h).2
  · have e : G.star x u = ∅ := by
      apply eq_empty_of_forall_notMem
      exact fun _ ht => hu ((mem_links.mp (mem_star.mp ht).1).1.1 (mem_star.mp ht).2)
    simp [e]

lemma cover_bound (h : ∀ T ∈ G.links x, ¬ Disjoint T Q)
    {d : ℕ} (hd : ∀ u, (G.star x u).card ≤ d) : G.l x ≤ Q.card * d := by
  have sub : G.links x ⊆ Q.biUnion (G.star x) := by
    intro T ht
    obtain ⟨u,hu,hq⟩ := not_disjoint_iff.mp (h _ ht)
    exact mem_biUnion.mpr ⟨u,hq,mem_star.mpr ⟨ht,hu⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ fun u _ => hd u)

lemma link_bound (hx : x ∈ G.W) {d : ℕ} (hd : ∀ u, (G.star x u).card ≤ d) :
    G.l x ≤ (G.s + 1) * d := by
  obtain ⟨A, ha, hxa⟩ := mem_supp.mp hx
  obtain ⟨N, ⟨hn, hs, hq⟩, hc⟩ := G.exchange (Q := {x}) (by simp) {A} (by
    intro B hb b
    exact disjoint_singleton_right.mpr (disjoint_left.mp
      (sep ha hb (Ne.symm (mt mem_singleton.mpr b))) hxa))
  have cov : ∀ T ∈ G.links x, ¬ Disjoint T (supp N ∩ G.U) := by
    intro T ht h
    obtain ⟨⟨su, _⟩, he⟩ := mem_links.mp ht
    exact G.hits hn hs he (disjoint_insert_left.mpr
      ⟨disjoint_singleton_right.mp hq, disjoint_left.mpr fun u hu hu' =>
        disjoint_left.mp h hu (mem_inter.mpr ⟨hu',su hu⟩)⟩)
  exact (cover_bound cov hd).trans (Nat.mul_le_mul_right _ (by simpa using hc))

lemma link_square (hx : x ∈ G.W) : G.l x ≤ (G.s + 1)^2 := by
  simpa [sq] using link_bound hx (star_le hx)

/- A play occupies some old vertices and at most w exterior vertices, using k edges. -/

def Play (G : Game n) (X : Block n) (w k : ℕ) : Prop :=
  X ⊆ G.W ∧ ∃ (Y : Block n) (R : Family n), Y ⊆ G.U ∧ Y.card ≤ w ∧
    IsMatching G.E R ∧ R.card = k ∧ supp R ⊆ X ∪ Y

variable {X Y Z : Block n} {w k : ℕ}

lemma start (G : Game n) : G.Play ∅ 0 0 := by
  refine ⟨empty_subset _, ∅, ∅, empty_subset _, by simp, ⟨empty_subset _, ?_⟩, rfl, ?_⟩
  · simp
  · simp [supp]

lemma Play.add (p : G.Play X w k) (hz : Z ⊆ G.W) (hd : Disjoint Z X)
    {t : ℕ} (pick : ∀ Y : Block n, Y ⊆ G.U → Y.card ≤ w →
      ∃ S, S ⊆ G.U ∧ S.card ≤ t ∧ Disjoint S Y ∧ Z ∪ S ∈ G.E) :
    G.Play (Z ∪ X) (t + w) (k + 1) := by
  obtain ⟨hx, Y, R, hy, cy, hr, cr, sr⟩ := p
  obtain ⟨S, hs, cs, ds, he⟩ := pick Y hy cy
  have d : Disjoint (Z ∪ S) (supp R) := by
    have zy := disjoint_of_subset_left hz (disjoint_of_subset_right hy G.sepWU)
    have sx := disjoint_of_subset_left hs (disjoint_of_subset_right hx G.sepWU.symm)
    apply disjoint_of_subset_right sr
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hd,zy⟩,
      disjoint_union_right.mpr ⟨sx,ds⟩⟩
  refine ⟨union_subset hz hx, S ∪ Y, insert (Z ∪ S) R, union_subset hs hy,
    (card_union_le _ _).trans (Nat.add_le_add cs cy), match_add hr he d, ?_, ?_⟩
  · rw [card_insert_of_notMem (outside_match (G.uniform _ he) d), cr]
  · intro u hu
    obtain ⟨F,hf,huf⟩ := mem_supp.mp hu
    rcases mem_insert.mp hf with rfl | hf
    · simp only [mem_union] at huf ⊢
      tauto
    · have t := sr (sub_supp hf huf)
      simp only [mem_union] at t ⊢
      tauto

lemma Play.addEdge (p : G.Play X w k) (hz : Z ⊆ G.W) (hd : Disjoint Z X)
    (he : Z ∈ G.E) : G.Play (Z ∪ X) w (k+1) := by
  have h := p.add hz hd (t := 0) (by
    intro Y _ _
    exact ⟨∅, empty_subset _, by simp, by simp, by simpa using he⟩)
  simpa using h

lemma Play.addPair (p : G.Play X w k) (hz : Z ⊆ G.W) (hd : Disjoint Z X)
    (hq : w < G.q Z) : G.Play (Z ∪ X) (1+w) (k+1) := by
  refine p.add hz hd ?_
  intro Y _ cy
  obtain ⟨u,hu,uy⟩ := exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt cy hq)
  obtain ⟨uu,e⟩ := mem_ext.mp hu
  exact ⟨{u}, singleton_subset_iff.mpr uu, by simp, disjoint_singleton_left.mpr uy,
    by simpa [union_comm] using e⟩

lemma link_play (hx : x ∈ G.W) (ha : 0 < G.l x) : G.Play {x} 2 1 := by
  have p := G.start.add (singleton_subset_iff.mpr hx) (by simp) (t := 2) (by
    intro Y _ cy
    have y0 : Y = ∅ := card_eq_zero.mp (by omega)
    obtain ⟨T,ht⟩ := card_pos.mp ha
    obtain ⟨⟨su, c⟩,he⟩ := mem_links.mp ht
    exact ⟨T,su,c.le,by simp [y0],by simpa using he⟩)
  simpa using p

lemma pair_play (hz : Z ⊆ G.W) (hq : 0 < G.q Z) : G.Play Z 1 1 := by
  simpa using G.start.addPair hz (by simp) hq

lemma Play.addBig (p : G.Play X w k) (hz : z ∈ G.W) (hd : z ∉ X)
    (hl : w * (G.s+1) < G.l z) : G.Play (insert z X) (2+w) (k+1) := by
  have h := p.add (singleton_subset_iff.mpr hz) (disjoint_singleton_left.mpr hd)
    (t := 2) (by
      intro Y _ cy
      have ex : ∃ T ∈ G.links z, Disjoint T Y := by
        by_contra no
        have hc : ∀ T ∈ G.links z, ¬ Disjoint T Y := fun T ht d => no ⟨T,ht,d⟩
        exact hl.not_ge ((cover_bound hc (star_le hz)).trans (Nat.mul_le_mul_right _ cy))
      obtain ⟨T,ht,d⟩ := ex
      obtain ⟨⟨su,c⟩,he⟩ := mem_links.mp ht
      exact ⟨T,su,c.le,d,by simpa using he⟩)
  simpa using h

lemma Play.impossible (p : G.Play X w k) (hk : K ⊆ G.M) (hs : X ⊆ supp K)
    (ck : K.card < k) : False := by
  obtain ⟨_, Y, R, hy, _, hr, cr, sr⟩ := p
  have sub : G.M \ K ⊆ G.M := sdiff_subset
  have dk : Disjoint (supp K) (supp (G.M \ K)) := by
    apply supp_sep.mpr
    intro F hf
    apply Disjoint.symm
    apply supp_sep.mpr
    intro H hh
    obtain ⟨hm, hh⟩ := mem_sdiff.mp hh
    exact sep hm (hk hf) (fun e => hh (e.symm ▸ hf))
  have dy := disjoint_of_subset_left hy (disjoint_of_subset_right (supp_mono sub) G.sepWU.symm)
  have d := disjoint_of_subset_left sr
    (disjoint_union_left.mpr ⟨disjoint_of_subset_left hs dk,dy⟩)
  obtain ⟨hm,cm⟩ := match_join G.uniform hr (matching_sub G.matchM sub) d
  have h := G.limit _ hm
  rw [cm,cr] at h
  have a := card_sdiff_add_card_eq_card hk
  rw [G.sizeM] at a
  omega

lemma Play.one (p : G.Play X w 2) (ha : A ∈ G.M) (hs : X ⊆ A) : False := by
  exact p.impossible (singleton_subset_iff.mpr ha)
    (by simpa [supp] using hs) (by simp)

lemma Play.two (p : G.Play X w 3) (ha : A ∈ G.M) (hb : B ∈ G.M)
    (hs : X ⊆ A ∪ B) : False := by
  exact p.impossible (insert_subset ha (singleton_subset_iff.mpr hb))
    (by simpa [supp] using hs) (lt_of_le_of_lt card_le_two (by decide))

lemma Play.three (p : G.Play X w 4) (ha : A ∈ G.M) (hb : B ∈ G.M) (hc : C ∈ G.M)
    (hs : X ⊆ A ∪ (B ∪ C)) : False := by
  have sub : ({A,B,C} : Family n) ⊆ G.M :=
    insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
  exact p.impossible sub (by simpa [supp] using hs) (lt_of_le_of_lt card_le_three (by decide))

lemma two_units (hx : x ∈ G.W) (ht : T ∈ G.links x)
    (hz : Z ⊆ G.W) (hd : x ∉ Z) (hu : Y ⊆ G.U) (he : Z ∪ Y ∈ G.E)
    (dt : Disjoint T Y) : ∃ R, IsMatching G.E R ∧ R.card = 2 ∧
      supp R ⊆ insert x Z ∪ (T ∪ Y) := by
  obtain ⟨⟨su,c⟩,e⟩ := mem_links.mp ht
  have hk : Disjoint (insert x T) (Z ∪ Y) := by
    have nx : x ∉ Y := fun a => mem_U.mp (hu a) hx
    have tz := disjoint_of_subset_left su (disjoint_of_subset_right hz G.sepWU.symm)
    exact disjoint_insert_left.mpr ⟨by simp [hd, nx],disjoint_union_right.mpr ⟨tz,dt⟩⟩
  have sr : supp ({Z ∪ Y} : Family n) = Z ∪ Y := by simp [supp]
  have m : IsMatching G.E {Z ∪ Y} := by
    refine ⟨singleton_subset_iff.mpr he, ?_⟩
    simp
  have d : Disjoint (insert x T) (supp {Z ∪ Y}) := by rw [sr]; exact hk
  refine ⟨insert (insert x T) {Z ∪ Y}, match_add m e d, ?_, ?_⟩
  · rw [card_insert_of_notMem (outside_match (G.uniform _ e) d), card_singleton]
  · intro a h
    obtain ⟨F,hf,ha⟩ := mem_supp.mp h
    simp only [mem_insert,mem_singleton] at hf
    rcases hf with rfl | rfl <;> simp only [mem_union,mem_insert] at ha ⊢ <;> tauto

lemma two_parts (hx : x ∈ G.W) (ht : T ∈ G.links x)
    (hz : Z ⊆ G.W) (hd : x ∉ Z) (hu : Y ⊆ G.U) (he : Z ∪ Y ∈ G.E)
    (dt : Disjoint T Y) (cy : Y.card ≤ w) : G.Play (insert x Z) (2+w) 2 := by
  obtain ⟨R,hr,cr,sr⟩ := two_units hx ht hz hd hu he dt
  obtain ⟨⟨su,c⟩,_⟩ := mem_links.mp ht
  exact ⟨insert_subset hx hz, T ∪ Y, R, union_subset su hu,
    (card_union_le _ _).trans (Nat.add_le_add c.le cy), hr, cr, sr⟩

lemma opposites (ha : A ∈ G.M) (hx : x ∈ A) (ht : T ∈ G.links x) :
    G.ext (A.erase x) ⊆ T := by
  intro u hu
  by_contra hn
  obtain ⟨hu,he⟩ := mem_ext.mp hu
  have p := two_parts (sub_supp ha hx) ht ((erase_subset x A).trans (sub_supp ha))
    (notMem_erase _ _) (singleton_subset_iff.mpr hu) (by simpa [union_comm] using he)
    (disjoint_singleton_right.mpr hn) (show ({u} : Block n).card ≤ 1 by simp)
  exact p.one ha (by simp [insert_erase hx])

lemma crossing (ha : A ∈ G.M) (hx : x ∈ A) (hy : y ∈ A) (ne : x ≠ y)
    (ht : T ∈ G.links x) (hu : Y ∈ G.links y) : ¬ Disjoint T Y := by
  intro d
  obtain ⟨⟨sy,cy⟩,e⟩ := mem_links.mp hu
  have p := two_parts (sub_supp ha hx) ht (singleton_subset_iff.mpr (sub_supp ha hy))
    (by simpa using ne) sy (by simpa using e) d cy.le
  exact p.one ha (insert_subset hx (singleton_subset_iff.mpr hy))

/- Link sizes and the local classification of vertices. -/

lemma sum_three {α : Type} [DecidableEq α] {a b c : α} {S : Finset α}
    {R : Type} [AddCommMonoid R] (f : α → R)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (eq : S = {a,b,c}) :
    ∑ u ∈ S, f u = f a + (f b + f c) := by
  rw [eq, sum_insert (by simp [ab,ac]), sum_insert (by simp [bc]), sum_singleton]

lemma other_two (ha : A ∈ G.M) (hx : x ∈ A) :
    ∃ y z, y ∈ A ∧ z ∈ A ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ A = {x,y,z} := by
  have h : (A.erase x).card = 2 := by rw [card_erase_of_mem hx,size ha]
  obtain ⟨y,z,ne,e⟩ := card_eq_two.mp h
  have hy : y ∈ A.erase x := by simp [e]
  have hz : z ∈ A.erase x := by simp [e]
  exact ⟨y,z,(mem_erase.mp hy).2,(mem_erase.mp hz).2,(mem_erase.mp hy).1.symm,
    (mem_erase.mp hz).1.symm, ne, by rw [← e,insert_erase hx]⟩

lemma active_ex (h : 0 < G.l x) : ∃ T, T ∈ G.links x := card_pos.mp h

lemma r_le (ha : A ∈ G.M) (hx : x ∈ A) (h : 0 < G.l x) : G.r A x ≤ 2 := by
  obtain ⟨T,ht⟩ := active_ex h
  exact (card_le_card (opposites ha hx ht)).trans (mem_links.mp ht).1.2.le

lemma r_unique (ha : A ∈ G.M) (hx : x ∈ A) (h : 2 ≤ G.r A x) : G.l x ≤ 1 := by
  have sub : G.links x ⊆ {G.ext (A.erase x)} := by
    intro T ht
    exact mem_singleton.mpr (eq_of_subset_of_card_le (opposites ha hx ht)
      ((mem_links.mp ht).1.2.le.trans h)).symm
  exact (card_le_card sub).trans (by simp)

lemma r_star (ha : A ∈ G.M) (hx : x ∈ A) (h : 0 < G.r A x) :
    G.l x ≤ G.s+1 := by
  obtain ⟨u,hu⟩ := card_pos.mp h
  have sub : G.links x ⊆ G.star x u :=
    fun _ ht => mem_star.mpr ⟨ht,opposites ha hx ht hu⟩
  exact (card_le_card sub).trans (star_le (sub_supp ha hx) u)

lemma r_bounds (ha : A ∈ G.M) (hx : x ∈ A) (ly : 0 < G.l x) :
    G.r A x = 0 ∨ (G.r A x = 1 ∧ G.l x ≤ G.s + 1) ∨ (G.r A x = 2 ∧ G.l x ≤ 1) := by
  have r2 := r_le ha hx ly
  by_cases h : 2 ≤ G.r A x
  · exact .inr (.inr ⟨by omega,r_unique ha hx h⟩)
  by_cases h' : 0 < G.r A x
  · exact .inr (.inl ⟨by omega,r_star ha hx h'⟩)
  exact .inl (by omega)

lemma single_cover (ha : A ∈ G.M) (hx : x ∈ A) (hy : y ∈ A)
    (xy : x ≠ y) (ly : 0 < G.l y) : G.l x ≤ 2 * (G.s+1) := by
  obtain ⟨S,hs⟩ := active_ex ly
  have h := cover_bound (fun T ht => crossing ha hx hy xy ht hs) (star_le (sub_supp ha hx))
  rw [(mem_links.mp hs).1.2] at h
  exact h

lemma via_common {u v w : Fin n} (vw : v ≠ w)
    (h : ¬ Disjoint T ({u,v} : Block n)) (h' : ¬ Disjoint T ({u,w} : Block n))
    (ct : T.card = 2) : u ∈ T ∨ T = {v,w} := by
  by_cases ht : u ∈ T
  · exact .inl ht
  have a : v ∈ T := by
    by_contra hn
    exact h (disjoint_insert_right.mpr ⟨ht,disjoint_singleton_right.mpr hn⟩)
  have b : w ∈ T := by
    by_contra hn
    exact h' (disjoint_insert_right.mpr ⟨ht,disjoint_singleton_right.mpr hn⟩)
  exact .inr (eq_of_subset_of_card_le (insert_subset a (singleton_subset_iff.mpr b))
    (ct.le.trans (card_pair_eq_two_iff.mpr vw).ge)).symm

lemma two_covers_meet (ha : A ∈ G.M) (hx : x ∈ A) (hy : y ∈ A)
    (xy : x ≠ y) (ht : T ∈ G.links y) (hz : Z ∈ G.links y)
    (ne : T ≠ Z) (d : ¬ Disjoint T Z) : G.l x ≤ G.s+2 := by
  obtain ⟨u,hu,hu'⟩ := not_disjoint_iff.mp d
  obtain ⟨v,_,rfl⟩ := pair_split (mem_links.mp ht).1.2 hu
  obtain ⟨w,_,rfl⟩ := pair_split (mem_links.mp hz).1.2 hu'
  have vw : v ≠ w := fun e => ne (by rw [e])
  have sub : G.links x ⊆ insert {v,w} (G.star x u) := by
    intro R hr
    rcases via_common vw (crossing ha hx hy xy hr ht) (crossing ha hx hy xy hr hz)
        (mem_links.mp hr).1.2 with a | a
    · exact mem_insert_of_mem (mem_star.mpr ⟨hr,a⟩)
    · exact mem_insert.mpr (.inl a)
  exact (card_le_card sub).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (star_le (sub_supp ha hx) u) 1))

lemma two_covers_sep (ha : A ∈ G.M) (hx : x ∈ A) (hy : y ∈ A)
    (xy : x ≠ y) (ht : T ∈ G.links y) (hz : Z ∈ G.links y)
    (d : Disjoint T Z) : G.l x ≤ 4 := by
  have sub : G.links x ⊆ (T ×ˢ Z).image (fun p => ({p.1,p.2} : Block n)) := by
    intro R hr
    obtain ⟨u,hu,ut⟩ := not_disjoint_iff.mp (crossing ha hx hy xy hr ht)
    obtain ⟨v,hv,vz⟩ := not_disjoint_iff.mp (crossing ha hx hy xy hr hz)
    have uv : u ≠ v := fun e => disjoint_left.mp d ut (e.symm ▸ vz)
    exact mem_image.mpr ⟨(u,v), mem_product.mpr ⟨ut,vz⟩,
      eq_of_subset_of_card_le (insert_subset hu (singleton_subset_iff.mpr hv))
        ((mem_links.mp hr).1.2.le.trans (card_pair_eq_two_iff.mpr uv).ge)⟩
  exact (card_le_card sub).trans (card_image_le.trans
    (by rw [card_product, (mem_links.mp ht).1.2,(mem_links.mp hz).1.2] <;> decide))

lemma other_small (ha : A ∈ G.M) (hx : x ∈ A) (hy : y ∈ A)
    (xy : x ≠ y) (s2 : 2 ≤ G.s) (big : G.s+2 < G.l x) : G.l y ≤ 1 := by
  by_contra! h
  obtain ⟨T,ht,Z,hz,ne⟩ := one_lt_card.mp h
  by_cases d : Disjoint T Z
  · have := two_covers_sep ha hx hy xy ht hz d
    omega
  · exact big.not_ge (two_covers_meet ha hx hy xy ht hz ne d)

def bit (p : Prop) [Decidable p] : ℤ := if p then 1 else 0

def level (G : Game n) (A : Block n) (x : Fin n) : ℕ :=
  if G.l x = 0 then (if 3 ≤ G.r A x then 0 else 1)
  else if G.s ≤ 1 ∨ G.l x + G.r A x ≤ 3 then 2
  else if G.l x ≤ G.s + 2 then 3
  else if G.l x ≤ 2 * G.s + 2 then 4 else 5

def rate (i : ℕ) : ℤ :=
  if i ≤ 2 then 0 else if i = 3 then 1 else if i = 4 then 3 else 4

def demand (G : Game n) (A : Block n) (x : Fin n) : ℤ := rate (G.level A x)

def rich (G : Game n) (A : Block n) : Prop := ∃ x ∈ A, 4 * G.s + 1 < G.l x

instance richDec (G : Game n) (A : Block n) : Decidable (G.rich A) := by
  unfold rich
  infer_instance

lemma level_le (G : Game n) (A : Block n) (x : Fin n) : G.level A x < 6 := by
  unfold level
  split_ifs <;> omega

lemma level_act (G : Game n) (A : Block n) (x : Fin n) :
    2 ≤ G.level A x ↔ 0 < G.l x := by
  unfold level
  split_ifs <;> omega

lemma level_flag (ha : A ∈ G.M) (hx : x ∈ A) :
    G.level A x = 0 ↔ 3 ≤ G.r A x := by
  by_cases l0 : G.l x = 0
  · have e : G.level A x = if 3 ≤ G.r A x then 0 else 1 := by
      simp [level, l0]
    rw [e]
    by_cases h : 3 ≤ G.r A x <;> simp [h]
  · have r2 := r_le ha hx (Nat.pos_of_ne_zero l0)
    have hnot : ¬ 3 ≤ G.r A x := by omega
    have hne : G.level A x ≠ 0 := by
      unfold level
      split_ifs <;> omega
    exact ⟨fun h => (hne h).elim, fun h => (hnot h).elim⟩

lemma level_three (h : 3 ≤ G.level A x) :
    0 < G.l x ∧ 3 < G.l x + G.r A x := by
  unfold level at h
  split_ifs at h <;> omega

lemma level_four (h : 4 ≤ G.level A x) :
    2 ≤ G.s ∧ G.s+2 < G.l x := by
  unfold level at h
  split_ifs at h <;> omega

lemma nearby (ha : A ∈ G.M) (hx : x ∈ A) (hy : y ∈ A) (ne : x ≠ y) :
    (4 ≤ G.level A x → G.level A y ≤ 2) ∧
    (5 ≤ G.level A x → G.level A y ≤ 1) := by
  have h5 : 5 ≤ G.level A x → 2*(G.s+1) < G.l x := by
    unfold level
    split_ifs <;> omega
  constructor
  · intro h
    have := other_small ha hx hy ne (level_four h).1 (level_four h).2
    by_cases y0 : G.l y = 0
    · unfold level
      split_ifs <;> omega
    have hr := r_le ha hy (Nat.pos_of_ne_zero y0)
    unfold level
    split_ifs <;> omega
  · intro h
    by_contra! lvl
    have ly := (G.level_act A y).mp lvl
    exact (h5 h).not_ge (single_cover ha hx hy ne ly)

lemma rich_ge (ha : A ∈ G.M) (h : G.rich A) : 3 ≤ G.s := by
  obtain ⟨x,hx,lx⟩ := h
  have sq := link_square (sub_supp ha hx)
  by_contra! b
  have hs : G.s = 0 ∨ G.s = 1 ∨ G.s = 2 := by omega
  rcases hs with e | e | e <;> rw [e] at sq lx <;> norm_num at sq lx <;> omega

def Huge (G : Game n) (x : Fin n) := 4 * G.s + 1 < G.l x

lemma huge_three (ha : A ∈ G.M) (hx : x ∈ A) (h : G.Huge x) :
    3 * (G.s + 1) < G.l x := by
  have := rich_ge ha ⟨x,hx,h⟩
  unfold Huge at h
  omega

lemma huge_unique (ha : A ∈ G.M) (hx : x ∈ A) (h : G.Huge x) :
    G.act A = {x} := by
  have hl := huge_three ha hx h
  apply Subset.antisymm
  · intro y hy
    obtain ⟨hy,ly⟩ := mem_act.mp hy
    apply mem_singleton.mpr
    by_contra ne
    have := single_cover ha hx hy (Ne.symm ne) ly
    omega
  · exact singleton_subset_iff.mpr (mem_act.mpr ⟨hx, by omega⟩)

lemma rich_g (ha : A ∈ G.M) (h : G.rich A) : G.g A = 1 := by
  obtain ⟨x,hx,hl⟩ := h
  rw [g,huge_unique ha hx hl,card_singleton]

lemma active_sum (G : Game n) (A : Block n) :
    ∑ x ∈ A, bit (0 < G.l x) = G.g A := by
  unfold g act
  rw [card_filter,Nat.cast_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases a : 0 < G.l x <;> simp [bit,a]

lemma choose_active (ha : 0 < G.g A) : ∃ x ∈ A, 0 < G.l x := by
  obtain ⟨x,hx⟩ := card_pos.mp ha
  exact ⟨x, mem_act.mp hx⟩

lemma choose_away (ha : 2 ≤ G.g A) (x : Fin n) : ∃ y ∈ A, 0 < G.l y ∧ y ≠ x := by
  obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp (show 1 < (G.act A).card from ha)
  by_cases ex : u = x
  · exact ⟨v,(mem_act.mp hv).1,(mem_act.mp hv).2,fun e => uv (ex.trans e.symm)⟩
  · exact ⟨u,(mem_act.mp hu).1,(mem_act.mp hu).2,ex⟩

/- The one-block end of the link estimate. -/

def base (G : Game n) (A : Block n) (x : Fin n) : ℤ :=
  3 * ((G.l x : ℤ) - 1) + if G.r A x ≤ 2 then 3 * ((G.r A x : ℤ) - 2) else 0

lemma base_zero (hl : G.l x = 0) (A : Block n) : G.base A x ≤ -3 := by
  unfold base
  split <;> omega

lemma base_act (ha : A ∈ G.M) (hx : x ∈ A) (hl : 0 < G.l x) :
    G.base A x = 3 * ((G.l x : ℤ) + G.r A x - 3) := by
  rw [base, if_pos (r_le ha hx hl)]
  ring

lemma peak_all (hs : G.s = 1) (hd : 3 ≤ G.D) (hx : x ∈ G.W) : G.P ∈ G.links x := by
  have sub : nbr G.E G.P ⊆ G.W := by
    intro z hz
    by_contra h
    exact G.meets (mem_nbr.mp hz) (disjoint_insert_left.mpr ⟨h,G.avoidP.symm⟩)
  have eq : nbr G.E G.P = G.W :=
    eq_of_subset_of_card_le sub (by rw [G.sizeW, hs]; exact hd)
  have hu : G.P ⊆ G.U :=
    fun _ h => mem_U.mpr (disjoint_left.mp G.avoidP.symm h)
  exact mem_links.mpr ⟨⟨hu,G.pairP⟩,mem_nbr.mp (by rw [eq]; exact hx)⟩

lemma covered_by_stars (ha : A ∈ G.M) (hx : x ∈ A) (hy : y ∈ A) (ne : x ≠ y)
    {u v : Fin n} (ht : ({u,v} : Block n) ∈ G.links y) :
    G.links x ⊆ G.star x u ∪ G.star x v := by
  intro S hs
  obtain ⟨a,has,hat⟩ := not_disjoint_iff.mp (crossing ha hx hy ne hs ht)
  simp only [mem_insert,mem_singleton] at hat
  rcases hat with rfl | rfl
  · exact mem_union_left _ (mem_star.mpr ⟨hs,has⟩)
  · exact mem_union_right _ (mem_star.mpr ⟨hs,has⟩)

lemma no_three (ha : A ∈ G.M) (hx : x ∈ A) (hy : y ∈ A) (ne : x ≠ y)
    (hs : G.s = 1) (hl : 4 ≤ G.l x) : G.D < 3 := by
  by_contra! hd
  have wx := sub_supp ha hx
  have px := peak_all hs hd wx
  have py := peak_all hs hd (sub_supp ha hy)
  obtain ⟨u,v,_,e⟩ := card_eq_two.mp G.pairP
  rw [e] at px py
  have sub := card_le_card (covered_by_stars ha hx hy ne py)
  have pos : 0 < (G.star x u ∩ G.star x v).card :=
    card_pos.mpr ⟨{u,v},mem_inter.mpr ⟨mem_star.mpr ⟨px,by simp⟩,mem_star.mpr ⟨px,by simp⟩⟩⟩
  have tot := card_union_add_card_inter (G.star x u) (G.star x v)
  have su := star_le wx u
  have sv := star_le wx v
  unfold l at hl
  omega

lemma small_opp (ha : A ∈ G.M) (hx : x ∈ A) (hy : y ∈ A) (ne : x ≠ y)
    (hs : G.s = 1) (hl : 4 ≤ G.l x) (ly : 0 < G.l y) : G.r A y = 0 := by
  have hd := no_three ha hx hy ne hs hl
  by_contra h
  obtain ⟨u,hu⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨T,ht⟩ := active_ex ly
  obtain ⟨v,_,rfl⟩ := pair_split (mem_links.mp ht).1.2 (opposites ha hy ht hu)
  have sub := (card_le_card (covered_by_stars ha hx hy ne ht)).trans (card_union_le _ _)
  have sv := star_le (sub_supp ha hx) v
  have su := G.star_q x u
  unfold l at hl
  have lq : 2 ≤ G.q {x,u} := by omega
  have ce : (A.erase y).card = 2 := by rw [card_erase_of_mem hy, size ha]
  obtain ⟨z,_,ez⟩ := pair_split ce (mem_erase.mpr ⟨ne,hx⟩)
  obtain ⟨uu,eu⟩ := mem_ext.mp hu
  rw [ez] at eu
  have nz : z ∉ G.ext {x,u} := by
    have hyz : z ∈ A.erase y := by simp [ez]
    exact fun h => mem_U.mp (mem_ext.mp h).1 (sub_supp ha (mem_erase.mp hyz).2)
  have nx : x ≠ u := fun h => mem_U.mp uu (h ▸ sub_supp ha hx)
  have sub' : insert z (G.ext {x,u}) ⊆ nbr G.E {x,u} := by
    refine insert_subset (mem_nbr.mpr ?_) (fun _ hh => mem_nbr.mpr (mem_ext.mp hh).2)
    rw [show insert z ({x,u} : Block n) = {u,x,z} by ext; simp <;> tauto]
    exact eu
  have b := (card_le_card sub').trans (G.peak _ (card_pair_eq_two_iff.mpr nx))
  rw [card_insert_of_notMem nz] at b
  unfold q at lq
  unfold D at hd
  omega

lemma small_other (ha : A ∈ G.M) (hx : x ∈ A) (hy : y ∈ A) (ne : x ≠ y)
    (hs : G.s = 1) (hl : 4 ≤ G.l x) : G.base A y ≤ -3 := by
  by_cases l0 : G.l y = 0
  · exact base_zero l0 _
  have ly := Nat.pos_of_ne_zero l0
  have star1 (u : Fin n) : (G.star y u).card ≤ 1 := by
    refine card_le_one_iff.mpr ?_
    intro T Z ht hz
    by_contra h
    obtain ⟨ht,ut⟩ := mem_star.mp ht
    obtain ⟨hz,uz⟩ := mem_star.mp hz
    have := two_covers_meet ha hx hy ne ht hz h (not_disjoint_iff.mpr ⟨u,ut,uz⟩)
    omega
  obtain ⟨T,ht⟩ := active_ex (show 0 < G.l x by omega)
  have b := cover_bound (fun S h => crossing ha hy hx ne.symm h ht) star1
  rw [(mem_links.mp ht).1.2] at b
  rw [base_act ha hy ly, small_opp ha hx hy ne hs hl ly]
  omega

lemma small_base (ha : A ∈ G.M) (hs : G.s = 1) : (∑ x ∈ A, G.base A x) ≤ 0 := by
  by_cases h : ∃ x ∈ A, 4 ≤ G.l x
  · obtain ⟨x,hx,hl⟩ := h
    obtain ⟨y,z,hy,hz,xy,xz,yz,e⟩ := other_two ha hx
    have by' := small_other ha hx hy xy hs hl
    have bz := small_other ha hx hz xz hs hl
    have sq := link_square (sub_supp ha hx)
    rw [hs] at sq
    have r0 : G.r A x = 0 := by
      by_contra hp
      have := r_star ha hx (Nat.pos_of_ne_zero hp)
      omega
    rw [sum_three _ xy xz yz e, base_act ha hx (by omega),r0]
    norm_num at sq
    omega
  · push Not at h
    refine sum_nonpos fun x hx => ?_
    by_cases z : G.l x = 0
    · exact (base_zero z A).trans (by decide)
    have hr := r_bounds ha hx (Nat.pos_of_ne_zero z)
    have h3 := h x hx
    rw [base_act ha hx (Nat.pos_of_ne_zero z)]
    omega

lemma base_pay (ha : A ∈ G.M) (hx : x ∈ A) (hs : 2 ≤ G.s) (hl : G.l x ≤ 2*G.s+2) :
    G.base A x ≤ 3 * ((G.s : ℤ) - 1) * G.demand A x := by
  by_cases z : G.l x = 0
  · have d : G.demand A x = 0 := by
      unfold demand level rate
      split_ifs <;> omega
    rw [d, mul_zero]
    exact (base_zero z A).trans (by decide)
  have ly := Nat.pos_of_ne_zero z
  have hr := r_bounds ha hx ly
  rw [base_act ha hx ly]
  unfold demand level
  rw [if_neg z]
  split_ifs <;> norm_num [rate] <;> omega

/- The additional payments for a large link. All sums here are ordered. -/

def tax (i j : ℕ) : ℤ := if 2 ≤ i ∨ 2 ≤ j then 12 else if 0 < i ∨ 0 < j then 8 else 0

def extra (G : Game n) (A B C : Block n) : ℤ :=
  if G.rich A then tax (G.g B) (G.g C) else 0

lemma tax_symm (i j : ℕ) : tax i j = tax j i := by
  unfold tax
  split_ifs <;> omega

lemma extra_symm (G : Game n) (A B C : Block n) : G.extra A B C = G.extra A C B := by
  unfold extra
  rw [tax_symm]

lemma extra_nonneg (G : Game n) (A B C : Block n) : 0 ≤ G.extra A B C := by
  unfold extra tax
  split_ifs <;> omega

lemma tax_lower {i j : ℕ} (hi : i ≤ 3) (hj : j ≤ 3) :
    12 * (i : ℤ) + 12 * j - 4 * i * j ≤ 3 * tax i j := by
  interval_cases i <;> interval_cases j <;> norm_num [tax]

lemma poly_tax {s t u v : ℤ} (hs : 3 ≤ s) (ht : 0 ≤ t) (tc : t ≤ 3*(s-1))
    (h1 : t ≤ u) (h2 : 3*t-2*(s-1) ≤ u) (hv : v ≤ (s+1)^2)
    (hv' : v ≤ (s+1)*(1+t)) :
    18*(v-4*s-1) ≤ 24*(s-2)*t - 4*t^2 + 4*u := by
  by_cases h : t < s
  · have d : 0 ≤ (6*s-8-4*t)*t := mul_nonneg (by omega) ht
    nlinarith only [d, h1, hv', h]
  · have d : 0 ≤ (t-s)*(20*s-36-4*t) := mul_nonneg (by omega) (by omega)
    nlinarith only [d,h2,hv,sq_nonneg (s-2)]

def levy (G : Game n) (A : Block n) : ℤ :=
  ∑ B ∈ G.M.erase A, ∑ C ∈ (G.M.erase A).erase B, G.extra A B C

lemma levy_nonneg (G : Game n) (A : Block n) : 0 ≤ G.levy A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => extra_nonneg _ _ _ _

set_option maxHeartbeats 800000 in
lemma levy_lower (ha : A ∈ G.M) (large : G.rich A) :
    let t := ∑ B ∈ G.M.erase A, (G.g B : ℤ)
    let u := ∑ B ∈ G.M.erase A, (G.g B : ℤ)^2
    24*((G.s : ℤ)-2)*t - 4*t^2 + 4*u ≤ 3 * G.levy A := by
  let L := G.M.erase A
  let f := fun B => (G.g B : ℤ)
  let t := ∑ B ∈ L, f B
  have s3 := rich_ge ha large
  have cl : (L.card : ℤ) = (G.s : ℤ)-1 := by
    dsimp [L]
    rw [card_erase_of_mem ha, G.sizeM]
    omega
  have row (B : Block n) (hb : B ∈ L) :
      12*((G.s : ℤ)-2)*f B + 12*(t - f B) - 4 * f B * (t - f B) ≤
        ∑ C ∈ L.erase B, 3 * G.extra A B C := by
    have c : ((L.erase B).card : ℤ) = (G.s : ℤ)-2 := by
      have q := card_erase_add_one hb
      omega
    have e : ∑ C ∈ L.erase B, f C = t - f B :=
      eq_sub_of_add_eq (sum_erase_add _ _ hb)
    calc
      _ = ∑ C ∈ L.erase B, (12 * f B + 12 * f C - 4 * f B * f C) := by
        rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← mul_sum,e,c]
        ring
      _ ≤ _ := by
        refine sum_le_sum fun C hc => ?_
        rw [extra,if_pos large]
        exact tax_lower (g_le (mem_of_mem_erase hb)) (g_le (mem_of_mem_erase (mem_of_mem_erase hc)))
  have b := sum_le_sum row
  simp only [← mul_sum] at b
  change _ ≤ 3 * G.levy A at b
  refine le_trans ?_ b
  change 24*((G.s : ℤ)-2)*t - 4*t^2 + 4*(∑ B ∈ L, (f B)^2) ≤ _
  have r (B : Block n) :
      12*((G.s : ℤ)-2)*f B + 12*(t - f B) - 4 * f B * (t - f B) =
        12*((G.s : ℤ)-2)*f B + 12*t - 12*f B - 4*t*f B + 4*(f B)^2 := by ring
  simp only [r, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, cl]
  change 24*((G.s : ℤ)-2)*t - 4*t^2 + 4*(∑ B ∈ L, (f B)^2) ≤
    12*((G.s : ℤ)-2)*t + ((G.s : ℤ)-1)*(12*t) - 12*t - 4*t*t + 4*(∑ B ∈ L, (f B)^2)
  exact le_of_eq (by ring)

set_option maxHeartbeats 800000 in
lemma levy_covers (ha : A ∈ G.M) (hx : x ∈ A) (big : G.Huge x) :
    6*((G.l x : ℤ)-4*G.s-1) ≤ G.levy A := by
  have large : G.rich A := ⟨x,hx,big⟩
  let L := G.M.erase A
  let t := ∑ B ∈ L, (G.g B : ℤ)
  let u := ∑ B ∈ L, (G.g B : ℤ)^2
  have s3 := rich_ge ha large
  have cl : (L.card : ℤ) = (G.s : ℤ)-1 := by
    dsimp [L]
    rw [card_erase_of_mem ha, G.sizeM]
    omega
  have tc : t ≤ 3*((G.s : ℤ)-1) := by
    calc
      _ ≤ ∑ _ ∈ L, (3 : ℤ) := sum_le_sum fun B hb => by
        exact_mod_cast g_le (mem_of_mem_erase hb : B ∈ G.M)
      _ = _ := by rw [sum_const,nsmul_eq_mul,cl,mul_comm]
  have h1 : t ≤ u := by
    refine sum_le_sum fun B _ => ?_
    by_cases e : G.g B = 0
    · simp [e]
    · have b : (1 : ℤ) ≤ G.g B := by omega
      nlinarith
  have h2 : 3*t-2*((G.s : ℤ)-1) ≤ u := by
    calc
      _ = ∑ B ∈ L, (3*(G.g B : ℤ)-2) := by
        rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,cl]
        unfold t
        ring
      _ ≤ _ := by
        refine sum_le_sum fun B hb => ?_
        have d := g_le (mem_of_mem_erase hb : B ∈ G.M)
        generalize G.g B = k at d ⊢
        interval_cases k <;> norm_num
  have ht : 0 ≤ t := sum_nonneg fun _ _ => by positivity
  have d : (G.D : ℤ) ≤ 1+t := by
    have h := G.D_le
    rw [← add_sum_erase G.M G.g ha, rich_g ha large] at h
    unfold t L
    exact_mod_cast h
  have hv : (G.l x : ℤ) ≤ ((G.s : ℤ)+1)^2 := by exact_mod_cast link_square (sub_supp ha hx)
  have hv' : (G.l x : ℤ) ≤ ((G.s : ℤ)+1)*(1+t) := by
    refine le_trans (b := ((G.s : ℤ)+1)*G.D) ?_ (mul_le_mul_of_nonneg_left d (by positivity))
    exact_mod_cast link_bound (sub_supp ha hx) (star_peak (sub_supp ha hx))
  have b := (poly_tax (by omega) ht tc h1 h2 hv hv').trans (levy_lower ha large)
  omega

lemma demand_nonneg (G : Game n) (A : Block n) (x : Fin n) : 0 ≤ G.demand A x := by
  unfold demand rate
  split_ifs <;> omega

set_option maxHeartbeats 800000 in
lemma block_pay (ha : A ∈ G.M) :
    2 * (∑ x ∈ A, G.base A x) ≤
      6 * ((G.s : ℤ)-1) * (∑ x ∈ A, G.demand A x) + G.levy A := by
  have sp : 0 < G.s := G.sizeM ▸ card_pos.mpr ⟨A,ha⟩
  have levy := G.levy_nonneg A
  by_cases hs : G.s = 1
  · have sm := small_base ha hs
    rw [hs]
    norm_num
    omega
  have s2 : 2 ≤ G.s := by omega
  by_cases big : ∃ x ∈ A, 2*G.s+2 < G.l x
  · obtain ⟨x,hx,lx⟩ := big
    have r0 : G.r A x = 0 := by
      by_contra h
      have := r_star ha hx (Nat.pos_of_ne_zero h)
      omega
    have d : G.demand A x = 4 := by
      unfold demand level
      split_ifs <;> norm_num [rate] <;> omega
    have fo : 4 ≤ ∑ y ∈ A, G.demand A y :=
      d.ge.trans (single_le_sum (f := G.demand A) (fun a _ => G.demand_nonneg A a) hx)
    have ar : 6*((G.s : ℤ)-1)*4 ≤ 6*((G.s : ℤ)-1)*(∑ y ∈ A, G.demand A y) :=
      mul_le_mul_of_nonneg_left fo (by omega)
    have el : 6*((G.l x : ℤ)-4*G.s-1) ≤ G.levy A := by
      by_cases h : 4*G.s+1 < G.l x
      · exact levy_covers ha hx h
      · omega
    obtain ⟨y,z,hy,hz,xy,xz,yz,e⟩ := other_two ha hx
    have ly : G.l y = 0 := by
      by_contra h
      exact lx.not_ge (by simpa [Nat.mul_add] using single_cover ha hx hy xy (Nat.pos_of_ne_zero h))
    have lz : G.l z = 0 := by
      by_contra h
      exact lx.not_ge (by simpa [Nat.mul_add] using single_cover ha hx hz xz (Nat.pos_of_ne_zero h))
    have by' := base_zero ly A
    have bz := base_zero lz A
    rw [sum_three (G.base A) xy xz yz e, base_act ha hx (by omega), r0]
    omega
  · push Not at big
    have h := sum_le_sum (s := A) (fun x hx => base_pay ha hx s2 (big x hx))
    rw [← mul_sum] at h
    linarith

/- Disjoint exterior representatives for the column inequalities. -/

def signal (i t : ℕ) : Bool :=
  decide ((2 ≤ i ∧ 3 ≤ t) ∨ (3 ≤ i ∧ 2 ≤ t) ∨ (4 ≤ i ∧ 1 ≤ t))

def strong (i t : ℕ) : Bool :=
  decide ((2 ≤ i ∧ 4 ≤ t) ∨ (3 ≤ i ∧ 2 ≤ t) ∨ (4 ≤ i ∧ 1 ≤ t))

def Starts (G : Game n) (x : Fin n) (Q : Block n) :=
  ∃ T ∈ G.links x, ∃ u ∈ G.ext Q, u ∉ T

def Forces (G : Game n) (x : Fin n) (Q R : Block n) :=
  ∃ T ∈ G.links x, ∃ u ∈ G.ext Q, u ∉ T ∧ ∃ v ∈ G.ext R, v ∉ insert u T

lemma starters (ha : A ∈ G.M) (hx : x ∈ A)
    (h : signal (G.level A x) (min (G.q Q) 4) = true) : G.Starts x Q := by
  by_contra no
  have sub (T : Block n) (ht : T ∈ G.links x) : G.ext Q ⊆ T :=
    fun u hu => Classical.byContradiction fun nu => no ⟨T,ht,u,hu,nu⟩
  have le2 (a : 0 < G.l x) : G.q Q ≤ 2 := by
    obtain ⟨T,ht⟩ := active_ex a
    exact (card_le_card (sub T ht)).trans (mem_links.mp ht).1.2.le
  have le1 (q : 2 ≤ G.q Q) : G.l x ≤ 1 := by
    have inc : G.links x ⊆ {G.ext Q} := by
      intro T ht
      exact mem_singleton.mpr (eq_of_subset_of_card_le (sub _ ht)
        ((mem_links.mp ht).1.2.le.trans q)).symm
    exact (card_le_card inc).trans (by simp)
  have lest (q : 1 ≤ G.q Q) : G.l x ≤ G.s+1 := by
    obtain ⟨u,hu⟩ := card_pos.mp q
    have inc : G.links x ⊆ G.star x u := fun _ ht => mem_star.mpr ⟨ht,sub _ ht hu⟩
    exact (card_le_card inc).trans (star_le (sub_supp ha hx) u)
  simp only [signal,decide_eq_true_eq] at h
  rcases h with h | h | h
  · have := le2 ((G.level_act A x).mp h.1)
    omega
  · obtain ⟨a,b⟩ := level_three h.1
    have lx := le1 (by omega)
    have rx := r_le ha hx a
    omega
  · have lx := lest (by omega)
    have hi := (level_four h.1).2
    omega

def avoidU (G : Game n) (x u : Fin n) := (G.links x).filter fun T => u ∉ T

lemma one_avoid {R : Block n} (no : ¬ G.Forces x Q R) (hr : 3 ≤ G.q R)
    {u : Fin n} (h : u ∈ G.ext Q) : (G.avoidU x u).card ≤ 1 := by
  have eq (T : Block n) (ht : T ∈ G.avoidU x u) : T = (G.ext R).erase u := by
    obtain ⟨ht,ut⟩ := mem_filter.mp ht
    have sub : (G.ext R).erase u ⊆ T := by
      intro v hv
      obtain ⟨ne,hv⟩ := mem_erase.mp hv
      by_contra nv
      exact no ⟨T,ht,u,h,ut,v,hv,by simp [ne,nv]⟩
    have c : 2 ≤ ((G.ext R).erase u).card := by
      unfold q at hr
      rw [card_erase_eq_ite]
      split <;> omega
    exact (eq_of_subset_of_card_le sub ((mem_links.mp ht).1.2.le.trans c)).symm
  exact card_le_one.mpr fun T ht S hs => (eq T ht).trans (eq S hs).symm

lemma two_avoid {u v : Fin n} (ne : u ≠ v)
    (hu : (G.avoidU x u).card ≤ 1) (hv : (G.avoidU x v).card ≤ 1) :
    G.l x ≤ 3 ∧ (0 < G.r A x → x ∈ A → A ∈ G.M → G.l x ≤ 2) := by
  let H := G.avoidU x u ∪ G.avoidU x v
  have b : H.card ≤ 2 := (card_union_le _ _).trans (Nat.add_le_add hu hv)
  have inc : G.links x ⊆ insert {u,v} H := by
    intro T ht
    by_cases a : u ∈ T
    · by_cases c : v ∈ T
      · exact mem_insert.mpr (.inl (eq_of_subset_of_card_le
          (insert_subset a (singleton_subset_iff.mpr c))
          ((mem_links.mp ht).1.2.le.trans (card_pair_eq_two_iff.mpr ne).ge)).symm)
      · exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨ht,c⟩))
    · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨ht,a⟩))
  refine ⟨(card_le_card inc).trans ((card_insert_le _ _).trans (Nat.succ_le_succ b)), ?_⟩
  intro r hx ha
  by_cases p : ({u,v} : Block n) ∈ G.links x
  · obtain ⟨z,hz⟩ := card_pos.mp r
    have all (T : Block n) (ht : T ∈ G.links x) := opposites ha hx ht hz
    have zp := all _ p
    simp only [mem_insert,mem_singleton] at zp
    rcases zp with zu | zv
    · subst u
      have e : G.avoidU x z = ∅ := eq_empty_of_forall_notMem fun T ht =>
        (mem_filter.mp ht).2 (all _ (mem_filter.mp ht).1)
      have b' : H.card ≤ 1 := by simpa [H,e] using hv
      exact (card_le_card inc).trans ((card_insert_le _ _).trans (Nat.succ_le_succ b'))
    · subst v
      have e : G.avoidU x z = ∅ := eq_empty_of_forall_notMem fun T ht =>
        (mem_filter.mp ht).2 (all _ (mem_filter.mp ht).1)
      have b' : H.card ≤ 1 := by simpa [H,e] using hu
      exact (card_le_card inc).trans ((card_insert_le _ _).trans (Nat.succ_le_succ b'))
  · have sub : G.links x ⊆ H := by
      intro T ht
      rcases mem_insert.mp (inc ht) with rfl | h
      · exact (p ht).elim
      · exact h
    exact (card_le_card sub).trans b

lemma force_reps {R : Block n} (ha : A ∈ G.M) (hx : x ∈ A)
    (h : strong (G.level A x) (min (G.q Q) 4) = true)
    (hr : 3 ≤ G.q R) : G.Forces x Q R := by
  by_contra no
  simp only [strong,decide_eq_true_eq] at h
  rcases h with h | h | h
  · obtain ⟨T,ht⟩ := active_ex ((G.level_act A x).mp h.1)
    obtain ⟨v,hv,nv⟩ := exists_mem_notMem_of_card_lt_card
      (show T.card < (G.ext R).card from lt_of_eq_of_lt (mem_links.mp ht).1.2 hr)
    have ct := card_insert_le v T
    have t := (mem_links.mp ht).1.2
    have q4 : 4 ≤ G.q Q := by omega
    obtain ⟨u,hu,nu⟩ := exists_mem_notMem_of_card_lt_card
      (show (insert v T).card < (G.ext Q).card from lt_of_lt_of_le (by omega) q4)
    simp only [mem_insert,not_or] at nu
    exact no ⟨T,ht,u,hu,nu.2,v,hv,by simp [Ne.symm nu.1,nv]⟩
  · obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp (show 1 < G.q Q by omega)
    obtain ⟨b,c⟩ := two_avoid (A := A) ne (one_avoid no hr hu) (one_avoid no hr hv)
    obtain ⟨a,d⟩ := level_three h.1
    have low := c (by omega) hx ha
    have hr := r_bounds ha hx a
    omega
  · obtain ⟨u,hu⟩ := card_pos.mp (show 0 < G.q Q by omega)
    have sub : G.links x ⊆ G.star x u ∪ G.avoidU x u := by
      intro T ht
      by_cases e : u ∈ T
      · exact mem_union_left _ (mem_star.mpr ⟨ht,e⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨ht,e⟩)
    have b : G.l x ≤ G.s + 1 + 1 := (card_le_card sub).trans
      ((card_union_le _ _).trans (Nat.add_le_add (star_le (sub_supp ha hx) u)
        (one_avoid no hr hu)))
    exact (level_four h.1).2.not_ge b

lemma Starts.play (h : G.Starts x Q) (hx : x ∈ G.W) (hq : Q ⊆ G.W) (nq : x ∉ Q) :
    G.Play (insert x Q) 3 2 := by
  obtain ⟨T,ht,u,hu,nu⟩ := h
  obtain ⟨hu,he⟩ := mem_ext.mp hu
  exact two_parts hx ht hq nq (singleton_subset_iff.mpr hu) (by simpa [union_comm] using he)
    (disjoint_singleton_right.mpr nu) (show ({u} : Block n).card ≤ 1 by simp)

lemma Forces.play {R : Block n} (h : G.Forces x Q R) (hx : x ∈ G.W) (hq : Q ⊆ G.W)
    (nq : x ∉ Q) (hr : R ⊆ G.W) (dr : Disjoint R (insert x Q)) :
    G.Play (R ∪ insert x Q) 4 3 := by
  obtain ⟨T,ht,u,hu,nu,v,hv,nv⟩ := h
  obtain ⟨hu,he⟩ := mem_ext.mp hu
  obtain ⟨hv,ev⟩ := mem_ext.mp hv
  obtain ⟨M,hm,cm,sm⟩ := two_units hx ht hq nq (singleton_subset_iff.mpr hu)
    (by simpa [union_comm] using he) (disjoint_singleton_right.mpr nu)
  obtain ⟨⟨tu,ct⟩,_⟩ := mem_links.mp ht
  have s1 : insert x Q ⊆ G.W := insert_subset hx hq
  have s2 : T ∪ {u} ⊆ G.U := union_subset tu (singleton_subset_iff.mpr hu)
  have d : Disjoint (insert v R) (supp M) := by
    apply disjoint_of_subset_right sm
    apply disjoint_insert_left.mpr
    constructor
    · have v1 : v ∉ insert x Q := fun a => mem_U.mp hv (s1 a)
      have v2 : v ∉ T ∪ {u} := by simpa [union_comm] using nv
      intro h
      rcases mem_union.mp h with h | h
      · exact v1 h
      · exact v2 h
    · exact disjoint_union_right.mpr ⟨dr,disjoint_of_subset_left hr
        (disjoint_of_subset_right s2 G.sepWU)⟩
  refine ⟨union_subset hr s1, insert v (T ∪ {u}), insert (insert v R) M, insert_subset hv s2,
    ?_, match_add hm ev d, ?_, ?_⟩
  · have b := card_union_le T ({u} : Block n)
    rw [ct,card_singleton] at b
    exact (card_insert_le _ _).trans (Nat.succ_le_succ b)
  · rw [card_insert_of_notMem (outside_match (G.uniform _ ev) d),cm]
  · intro a h
    obtain ⟨F,hf,ha⟩ := mem_supp.mp h
    rcases mem_insert.mp hf with rfl | hf
    · simp only [mem_union, mem_insert] at ha ⊢
      tauto
    · have b := sm (sub_supp hf ha)
      simp only [mem_union, mem_insert] at b ⊢
      tauto

/- A small Boolean fold. Its only use is checking bounded arithmetic tables. -/

def scan (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i+1 => scan f i && f i

lemma scan_get {f : ℕ → Bool} {n i : ℕ} (h : scan f n = true) (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scan,Bool.and_eq_true_iff] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e | lt
    · exact e.symm ▸ h.2
    · exact ih h.1 lt

def mark (i : ℕ) : ℤ := bit (i = 0)

def price (g : ℕ) (h b : ℤ) (t : ℕ) : ℤ :=
  if t = 0 then -6
  else if t = 1 then -3-h+b
  else if t = 2 then 0
  else if t = 3 then 2*((g : ℤ)-2+h-b)
  else 2*((g : ℤ)-1)

def activeN (i : ℕ) : ℕ := if 2 ≤ i then 1 else 0

def alert (j k e f : ℕ) := signal j f || signal k e
def lock (j k e f : ℕ) := strong j f || strong k e

def credit (i j k e f y : ℕ) : ℤ :=
  (if lock j k e f then 4 else 0) +
  if alert j k e f = true ∧ i ≠ 0 ∧ y ≠ 0 then 2 else 0

def side (i j k d e f y : ℕ) : ℤ :=
  2 * rate i + price (activeN i + (activeN j + activeN k)) (mark i) (mark y) d -
    credit i j k e f y

def adjacent (i j : ℕ) : Bool := decide ((4 ≤ i → j ≤ 2) ∧ (5 ≤ i → j ≤ 1))

def neighbours (i j k : ℕ) : Bool :=
  ((((adjacent i j && adjacent i k) && adjacent j i) && adjacent j k) &&
    adjacent k i) && adjacent k j

def lineAllowed (i j k d e f y : ℕ) : Bool :=
  decide (y = 0 → lock j k e f = false ∧ lock k i f d = false ∧ lock i j d e = false)

def lineTest (i j k d e f y : ℕ) : Bool :=
  !lineAllowed i j k d e f y ||
    decide (side i j k d e f y + (side j k i e f d y + side k i j f d e y) ≤ 0)

def lineTable (i j k : ℕ) : Bool :=
  !neighbours i j k ||
    scan (fun d => scan (fun e => scan (fun f => scan (lineTest i j k d e f) 2) 5) 5) 5

set_option maxHeartbeats 12000000 in
lemma lineCertificate :
    scan (fun i => scan (fun j => scan (lineTable i j) 6) 6) 6 = true := by
  decide +kernel

lemma line_arith {i j k d e f y : ℕ} (hi : i < 6) (hj : j < 6) (hk : k < 6)
    (hd : d < 5) (he : e < 5) (hf : f < 5) (hy : y < 2) (hn : neighbours i j k = true)
    (ha : lineAllowed i j k d e f y = true) :
    side i j k d e f y + (side j k i e f d y + side k i j f d e y) ≤ 0 := by
  have h1 : scan (fun j => scan (lineTable i j) 6) 6 = true :=
    scan_get (n := 6) (i := i) lineCertificate hi
  have h2 : scan (lineTable i j) 6 = true :=
    scan_get (n := 6) (i := j) h1 hj
  have h3 : lineTable i j k = true :=
    scan_get (n := 6) (i := k) h2 hk
  simp [lineTable,hn] at h3
  have h4 : scan (fun e => scan (fun f => scan (lineTest i j k d e f) 2) 5) 5 = true :=
    scan_get (n := 5) (i := d) h3 hd
  have h5 : scan (fun f => scan (lineTest i j k d e f) 2) 5 = true :=
    scan_get (n := 5) (i := e) h4 he
  have h6 : scan (lineTest i j k d e f) 2 = true :=
    scan_get (n := 5) (i := f) h5 hf
  have h7 : lineTest i j k d e f y = true :=
    scan_get (n := 2) (i := y) h6 hy
  simpa [lineTest,ha] using h7

def miss (G : Game n) (F : Block n) : ℤ := bit (F ∉ G.E)
def low (G : Game n) (F : Block n) : ℤ := bit (G.q F ≤ 2)
def high (G : Game n) (A : Block n) (x : Fin n) : ℤ := bit (3 ≤ G.r A x)
def status (G : Game n) (A : Block n) (x : Fin n) : ℕ :=
  if 3 ≤ G.r A x then 0 else 1
def cap (G : Game n) (x y : Fin n) := min (G.q {x,y}) 4

def room (G : Game n) (B : Block n) (x y : Fin n) : ℤ :=
  G.low (B.erase y) + ∑ z ∈ B.erase y, G.low {x,z}

def mixedCell (G : Game n) (A B : Block n) (x y : Fin n) : ℤ :=
  2 * G.demand A x +
    price (G.g A) (G.high A x) (G.high B y) (G.cap x y) +
    2 * (G.high A x * bit (0 < G.l y) - G.miss (insert x (B.erase y)) * G.room B x y)

lemma miss_one (h : T ∉ G.E) : G.miss T = 1 := by simp [miss,bit,h]

lemma miss_nn (G : Game n) (F : Block n) : 0 ≤ G.miss F := by
  unfold miss bit
  split <;> omega

lemma low_nn (G : Game n) (F : Block n) : 0 ≤ G.low F := by
  unfold low bit
  split <;> omega

lemma low_one (h : G.q Q ≤ 2) : G.low Q = 1 := by simp [low,bit,h]

lemma low_zero (h : 3 ≤ G.q Q) : G.low Q = 0 := by
  simp [low,bit,show ¬ G.q Q ≤ 2 by omega]

lemma mark_status (G : Game n) (A : Block n) (x : Fin n) :
    mark (G.status A x) = G.high A x := by
  by_cases h : 3 ≤ G.r A x <;> simp [mark,status,high,bit,h]

lemma mark_level (ha : A ∈ G.M) (hx : x ∈ A) :
    mark (G.level A x) = G.high A x := by simp only [mark,high,bit,level_flag ha hx]

lemma status_lt (G : Game n) (B : Block n) (y : Fin n) : G.status B y < 2 := by
  unfold status
  split <;> decide

lemma cap_lt (G : Game n) (x y : Fin n) : G.cap x y < 5 := by unfold cap; omega

lemma cnt_levels {a b c : Fin n} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (e : A = {a,b,c}) :
    activeN (G.level A a) + (activeN (G.level A b) + activeN (G.level A c)) = G.g A := by
  have act : ∀ x, activeN (G.level A x) = (if 0 < G.l x then 1 else 0) := by
    intro x
    simp only [activeN,level_act]
  simp only [act]
  rw [g,Game.act,card_filter,sum_three _ ab ac bc e]

lemma neighbours_of_mem {a b c : Fin n} (ha : A ∈ G.M)
    (h1 : a ∈ A) (h2 : b ∈ A) (h3 : c ∈ A) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    neighbours (G.level A a) (G.level A b) (G.level A c) = true := by
  simp only [neighbours,adjacent,Bool.and_eq_true_iff,decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨nearby ha h1 h2 ab,nearby ha h1 h3 ac⟩,nearby ha h2 h1 ab.symm⟩,
    nearby ha h2 h3 bc⟩,nearby ha h3 h1 ac.symm⟩,nearby ha h3 h2 bc.symm⟩

def pairBill (G : Game n) (A B : Block n) : ℤ :=
  ∑ x ∈ A, ∑ y ∈ B, G.mixedCell A B x y

/- Implementation of the local payments in a column. -/

lemma pair_in (ha : A ∈ G.M) (hb : B ∈ G.M) (hx : x ∈ A) (hy : y ∈ B) :
    ({x,y} : Block n) ⊆ G.W :=
  insert_subset (sub_supp ha hx) (singleton_subset_iff.mpr (sub_supp hb hy))

lemma mixed_high (ha : A ∈ G.M) (hb : B ∈ G.M) (ab : A ≠ B)
    (hx : x ∈ A) (hy : y ∈ B) (hi : 3 ≤ G.r A x) (ly : 0 < G.l y) :
    insert x (B.erase y) ∉ G.E := by
  intro e
  have d := disjoint_left.mp (sep ha hb ab)
  have p := (link_play (sub_supp hb hy) ly).addPair
    ((erase_subset x A).trans (sub_supp ha))
    (disjoint_singleton_right.mpr fun h => d (mem_of_mem_erase h) hy) hi
  have s := insert_subset (sub_supp ha hx) ((erase_subset y B).trans (sub_supp hb))
  have de : Disjoint (insert x (B.erase y)) (A.erase x ∪ {y}) := by
    simp only [disjoint_left,mem_union,mem_insert,mem_singleton,mem_erase]
    grind
  apply (p.addEdge s de e).two ha hb
  simp only [subset_iff,mem_union,mem_insert,mem_singleton,mem_erase]
  grind

variable {a b c : Fin n}

lemma mixed_signal (ha : A ∈ G.M) (hb : B ∈ G.M) (ab : A ≠ B)
    (h1 : a ∈ A) (h2 : b ∈ A) (h3 : c ∈ A) (hy : y ∈ B)
    (n1 : a ≠ b) (n2 : a ≠ c) (n3 : b ≠ c)
    (sig : signal (G.level A b) (G.cap c y) = true) :
    insert a (B.erase y) ∉ G.E := by
  intro e
  have d := disjoint_left.mp (sep ha hb ab)
  have p := (starters (Q := {c,y}) ha h2 sig).play (sub_supp ha h2) (pair_in ha hb h3 hy)
    (by simp [n3, diff ha hb ab h2 hy])
  have s := insert_subset (sub_supp ha h1) ((erase_subset y B).trans (sub_supp hb))
  have de : Disjoint (insert a (B.erase y)) ({b,c,y} : Block n) := by
    simp only [disjoint_left,mem_insert,mem_singleton,mem_erase]
    grind
  apply (p.addEdge s de e).two ha hb
  simp only [subset_iff,mem_union,mem_insert,mem_singleton,mem_erase]
  grind

lemma mixed_strong (ha : A ∈ G.M) (hb : B ∈ G.M) (ab : A ≠ B)
    (h1 : a ∈ A) (h2 : b ∈ A) (h3 : c ∈ A) (hy : y ∈ B)
    (n1 : a ≠ b) (n2 : a ≠ c) (n3 : b ≠ c)
    (sig : strong (G.level A b) (G.cap c y) = true) :
    G.r B y ≤ 2 ∧ ∀ z ∈ B.erase y, G.q {a,z} ≤ 2 := by
  have d := disjoint_left.mp (sep ha hb ab)
  have forbid (R : Block n) (hr : R ⊆ insert a (B.erase y)) : G.q R ≤ 2 := by
    by_contra! hi
    have s := insert_subset (sub_supp ha h1) ((erase_subset y B).trans (sub_supp hb))
    have de : Disjoint (insert a (B.erase y)) ({b,c,y} : Block n) := by
      simp only [disjoint_left,mem_insert,mem_singleton,mem_erase]
      grind
    have p := (force_reps (Q := {c,y}) ha h2 sig hi).play (sub_supp ha h2)
      (pair_in ha hb h3 hy) (by simp [n3,diff ha hb ab h2 hy])
      (hr.trans s) (disjoint_of_subset_left hr de)
    apply p.two ha hb
    simp only [subset_iff,mem_union,mem_insert,mem_singleton,mem_erase] at hr ⊢
    grind
  exact ⟨forbid _ (subset_insert _ _), fun z hz =>
    forbid _ (insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (mem_insert_of_mem hz)))⟩

lemma on_alert (ha : A ∈ G.M) (hb : B ∈ G.M) (ab : A ≠ B)
    (h1 : a ∈ A) (h2 : b ∈ A) (h3 : c ∈ A) (hy : y ∈ B)
    (n1 : a ≠ b) (n2 : a ≠ c) (n3 : b ≠ c)
    (sig : alert (G.level A b) (G.level A c) (G.cap b y) (G.cap c y) = true) :
    G.miss (insert a (B.erase y)) = 1 := by
  apply miss_one
  rcases Bool.or_eq_true_iff.mp sig with h | h
  · exact mixed_signal ha hb ab h1 h2 h3 hy n1 n2 n3 h
  · exact mixed_signal ha hb ab h1 h3 h2 hy n2 n1 n3.symm h

lemma on_lock (ha : A ∈ G.M) (hb : B ∈ G.M) (ab : A ≠ B)
    (h1 : a ∈ A) (h2 : b ∈ A) (h3 : c ∈ A) (hy : y ∈ B)
    (n1 : a ≠ b) (n2 : a ≠ c) (n3 : b ≠ c)
    (sig : lock (G.level A b) (G.level A c) (G.cap b y) (G.cap c y) = true) :
    G.status B y ≠ 0 ∧ G.room B a y = 3 ∧ G.miss (insert a (B.erase y)) = 1 := by
  have res : G.r B y ≤ 2 ∧ ∀ z ∈ B.erase y, G.q {a,z} ≤ 2 := by
    rcases Bool.or_eq_true_iff.mp sig with h | h
    · exact mixed_strong ha hb ab h1 h2 h3 hy n1 n2 n3 h
    · exact mixed_strong ha hb ab h1 h3 h2 hy n2 n1 n3.symm h
  have r0 := res.1
  refine ⟨by unfold status; split <;> omega, ?_, ?_⟩
  · unfold room
    rw [low_one (show G.q (B.erase y) ≤ 2 from r0)]
    have s : ∑ z ∈ B.erase y, G.low {a,z} = ∑ _z ∈ B.erase y, (1 : ℤ) :=
      sum_congr rfl fun z hz => low_one (res.2 z hz)
    rw [s,sum_const,nsmul_eq_mul,card_erase_of_mem hy,size hb] <;> norm_num
  · apply on_alert ha hb ab h1 h2 h3 hy n1 n2 n3
    simp only [alert,lock,signal,strong,Bool.or_eq_true_iff,decide_eq_true_eq] at sig ⊢
    omega

lemma room_bound (G : Game n) (B : Block n) (a y : Fin n) :
    G.low (B.erase y) ≤ G.room B a y :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => low_nn _ _)

set_option maxHeartbeats 800000 in
lemma cell_bound (ha : A ∈ G.M) (hb : B ∈ G.M) (ab : A ≠ B)
    (h1 : a ∈ A) (h2 : b ∈ A) (h3 : c ∈ A) (hy : y ∈ B)
    (n1 : a ≠ b) (n2 : a ≠ c) (n3 : b ≠ c) (eq : A = {a,b,c}) :
    G.mixedCell A B a y ≤ side (G.level A a) (G.level A b) (G.level A c)
      (G.cap a y) (G.cap b y) (G.cap c y) (G.status B y) := by
  rw [mixedCell,side,cnt_levels n1 n2 n3 eq,mark_status,mark_level ha h1,demand]
  let i := G.level A a
  let j := G.level A b
  let k := G.level A c
  let e := G.cap b y
  let f := G.cap c y
  let Y := G.status B y
  let m := G.miss (insert a (B.erase y))
  let u := G.room B a y
  have tr : alert j k e f = true → m = 1 :=
    on_alert ha hb ab h1 h2 h3 hy n1 n2 n3
  have lk : lock j k e f = true → Y ≠ 0 ∧ u = 3 ∧ m = 1 :=
    on_lock ha hb ab h1 h2 h3 hy n1 n2 n3
  have rb := G.room_bound B a y
  have pos : 0 ≤ m*u := mul_nonneg (miss_nn _ _) ((low_nn _ _).trans rb)
  have room1 : Y ≠ 0 → 1 ≤ u := by
    intro h
    have s : G.r B y ≤ 2 := by unfold Y status at h; split at h <;> omega
    exact (low_one (show G.q (B.erase y) ≤ 2 from s)).ge.trans rb
  have ch : 2 * (G.high A a * bit (0 < G.l y) - m*u) + credit i j k e f Y ≤ 0 := by
    by_cases h : i = 0
    · have hh := (level_flag ha h1).mp h
      have hw : G.high A a = 1 := by simp [high,bit,hh]
      rw [hw,one_mul]
      have pay : bit (0 < G.l y) ≤ m*u := by
        by_cases ly : 0 < G.l y
        · have em : m = 1 := miss_one (mixed_high ha hb ab h1 hy hh ly)
          have ry := r_le hb hy ly
          have yy : Y ≠ 0 := by unfold Y status; split <;> omega
          simpa [bit,ly,em] using room1 yy
        · simpa [bit,ly] using pos
      by_cases q : lock j k e f = true
      · obtain ⟨_,eu,em⟩ := lk q
        by_cases ly : 0 < G.l y <;> norm_num [credit,q,h,em,eu,bit,ly]
      · have z : credit i j k e f Y = 0 := by simp [credit,q,h]
        rw [z]
        omega
    · have hw : G.high A a = 0 := by
        rw [← mark_level ha h1]
        simp [mark,bit,show G.level A a ≠ 0 from h]
      rw [hw,zero_mul]
      by_cases q : lock j k e f = true
      · obtain ⟨_,eu,em⟩ := lk q
        rw [em,eu,credit,if_pos q]
        split <;> norm_num
      · rw [credit,if_neg q]
        split
        · rename_i h'
          rw [tr h'.1,one_mul]
          have := room1 h'.2.2
          omega
        · omega
  change 2 * rate i + _ + 2 * (G.high A a * bit (0 < G.l y) - m*u) ≤
    2 * rate i + _ - credit i j k e f Y
  omega

lemma column_ok (ha : A ∈ G.M) (hb : B ∈ G.M) (ab : A ≠ B) (hy : y ∈ B) :
    (∑ x ∈ A, G.mixedCell A B x y) ≤ 0 := by
  obtain ⟨a,b,c,n1,n2,n3,eq⟩ := card_eq_three.mp (size ha)
  have h1 : a ∈ A := by simp [eq]
  have h2 : b ∈ A := by simp [eq]
  have h3 : c ∈ A := by simp [eq]
  have bca : A = {b,c,a} := by rw [eq]; ext; simp <;> tauto
  have cab : A = {c,a,b} := by rw [eq]; ext; simp <;> tauto
  have p1 := cell_bound ha hb ab h1 h2 h3 hy n1 n2 n3 eq
  have p2 := cell_bound ha hb ab h2 h3 h1 hy n3 n1.symm n2.symm bca
  have p3 := cell_bound ha hb ab h3 h1 h2 hy n2.symm n3.symm n1 cab
  have allowed : lineAllowed (G.level A a) (G.level A b) (G.level A c)
      (G.cap a y) (G.cap b y) (G.cap c y) (G.status B y) = true := by
    rw [lineAllowed,decide_eq_true_eq]
    intro lowY
    have q1 := on_lock ha hb ab h1 h2 h3 hy n1 n2 n3
    have q2 := on_lock ha hb ab h2 h3 h1 hy n3 n1.symm n2.symm
    have q3 := on_lock ha hb ab h3 h1 h2 hy n2.symm n3.symm n1
    exact ⟨Bool.eq_false_iff.mpr (fun h => (q1 h).1 lowY),
      Bool.eq_false_iff.mpr (fun h => (q2 h).1 lowY),
      Bool.eq_false_iff.mpr (fun h => (q3 h).1 lowY)⟩
  rw [sum_three _ n1 n2 n3 eq]
  exact (add_le_add p1 (add_le_add p2 p3)).trans
    (line_arith (level_le _ _ _) (level_le _ _ _) (level_le _ _ _)
      (cap_lt _ _ _) (cap_lt _ _ _) (cap_lt _ _ _) (status_lt _ _ _)
      (neighbours_of_mem ha h1 h2 h3 n1 n2 n3) allowed)

lemma pair_ok (ha : A ∈ G.M) (hb : B ∈ G.M) (ab : A ≠ B) : G.pairBill A B ≤ 0 := by
  rw [pairBill,sum_comm]
  exact sum_nonpos fun _ hy => column_ok ha hb ab hy

/- Coordinates for transversals and their simultaneous permutations. -/

structure Pt (n : ℕ) where
  a : Fin n
  b : Fin n
  c : Fin n

def Pt.all (p : Pt n) : Block n := {p.a,p.b,p.c}
def Pt.pair (p : Pt n) : Block n := {p.a,p.b}
def Pt.rot (p : Pt n) : Pt n := ⟨p.b,p.c,p.a⟩
def Pt.flp (p : Pt n) : Pt n := ⟨p.b,p.a,p.c⟩

lemma Pt.rot_all (p : Pt n) : p.rot.all = p.all := by
  ext x
  simp only [all,rot,mem_insert,mem_singleton]
  tauto

lemma Pt.flp_all (p : Pt n) : p.flp.all = p.all := by
  ext x
  simp only [all,flp,mem_insert,mem_singleton]
  tauto

structure Tri (G : Game n) (A B C : Block n) : Prop where
  ha : A ∈ G.M
  hb : B ∈ G.M
  hc : C ∈ G.M
  ab : A ≠ B
  ac : A ≠ C
  bc : B ≠ C

lemma Tri.rot (h : G.Tri A B C) : G.Tri B C A :=
  ⟨h.hb,h.hc,h.ha,h.bc,h.ab.symm,h.ac.symm⟩

lemma Tri.flp (h : G.Tri A B C) : G.Tri B A C :=
  ⟨h.hb,h.ha,h.hc,h.ab.symm,h.bc,h.ac⟩

structure InBox (A B C : Block n) (p : Pt n) : Prop where
  a : p.a ∈ A
  b : p.b ∈ B
  c : p.c ∈ C

structure Apart (p t : Pt n) : Prop where
  a : p.a ≠ t.a
  b : p.b ≠ t.b
  c : p.c ≠ t.c

variable {p t u : Pt n}

lemma InBox.rot (h : InBox A B C p) : InBox B C A p.rot := ⟨h.b,h.c,h.a⟩
lemma Apart.rot (h : Apart p t) : Apart p.rot t.rot := ⟨h.b,h.c,h.a⟩
lemma Apart.rev (h : Apart p t) : Apart t p := ⟨h.a.symm,h.b.symm,h.c.symm⟩

lemma InBox.pair (hp : InBox A B C p) (h : G.Tri A B C) : p.pair ⊆ G.W :=
  pair_in h.ha h.hb hp.a hp.b

lemma InBox.all (hp : InBox A B C p) (h : G.Tri A B C) : p.all ⊆ G.W :=
  insert_subset (sub_supp h.ha hp.a) (pair_in h.hb h.hc hp.b hp.c)

lemma Tri.sep_all (h : G.Tri A B C) (hp : InBox A B C p) (ht : InBox A B C t)
    (d : Apart p t) : Disjoint p.all t.all := by
  obtain ⟨ha,hb,hc⟩ := hp
  obtain ⟨ta,tb,tc⟩ := ht
  obtain ⟨da,db,dc⟩ := d
  have ab := disjoint_left.mp (sep h.ha h.hb h.ab)
  have bc := disjoint_left.mp (sep h.hb h.hc h.bc)
  have ac := disjoint_left.mp (sep h.ha h.hc h.ac)
  simp only [Pt.all,disjoint_left,mem_insert,mem_singleton]
  grind

lemma Pt.pair_sub (p : Pt n) : p.pair ⊆ p.all := by
  simp only [Pt.all,Pt.pair,subset_iff,mem_insert,mem_singleton]
  grind

lemma InBox.sub (hp : InBox A B C p) : p.all ⊆ A ∪ (B ∪ C) := by
  obtain ⟨a,b,c⟩ := hp
  simp only [Pt.all,subset_iff,mem_insert,mem_singleton,mem_union]
  grind

def box (A B C : Block n) (f : Pt n → ℤ) : ℤ :=
  ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, f ⟨a,b,c⟩

lemma box_le {f g : Pt n → ℤ} (h : ∀ p, InBox A B C p → f p ≤ g p) :
    box A B C f ≤ box A B C g :=
  sum_le_sum fun _ ha => sum_le_sum fun _ hb => sum_le_sum fun _ hc => h _ ⟨ha,hb,hc⟩

lemma box_nonpos {f : Pt n → ℤ} (h : ∀ p, InBox A B C p → f p ≤ 0) :
    box A B C f ≤ 0 :=
  sum_nonpos fun _ ha => sum_nonpos fun _ hb => sum_nonpos fun _ hc => h _ ⟨ha,hb,hc⟩

lemma box_mono {A' B' C' : Block n} (aa : A ⊆ A') (bb : B ⊆ B') (cc : C ⊆ C')
    {f : Pt n → ℤ} (h : ∀ p, 0 ≤ f p) : box A B C f ≤ box A' B' C' f := by
  unfold box
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg aa
    (fun _ _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => h _))
  intro a _
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg bb
    (fun _ _ _ => sum_nonneg fun _ _ => h _))
  exact fun _ _ => sum_le_sum_of_subset_of_nonneg cc fun _ _ _ => h _

lemma box_add (A B C : Block n) (f g : Pt n → ℤ) :
    box A B C (fun p => f p + g p) = box A B C f + box A B C g := by
  simp only [box,sum_add_distrib]

lemma box_rot (A B C : Block n) (f : Pt n → ℤ) :
    box A B C (fun p => f p.rot) = box B C A f := by
  exact (sum_comm_cycle (s := B) (t := C) (u := A)
    (f := fun b c a => f ⟨b,c,a⟩)).symm

lemma box_flp (A B C : Block n) (f : Pt n → ℤ) :
    box A B C (fun p => f p.flp) = box B A C f := by
  exact sum_comm (s := A) (t := B) (f := fun a b => ∑ c ∈ C, f ⟨b,a,c⟩)

lemma box_const (A B C : Block n) (z : ℤ) :
    box A B C (fun _ => z) = A.card * (B.card * (C.card * z)) := by
  simp only [box,sum_const,nsmul_eq_mul]

structure Motion (A : Block n) (f : Fin n → Fin n) : Prop where
  mem : ∀ x ∈ A, f x ∈ A
  ne : ∀ x ∈ A, x ≠ f x
  shift : ∀ g : Fin n → ℤ, (∑ x ∈ A, g (f x)) = ∑ x ∈ A, g x

lemma motion_two (h : A.card = 2) : ∃ f, Motion A f := by
  obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp h
  let f := fun x => if x = a then b else a
  refine ⟨f, ⟨?_, ?_, ?_⟩⟩
  · intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [f,ab.symm]
  · intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [f,ab,ab.symm]
  · intro g
    simp [f,ab,ab.symm,add_comm]

lemma motion_three (h : A.card = 3) :
    ∃ f, Motion A f ∧ ∀ x ∈ A, x ≠ f (f x) := by
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp h
  let f := fun x => if x = a then b else if x = b then c else a
  have ea : f a = b := by simp [f]
  have eb : f b = c := by simp [f,ab.symm]
  have ec : f c = a := by simp [f,ac.symm,bc.symm]
  refine ⟨f, ⟨?_,?_,?_⟩, ?_⟩
  · intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [ea,eb,ec]
  · intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [ea,eb,ec,ab,bc,ac.symm]
  · intro g
    rw [sum_three _ ab ac bc rfl,sum_three g ab ac bc rfl,ea,eb,ec]
    ring
  · intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [ea,eb,ec,ac,ab.symm,bc.symm]

def step (f g h : Fin n → Fin n) (p : Pt n) : Pt n := ⟨f p.a,g p.b,h p.c⟩

variable {f g' h : Fin n → Fin n}

lemma shift_box (m : Motion A f) (l : Motion B g') (k : Motion C h)
    (v : Pt n → ℤ) :
    box A B C (fun p => v (step f g' h p)) = box A B C v := by
  unfold box
  rw [← m.shift (fun a => ∑ b ∈ B, ∑ c ∈ C, v ⟨a,b,c⟩)]
  refine sum_congr rfl fun a _ => ?_
  rw [← l.shift (fun b => ∑ c ∈ C, v ⟨f a,b,c⟩)]
  refine sum_congr rfl fun b _ => ?_
  exact k.shift (fun c => v ⟨f a,g' b,c⟩)

lemma step_mem (m : Motion A f) (l : Motion B g') (k : Motion C h)
    (hp : InBox A B C p) : InBox A B C (step f g' h p) :=
  ⟨m.mem _ hp.a,l.mem _ hp.b,k.mem _ hp.c⟩

lemma step_apart (m : Motion A f) (l : Motion B g') (k : Motion C h)
    (hp : InBox A B C p) : Apart p (step f g' h p) :=
  ⟨m.ne _ hp.a,l.ne _ hp.b,k.ne _ hp.c⟩

lemma mates (aa : A.card = 2) (bb : B.card = 2) (cc : C.card = 3)
    (v : Pt n → ℤ) (z : ℤ)
    (hyp : ∀ p t, InBox A B C p → InBox A B C t → Apart p t → z ≤ v p + v t) :
    6*z ≤ box A B C v := by
  obtain ⟨fa,ma⟩ := motion_two aa
  obtain ⟨fb,mb⟩ := motion_two bb
  obtain ⟨fc,mc,_⟩ := motion_three cc
  have aux : box A B C (fun _ => z) ≤
      box A B C (fun p => v p + v (step fa fb fc p)) :=
    box_le fun p hp => hyp _ _ hp (step_mem ma mb mc hp) (step_apart ma mb mc hp)
  rw [box_const,aa,bb,cc,box_add,shift_box ma mb mc] at aux
  norm_num at aux
  omega

lemma diagonals (aa : A.card = 3) (bb : B.card = 3) (cc : C.card = 3)
    (v : Pt n → ℤ)
    (hyp : ∀ p t u, InBox A B C p → InBox A B C t → InBox A B C u →
      Apart p t → Apart p u → Apart t u → v p + v t + v u ≤ 0) :
    box A B C v ≤ 0 := by
  obtain ⟨fa,ma,da⟩ := motion_three aa
  obtain ⟨fb,mb,db⟩ := motion_three bb
  obtain ⟨fc,mc,dc⟩ := motion_three cc
  let F := step fa fb fc
  have aux : box A B C (fun p => v p + v (F p) + v (F (F p))) ≤ 0 := by
    apply box_nonpos
    intro p hp
    have ht := step_mem ma mb mc hp
    exact hyp p _ _ hp ht (step_mem ma mb mc ht) (step_apart ma mb mc hp)
      ⟨da _ hp.a,db _ hp.b,dc _ hp.c⟩ (step_apart ma mb mc ht)
  rw [box_add,box_add] at aux
  have s1 : box A B C (fun p => v (F p)) = box A B C v := shift_box ma mb mc v
  have s2 : box A B C (fun p => v (F (F p))) = box A B C v :=
    (shift_box ma mb mc (fun p => v (F p))).trans s1
  rw [s1,s2] at aux
  omega

/- The diagonal check has three rows, each containing three cells.
A positive row is paid by half the surplus in each of the two other rows. -/

def live (i : ℕ) : Bool := decide (i = 1 ∨ i = 2 ∨ i = 4)

def amount (w : ℤ) (i m : ℕ) : ℤ :=
  if i = 4 then w else if i < 2 ∧ m = 1 then -6 else 0

def score (i j k d e f : ℕ) : ℤ :=
  let w : ℤ := if live i && live j && live k then 4 else 3
  amount w i d + amount w j e + amount w k f

def own (i j e f : ℕ) : Bool :=
  decide (i = 4 → (e = 1 ∨ f = 1) ∧ (2 ≤ j → f = 1))

def safeRow (i j k d e f : ℕ) : Bool :=
  ((((own i j e f && own i k f e) && own j i d f) &&
    own j k f d) && own k i d e) && own k j e d

def compatible (i j k l m o f : ℕ) : Bool :=
  decide ((i = 4 → 2 ≤ m → f = 1) ∧
    (3 ≤ i → 2 ≤ j → live o = false) ∧ (3 ≤ l → 2 ≤ m → live k = false))

def across (i j k l m o d e f : ℕ) : Bool :=
  ((((compatible i j k l m o f && compatible i k j l o m e) &&
    compatible j i k m l o f) && compatible j k i m o l d) &&
    compatible k i j o l m e) && compatible k j i o m l d

def partnerTest (i j k d e f l m o : ℕ) : Bool :=
  !across i j k l m o d e f || decide (score i j k d e f + 2 * score l m o d e f ≤ 0)

def rowTest (i j k d e f : ℕ) : Bool :=
  !(safeRow i j k d e f && decide (0 < score i j k d e f)) ||
    scan (fun l => scan (fun m => scan (partnerTest i j k d e f l m) 5) 5) 5

set_option maxHeartbeats 8000000 in
lemma rowCertificate :
    scan (fun i => scan (fun j => scan (fun k =>
      scan (fun d => scan (fun e => scan (rowTest i j k d e) 2) 2) 2) 5) 5) 5 = true := by
  decide +kernel

lemma row_arith {i j k d e f l m o : ℕ} (hi : i < 5) (hj : j < 5) (hk : k < 5)
    (hd : d < 2) (he : e < 2) (hf : f < 2) (hl : l < 5) (hm : m < 5) (ho : o < 5)
    (safe : safeRow i j k d e f = true) (cross : across i j k l m o d e f = true)
    (pos : 0 < score i j k d e f) : score i j k d e f + 2 * score l m o d e f ≤ 0 := by
  have h1 : scan (fun j => scan (fun k => scan (fun d => scan (fun e => scan (rowTest i j k d e) 2) 2) 2) 5) 5 = true :=
    scan_get (n := 5) (i := i) rowCertificate hi
  have h2 : scan (fun k => scan (fun d => scan (fun e => scan (rowTest i j k d e) 2) 2) 2) 5 = true :=
    scan_get (n := 5) (i := j) h1 hj
  have h3 : scan (fun d => scan (fun e => scan (rowTest i j k d e) 2) 2) 2 = true :=
    scan_get (n := 5) (i := k) h2 hk
  have h4 : scan (fun e => scan (rowTest i j k d e) 2) 2 = true :=
    scan_get (n := 2) (i := d) h3 hd
  have h5 : scan (rowTest i j k d e) 2 = true :=
    scan_get (n := 2) (i := e) h4 he
  have h6 : rowTest i j k d e f = true :=
    scan_get (n := 2) (i := f) h5 hf
  simp [rowTest,safe,pos] at h6
  have r1 : scan (fun m => scan (partnerTest i j k d e f l m) 5) 5 = true :=
    scan_get (n := 5) (i := l) h6 hl
  have r2 : scan (partnerTest i j k d e f l m) 5 = true :=
    scan_get (n := 5) (i := m) r1 hm
  have r3 : partnerTest i j k d e f l m o = true :=
    scan_get (n := 5) (i := o) r2 ho
  simpa [partnerTest,cross] using r3

def colour (G : Game n) (p : Pt n) : ℕ :=
  if 4 ≤ G.q p.pair then (if 0 < G.l p.c then 4 else 3)
  else if 3 ≤ G.q p.pair ∧ 0 < G.l p.c then 2
  else if 0 < G.l p.c then 1 else 0

def hole (G : Game n) (p : Pt n) : ℕ := if p.all ∈ G.E then 0 else 1

lemma colour_lt (G : Game n) (p : Pt n) : G.colour p < 5 := by
  unfold colour
  split_ifs <;> decide

lemma hole_lt (G : Game n) (p : Pt n) : G.hole p < 2 := by
  unfold hole
  split <;> decide

lemma hole_rot (G : Game n) (p : Pt n) : G.hole p.rot = G.hole p := by
  simp only [hole,Pt.rot_all]

lemma hole_one (he : p.all ∉ G.E) : G.hole p = 1 := by simp [hole,he]

lemma colour_live (G : Game n) (p : Pt n) :
    live (G.colour p) = true ↔ 0 < G.l p.c := by
  unfold live colour
  split_ifs <;> simp_all

lemma colour_high (h : 2 ≤ G.colour p) : 3 ≤ G.q p.pair := by
  unfold colour at h
  split_ifs at h <;> omega

lemma colour_heavy (h : 3 ≤ G.colour p) : 4 ≤ G.q p.pair := by
  unfold colour at h
  split_ifs at h <;> omega

lemma colour_promoted (h : G.colour p = 4) : 4 ≤ G.q p.pair ∧ 0 < G.l p.c := by
  unfold colour at h
  split_ifs at h <;> omega

def rowScore (G : Game n) (p t u : Pt n) :=
  score (G.colour p) (G.colour t) (G.colour u) (G.hole p) (G.hole t) (G.hole u)

def fee (G : Game n) (Q C : Block n) : ℤ :=
  if 4 ≤ G.q Q then (G.g C : ℤ)-1
  else if 3 ≤ G.q Q then (G.g C : ℤ)-3 else 0

def fees (G : Game n) (A B C : Block n) : ℤ :=
  ∑ x ∈ A, ∑ y ∈ B, G.fee {x,y} C

def label (G : Game n) (p : Pt n) : ℤ := G.miss p.all * G.low p.pair
def lost (G : Game n) (A B C : Block n) : ℤ := box A B C G.label
def balance (G : Game n) (A B C : Block n) : ℤ := G.fees A B C - G.lost A B C

lemma label_nn (G : Game n) (p : Pt n) : 0 ≤ G.label p :=
  mul_nonneg (G.miss_nn _) (G.low_nn _)

lemma lost_nn (G : Game n) (A B C : Block n) : 0 ≤ G.lost A B C :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => G.label_nn _

lemma lost_mono {A' B' C' : Block n} (G : Game n) (a : A ⊆ A') (b : B ⊆ B') (c : C ⊆ C') :
    G.lost A B C ≤ G.lost A' B' C' := box_mono a b c G.label_nn

lemma lost_symm (G : Game n) (A B C : Block n) : G.lost A B C = G.lost B A C := by
  unfold lost
  rw [← box_flp A B C G.label]
  have e : (fun p : Pt n => G.label p.flp) = G.label := by
    funext p
    rw [label,Pt.flp_all,show p.flp.pair = p.pair from pair_comm _ _] <;> rfl
  rw [e]

lemma balance_symm (G : Game n) (A B C : Block n) :
    G.balance A B C = G.balance B A C := by
  have e : G.fees A B C = G.fees B A C := by
    unfold fees
    rw [sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    rw [pair_comm]
  rw [balance,balance,e,G.lost_symm A B C]

/- Why the two-row constraints hold on every diagonal. -/

structure Aligned (G : Game n) (A B C : Block n) (p t u : Pt n) : Prop where
  tri : G.Tri A B C
  p1 : InBox A B C p
  p2 : InBox A B C t
  p3 : InBox A B C u
  d12 : Apart p t
  d13 : Apart p u
  d23 : Apart t u

namespace Aligned

variable (s : G.Aligned A B C p t u)

lemma rot (s : G.Aligned A B C p t u) : G.Aligned B C A p.rot t.rot u.rot :=
  ⟨s.tri.rot,s.p1.rot,s.p2.rot,s.p3.rot,s.d12.rot,s.d13.rot,s.d23.rot⟩

lemma cycle (s : G.Aligned A B C p t u) : G.Aligned A B C t u p :=
  ⟨s.tri,s.p2,s.p3,s.p1,s.d23,s.d12.rev,s.d13.rev⟩

lemma swap (s : G.Aligned A B C p t u) : G.Aligned A B C t p u :=
  ⟨s.tri,s.p2,s.p1,s.p3,s.d12.rev,s.d23,s.d13⟩

include s

lemma promote (hp : G.colour p = 4) : G.Play p.all 3 2 := by
  obtain ⟨hq,hl⟩ := colour_promoted hp
  have pt := link_play (sub_supp s.tri.hc s.p1.c) hl
  have ne1 := diff s.tri.ha s.tri.hc s.tri.ac s.p1.a s.p1.c
  have ne2 := diff s.tri.hb s.tri.hc s.tri.bc s.p1.b s.p1.c
  have d : Disjoint p.pair {p.c} := disjoint_singleton_right.mpr
    (by simp [Pt.pair,ne1.symm,ne2.symm])
  have t := pt.addPair (s.p1.pair s.tri) d (show 2 < G.q p.pair by omega)
  rw [show p.pair ∪ {p.c} = p.all by ext; simp [Pt.pair,Pt.all] <;> tauto] at t
  exact t

lemma blocked (hp : G.colour p = 4) (hq : Q ⊆ t.all) (hh : 3 ≤ G.q Q) :
    G.hole u = 1 := by
  apply hole_one
  intro eu
  obtain ⟨h4,hl⟩ := colour_promoted hp
  have h := s.tri
  have pt := h.sep_all s.p1 s.p2 s.d12
  have pu := h.sep_all s.p1 s.p3 s.d13
  have tu := h.sep_all s.p2 s.p3 s.d23
  have sc : ({p.c} : Block n) ⊆ p.all := singleton_subset_iff.mpr (by simp [Pt.all])
  have dc := disjoint_of_subset_right sc (disjoint_of_subset_left hq pt.symm)
  have r := (link_play (sub_supp h.hc s.p1.c) hl).addPair (hq.trans (s.p2.all h)) dc hh
  have d : Disjoint p.pair (Q ∪ {p.c}) := by
    have ca := diff h.ha h.hc h.ac s.p1.a s.p1.c
    have cb := diff h.hb h.hc h.bc s.p1.b s.p1.c
    exact disjoint_union_right.mpr ⟨disjoint_of_subset_right hq
      (disjoint_of_subset_left p.pair_sub pt),
      disjoint_singleton_right.mpr (by simp [Pt.pair,ca.symm,cb.symm])⟩
  have r' := r.addPair (s.p1.pair h) d h4
  have du : Disjoint u.all (p.pair ∪ (Q ∪ {p.c})) :=
    disjoint_union_right.mpr ⟨disjoint_of_subset_right p.pair_sub pu.symm,
      disjoint_union_right.mpr ⟨disjoint_of_subset_right hq tu.symm,
        disjoint_of_subset_right sc pu.symm⟩⟩
  exact (r'.addEdge (s.p3.all h) du eu).three h.ha h.hb h.hc
    (union_subset s.p3.sub (union_subset (p.pair_sub.trans s.p1.sub)
      (union_subset (hq.trans s.p2.sub) (sc.trans s.p1.sub))))

lemma own_ok : own (G.colour p) (G.colour t) (G.hole t) (G.hole u) = true := by
  rw [own,decide_eq_true_eq]
  intro hp
  refine ⟨?_,fun ht => s.blocked hp t.pair_sub (colour_high ht)⟩
  by_cases e : t.all ∈ G.E
  · right
    apply hole_one
    intro eu
    have h := s.tri
    have pt := h.sep_all s.p1 s.p2 s.d12
    have pu := h.sep_all s.p1 s.p3 s.d13
    have tu := h.sep_all s.p2 s.p3 s.d23
    have z := (s.promote hp).addEdge (s.p2.all h) pt.symm e
    exact (z.addEdge (s.p3.all h) (disjoint_union_right.mpr ⟨tu.symm,pu.symm⟩) eu).three
      h.ha h.hb h.hc (union_subset s.p3.sub (union_subset s.p2.sub s.p1.sub))
  · exact .inl (hole_one e)

lemma inactive (hi : 3 ≤ G.colour p) (hj : 2 ≤ G.colour t) :
    G.l u.a = 0 ∧ G.l u.b = 0 := by
  have h := s.tri
  have hp := h.sep_all s.p1 s.p2 s.d12
  have hu := h.sep_all s.p1 s.p3 s.d13
  have tu := h.sep_all s.p2 s.p3 s.d23
  have f (w : Fin n) (hw : w ∈ u.pair) : G.l w = 0 := by
    by_contra nz
    have uw := u.pair_sub hw
    have r := (link_play (s.p3.all h uw) (Nat.pos_of_ne_zero nz)).addPair
      (s.p2.pair h) (disjoint_singleton_right.mpr
        (fun ht => disjoint_left.mp tu (t.pair_sub ht) uw)) (colour_high hj)
    have d : Disjoint p.pair (t.pair ∪ {w}) :=
      disjoint_union_right.mpr ⟨disjoint_of_subset_right t.pair_sub
        (disjoint_of_subset_left p.pair_sub hp),
        disjoint_singleton_right.mpr (fun hx => disjoint_left.mp hu (p.pair_sub hx) uw)⟩
    have sub (v : Pt n) (hv : InBox A B C v) : v.pair ⊆ A ∪ B :=
      insert_subset (mem_union_left _ hv.a) (singleton_subset_iff.mpr (mem_union_right _ hv.b))
    exact (r.addPair (s.p1.pair h) d (colour_heavy hi)).two h.ha h.hb
      (union_subset (sub _ s.p1) (union_subset (sub _ s.p2)
        (singleton_subset_iff.mpr (sub _ s.p3 hw))))
  exact ⟨f _ (by simp [Pt.pair]), f _ (by simp [Pt.pair])⟩

lemma safe : safeRow (G.colour p) (G.colour t) (G.colour u)
    (G.hole p) (G.hole t) (G.hole u) = true := by
  simp only [safeRow,Bool.and_eq_true_iff]
  exact ⟨⟨⟨⟨⟨s.own_ok,s.cycle.cycle.swap.own_ok⟩,s.swap.own_ok⟩,
    s.cycle.own_ok⟩,s.cycle.cycle.own_ok⟩,s.cycle.swap.own_ok⟩

lemma compatible_rot {r : Pt n → Pt n}
    (hr : r = Pt.rot ∨ r = fun v => v.rot.rot) :
    compatible (G.colour p) (G.colour t) (G.colour u)
      (G.colour (r p)) (G.colour (r t)) (G.colour (r u)) (G.hole u) = true := by
  rw [compatible,decide_eq_true_eq]
  refine ⟨?_,?_,?_⟩
  · intro hp ht
    have er : (r t).all = t.all := by rcases hr with rfl | rfl <;> simp [Pt.rot_all]
    exact s.blocked hp (by rw [← er]; exact (r t).pair_sub) (colour_high ht)
  · intro hp ht
    apply Bool.eq_false_iff.mpr
    intro h
    have hz := s.inactive hp ht
    rw [colour_live] at h
    rcases hr with rfl | rfl
    · exact not_lt_of_ge hz.1.le h
    · exact not_lt_of_ge hz.2.le h
  · intro hp ht
    apply Bool.eq_false_iff.mpr
    intro h
    rw [colour_live] at h
    rcases hr with rfl | rfl
    · exact not_lt_of_ge (s.rot.inactive hp ht).2.le h
    · exact not_lt_of_ge (s.rot.rot.inactive hp ht).1.le h

lemma compensation {r : Pt n → Pt n} (hr : r = Pt.rot ∨ r = fun v => v.rot.rot)
    (pos : 0 < G.rowScore p t u) :
    G.rowScore p t u + 2 * G.rowScore (r p) (r t) (r u) ≤ 0 := by
  have e (v : Pt n) : G.hole (r v) = G.hole v := by
    rcases hr with rfl | rfl <;> simp [hole_rot]
  have cross : across (G.colour p) (G.colour t) (G.colour u)
      (G.colour (r p)) (G.colour (r t)) (G.colour (r u)) (G.hole p) (G.hole t) (G.hole u) = true := by
    simp only [across,Bool.and_eq_true_iff]
    exact ⟨⟨⟨⟨⟨s.compatible_rot hr,s.cycle.cycle.swap.compatible_rot hr⟩,
      s.swap.compatible_rot hr⟩,s.cycle.compatible_rot hr⟩,
      s.cycle.cycle.compatible_rot hr⟩,s.cycle.swap.compatible_rot hr⟩
  simp only [rowScore,e]
  exact row_arith (colour_lt _ _) (colour_lt _ _) (colour_lt _ _)
    (hole_lt _ _) (hole_lt _ _) (hole_lt _ _) (colour_lt _ _) (colour_lt _ _) (colour_lt _ _)
    s.safe cross pos

lemma score_bound : G.rowScore p t u + G.rowScore p.rot t.rot u.rot +
    G.rowScore p.rot.rot t.rot.rot u.rot.rot ≤ 0 := by
  let i := G.rowScore p t u
  let j := G.rowScore p.rot t.rot u.rot
  let k := G.rowScore p.rot.rot t.rot.rot u.rot.rot
  have ij : 0 < i → i + 2*j ≤ 0 := s.compensation (r := Pt.rot) (.inl rfl)
  have ik : 0 < i → i + 2*k ≤ 0 := s.compensation (r := fun v => v.rot.rot) (.inr rfl)
  have jk : 0 < j → j + 2*k ≤ 0 := s.rot.compensation (r := Pt.rot) (.inl rfl)
  have ji : 0 < j → j + 2*i ≤ 0 := s.rot.compensation (r := fun v => v.rot.rot) (.inr rfl)
  have ki : 0 < k → k + 2*i ≤ 0 := s.rot.rot.compensation (r := Pt.rot) (.inl rfl)
  have kj : 0 < k → k + 2*j ≤ 0 :=
    s.rot.rot.compensation (r := fun v => v.rot.rot) (.inr rfl)
  change i+j+k ≤ 0
  by_cases pi : 0 < i
  · linarith [ij pi,ik pi]
  by_cases pj : 0 < j
  · linarith [ji pj,jk pj]
  by_cases pk : 0 < k
  · linarith [ki pk,kj pk]
  omega

end Aligned

/- Summing the diagonal inequality over all transversals. -/

def tariff (G : Game n) (C Q : Block n) (z : Fin n) : ℤ :=
  if 4 ≤ G.q Q then (if G.g C = 3 then 4 else 3) * bit (0 < G.l z)
  else if 3 ≤ G.q Q then 6 * (bit (0 < G.l z) - 1) else 0

def debit (G : Game n) (C : Block n) (p : Pt n) : ℤ :=
  G.tariff C p.pair p.c - 6 * G.label p

lemma tariff_le {w : ℤ} (hw : 3 ≤ w)
    (hf : G.g C = 3 → 4 ≤ w) :
    G.debit C p ≤ amount w (G.colour p) (G.hole p) := by
  unfold debit tariff label low miss bit amount colour hole
  by_cases h : 4 ≤ G.q p.pair
  · have a : 3 ≤ G.q p.pair := by omega
    have b : ¬ G.q p.pair ≤ 2 := by omega
    by_cases z : 0 < G.l p.c
    · by_cases g : G.g C = 3
      · simpa [h,a,b,z,g] using hf g
      · simpa [h,a,b,z,g] using hw
    · simp [h,a,b,z]
  · by_cases a : 3 ≤ G.q p.pair
    · have b : ¬ G.q p.pair ≤ 2 := by omega
      by_cases z : 0 < G.l p.c <;> by_cases e : p.all ∈ G.E <;> norm_num [h,a,b,z,e]
    · have b : G.q p.pair ≤ 2 := by omega
      by_cases z : 0 < G.l p.c <;> by_cases e : p.all ∈ G.E <;> norm_num [h,a,b,z,e]

lemma tariff_sum (hc : C ∈ G.M) (Q : Block n) :
    6 * G.fee Q C ≤ ∑ z ∈ C, G.tariff C Q z := by
  have g := g_le hc
  by_cases h : 4 ≤ G.q Q
  · simp only [fee,tariff,if_pos h,← mul_sum,active_sum]
    split <;> omega
  · by_cases m : 3 ≤ G.q Q
    · simp only [fee,tariff,if_neg h,if_pos m,← mul_sum,sum_sub_distrib,
        active_sum,sum_const,nsmul_eq_mul,size hc] <;> norm_num
    · simp [fee,tariff,h,m]

lemma row_dominates (hc : C ∈ G.M) (hp : InBox A B C p) (ht : InBox A B C t)
    (hu : InBox A B C u) : G.debit C p + G.debit C t + G.debit C u ≤ G.rowScore p t u := by
  let w : ℤ := if live (G.colour p) && live (G.colour t) && live (G.colour u) then 4 else 3
  have hw : 3 ≤ w := by unfold w; split <;> decide
  have hf : G.g C = 3 → 4 ≤ w := by
    intro h
    have lp := (G.colour_live p).mpr (act_all hc h hp.c)
    have lt := (G.colour_live t).mpr (act_all hc h ht.c)
    have lu := (G.colour_live u).mpr (act_all hc h hu.c)
    simp [w,lp,lt,lu]
  exact add_le_add (add_le_add (tariff_le (p := p) hw hf) (tariff_le (p := t) hw hf))
    (tariff_le (p := u) hw hf)

lemma debit_bound (hc : C ∈ G.M) (A B : Block n) :
    6 * G.balance A B C ≤ box A B C (G.debit C) := by
  have h : 6 * G.fees A B C ≤
      ∑ x ∈ A, ∑ y ∈ B, ∑ z ∈ C, G.tariff C {x,y} z := by
    unfold fees
    simp only [mul_sum]
    exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => tariff_sum hc _
  simp only [balance, lost, box, debit, Pt.pair, sum_sub_distrib, ← mul_sum]
  linarith only [h]

lemma plain_three (h : G.Tri A B C) :
    G.balance A B C + G.balance B C A + G.balance C A B ≤ 0 := by
  let v := fun p : Pt n => G.debit C p + G.debit A p.rot + G.debit B p.rot.rot
  have diag : box A B C v ≤ 0 := by
    apply diagonals (size h.ha) (size h.hb) (size h.hc)
    intro p t u hp ht hu pt pu tu
    have s : G.Aligned A B C p t u := ⟨h,hp,ht,hu,pt,pu,tu⟩
    have r1 := row_dominates h.hc hp ht hu
    have r2 := row_dominates h.ha hp.rot ht.rot hu.rot
    have r3 := row_dominates h.hb hp.rot.rot ht.rot.rot hu.rot.rot
    unfold v
    linarith only [r1,r2,r3,s.score_bound]
  have rot2 : box A B C (fun p => G.debit B p.rot.rot) = box C A B (G.debit B) :=
    (box_rot A B C (fun p => G.debit B p.rot)).trans (box_rot B C A _)
  unfold v at diag
  rw [box_add,box_add,box_rot A B C (G.debit A),rot2] at diag
  linarith only [diag,debit_bound h.hc A B,debit_bound h.ha B C,debit_bound h.hb C A]

/- Augmentations from a link large enough to avoid three arbitrary points. -/

lemma huge_low (ha : A ∈ G.M) (hb : B ∈ G.M) (ab : A ≠ B)
    (hx : x ∈ A) (hy : y ∈ B) (lx : G.Huge x) (ly : 0 < G.l y)
    (sub : Q ⊆ A ∪ B) (nx : x ∉ Q) (ny : y ∉ Q) : G.q Q ≤ 2 := by
  by_contra! hq
  have sp := sub.trans (union_subset (sub_supp ha) (sub_supp hb))
  have p := (link_play (sub_supp hb hy) ly).addPair sp (disjoint_singleton_right.mpr ny) hq
  have q := p.addBig (sub_supp ha hx) (by simp [nx,diff ha hb ab hx hy])
    (huge_three ha hx lx)
  exact q.two ha hb (insert_subset (mem_union_left _ hx)
    (union_subset sub (singleton_subset_iff.mpr (mem_union_right _ hy))))

lemma huge_cell (ha : A ∈ G.M) (hb : B ∈ G.M) (ab : A ≠ B)
    (hx : x ∈ A) (hy : y ∈ B) (lx : G.Huge x) (ly : 0 < G.l y)
    (h1 : a ∈ A) (h2 : b ∈ B) (ax : a ≠ x) (by' : b ≠ y) :
    G.q {a,b} ≤ 2 := by
  apply huge_low ha hb ab hx hy lx ly
  · exact insert_subset (mem_union_left _ h1) (singleton_subset_iff.mpr (mem_union_right _ h2))
  · simp [ax.symm,diff ha hb ab hx h2]
  · simp [by'.symm,(diff ha hb ab h1 hy).symm]

lemma triple_sub (h : G.Tri A B C) : A ∪ (B ∪ C) ⊆ G.W :=
  union_subset (sub_supp h.ha) (union_subset (sub_supp h.hb) (sub_supp h.hc))

lemma huge_high (h : G.Tri A B C) (hx : x ∈ A) (hy : y ∈ B)
    (lx : G.Huge x) (ly : 0 < G.l y)
    (sq : Q ⊆ A ∪ (B ∪ C)) (nx : x ∉ Q) (ny : y ∉ Q)
    (hd : Disjoint T (insert x (insert y Q))) (st : T ⊆ A ∪ (B ∪ C))
    (hq : 3 ≤ G.q Q) : T ∉ G.E := by
  intro e
  have r := (link_play (sub_supp h.hb hy) ly).addPair (sq.trans (triple_sub h))
    (disjoint_singleton_right.mpr ny) hq
  have p := r.addBig (sub_supp h.ha hx) (by simp [nx,diff h.ha h.hb h.ab hx hy])
    (huge_three h.ha hx lx)
  have eq : Q ∪ {y} = insert y Q := by simp
  rw [eq] at p
  apply (p.addEdge (st.trans (triple_sub h)) hd e).three h.ha h.hb h.hc
  exact union_subset st (insert_subset (mem_union_left _ hx)
    (insert_subset (mem_union_right _ (mem_union_left _ hy)) sq))

/- Two large links may have to avoid a prescribed pair simultaneously.
After excluding it, neither link can meet every pair of the other. -/

def leftOver (G : Game n) (x : Fin n) (Z : Block n) :=
  (G.links x).filter fun T => Disjoint T Z

lemma left_gt (ha : A ∈ G.M) (hx : x ∈ A) (lx : G.Huge x) (cz : Z.card = 2) :
    G.s+2 < (G.leftOver x Z).card := by
  have sub : G.links x ⊆ G.leftOver x Z ∪ Z.biUnion (G.star x) := by
    intro T ht
    by_cases h : Disjoint T Z
    · exact mem_union_left _ (mem_filter.mpr ⟨ht,h⟩)
    obtain ⟨u,hu,hz⟩ := not_disjoint_iff.mp h
    exact mem_union_right _ (mem_biUnion.mpr ⟨u,hz,mem_star.mpr ⟨ht,hu⟩⟩)
  have b := (card_le_card sub).trans (card_union_le _ _)
  have m := card_biUnion_le_card_mul Z (G.star x) (G.s+1)
    (fun u _ => star_le (sub_supp ha hx) u)
  rw [cz] at m
  have s := rich_ge ha ⟨x,hx,lx⟩
  unfold Huge l at lx
  omega

lemma big_disjoint (ha : A ∈ G.M) (hb : B ∈ G.M) (hx : x ∈ A) (hy : y ∈ B)
    (lx : G.Huge x) (ly : G.Huge y) (cz : Z.card = 2) :
    ∃ X ∈ G.links x, ∃ Y ∈ G.links y, Disjoint X Z ∧ Disjoint Y Z ∧ Disjoint X Y := by
  have hX := left_gt ha hx lx cz
  have hY := left_gt hb hy ly cz
  by_contra no
  have d (X : Block n) (x' : X ∈ G.leftOver x Z) (Y : Block n)
      (y' : Y ∈ G.leftOver y Z) : ¬ Disjoint X Y := by
    obtain ⟨tx,dx⟩ := mem_filter.mp x'
    obtain ⟨ty,dy⟩ := mem_filter.mp y'
    exact fun d => no ⟨X,tx,Y,ty,dx,dy,d⟩
  obtain ⟨S,hs,T,ht,ne⟩ := one_lt_card.mp
    (show 1 < (G.leftOver y Z).card by omega)
  have cs := (mem_links.mp (mem_filter.mp hs).1).1.2
  have ct := (mem_links.mp (mem_filter.mp ht).1).1.2
  by_cases e : Disjoint S T
  · have sub : G.leftOver x Z ⊆ (S ×ˢ T).image (fun p => ({p.1,p.2} : Block n)) := by
      intro F hf
      obtain ⟨a,af,as'⟩ := not_disjoint_iff.mp (d F hf S hs)
      obtain ⟨b,bf,bt⟩ := not_disjoint_iff.mp (d F hf T ht)
      have ab : a ≠ b := fun h => disjoint_left.mp e as' (h.symm ▸ bt)
      have cf := (mem_links.mp (mem_filter.mp hf).1).1.2
      exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨as',bt⟩,
        eq_of_subset_of_card_le (insert_subset af (singleton_subset_iff.mpr bf))
          (cf.le.trans (card_pair_eq_two_iff.mpr ab).ge)⟩
    have m := (card_le_card sub).trans card_image_le
    rw [card_product,cs,ct] at m
    have s := rich_ge ha ⟨x,hx,lx⟩
    omega
  · obtain ⟨a,as',at'⟩ := not_disjoint_iff.mp e
    obtain ⟨b,_,rfl⟩ := pair_split cs as'
    obtain ⟨c,_,rfl⟩ := pair_split ct at'
    have bc : b ≠ c := fun h => ne (by rw [h])
    have sub : G.leftOver x Z ⊆ insert {b,c} (G.star x a) := by
      intro F hf
      have h := (mem_filter.mp hf).1
      rcases via_common bc (d F hf _ hs) (d F hf _ ht) (mem_links.mp h).1.2 with a | a
      · exact mem_insert_of_mem (mem_star.mpr ⟨h,a⟩)
      · exact mem_insert.mpr (.inl a)
    have m := (card_le_card sub).trans (card_insert_le _ _)
    have st := star_le (sub_supp ha hx) a
    omega

lemma huge_three_links (h : G.Tri A B C) (hx : x ∈ A) (hy : y ∈ B) (hz : z ∈ C)
    (lx : G.Huge x) (ly : G.Huge y) (lz : 0 < G.l z)
    (hp : InBox A B C p) (dx : p.a ≠ x) (dy : p.b ≠ y) (dz : p.c ≠ z) :
    p.all ∉ G.E := by
  intro e
  obtain ⟨Z,hz'⟩ := active_ex lz
  have cz := (mem_links.mp hz').1.2
  obtain ⟨X,hX,Y,hY,xz,yz,xy⟩ := big_disjoint h.ha h.hb hx hy lx ly cz
  obtain ⟨⟨ys,_⟩,ey⟩ := mem_links.mp hY
  obtain ⟨⟨xs,_⟩,ex⟩ := mem_links.mp hX
  obtain ⟨⟨zs,_⟩,ez⟩ := mem_links.mp hz'
  have wx := sub_supp h.ha hx
  have wy := sub_supp h.hb hy
  have wz := sub_supp h.hc hz
  obtain ⟨R,hr,cr,sr⟩ := two_units wy hY (singleton_subset_iff.mpr wz)
    (by simp [diff h.hb h.hc h.bc hy hz]) zs (by simpa using ez) yz
  have dxr : Disjoint (insert x X) (supp R) := by
    apply disjoint_of_subset_right sr
    have xout : x ∉ Y ∪ Z := fun a => mem_U.mp (union_subset ys zs a) wx
    have xn : x ∉ ({y,z} : Block n) := by
      simp [diff h.ha h.hb h.ab hx hy,diff h.ha h.hc h.ac hx hz]
    have d := disjoint_of_subset_left xs (disjoint_of_subset_right
      (insert_subset wy (singleton_subset_iff.mpr wz)) G.sepWU.symm)
    exact disjoint_insert_left.mpr ⟨fun a => (mem_union.mp a).elim xn xout,
      disjoint_union_right.mpr ⟨d,disjoint_union_right.mpr ⟨xy,xz⟩⟩⟩
  have w : G.Play {x,y,z} (X ∪ (Y ∪ Z)).card 3 := by
    refine ⟨insert_subset wx (insert_subset wy (singleton_subset_iff.mpr wz)),
      X ∪ (Y ∪ Z), insert (insert x X) R, union_subset xs (union_subset ys zs),
      le_rfl,match_add hr ex dxr,?_,?_⟩
    · rw [card_insert_of_notMem (outside_match (G.uniform _ ex) dxr),cr]
    · intro v hv
      obtain ⟨F,hf,hv⟩ := mem_supp.mp hv
      rcases mem_insert.mp hf with rfl | hf
      · simp only [mem_insert,mem_union,mem_singleton] at hv ⊢
        tauto
      · have a := sr (sub_supp hf hv)
        simp only [mem_insert,mem_union,mem_singleton] at a ⊢
        tauto
  have xyz : InBox A B C ⟨x,y,z⟩ := ⟨hx,hy,hz⟩
  have d := h.sep_all hp xyz ⟨dx,dy,dz⟩
  exact (w.addEdge (hp.all h) d e).three h.ha h.hb h.hc (union_subset hp.sub xyz.sub)

lemma er_card (ha : A ∈ G.M) (hx : x ∈ A) : (A.erase x).card = 2 := by
  rw [card_erase_of_mem hx,size ha]

lemma InBox.restore (hp : InBox (A.erase x) (B.erase y) C p) : InBox A B C p :=
  ⟨mem_of_mem_erase hp.a,mem_of_mem_erase hp.b,hp.c⟩

lemma InBox.outside (hp : InBox (A.erase x) (B.erase y) C p) (h : G.Tri A B C)
    (hx : x ∈ A) (hy : y ∈ B) : x ∉ p.all ∧ y ∉ p.all := by
  have x1 := (mem_erase.mp hp.a).1
  have y1 := (mem_erase.mp hp.b).1
  have ah := hp.restore
  simp [Pt.all,x1.symm,y1.symm,diff h.ha h.hb h.ab hx ah.b,
    diff h.ha h.hc h.ac hx ah.c,(diff h.ha h.hb h.ab ah.a hy).symm,diff h.hb h.hc h.bc hy ah.c]

lemma mate_absent (h : G.Tri A B C) (hx : x ∈ A) (hy : y ∈ B)
    (lx : G.Huge x) (ly : 0 < G.l y) (hp : InBox (A.erase x) (B.erase y) C p)
    (ht : InBox (A.erase x) (B.erase y) C t) (d : Apart p t) (e : p.all ∈ G.E) :
    t.all ∉ G.E ∧ ∀ Q ⊆ t.all, G.q Q ≤ 2 := by
  have ep := hp.outside h hx hy
  have et := ht.outside h hx hy
  have dt := h.sep_all hp.restore ht.restore d
  constructor
  · intro f
    have m := (link_play (sub_supp h.hb hy) ly).addBig (sub_supp h.ha hx)
      (by simp [diff h.ha h.hb h.ab hx hy])
      (show 2 * (G.s+1) < G.l x by have := huge_three h.ha hx lx; omega)
    have r := m.addEdge (hp.restore.all h)
      (disjoint_insert_right.mpr ⟨ep.1,disjoint_singleton_right.mpr ep.2⟩) e
    have dt' := disjoint_union_right.mpr ⟨dt.symm,
      disjoint_insert_right.mpr ⟨et.1,disjoint_singleton_right.mpr et.2⟩⟩
    exact (r.addEdge (ht.restore.all h) dt' f).three h.ha h.hb h.hc
      (union_subset ht.restore.sub (union_subset hp.restore.sub
        (insert_subset (mem_union_left _ hx)
          (singleton_subset_iff.mpr (mem_union_right _ (mem_union_left _ hy))))))
  · intro Q hq
    by_contra! hi
    exact huge_high h hx hy lx ly (hq.trans ht.restore.sub) (fun a => et.1 (hq a))
      (fun a => et.2 (hq a)) (disjoint_insert_right.mpr ⟨ep.1,
      disjoint_insert_right.mpr ⟨ep.2,disjoint_of_subset_right hq dt⟩⟩) hp.restore.sub hi e

lemma mate_label (h : G.Tri A B C) (hx : x ∈ A) (hy : y ∈ B)
    (lx : G.Huge x) (ly : 0 < G.l y) (hp : InBox (A.erase x) (B.erase y) C p)
    (ht : InBox (A.erase x) (B.erase y) C t) (d : Apart p t) (e : p.all ∈ G.E) :
    G.label t = 1 ∧ G.label t.rot = 1 := by
  obtain ⟨et,lo⟩ := mate_absent h hx hy lx ly hp ht d e
  have sub : t.rot.pair ⊆ t.all := by rw [← t.rot_all]; exact t.rot.pair_sub
  simp [label,Pt.rot_all,miss_one et,low_one (lo _ t.pair_sub),low_one (lo _ sub)]

lemma mate_low (h : G.Tri A B C) (hx : x ∈ A) (hy : y ∈ B)
    (lx : G.Huge x) (ly : 0 < G.l y) (hp : InBox (A.erase x) (B.erase y) C p)
    (e : p.all ∉ G.E) : G.label p = 1 := by
  have low := huge_cell h.ha h.hb h.ab hx hy lx ly hp.restore.a hp.restore.b
    (mem_erase.mp hp.a).1 (mem_erase.mp hp.b).1
  exact show G.miss p.all * G.low p.pair = 1 by
    rw [miss_one e,low_one (show G.q p.pair ≤ 2 from low),one_mul]

lemma mate_count (h : G.Tri A B C) (hx : x ∈ A) (hy : y ∈ B)
    (lx : G.Huge x) (ly : 0 < G.l y) :
    12 ≤ G.lost (A.erase x) (B.erase y) C + G.lost (B.erase y) C (A.erase x) ∧
    6 ≤ G.lost (A.erase x) (B.erase y) C := by
  have ad (p t : Pt n) (hp : InBox (A.erase x) (B.erase y) C p)
      (ht : InBox (A.erase x) (B.erase y) C t) (d : Apart p t) :
      2 ≤ (G.label p + G.label p.rot) + (G.label t + G.label t.rot) ∧
      1 ≤ G.label p + G.label t := by
    have l1 := G.label_nn p
    have l2 := G.label_nn p.rot
    have l3 := G.label_nn t
    have l4 := G.label_nn t.rot
    by_cases ep : p.all ∈ G.E
    · obtain ⟨a,b⟩ := mate_label h hx hy lx ly hp ht d ep
      omega
    by_cases et : t.all ∈ G.E
    · obtain ⟨a,b⟩ := mate_label h hx hy lx ly ht hp d.rev et
      omega
    have a := mate_low h hx hy lx ly hp ep
    have b := mate_low h hx hy lx ly ht et
    omega
  have r := mates (er_card h.ha hx) (er_card h.hb hy) (size h.hc)
    (fun p => G.label p + G.label p.rot) 2 (fun p t hp ht d => (ad p t hp ht d).1)
  rw [box_add,box_rot] at r
  have l := mates (er_card h.ha hx) (er_card h.hb hy) (size h.hc)
    G.label 1 (fun p t hp ht d => (ad p t hp ht d).2)
  exact ⟨r,l⟩

lemma erase_sum_three (B : Block n) (b3 : B.card = 3) (f : Fin n → ℤ) :
    ∑ y ∈ B, ∑ v ∈ B.erase y, f v = 2 * ∑ v ∈ B, f v := by
  have e (y : Fin n) (hy : y ∈ B) : ∑ v ∈ B.erase y, f v = (∑ v ∈ B, f v) - f y :=
    eq_sub_of_add_eq (sum_erase_add _ _ hy)
  rw [sum_congr rfl e,sum_sub_distrib,sum_const,nsmul_eq_mul,b3]
  push_cast
  ring

lemma lost_erase (G : Game n) (A C : Block n) (b3 : B.card = 3) :
    (∑ y ∈ B, G.lost (B.erase y) A C) = 2 * G.lost B A C := by
  exact erase_sum_three B b3 (fun b => ∑ a ∈ A, ∑ c ∈ C, G.label ⟨b,a,c⟩)

lemma lost_three (h : G.Tri A B C) (hx : x ∈ A) (lx : G.Huge x) (gb : G.g B = 3) :
    18 ≤ G.lost A B C + G.lost B C A := by
  have k : ∑ _y ∈ B, (12 : ℤ) ≤
      ∑ y ∈ B, (G.lost (B.erase y) A C + G.lost (B.erase y) C A) := by
    refine sum_le_sum fun y hy => ?_
    have b := (mate_count h hx hy lx (act_all h.hb gb hy)).1
    rw [G.lost_symm (B.erase y) A C]
    exact b.trans (add_le_add
      (G.lost_mono (erase_subset x A) (Subset.refl _) (Subset.refl _))
      (G.lost_mono (Subset.refl _) (Subset.refl _) (erase_subset x A)))
  rw [sum_const,nsmul_eq_mul,size h.hb,sum_add_distrib,lost_erase _ _ _ (size h.hb),
    lost_erase _ _ _ (size h.hb),G.lost_symm B A C] at k
  norm_num at k
  omega

lemma lost_active (h : G.Tri A B C) (hx : x ∈ A) (hy : y ∈ B)
    (lx : G.Huge x) (ly : 0 < G.l y) :
    12 ≤ G.lost A B C + G.lost B C A :=
  (mate_count h hx hy lx ly).1.trans (add_le_add
    (G.lost_mono (erase_subset x A) (erase_subset y B) (Subset.refl _))
    (G.lost_mono (erase_subset y B) (Subset.refl _) (erase_subset x A)))

lemma two_rows (ha : A ∈ G.M) (hc : C ∈ G.M) (ac : A ≠ C) (hx : x ∈ A)
    (lx : G.Huge x) {a' c' : Fin n} (ha' : a ∈ A.erase x) (hc' : c ∈ C)
    (ha'' : a' ∈ A.erase x) (hc'' : c' ∈ C) (da : a' ≠ a) (dc : c' ≠ c)
    (hi : 3 ≤ G.q {a,c}) : G.q {a',c'} ≤ 2 := by
  by_contra! hi'
  obtain ⟨ax,aA⟩ := mem_erase.mp ha'
  obtain ⟨ax',aA'⟩ := mem_erase.mp ha''
  have ca := diff ha hc ac aA hc''
  have ca' := diff ha hc ac aA' hc'
  have d : Disjoint ({a',c'} : Block n) {a,c} := by
    refine disjoint_left.mpr ?_
    intro u hu hv
    simp only [mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact da rfl
    · exact ca' rfl
    · exact ca rfl.symm
    · exact dc rfl
  have pt := (pair_play (pair_in ha hc aA hc') (show 0 < G.q {a,c} by omega)).addPair
    (pair_in ha hc aA' hc'') d (show 1 < G.q {a',c'} by omega)
  have q := pt.addBig (sub_supp ha hx) (by
    simp [ax.symm,ax'.symm,diff ha hc ac hx hc',diff ha hc ac hx hc''])
    (show 2*(G.s+1) < G.l x by have := huge_three ha hx lx; omega)
  apply q.two ha hc
  simp only [subset_iff,mem_union,mem_insert,mem_singleton]
  grind

lemma label_one (he : p.all ∉ G.E) (lo : G.q p.pair ≤ 2) : G.label p = 1 := by
  rw [label,miss_one he,low_one lo,one_mul]

lemma high_forbids (h : G.Tri A B C) (hx : x ∈ A) (hy : y ∈ B) (lx : G.Huge x)
    (ly : 0 < G.l y) (ha : a ∈ A.erase x) (hc : c ∈ C) (high : 3 ≤ G.q {a,c})
    (hp : InBox ((A.erase x).erase a) B (C.erase c) p) (dy : p.b ≠ y) :
    G.label p.rot.rot = 1 := by
  obtain ⟨da,pa⟩ := mem_erase.mp hp.a
  obtain ⟨dc,pc⟩ := mem_erase.mp hp.c
  have low := two_rows h.ha h.hc h.ac hx lx ha hc pa pc da dc high
  have sp : InBox A B C p := ⟨mem_of_mem_erase pa,hp.b,pc⟩
  have ua : a ∈ A := mem_of_mem_erase ha
  have d1 := (mem_erase.mp ha).1
  have d2 := (mem_erase.mp pa).1
  have ab := disjoint_left.mp (sep h.ha h.hb h.ab)
  have bc := disjoint_left.mp (sep h.hb h.hc h.bc)
  have ac := disjoint_left.mp (sep h.ha h.hc h.ac)
  have e : p.all ∉ G.E := by
    have pb := hp.b
    have aa := sp.a
    refine huge_high (Q := {a,c}) h hx hy lx ly ?_ ?_ ?_ ?_ sp.sub high
    · simp only [subset_iff,mem_insert,mem_singleton,mem_union]
      grind
    · simp [d1.symm,diff h.ha h.hc h.ac hx hc]
    · simp [(diff h.ha h.hb h.ab ua hy).symm,diff h.hb h.hc h.bc hy hc]
    · simp only [disjoint_left,Pt.all,mem_insert,mem_singleton]
      grind
  apply label_one
  · simpa only [Pt.rot_all] using e
  · change G.q {p.c,p.a} ≤ 2
    rw [pair_comm]
    exact low

lemma box_ca (G : Game n) (A B C : Block n) :
    box A B C (fun p => G.label p.rot.rot) = G.lost C A B :=
  (box_rot A B C (fun p => G.label p.rot)).trans (box_rot B C A G.label)

lemma high_many (h : G.Tri A B C) (hx : x ∈ A) (lx : G.Huge x)
    (ha : a ∈ A.erase x) (hc : c ∈ C) (high : 3 ≤ G.q {a,c})
    (sb : T ⊆ B) (hyp : ∀ b ∈ T, ∃ y ∈ B, 0 < G.l y ∧ b ≠ y) :
    2*(T.card : ℤ) ≤ G.lost C A B := by
  let S := (A.erase x).erase a
  let V := C.erase c
  have hs : S.card = 1 := by unfold S; rw [card_erase_of_mem ha,er_card h.ha hx]
  have hv : V.card = 2 := er_card h.hc hc
  have k : box S T V (fun _ => 1) ≤ box S T V (fun p => G.label p.rot.rot) := by
    apply box_le
    intro p hp
    obtain ⟨y,hy,ly,ne⟩ := hyp _ hp.b
    have pf : InBox S B V p := ⟨hp.a,sb hp.b,hp.c⟩
    exact (high_forbids h hx hy lx ly ha hc high pf ne).ge
  rw [box_const,hs,hv,box_ca] at k
  have sb' : S ⊆ A := (erase_subset a _).trans (erase_subset x A)
  have b := k.trans (G.lost_mono (erase_subset c C) sb' sb)
  norm_num at b
  linarith

lemma third_labels (h : G.Tri A B C) (hx : x ∈ A) (hy : y ∈ B)
    (lx : G.Huge x) (ly : 0 < G.l y) :
    4 ≤ G.lost C A B ∧ (2 ≤ G.g B → 6 ≤ G.lost C A B) := by
  by_cases high : ∃ a ∈ A.erase x, ∃ c ∈ C, 3 ≤ G.q {a,c}
  · obtain ⟨a,ha,c,hc,q⟩ := high
    constructor
    · have k := high_many h hx lx ha hc q (erase_subset y B)
        (fun _ hb => ⟨y,hy,ly,(mem_erase.mp hb).1⟩)
      rw [er_card h.hb hy] at k
      exact k
    · intro gb
      have k := high_many h hx lx ha hc q (Subset.refl B) (by
        intro b _
        obtain ⟨z,hz,lz,ne⟩ := choose_away gb b
        exact ⟨z,hz,lz,ne.symm⟩)
      rw [size h.hb] at k
      exact k
  · push Not at high
    have k : G.lost (A.erase x) (B.erase y) C ≤
        box (A.erase x) (B.erase y) C (fun p => G.label p.rot.rot) := by
      apply box_le
      intro p hp
      have la : G.q p.rot.rot.pair ≤ 2 := by
        change G.q {p.c,p.a} ≤ 2
        rw [pair_comm]
        exact Nat.le_of_lt_succ (high p.a hp.a p.c hp.c)
      simp only [label,Pt.rot_all,low_one la,mul_one]
      exact mul_le_of_le_one_right (G.miss_nn _) (by unfold low bit; split <;> omega)
    rw [box_ca] at k
    have m := (mate_count h hx hy lx ly).2.trans
      (k.trans (G.lost_mono (Subset.refl _) (erase_subset x A) (erase_subset y B)))
    exact ⟨by omega,fun _ => m⟩

def totalLost (G : Game n) (A B C : Block n) : ℤ :=
  G.lost A B C + G.lost B C A + G.lost C A B

lemma box_labels (G : Game n) (A B C : Block n) :
    box A B C (fun p => G.label p + G.label p.rot + G.label p.rot.rot) = G.totalLost A B C := by
  rw [box_add,box_add,box_rot A B C G.label,box_ca] <;> rfl

lemma two_large_labels (h : G.Tri A B C) (hx : x ∈ A) (hy : y ∈ B)
    (lx : G.Huge x) (ly : G.Huge y) (T : Block n) (st : T ⊆ C)
    (away : ∀ c ∈ T, ∃ z ∈ C, 0 < G.l z ∧ c ≠ z) :
    12*(T.card : ℤ) ≤ G.totalLost A B C := by
  let v := fun p : Pt n => G.label p + G.label p.rot + G.label p.rot.rot
  have l2 : 0 < G.l y := by unfold Huge at ly; omega
  have k : box (A.erase x) (B.erase y) T (fun _ => 3) ≤ box (A.erase x) (B.erase y) T v := by
    apply box_le
    intro p hp
    obtain ⟨z,hz,lz,dz⟩ := away _ hp.c
    obtain ⟨dx,pa⟩ := mem_erase.mp hp.a
    obtain ⟨dy,pb⟩ := mem_erase.mp hp.b
    have pc := st hp.c
    have e := huge_three_links h hx hy hz lx ly lz (show InBox A B C p from ⟨pa,pb,pc⟩)
      dx dy dz
    have r1 : G.label p = 1 := label_one e (huge_cell h.ha h.hb h.ab hx hy lx l2 pa pb dx dy)
    have r2 : G.label p.rot = 1 := label_one (by simpa only [Pt.rot_all] using e)
      (huge_cell h.hb h.hc h.bc hy hz ly lz pb pc dy dz)
    have r3 : G.label p.rot.rot = 1 := by
      apply label_one (p := p.rot.rot) (by simpa only [Pt.rot_all] using e)
      change G.q {p.c,p.a} ≤ 2
      rw [pair_comm]
      exact huge_cell h.ha h.hc h.ac hx hz lx lz pa pc dx dz
    norm_num [v,r1,r2,r3]
  have m := k.trans (box_mono (erase_subset x A) (erase_subset y B) st (f := v)
    (fun p => add_nonneg (add_nonneg (G.label_nn _) (G.label_nn _)) (G.label_nn _)))
  unfold v at m
  rw [box_const,er_card h.ha hx,er_card h.hb hy,box_labels] at m
  norm_num at m
  linarith

def penalty (i : ℕ) : ℤ := if i ≤ 1 then 0 else (i : ℤ)-1

lemma fee_le (G : Game n) (Q C : Block n) : G.fee Q C ≤ penalty (G.g C) := by
  unfold fee penalty
  split_ifs <;> omega

lemma fee_zero (b : G.q Q ≤ 2) (C : Block n) : G.fee Q C = 0 := by
  unfold fee
  split_ifs <;> omega

lemma fees_small (G : Game n) (A B : Block n) (g : G.g C ≤ 1) :
    G.fees A B C ≤ 0 := by
  exact sum_nonpos fun x _ => sum_nonpos fun y _ => (G.fee_le {x,y} C).trans
    (by simp [penalty,g])

lemma fee_row (hb : B ∈ G.M) (a : Fin n) (C : Block n) :
    (∑ b ∈ B, G.fee {a,b} C) ≤ 3 * penalty (G.g C) := by
  calc
    _ ≤ ∑ _ ∈ B, penalty (G.g C) := sum_le_sum fun _ _ => G.fee_le _ _
    _ = _ := by rw [sum_const,nsmul_eq_mul,size hb] <;> norm_num

lemma fees_six (ha : A ∈ G.M) (hb : B ∈ G.M) (ab : A ≠ B)
    (hx : x ∈ A) (lx : G.Huge x) (C : Block n) :
    G.fees A B C ≤ 6 * penalty (G.g C) := by
  obtain ⟨f,m⟩ := motion_two (er_card ha hx)
  obtain ⟨g,k,_⟩ := motion_three (size hb)
  let v := fun a b => G.fee {a,b} C
  let u := penalty (G.g C)
  have bound (a) (ah : a ∈ A.erase x) (b) (bh : b ∈ B) :
      v a b + v (f a) (g b) ≤ u := by
    have pa : v a b ≤ u := G.fee_le _ _
    have pb : v (f a) (g b) ≤ u := G.fee_le _ _
    by_cases q : 3 ≤ G.q {a,b}
    · have q' := two_rows ha hb ab hx lx ah bh (m.mem a ah) (k.mem b bh)
        (m.ne a ah).symm (k.ne b bh).symm q
      have eq : v (f a) (g b) = 0 := fee_zero q' C
      omega
    · have eq : v a b = 0 := fee_zero (by omega : G.q {a,b} ≤ 2) C
      omega
  have shift : ∑ a ∈ A.erase x, ∑ b ∈ B, v (f a) (g b) =
      ∑ a ∈ A.erase x, ∑ b ∈ B, v a b := by
    rw [← m.shift (fun a => ∑ b ∈ B, v a b)]
    exact sum_congr rfl fun a _ => k.shift (v (f a))
  have sum : ∑ a ∈ A.erase x, ∑ b ∈ B, (v a b + v (f a) (g b)) ≤
      ∑ _ ∈ A.erase x, ∑ _ ∈ B, u := sum_le_sum fun a ha => sum_le_sum (bound a ha)
  simp only [sum_add_distrib,shift,sum_const,nsmul_eq_mul,er_card ha hx,size hb] at sum
  have row : ∑ b ∈ B, v x b ≤ 3 * u := fee_row hb x C
  change (∑ a ∈ A, ∑ b ∈ B, v a b) ≤ 6 * u
  rw [← add_sum_erase _ _ hx]
  norm_num at sum
  linarith only [row,sum]

lemma fees_three (ha : A ∈ G.M) (hb : B ∈ G.M) (ab : A ≠ B)
    (hx : x ∈ A) (lx : G.Huge x) (gb : 2 ≤ G.g B) (C : Block n) :
    G.fees A B C ≤ 3 * penalty (G.g C) := by
  unfold fees
  rw [← add_sum_erase _ _ hx]
  have z : ∑ a ∈ A.erase x, ∑ b ∈ B, G.fee {a,b} C = 0 := by
    refine sum_eq_zero fun a ha' => sum_eq_zero fun b hb' => ?_
    obtain ⟨y,hy,ly,dy⟩ := choose_away gb b
    exact fee_zero (huge_cell ha hb ab hx hy lx ly (mem_erase.mp ha').2 hb'
      (mem_erase.mp ha').1 dy.symm) C
  rw [z,add_zero]
  exact fee_row hb x C

lemma fees_five (ha : A ∈ G.M) (hb : B ∈ G.M) (ab : A ≠ B)
    (hx : x ∈ A) (hy : y ∈ B) (lx : G.Huge x) (ly : 0 < G.l y) (C : Block n) :
    G.fees A B C ≤ 5 * penalty (G.g C) := by
  have row (a) (a' : a ∈ A.erase x) : ∑ b ∈ B, G.fee {a,b} C ≤ penalty (G.g C) := by
    rw [← add_sum_erase _ _ hy]
    have z : ∑ b ∈ B.erase y, G.fee {a,b} C = 0 := by
      refine sum_eq_zero fun b b' => ?_
      exact fee_zero (huge_cell ha hb ab hx hy lx ly (mem_erase.mp a').2
        (mem_erase.mp b').2 (mem_erase.mp a').1 (mem_erase.mp b').1) C
    rw [z,add_zero]
    exact G.fee_le _ _
  have r := sum_le_sum row
  rw [sum_const,nsmul_eq_mul,er_card ha hx] at r
  unfold fees
  rw [← add_sum_erase _ _ hx]
  norm_num at r
  linarith only [r,fee_row hb x C]

def groupCost (G : Game n) (A B C : Block n) : ℤ :=
  G.balance A B C + G.balance B C A + G.balance C A B +
  (G.extra A B C + G.extra B C A + G.extra C A B)

lemma group_rot (G : Game n) (A B C : Block n) :
    G.groupCost A B C = G.groupCost B C A := by unfold groupCost; ring

lemma group_flip (G : Game n) (A B C : Block n) :
    G.groupCost A B C = G.groupCost A C B := by
  unfold groupCost
  rw [G.balance_symm A B C,G.balance_symm B C A,G.balance_symm C A B,
    G.extra_symm A B C,G.extra_symm B C A,G.extra_symm C A B]
  ring

lemma group_form (G : Game n) (A B C : Block n) :
    G.groupCost A B C = G.fees A B C + G.fees B C A + G.fees A C B -
      G.totalLost A B C + (G.extra A B C + G.extra B C A + G.extra C A B) := by
  rw [groupCost,G.balance_symm C A B]
  unfold balance totalLost
  rw [G.lost_symm A C B]
  ring

set_option maxHeartbeats 800000 in
lemma one_large (h : G.Tri A B C) (ra : G.rich A) (rb : ¬ G.rich B) (rc : ¬ G.rich C)
    (order : G.g C ≤ G.g B) : G.groupCost A B C ≤ 0 := by
  have ga := rich_g h.ha ra
  have gb := g_le h.hb
  have gc := g_le h.hc
  have bc := G.fees_small B C ga.le
  simp only [group_form,extra,if_pos ra,if_neg rb,if_neg rc]
  have small : tax (G.g B) (G.g C) ≤ 12 := by unfold tax; split_ifs <;> omega
  by_cases pos : 0 < G.g B
  · obtain ⟨x,hx,lx⟩ := ra
    obtain ⟨y,hy,ly⟩ := choose_active pos
    have lab := lost_active h hx hy lx ly
    have add := third_labels h hx hy lx ly
    unfold totalLost
    by_cases two : 2 ≤ G.g B
    · have plus := add.2 two
      have ab := fees_three h.ha h.hb h.ab hx lx two C
      have ac := fees_six h.ha h.hc h.ac hx lx B
      have labelBound : (if G.g B = 3 then (18:ℤ) else 12) ≤ G.lost A B C + G.lost B C A := by
        split
        · rename_i b
          exact lost_three h hx lx b
        · exact lab
      by_cases two' : 2 ≤ G.g C
      · have ac' := fees_three h.ha h.hc h.ac hx lx two' B
        unfold penalty at ab ac'
        split_ifs at ab ac' labelBound <;> omega
      · have ab' := G.fees_small A B (show G.g C ≤ 1 by omega)
        unfold penalty at ac
        split_ifs at ac labelBound <;> omega
    · have ab := G.fees_small A B (show G.g C ≤ 1 by omega)
      have ac := G.fees_small A C (show G.g B ≤ 1 by omega)
      have := add.1
      omega
  · have z : tax (G.g B) (G.g C) = 0 := by unfold tax; split_ifs <;> omega
    have ab := G.fees_small A B (show G.g C ≤ 1 by omega)
    have ac := G.fees_small A C (show G.g B ≤ 1 by omega)
    have lost : 0 ≤ G.totalLost A B C :=
      add_nonneg (add_nonneg (G.lost_nn _ _ _) (G.lost_nn _ _ _)) (G.lost_nn _ _ _)
    omega

set_option maxHeartbeats 800000 in
lemma two_large (h : G.Tri A B C) (ra : G.rich A) (rb : G.rich B) :
    G.groupCost A B C ≤ 0 := by
  have ga := rich_g h.ha ra
  have gb := rich_g h.hb rb
  have gc := g_le h.hc
  have bc := G.fees_small B C ga.le
  have ac := G.fees_small A C gb.le
  simp only [group_form,extra,if_pos ra,if_pos rb,ga,gb]
  obtain ⟨x,hx,lx⟩ := ra
  obtain ⟨y,hy,ly⟩ := rb
  have py : 0 < G.l y := by omega
  by_cases g2 : 2 ≤ G.g C
  · have no : ¬ G.rich C := fun h' => by have := rich_g h.hc h'; omega
    have k := two_large_labels h hx hy lx ly C (Subset.refl _) (by
      intro c _
      obtain ⟨z,hz,lz,d⟩ := choose_away g2 c
      exact ⟨z,hz,lz,d.symm⟩)
    rw [size h.hc] at k
    have ab := fees_five h.ha h.hb h.ab hx hy lx py C
    rw [if_neg no]
    unfold penalty at ab
    unfold tax
    split_ifs at ab ⊢ <;> omega
  · have ab := G.fees_small A B (show G.g C ≤ 1 by omega)
    by_cases pos : 0 < G.g C
    · obtain ⟨z,hz,lz⟩ := choose_active pos
      have k := two_large_labels h hx hy lx ly (C.erase z) (erase_subset z _)
        (fun c hc => ⟨z,hz,lz,(mem_erase.mp hc).1⟩)
      rw [er_card h.hc hz] at k
      have e : G.g C = 1 := by omega
      rw [e]
      norm_num [tax]
      split <;> omega
    · have no : ¬ G.rich C := fun h' => by have := rich_g h.hc h'; omega
      have lab := lost_active h hx hy lx py
      have add := (third_labels h hx hy lx py).1
      rw [if_neg no,show G.g C = 0 by omega]
      unfold totalLost
      norm_num [tax]
      omega

lemma first_large (h : G.Tri A B C) (ra : G.rich A) : G.groupCost A B C ≤ 0 := by
  by_cases rb : G.rich B
  · exact two_large h ra rb
  have h' := h.flp.rot
  by_cases rc : G.rich C
  · rw [group_flip]
    exact two_large h' ra rc
  rcases le_total (G.g C) (G.g B) with h1 | h1
  · exact one_large h ra rb rc h1
  · rw [group_flip]
    exact one_large h' ra rc rb h1

lemma triple_ok (h : G.Tri A B C) : G.groupCost A B C ≤ 0 := by
  by_cases ra : G.rich A
  · exact first_large h ra
  by_cases rb : G.rich B
  · rw [group_rot]
    exact first_large h.rot rb
  by_cases rc : G.rich C
  · rw [group_rot,group_rot]
    exact first_large h.rot.rot rc
  simp only [groupCost,extra,if_neg ra,if_neg rb,if_neg rc,add_zero]
  exact plain_three h

/- Double counting ordered pairs, ordered block triples and completions. -/

def pairs {α : Type} [DecidableEq α] (S : Finset α) (f : α → α → ℤ) : ℤ :=
  ∑ i ∈ S, ∑ j ∈ S.erase i, f i j

def triples {α : Type} [DecidableEq α] (S : Finset α) (f : α → α → α → ℤ) : ℤ :=
  ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j, f i j k

lemma pairs_swap {α : Type} [DecidableEq α] (S : Finset α) (f : α → α → ℤ) :
    pairs S (fun a b => f b a) = pairs S f := by
  have e (g : α → α → ℤ) :
      pairs S g = (∑ a ∈ S, ∑ b ∈ S, g a b) - ∑ a ∈ S, g a a := by
    unfold pairs
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun a ha => eq_sub_of_add_eq (sum_erase_add S _ ha)
  rw [e,e,sum_comm]

lemma triples_rot {α : Type} [DecidableEq α] (S : Finset α) (f : α → α → α → ℤ) :
    triples S (fun a b c => f b c a) = triples S f := by
  have e := pairs_swap S (fun b a => ∑ c ∈ (S.erase a).erase b, f b c a)
  unfold pairs at e
  unfold triples
  rw [e]
  refine sum_congr rfl fun b _ => ?_
  refine Eq.trans ?_ (pairs_swap (S.erase b) (f b))
  unfold pairs
  refine sum_congr rfl fun a _ => ?_
  rw [erase_right_comm]

lemma extensions (W : Block n) (k : ℕ) (f : Block n → ℤ) :
    ∑ Q ∈ W.powersetCard k, ∑ z ∈ W \ Q, f (insert z Q) =
      ((k : ℤ)+1) * ∑ T ∈ W.powersetCard (k+1), f T := by
  have eq (z : Fin n) (hz : z ∈ W) :
      (∑ Q ∈ W.powersetCard k with z ∉ Q, f (insert z Q)) =
      ∑ T ∈ W.powersetCard (k+1) with z ∈ T, f T := by
    refine sum_bij' (fun Q _ => insert z Q) (fun T _ => T.erase z) ?_ ?_ ?_ ?_ ?_
    · intro Q hq
      obtain ⟨h,ne⟩ := mem_filter.mp hq
      obtain ⟨sw,c⟩ := mem_powersetCard.mp h
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hz sw,
        by rw [card_insert_of_notMem ne,c]⟩,mem_insert_self _ _⟩
    · intro T ht
      obtain ⟨h,a⟩ := mem_filter.mp ht
      obtain ⟨sw,c⟩ := mem_powersetCard.mp h
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans sw,
        by rw [card_erase_of_mem a,c] <;> omega⟩,notMem_erase _ _⟩
    · exact fun _ h => erase_insert (mem_filter.mp h).2
    · exact fun _ h => insert_erase (mem_filter.mp h).2
    · exact fun _ _ => rfl
  calc
    _ = ∑ z ∈ W, ∑ Q ∈ W.powersetCard k with z ∉ Q, f (insert z Q) := by
      simp only [sdiff_eq_filter,sum_filter]
      rw [sum_comm]
    _ = ∑ z ∈ W, ∑ T ∈ W.powersetCard (k+1) with z ∈ T, f T := sum_congr rfl eq
    _ = ∑ T ∈ W.powersetCard (k+1), ∑ z ∈ T, f T := by
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun T ht => ?_
      rw [← sum_filter,filter_mem_eq_of_subset (mem_powersetCard.mp ht).1]
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun T ht => ?_
      rw [sum_const,nsmul_eq_mul,(mem_powersetCard.mp ht).2,Nat.cast_add,Nat.cast_one]

lemma sum_singletons (W : Block n) (f : Block n → ℤ) :
    ∑ Q ∈ W.powersetCard 1, f Q = ∑ x ∈ W, f {x} := by
  symm
  refine sum_bij (fun x _ => ({x} : Block n)) ?_ ?_ ?_ ?_
  · exact fun x hx => mem_powersetCard.mpr ⟨singleton_subset_iff.mpr hx,card_singleton _⟩
  · intro x _ y _ h
    simpa using h
  · intro Q h
    obtain ⟨s,c⟩ := mem_powersetCard.mp h
    obtain ⟨x,rfl⟩ := card_eq_one.mp c
    exact ⟨x,singleton_subset_iff.mp s,rfl⟩
  · exact fun _ _ => rfl

lemma two_pairs (W : Block n) (f : Block n → ℤ) :
    2 * ∑ Q ∈ W.powersetCard 2, f Q = pairs W (fun x y => f {x,y}) := by
  have h := extensions W 1 f
  rw [sum_singletons] at h
  have e : ((1 : ℕ) : ℤ) + 1 = 2 := by norm_num
  rw [e] at h
  change _ = 2 * ∑ Q ∈ W.powersetCard 2, f Q at h
  rw [← h]
  unfold pairs
  refine sum_congr rfl fun a _ => ?_
  rw [← erase_eq]
  exact sum_congr rfl fun b _ => congrArg f (pair_comm _ _)

lemma opp_pairs (ha : A ∈ G.M) (f : Block n → ℤ) :
    ∑ Q ∈ A.powersetCard 2, f Q = ∑ x ∈ A, f (A.erase x) := by
  symm
  refine sum_bij (fun x _ => A.erase x) ?_ ?_ ?_ ?_
  · exact fun x hx => mem_powersetCard.mpr ⟨erase_subset _ _,er_card ha hx⟩
  · intro x hx y _ eq
    by_contra ne
    have m := mem_erase.mpr ⟨ne,hx⟩
    rw [← eq] at m
    exact notMem_erase _ _ m
  · intro Q h
    obtain ⟨s,c⟩ := mem_powersetCard.mp h
    obtain ⟨x,hx,nx⟩ := exists_mem_notMem_of_card_lt_card (show Q.card < A.card by rw [c,size ha]; decide)
    have sub : Q ⊆ A.erase x := by
      intro z hz
      exact mem_erase.mpr ⟨fun e => nx (e ▸ hz),s hz⟩
    exact ⟨x,hx,(eq_of_subset_of_card_le sub ((er_card ha hx).le.trans c.ge)).symm⟩
  · exact fun _ _ => rfl

lemma sum_pair_decomp (G : Game n) (f : Block n → ℤ) :
    2 * (∑ Q ∈ G.W.powersetCard 2, f Q) =
      2 * (∑ A ∈ G.M, ∑ x ∈ A, f (A.erase x)) +
        pairs G.M (fun A B => ∑ x ∈ A, ∑ y ∈ B, f {x,y}) := by
  let k := fun x y : Fin n => if y = x then (0 : ℤ) else f {x,y}
  have pp (S : Block n) :
      pairs S (fun x y => f {x,y}) = ∑ x ∈ S, ∑ y ∈ S, k x y := by
    unfold pairs
    refine sum_congr rfl fun x _ => ?_
    calc
      _ = ∑ y ∈ S.erase x, k x y :=
        sum_congr rfl fun y hy => (if_neg (mem_erase.mp hy).1).symm
      _ = ∑ y ∈ S, k x y := sum_erase S (f := k x) (a := x) (by simp [k])
  rw [two_pairs,pp,sum_supp G.matchM,pairs,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun A ha => ?_
  rw [← opp_pairs ha f, two_pairs,pp]
  simp_rw [sum_supp G.matchM]
  rw [sum_comm]
  rw [← add_sum_erase G.M _ ha]
  apply congrArg (fun m : ℤ => (∑ x ∈ A, ∑ y ∈ A, k x y) + m)
  refine sum_congr rfl fun B hb => sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  exact if_neg (diff (mem_erase.mp hb).2 ha (mem_erase.mp hb).1 hy hx)

/- The codegree discount for high pairs and the unused labels at low pairs. -/

def missing (G : Game n) (Q : Block n) : ℤ :=
  ∑ z ∈ G.W \ Q, G.miss (insert z Q)

def cost (G : Game n) (Q : Block n) : ℤ := 3*((G.q Q : ℤ)-2) - G.missing Q

def inc (G : Game n) (A B : Block n) (x y : Fin n) : ℤ :=
  G.demand A x + G.high A x * bit (0 < G.l y) -
    G.low (A.erase x) * G.miss (insert y (A.erase x))

def fromPair (G : Game n) (A B : Block n) : ℤ :=
  ∑ x ∈ A, ∑ y ∈ B, G.inc A B x y

def fixedPay (G : Game n) (A : Block n) : ℤ :=
  ∑ x ∈ A, (3*((G.l x : ℤ)-1) + G.cost (A.erase x))

def crossPay (G : Game n) (A B : Block n) : ℤ :=
  ∑ x ∈ A, ∑ y ∈ B, G.cost {x,y}

lemma high_cost (sub : Q ⊆ G.W) (cq : Q.card = 2) :
    G.cost Q ≤ 2*((G.q Q : ℤ)-2) - (3*(G.s : ℤ) - G.D) := by
  let S := G.W \ Q
  let J := S.filter fun z => insert z Q ∈ G.E
  have inc : G.ext Q ∪ J ⊆ nbr G.E Q := by
    intro z hz
    rcases mem_union.mp hz with hz | hz
    · exact mem_nbr.mpr (mem_ext.mp hz).2
    · exact mem_nbr.mpr (mem_filter.mp hz).2
  have dj : Disjoint (G.ext Q) J := by
    refine disjoint_left.mpr ?_
    intro z hz hj
    exact mem_U.mp (mem_ext.mp hz).1 (mem_sdiff.mp (mem_filter.mp hj).1).1
  have deg := (card_le_card inc).trans (G.peak _ cq)
  rw [card_union_of_disjoint dj] at deg
  have d : G.q Q + J.card ≤ G.D := deg
  have total : (J.card : ℤ) + G.missing Q = S.card := by
    have c : (J.card : ℤ) = ∑ z ∈ S, bit (insert z Q ∈ G.E) := by
      unfold J
      rw [card_filter,Nat.cast_sum]
      exact sum_congr rfl fun z _ => by by_cases e : insert z Q ∈ G.E <;> simp [bit,e]
    change (J.card : ℤ) + (∑ z ∈ S, G.miss (insert z Q)) = _
    rw [c,← sum_add_distrib]
    calc
      _ = ∑ _z ∈ S, (1 : ℤ) := by
        refine sum_congr rfl fun z _ => ?_
        by_cases e : insert z Q ∈ G.E <;> simp [miss,bit,e]
      _ = _ := by simp
  have cs : S.card + Q.card = G.W.card := card_sdiff_add_card_eq_card sub
  rw [cq,sizeW] at cs
  unfold cost
  omega

lemma degree_after (ha : A ∈ G.M) :
    (G.D : ℤ) ≤ G.g A + ∑ B ∈ G.M.erase A, (G.g B : ℤ) := by
  have h := G.D_le
  rw [← add_sum_erase _ _ ha] at h
  exact_mod_cast h

lemma degree_after_pair (ha : A ∈ G.M) (hb : B ∈ G.M) (ab : A ≠ B) :
    (G.D : ℤ) ≤ G.g A + (G.g B + ∑ C ∈ (G.M.erase A).erase B, (G.g C : ℤ)) := by
  have h := degree_after ha
  rw [← add_sum_erase (G.M.erase A) _ (mem_erase.mpr ⟨ab.symm,hb⟩)] at h
  exact h

lemma inside_missing (ha : A ∈ G.M) (x : Fin n) :
    (∑ B ∈ G.M.erase A, ∑ y ∈ B, G.miss (insert y (A.erase x))) ≤
      G.missing (A.erase x) := by
  let f := fun z => if z ∉ A.erase x then G.miss (insert z (A.erase x)) else 0
  have m : G.missing (A.erase x) = ∑ B ∈ G.M, ∑ z ∈ B, f z := by
    rw [missing,sdiff_eq_filter,sum_filter,sum_supp G.matchM]
  rw [m,← add_sum_erase _ _ ha]
  have nonneg : 0 ≤ ∑ z ∈ A, f z := by
    refine sum_nonneg fun z _ => ?_
    unfold f
    split
    · exact G.miss_nn _
    · exact le_rfl
  apply le_add_of_nonneg_of_le nonneg
  apply le_of_eq
  refine sum_congr rfl fun B hb => sum_congr rfl fun z hz => ?_
  obtain ⟨ne,hb⟩ := mem_erase.mp hb
  have a : z ∉ A.erase x := fun az => disjoint_left.mp (sep hb ha ne) hz (mem_of_mem_erase az)
  exact (if_pos a).symm

lemma inside_cost (ha : A ∈ G.M) (hx : x ∈ A) :
    3*((G.l x : ℤ)-1) + G.cost (A.erase x) ≤ G.base A x +
      ∑ B ∈ G.M.erase A, ∑ y ∈ B, (G.high A x * bit (0 < G.l y) -
        G.low (A.erase x) * G.miss (insert y (A.erase x))) := by
  by_cases h : G.r A x ≤ 2
  · have hh : G.high A x = 0 := by simp [high,bit,show ¬ 3 ≤ G.r A x by omega]
    have lo := low_one (show G.q (A.erase x) ≤ 2 from h)
    simp only [hh,zero_mul,lo,one_mul,zero_sub,sum_neg_distrib,base,if_pos h,cost]
    unfold r
    linarith only [inside_missing ha x]
  · have hi : 3 ≤ G.r A x := by omega
    have hh : G.high A x = 1 := by simp [high,bit,hi]
    have lo := low_zero (show 3 ≤ G.q (A.erase x) from hi)
    have cost := high_cost ((erase_subset x A).trans (sub_supp ha)) (er_card ha hx)
    have q := q_inside ha (erase_subset x A) (er_card ha hx).le
    have g := g_le ha
    have c := degree_after ha
    have sp : 0 < G.s := by
      rw [← G.sizeM]
      exact card_pos.mpr ⟨A,ha⟩
    simp only [hh,one_mul,lo,zero_mul,sub_zero,active_sum,base,if_neg h]
    omega

lemma fixed_bound (ha : A ∈ G.M) : 2 * G.fixedPay A ≤
    G.levy A + 2 * ∑ B ∈ G.M.erase A, G.fromPair A B := by
  let f := fun (_B : Block n) (x y : Fin n) => G.high A x * bit (0 < G.l y) -
    G.low (A.erase x) * G.miss (insert y (A.erase x))
  have s : G.fixedPay A ≤ (∑ x ∈ A, G.base A x) +
      ∑ B ∈ G.M.erase A, ∑ x ∈ A, ∑ y ∈ B, f B x y := by
    rw [sum_comm (s := G.M.erase A) (t := A),← sum_add_distrib]
    exact sum_le_sum fun x hx => inside_cost ha hx
  have incB (B) (hb : B ∈ G.M.erase A) :
      G.fromPair A B = 3 * (∑ x ∈ A, G.demand A x) + ∑ x ∈ A, ∑ y ∈ B, f B x y := by
    unfold fromPair
    rw [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    have e (y : Fin n) : G.inc A B x y = G.demand A x + f B x y := by
      unfold inc f
      ring
    simp only [e,sum_add_distrib,sum_const,nsmul_eq_mul,size (mem_of_mem_erase hb)] <;> norm_num
  have cs := card_erase_add_one ha
  rw [G.sizeM] at cs
  have eq : ((G.M.erase A).card : ℤ) = (G.s : ℤ)-1 := by omega
  rw [sum_congr rfl incB,sum_add_distrib,sum_const,nsmul_eq_mul,eq]
  linarith only [s,block_pay ha]

lemma cross_missing (ha : A ∈ G.M) (hb : B ∈ G.M) (ab : A ≠ B)
    (hx : x ∈ A) (hy : y ∈ B) :
    G.missing {x,y} = (∑ z ∈ A.erase x, G.miss (insert z {x,y})) +
      ((∑ z ∈ B.erase y, G.miss (insert z {x,y})) +
        ∑ C ∈ (G.M.erase A).erase B, ∑ z ∈ C, G.miss (insert z {x,y})) := by
  let v := fun z => G.miss (insert z {x,y})
  have se : ∀ S : Block n, (∑ z ∈ S, if z ∉ ({x,y} : Block n) then v z else 0) =
      ∑ z ∈ S \ {x,y}, v z := fun S => by rw [sdiff_eq_filter,sum_filter]
  have e1 : A \ {x,y} = A.erase x := by
    have ny := disjoint_left.mp (sep ha hb ab).symm hy
    ext z
    simp only [mem_sdiff,mem_erase,mem_insert,mem_singleton]
    grind
  have e2 : B \ {x,y} = B.erase y := by
    have nx := disjoint_left.mp (sep ha hb ab) hx
    ext z
    simp only [mem_sdiff,mem_erase,mem_insert,mem_singleton]
    grind
  change (∑ z ∈ G.W \ {x,y}, v z) = _
  rw [← se,sum_supp G.matchM,← add_sum_erase G.M _ ha,
    ← add_sum_erase (G.M.erase A) _ (mem_erase.mpr ⟨ab.symm,hb⟩),se A,se B,e1,e2]
  have end_eq (C : Block n) (hc : C ∈ (G.M.erase A).erase B) :
      (∑ z ∈ C, if z ∉ ({x,y} : Block n) then v z else 0) = ∑ z ∈ C, v z := by
    obtain ⟨cb,c⟩ := mem_erase.mp hc
    obtain ⟨ca,c⟩ := mem_erase.mp c
    refine sum_congr rfl fun z hz => if_pos ?_
    simp [diff c ha ca hz hx,diff c hb cb hz hy]
  rw [sum_congr rfl end_eq]

def share (G : Game n) (B : Block n) (x y : Fin n) : ℤ :=
  G.low {x,y} * ∑ z ∈ B.erase y, G.miss (insert z {x,y})

def part (G : Game n) (Q C : Block n) : ℤ :=
  G.fee Q C - G.low Q * ∑ z ∈ C, G.miss (insert z Q)

def raw (G : Game n) (A B : Block n) (x y : Fin n) : ℤ :=
  2 * G.demand A x + price (G.g A) (G.high A x) (G.high B y) (G.cap x y) +
  2 * (G.high A x * bit (0 < G.l y) - G.miss (insert x (B.erase y)) * G.low (B.erase y)
    - G.share B x y)

lemma split_missing (hb : B ∈ G.M) (hy : y ∈ B) (x : Fin n) :
    (∑ z ∈ B.erase y, G.miss (insert z {x,y})) =
    ∑ z ∈ B.erase y, G.miss (insert x (B.erase z)) := by
  obtain ⟨b,c,hb',hc',yb,yc,bc,eq⟩ := other_two hb hy
  have eb : B.erase b = {y,c} := by
    rw [eq]
    ext z
    simp only [mem_erase,mem_insert,mem_singleton]
    grind
  have ec : B.erase c = {y,b} := by
    rw [eq]
    ext z
    simp only [mem_erase,mem_insert,mem_singleton]
    grind
  have ey : B.erase y = {b,c} := by
    rw [eq]
    ext z
    simp only [mem_erase,mem_insert,mem_singleton]
    grind
  have e1 : ({b,x,y} : Block n) = {x,y,b} := by ext; simp <;> tauto
  have e2 : ({c,x,y} : Block n) = {x,y,c} := by ext; simp <;> tauto
  rw [ey, sum_insert (by simp [bc]),sum_singleton, sum_insert (by simp [bc]),
    sum_singleton,eb,ec,e1,e2,add_comm]

lemma share_sum (hb : B ∈ G.M) (x : Fin n) :
    (∑ y ∈ B, G.share B x y) =
      ∑ y ∈ B, G.miss (insert x (B.erase y)) * (∑ z ∈ B.erase y, G.low {x,z}) := by
  calc
    _ = pairs B (fun y z => G.miss (insert x (B.erase z)) * G.low {x,y}) := by
      unfold pairs
      refine sum_congr rfl fun y hy => ?_
      rw [share,split_missing hb hy,← sum_mul,mul_comm]
    _ = _ := by
      rw [pairs_swap B (fun z y => G.miss (insert x (B.erase z)) * G.low {x,y})]
      simp only [pairs, mul_sum]

lemma raw_sum (hb : B ∈ G.M) (A : Block n) :
    ∑ x ∈ A, ∑ y ∈ B, G.raw A B x y = G.pairBill A B := by
  unfold pairBill
  refine sum_congr rfl fun x _ => ?_
  simp only [raw,mixedCell,room,mul_add,← sub_sub,sum_add_distrib,sum_sub_distrib,
    ← mul_sum,share_sum hb]

lemma part_sum (G : Game n) (A B C : Block n) :
    ∑ x ∈ A, ∑ y ∈ B, G.part {x,y} C = G.balance A B C := by
  have e (x y : Fin n) :
      G.low {x,y} * (∑ z ∈ C, G.miss (insert z {x,y})) =
        ∑ z ∈ C, G.label ⟨x,y,z⟩ := by
    rw [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    have ez : insert z ({x,y} : Block n) = {x,y,z} := by ext; simp <;> tauto
    rw [ez,mul_comm] <;> rfl
  simp only [part,e,sum_sub_distrib] <;> rfl

set_option maxHeartbeats 800000 in
lemma price_quota (ha : A ∈ G.M) (hb : B ∈ G.M) (ab : A ≠ B)
    (hx : x ∈ A) (hy : y ∈ B) :
    2 * G.cost {x,y} ≤
      price (G.g A) (G.high A x) (G.high B y) (G.cap x y) +
      price (G.g B) (G.high B y) (G.high A x) (G.cap y x) -
      2 * (G.share B x y + G.share A y x) +
      2 * ∑ C ∈ (G.M.erase A).erase B, G.part {x,y} C := by
  have xy : ({y,x} : Block n) = {x,y} := pair_comm _ _
  unfold share cap
  simp only [xy]
  by_cases lo : G.q {x,y} ≤ 2
  · have m := cross_missing ha hb ab hx hy
    have z (C : Block n) : G.part {x,y} C = -(∑ u ∈ C, G.miss (insert u {x,y})) := by
      rw [part,fee_zero lo,low_one lo,one_mul,zero_sub]
    simp only [z,sum_neg_distrib,low_one lo,one_mul,cost]
    unfold price
    split_ifs <;> omega
  · have hi : 3 ≤ G.q {x,y} := by omega
    have bound := high_cost (pair_in ha hb hx hy) (card_pair_eq_two_iff.mpr (diff ha hb ab hx hy))
    have maxd := degree_after_pair ha hb ab
    have q := q_cross ha hb hx hy
    have sa := card_erase_add_one ha
    have sb := card_erase_add_one (mem_erase.mpr ⟨ab.symm,hb⟩)
    rw [G.sizeM] at sa
    have count : (((G.M.erase A).erase B).card : ℤ) = (G.s : ℤ)-2 := by omega
    simp only [part,low_zero hi,zero_mul,sub_zero,add_zero,mul_zero]
    by_cases top : 4 ≤ G.q {x,y}
    · have e : min (G.q {x,y}) 4 = 4 := min_eq_right top
      simp only [fee,if_pos top,e,price,sum_sub_distrib,sum_const,nsmul_eq_mul,count]
      norm_num
      omega
    · have q3 : G.q {x,y} = 3 := by omega
      have e : min (G.q {x,y}) 4 = 3 := by omega
      simp only [fee,if_neg top,if_pos hi,e,price,sum_sub_distrib,sum_const,nsmul_eq_mul,count]
      norm_num
      omega

lemma per_cell (ha : A ∈ G.M) (hb : B ∈ G.M) (ab : A ≠ B) (hx : x ∈ A) (hy : y ∈ B) :
    2 * (G.cost {x,y} + G.inc A B x y + G.inc B A y x) ≤
      G.raw A B x y + G.raw B A y x + 2 * ∑ C ∈ (G.M.erase A).erase B, G.part {x,y} C := by
  unfold inc raw
  linarith only [price_quota ha hb ab hx hy]

lemma cross_bound (ha : A ∈ G.M) (hb : B ∈ G.M) (ab : A ≠ B) :
    G.crossPay A B + G.fromPair A B + G.fromPair B A ≤
      ∑ C ∈ (G.M.erase A).erase B, G.balance A B C := by
  have h := sum_le_sum (s := A) fun x hx => sum_le_sum (s := B) fun y hy =>
    per_cell ha hb ab hx hy
  have pinc : ∑ x ∈ A, ∑ y ∈ B, G.inc B A y x = G.fromPair B A := sum_comm
  have praw : ∑ x ∈ A, ∑ y ∈ B, G.raw B A y x = G.pairBill B A :=
    sum_comm.trans (raw_sum ha B)
  have pc : ∑ x ∈ A, ∑ y ∈ B, ∑ C ∈ (G.M.erase A).erase B, G.part {x,y} C =
      ∑ C ∈ (G.M.erase A).erase B, G.balance A B C := by
    exact (sum_comm_cycle (s := A) (t := B) (u := (G.M.erase A).erase B)
      (f := fun x y C => G.part {x,y} C)).trans
      (sum_congr rfl fun C _ => part_sum G A B C)
  simp only [← mul_sum,sum_add_distrib] at h
  rw [pinc,raw_sum hb A,praw,pc] at h
  unfold crossPay fromPair
  have p := pair_ok ha hb ab
  have q := pair_ok hb ha ab.symm
  unfold fromPair at h
  linarith only [h,p,q]

/- Adding the local bounds. -/

lemma triple_total (G : Game n) :
    triples G.M G.balance + triples G.M G.extra ≤ 0 := by
  have r : triples G.M G.groupCost ≤ 0 := by
    refine sum_nonpos fun A ha => sum_nonpos fun B hb => sum_nonpos fun C hc => ?_
    obtain ⟨cb,hc⟩ := mem_erase.mp hc
    obtain ⟨ca,hc⟩ := mem_erase.mp hc
    obtain ⟨ba,hb⟩ := mem_erase.mp hb
    exact triple_ok ⟨ha,hb,hc,ba.symm,ca.symm,cb.symm⟩
  have tot (f : Block n → Block n → Block n → ℤ) :
      triples G.M (fun A B C => f A B C + f B C A + f C A B) = 3 * triples G.M f := by
    have r1 := triples_rot G.M f
    have r2 : triples G.M (fun A B C => f C A B) = triples G.M f :=
      (triples_rot G.M (fun A B C => f B C A)).trans r1
    unfold triples at *
    simp only [sum_add_distrib]
    linarith only [r1,r2]
  have e : triples G.M G.groupCost =
      3 * triples G.M G.balance + 3 * triples G.M G.extra := by
    rw [← tot,← tot]
    simp only [triples,groupCost,sum_add_distrib]
  rw [e] at r
  omega

lemma aggregate (G : Game n) :
    2 * (∑ A ∈ G.M, G.fixedPay A) + pairs G.M G.crossPay ≤ 0 := by
  have f := sum_le_sum (s := G.M) fun A ha => fixed_bound ha
  simp only [sum_add_distrib,← mul_sum] at f
  change 2 * (∑ A ∈ G.M, G.fixedPay A) ≤ triples G.M G.extra + 2 * pairs G.M G.fromPair at f
  have c : (∑ A ∈ G.M, ∑ B ∈ G.M.erase A,
        (G.crossPay A B + G.fromPair A B + G.fromPair B A)) ≤ triples G.M G.balance := by
    refine sum_le_sum fun A ha => sum_le_sum fun B hb => ?_
    exact cross_bound ha (mem_of_mem_erase hb) (mem_erase.mp hb).1.symm
  simp only [sum_add_distrib] at c
  change pairs G.M G.crossPay + pairs G.M G.fromPair +
      pairs G.M (fun A B => G.fromPair B A) ≤ _ at c
  rw [pairs_swap G.M G.fromPair] at c
  linarith only [f,c,G.triple_total]

lemma count_budget (G : Game n) :
    (∑ x ∈ G.W, 3*((G.l x : ℤ)-1)) +
      (∑ Q ∈ G.W.powersetCard 2, G.cost Q) ≤ 0 := by
  have a := G.aggregate
  have p := G.sum_pair_decomp G.cost
  change 2 * (∑ Q ∈ G.W.powersetCard 2, G.cost Q) =
    2 * (∑ A ∈ G.M, ∑ x ∈ A, G.cost (A.erase x)) + pairs G.M G.crossPay at p
  unfold fixedPay at a
  simp only [sum_add_distrib] at a
  rw [sum_supp G.matchM]
  linarith only [a,p]

lemma missing_sum (G : Game n) :
    ∑ Q ∈ G.W.powersetCard 2, G.missing Q =
      3 * ∑ T ∈ G.W.powersetCard 3, G.miss T := by
  have e := extensions G.W 2 G.miss
  exact e

lemma outer_budget (G : Game n) :
    (∑ x ∈ G.W, (G.l x : ℤ)) + (∑ Q ∈ G.W.powersetCard 2, (G.q Q : ℤ)) ≤
      G.W.card + 2 * ((G.W.powersetCard 2).card : ℤ) +
        ∑ T ∈ G.W.powersetCard 3, G.miss T := by
  have h := G.count_budget
  unfold cost at h
  rw [sum_sub_distrib,G.missing_sum] at h
  simp only [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul] at h
  linarith only [h]

/- Recover the edge count. A triple outside the matching support has
either one or two covered vertices. -/

def inside (G : Game n) := (G.W.powersetCard 3).filter fun F => F ∈ G.E

lemma inside_size (G : Game n) :
    (G.inside.card : ℤ) + (∑ T ∈ G.W.powersetCard 3, G.miss T) =
      (G.W.powersetCard 3).card := by
  unfold inside
  rw [card_filter,Nat.cast_sum,← sum_add_distrib]
  calc
    _ = ∑ _ ∈ G.W.powersetCard 3, (1 : ℤ) := by
      refine sum_congr rfl fun T _ => ?_
      by_cases h : T ∈ G.E <;> simp [miss,bit,h]
    _ = _ := by simp

lemma count_edges (G : Game n) : G.E.card ≤ G.inside.card +
    (∑ x ∈ G.W, G.l x) + (∑ Q ∈ G.W.powersetCard 2, G.q Q) := by
  let L := fun x : Fin n => (G.links x).image (fun T => insert x T)
  let H := fun Q : Block n => (G.ext Q).image (fun z => insert z Q)
  have sub : G.E ⊆ (G.inside ∪ G.W.biUnion L) ∪ (G.W.powersetCard 2).biUnion H := by
    intro F hF
    have c := G.uniform F hF
    have total := card_inter_add_card_sdiff F G.W
    obtain ⟨w,hw,wW⟩ := not_disjoint_iff.mp (G.meets hF)
    have pos : 0 < (F ∩ G.W).card := card_pos.mpr ⟨w,mem_inter.mpr ⟨hw,wW⟩⟩
    have su : F \ G.W ⊆ G.U := fun _ h => mem_U.mpr (mem_sdiff.mp h).2
    have eq := sdiff_union_inter F G.W
    by_cases h0 : F ⊆ G.W
    · exact mem_union_left _ (mem_union_left _
        (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨h0,c⟩,hF⟩))
    have cp : 0 < (F \ G.W).card :=
      card_pos.mpr (nonempty_iff_ne_empty.mpr (mt sdiff_eq_empty_iff_subset.mp h0))
    by_cases h1 : (F ∩ G.W).card = 1
    · obtain ⟨x,hx⟩ := card_eq_one.mp h1
      have xw : x ∈ G.W := (mem_inter.mp (show x ∈ F ∩ G.W by rw [hx]; simp)).2
      rw [hx] at eq
      have e : insert x (F \ G.W) = F := by simpa using eq
      have hl : F \ G.W ∈ G.links x := mem_links.mpr ⟨⟨su,by omega⟩,by rw [e]; exact hF⟩
      exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
        ⟨x,xw,mem_image.mpr ⟨_,hl,e⟩⟩))
    · obtain ⟨z,hz⟩ := card_eq_one.mp (show (F \ G.W).card = 1 by omega)
      have zu : z ∈ G.U := su (by rw [hz]; simp)
      rw [hz] at eq
      have e : insert z (F ∩ G.W) = F := by simpa using eq
      have hp : F ∩ G.W ∈ G.W.powersetCard 2 :=
        mem_powersetCard.mpr ⟨inter_subset_right,by omega⟩
      have he : z ∈ G.ext (F ∩ G.W) := mem_ext.mpr ⟨zu,by rw [e]; exact hF⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨_,hp,mem_image.mpr ⟨_,he,e⟩⟩)
  have lc : (G.W.biUnion L).card ≤ ∑ x ∈ G.W, G.l x :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  have hc : ((G.W.powersetCard 2).biUnion H).card ≤ ∑ Q ∈ G.W.powersetCard 2, G.q Q :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add_left lc _)) hc))

lemma binomial (w : ℕ) : (w+2).choose 3 = w.choose 3 + w + 2 * w.choose 2 := by
  rw [Nat.choose_succ_succ' (w+1) 2, Nat.choose_succ_succ' w 1,
    Nat.choose_succ_succ' w 2, Nat.choose_one_right]
  ring

lemma full (G : Game n) : G.E.card ≤ (3 * G.s + 2).choose 3 := by
  have b := G.outer_budget
  have e := G.inside_size
  have c : (G.E.card : ℤ) ≤ G.inside.card + (∑ x ∈ G.W, (G.l x : ℤ)) +
      (∑ Q ∈ G.W.powersetCard 2, (G.q Q : ℤ)) := by exact_mod_cast G.count_edges
  rw [← G.sizeW,binomial]
  have k2 := card_powersetCard 2 G.W
  have k3 := card_powersetCard 3 G.W
  omega

end Game

lemma solve (n s : ℕ) (E : Family n) (uniform : ∀ A ∈ E, A.card = 3)
    (number : HasMatchingNumber E s) (resil : IsResilient E s) :
    E.card ≤ (3*s+2).choose 3 := by
  rcases E.eq_empty_or_nonempty with h | h
  · simp [h]
  obtain ⟨A,ha⟩ := h
  obtain ⟨Q,_,cq⟩ := exists_subset_card_eq (show 2 ≤ A.card by rw [uniform _ ha]; decide)
  have all (P : Block n) (c : P.card = 2) : P ∈ (univ : Block n).powersetCard 2 :=
    mem_powersetCard.mpr ⟨subset_univ _,c⟩
  obtain ⟨P,hp,peak⟩ := exists_max_image ((univ : Block n).powersetCard 2)
    (fun P => (nbr E P).card) ⟨Q,all Q cq⟩
  have c := (mem_powersetCard.mp hp).2
  obtain ⟨M,hm,cm,hd⟩ := resil P c.le
  let G : Game n :=
    { E := E
      M := M
      P := P
      s := s
      uniform := uniform
      matchM := hm
      sizeM := cm
      limit := fun N hn => number.2 (show N.card ∈
        {m : ℕ | ∃ R, IsMatching E R ∧ R.card = m} from ⟨N,hn,rfl⟩)
      resil := resil
      pairP := c
      avoidP := supp_sep.mpr hd
      peak := fun R cr => peak _ (all R cr) }
  exact G.full

end ResilientTriples

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_08406.main := by
  exact ResilientTriples.solve
