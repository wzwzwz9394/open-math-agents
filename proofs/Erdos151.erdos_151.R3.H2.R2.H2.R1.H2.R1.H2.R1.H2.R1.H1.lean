import OMAReductions.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1
-- Credit: @ThatServerGuy

/-!
# Exclusion at order 62 by partners of pure anchors

Split the twelve neighbours of a centre into eight active anchors and
four other anchors. Count the replacements of each anchor in the free
neighbourhood. A missing replacement saves charge. Sending private charges
back to the other endpoint leaves four units, so every one of the last four
anchors has no incident edge in a triangle.

A pure anchor with a light replacement has many distinct partners. Two
such anchors share a supported partner and cannot be partners themselves.
Accounting for the omitted neighbours leaves exactly two good anchors.
Their common partners give unique replacements on the active side, forcing
too many distinct incidences on the pure side.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383252
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382371
namespace Weighted151

open Finset SimpleGraph
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n))

def Free (S : Finset (Fin n)) : Prop :=
  ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S

def Stable (S : Finset (Fin n)) : Prop :=
  (∀ x ∉ S, ¬ Free G (insert x S)) ∧
  (∀ a ∈ S, ∀ x ∉ S, ∀ y ∉ S, x ≠ y → ¬ Free G (insert x (insert y (S.erase a))))

def Active (x y : Fin n) : Prop :=
  G.Adj x y ∧ ∃ z, G.Adj x z ∧ G.Adj y z

noncomputable def weight (S : Finset (Fin n)) (x : Fin n) : ℕ :=
  2 * (S.filter (G.Adj x)).card - (S.filter (Active G x)).card

end Weighted151
namespace Weighted151
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

lemma internal_active (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (free : Free G S) {x y : Fin n} (hx : x ∈ S) (hy : y ∈ S)
    (xy : G.Adj x y) : Active G x y := by
  refine ⟨xy,?_⟩
  by_contra none
  apply free {x,y} _ (insert_subset hx (singleton_subset_iff.mpr hy))
  refine ⟨⟨?_,?_⟩,(card_pair xy.ne).ge⟩
  · change G.IsClique (({x,y} : Finset (Fin n)) : Set (Fin n))
    rw [coe_insert,coe_singleton,isClique_pair]
    exact fun _ => xy
  intro t cl sub z hz
  by_contra h
  simp only [mem_insert,mem_singleton,not_or] at h
  exact none ⟨z,cl (sub (mem_insert_self _ _)) hz (Ne.symm h.1),
    cl (sub (mem_insert_of_mem (mem_singleton_self _))) hz (Ne.symm h.2)⟩

end Weighted151

namespace Block151
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ} {E P : Finset (Fin n)}
lemma flip_count (E P : Finset (Fin n)) (r : Fin n → Fin n → Prop) [∀ x y, Decidable (r x y)] :
    ∑ y ∈ E, (P.filter fun x => r x y).card = ∑ x ∈ P, (E.filter (r x)).card := by
  simp only [card_filter]
  rw [sum_comm]

lemma flip_mem (W : Fin n → Finset (Fin n)) (ss : ∀ x ∈ P, W x ⊆ E) :
    ∑ y ∈ E, (P.filter fun x => y ∈ W x).card = ∑ x ∈ P, (W x).card := by
  rw [flip_count E P (fun x y => y ∈ W x)]
  refine sum_congr rfl ?_
  intro x hx
  have e : E.filter (fun y => y ∈ W x) = W x := by
    ext y
    exact mem_filter.trans ⟨And.right,fun h => ⟨ss x hx h,h⟩⟩
  rw [e]
end Block151

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {x y z a : Fin n}

lemma triple {T : Finset (Fin n)} {a b c : Fin n}
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    3 ≤ T.card ∧ (T.card ≤ 3 → ∀ d ∈ T, d = a ∨ d = b ∨ d = c) := by
  have size : ({a,b,c} : Finset (Fin n)).card = 3 := by
    rw [card_insert_of_notMem (by simp [ab, ac]), card_pair bc]
  have sub : ({a,b,c} : Finset (Fin n)) ⊆ T :=
    insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
  refine ⟨size.ge.trans (card_le_card sub), ?_⟩
  intro small d hd
  rw [← eq_of_subset_of_card_le sub (small.trans size.ge)] at hd
  simpa only [mem_insert, mem_singleton] using hd

/-- A maximal clique cannot consist entirely of neighbours of any vertex. -/
lemma misses {t : Finset (Fin n)} (ht : G.IsBigMaximalClique t) (v : Fin n) :
    ∃ u ∈ t, ¬ G.Adj v u := by
  by_contra! all
  have h : G.IsClique (↑(insert v t) : Set (Fin n)) := by
    rw [coe_insert]
    exact ht.1.1.insert (fun u hu _ => all u hu)
  have hv : v ∈ t := ht.1.2 h (subset_insert v t) (mem_insert_self v t)
  exact G.irrefl (all v hv)

lemma blocked {T : Finset (Fin n)} (free : Free G S)
    (sub : T ⊆ S) (bad : ¬ Free G (insert x T)) :
    ∃ t, G.IsBigMaximalClique t ∧ t ⊆ insert x T ∧ x ∈ t := by
  unfold Free at bad
  push Not at bad
  obtain ⟨t, ht, hin⟩ := bad
  refine ⟨t, ht, hin, ?_⟩
  by_contra hx
  apply free _ ht
  intro y hy
  exact sub ((mem_insert.mp (hin hy)).resolve_left (fun e => hx (e ▸ hy)))

lemma weight_lower (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x : Fin n) :
    (S.filter (G.Adj x)).card ≤ weight G S x := by
  have inc : S.filter (Active G x) ⊆ S.filter (G.Adj x) :=
    fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.1⟩
  have := card_le_card inc
  unfold weight
  omega

lemma lone_lower (ha : a ∈ S.filter (G.Adj x)) (lone : ¬Active G x a) :
    (S.filter (G.Adj x)).card + 1 ≤ weight G S x := by
  have inc : S.filter (Active G x) ⊂ S.filter (G.Adj x) := by
    refine ⟨fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.1⟩, ?_⟩
    exact fun back => lone (mem_filter.mp (back ha)).2
  have := card_lt_card inc
  unfold weight
  omega

lemma neighbor (free : Free G S) (bad : ¬ Free G (insert x S)) :
    (S.filter (G.Adj x)).Nonempty := by
  obtain ⟨t,ht,sub,hx⟩ := blocked free (Subset.refl _) bad
  have h := ht.2
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (t.erase x).card by
    rw [card_erase_of_mem hx]; omega)
  obtain ⟨ne, mem⟩ := mem_erase.mp ha
  exact ⟨a, mem_filter.mpr ⟨(mem_insert.mp (sub mem)).resolve_left ne, ht.1.1 hx mem ne.symm⟩⟩

/-- When removing a neighbour fails, a blocker contains a different neighbour
missing the removed one. If its spoke is active there is a second such
remaining neighbour, joined to the first. -/
lemma failed (free : Free G S) (ha : a ∈ S.filter (G.Adj x))
    (bad : ¬ Free G (insert x (S.erase a))) :
    ∃ c ∈ S.filter (G.Adj x), c ≠ a ∧ ¬G.Adj a c ∧
      (Active G x c → ∃ b ∈ S.filter (G.Adj x), b ≠ a ∧ G.Adj c b) := by
  obtain ⟨t,ht,sub,hx⟩ := blocked free (erase_subset _ _) bad
  have kept {u} (hu : u ∈ t) (ne : x ≠ u) :
      u ∈ S.filter (G.Adj x) ∧ u ≠ a := by
    obtain ⟨h, m⟩ := mem_erase.mp ((mem_insert.mp (sub hu)).resolve_left ne.symm)
    exact ⟨mem_filter.mpr ⟨m, ht.1.1 hx hu ne⟩, h⟩
  obtain ⟨c,hc,miss⟩ := misses ht a
  have xc : x ≠ c := fun e => miss (e ▸ (mem_filter.mp ha).2.symm)
  refine ⟨c,(kept hc xc).1,(kept hc xc).2,miss,?_⟩
  rintro ⟨_,z,xz,cz⟩
  obtain ⟨b,hb,mb⟩ := misses ht z
  have xb : x ≠ b := fun e => mb (e ▸ xz.symm)
  have cb : c ≠ b := fun e => mb (e ▸ cz.symm)
  exact ⟨b,(kept hb xb).1,(kept hb xb).2,ht.1.1 hc hb cb⟩

lemma replace (free : Free G S) (bad : ¬ Free G (insert x S))
    (light : weight G S x < 4) :
    ∃ a ∈ S, Free G (insert x (S.erase a)) := by
  by_contra! none
  let N := S.filter (G.Adj x)
  have step (a : Fin n) (ha : a ∈ N) := failed free ha (none a (mem_filter.mp ha).1)
  obtain ⟨a,ha⟩ := neighbor free bad
  obtain ⟨c,hc,ca,miss,extend⟩ := step a ha
  have bound : N.card ≤ 3 := (weight_lower G S x).trans (by omega)
  by_cases big : 3 ≤ N.card
  · have all (u : Fin n) (hu : u ∈ N) : Active G x u := by
      by_contra h
      have : N.card + 1 ≤ weight G S x := lone_lower hu h
      omega
    obtain ⟨b,hb,ba,cb⟩ := extend (all c hc)
    have cover := (triple ha hb hc ba.symm ca.symm cb.ne.symm).2 bound
    obtain ⟨d,hd,db,_,extend'⟩ := step b hb
    obtain ⟨e,he,eb,de⟩ := extend' (all d hd)
    rcases cover d hd with rfl|rfl|rfl <;> rcases cover e he with rfl|rfl|rfl
      <;> first | exact db rfl | exact eb rfl | exact G.irrefl de | exact miss de | exact miss de.symm
  · have only_lone {u v : Fin n} (hu : u ∈ N) (hv : v ∈ N) (vu : v ≠ u)
        (ext : Active G x v → ∃ b ∈ N, b ≠ u ∧ G.Adj v b) : ¬ Active G x v := by
      intro h
      obtain ⟨b,hb,bu,vb⟩ := ext h
      exact big (triple hu hv hb vu.symm bu.symm vb.ne).1
    have lone := only_lone ha hc ca extend
    obtain ⟨d,hd,dc,_,extend'⟩ := step c hc
    have lone' := only_lone hc hd dc extend'
    have eq : ({c,d} : Finset (Fin n)) = N := by
      apply eq_of_subset_of_card_le
      · exact insert_subset hc (singleton_subset_iff.mpr hd)
      · rw [card_pair dc.symm]; omega
    have empty : S.filter (Active G x) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro u hu
      obtain ⟨us,hu⟩ := mem_filter.mp hu
      have h : u ∈ N := mem_filter.mpr ⟨us,hu.1⟩
      rw [← eq, mem_insert, mem_singleton] at h
      rcases h with h | h
      · exact lone (h ▸ hu)
      · exact lone' (h ▸ hu)
    change 2 * N.card - (S.filter (Active G x)).card < 4 at light
    rw [← eq, card_pair dc.symm, empty] at light
    simp at light

noncomputable def Q (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (a : Fin n) :
    Finset (Fin n) := Sᶜ.filter fun x => Free G (insert x (S.erase a))

lemma old_block (free : Free G S) (stable : Stable G S) (ha : a ∈ S)
    (hx : x ∈ Q G S a) :
    a ∈ S.filter (G.Adj x) ∧
      ∀ z, G.Adj x z → G.Adj a z →
        ∃ b ∈ S.filter (G.Adj x), b ≠ a ∧ G.Adj a b ∧ ¬ G.Adj z b := by
  obtain ⟨out, rep⟩ := mem_filter.mp hx
  have xout := mem_compl.mp out
  obtain ⟨t,ht,sub,xt⟩ := blocked free (Subset.refl _) (stable.1 x xout)
  have at' : a ∈ t := by
    by_contra absent
    apply rep t ht
    intro u hu
    rcases mem_insert.mp (sub hu) with h | h
    · exact mem_insert.mpr (.inl h)
    · exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => absent (e ▸ hu),h⟩)
  refine ⟨mem_filter.mpr ⟨ha,ht.1.1 xt at' (fun e => xout (e.symm ▸ ha))⟩, ?_⟩
  intro z xz az
  obtain ⟨b,bt,miss⟩ := misses ht z
  have xb : x ≠ b := fun h => miss (h ▸ xz.symm)
  have ab : a ≠ b := fun h => miss (h ▸ az.symm)
  exact ⟨b, mem_filter.mpr ⟨(mem_insert.mp (sub bt)).resolve_left xb.symm,
    ht.1.1 xt bt xb⟩, ab.symm, ht.1.1 at' bt ab, miss⟩

lemma two_weight (free : Free G S) (stable : Stable G S) (ha : a ∈ S)
    (hx : x ∈ Q G S a) : 2 ≤ weight G S x := by
  obtain ⟨ma, more⟩ := old_block free stable ha hx
  by_cases act : Active G x a
  · obtain ⟨_, z, xz, az⟩ := act
    obtain ⟨b,mb,ba,_⟩ := more z xz az
    have sub : ({a,b} : Finset (Fin n)) ⊆ S.filter (G.Adj x) :=
      insert_subset ma (singleton_subset_iff.mpr mb)
    exact (card_pair ba.symm).ge.trans ((card_le_card sub).trans (weight_lower G S x))
  · exact le_trans (Nat.succ_le_succ (card_pos.mpr ⟨_,ma⟩)) (lone_lower ma act)

/-- A pair at a common pivot forces a clique not using the pivot.
Every common neighbour of the pair misses a remaining vertex of this clique. -/
lemma joined (stable : Stable G S) (ha : a ∈ S)
    (hx : x ∈ Q G S a) (hy : y ∈ Q G S a) (xy : x ≠ y) :
    G.Adj x y ∧ ∀ z, G.Adj x z → G.Adj y z →
      ∃ c ∈ S.filter (G.Adj x), c ≠ a ∧ G.Adj y c ∧ ¬G.Adj z c := by
  obtain ⟨xo, fx⟩ := mem_filter.mp hx
  obtain ⟨yo, fy⟩ := mem_filter.mp hy
  have none := stable.2 a ha x (mem_compl.mp xo) y (mem_compl.mp yo) xy
  obtain ⟨t,ht,sub,xt⟩ := blocked fy (Subset.refl _) none
  have yt : y ∈ t := by
    by_contra absent
    apply fx t ht
    intro u hu
    rcases mem_insert.mp (sub hu) with h | h
    · exact mem_insert.mpr (.inl h)
    · exact mem_insert_of_mem ((mem_insert.mp h).resolve_left (fun e => absent (e ▸ hu)))
  refine ⟨ht.1.1 xt yt xy,?_⟩
  intro z xz yz
  obtain ⟨c,ct,miss⟩ := misses ht z
  have xc : x ≠ c := fun h => miss (h ▸ xz.symm)
  have yc : y ≠ c := fun h => miss (h ▸ yz.symm)
  obtain ⟨ca,cs⟩ := mem_erase.mp
    ((mem_insert.mp ((mem_insert.mp (sub ct)).resolve_left xc.symm)).resolve_left yc.symm)
  exact ⟨c,mem_filter.mpr ⟨cs,ht.1.1 xt ct xc⟩,ca,ht.1.1 yt ct yc,miss⟩

/-- When a second replacement exists, the first has at least three neighbours.
If its weight is below four, no third replacement can occur. -/
lemma shared (free : Free G S) (stable : Stable G S) (ha : a ∈ S)
    (hx : x ∈ Q G S a) (hy : y ∈ Q G S a) (xy : x ≠ y) :
    3 ≤ weight G S x ∧
       (weight G S x < 4 → Q G S a ⊆ ({x,y} : Finset (Fin n))) := by
  obtain ⟨ma, old⟩ := old_block free stable ha hx
  have xa := (mem_filter.mp ma).2
  have ya := (mem_filter.mp (old_block free stable ha hy).1).2
  obtain ⟨edge, new⟩ := joined stable ha hx hy xy
  obtain ⟨b,mb,ba,ab,yb⟩ := old y edge ya.symm
  obtain ⟨c,mc,ca,yc,ac⟩ := new a xa ya
  have bc : b ≠ c := fun e => ac (e ▸ ab)
  obtain ⟨lo, unique⟩ := triple ma mb mc ba.symm ca.symm bc
  have lower := weight_lower G S x
  refine ⟨lo.trans lower,?_⟩
  intro light z hz
  have cover := unique (by omega)
  by_contra out
  rw [mem_insert, mem_singleton] at out
  push Not at out
  obtain ⟨xz, new'⟩ := joined stable ha hx hz out.1.symm
  have yz := (joined stable ha hy hz out.2.symm).1
  have za := (mem_filter.mp (old_block free stable ha hz).1).2
  obtain ⟨d,md,da,yd,zd⟩ := new z xz yz
  obtain ⟨e,me,ea,ze,ae⟩ := new' a xa za
  have dc : d = c := ((cover d md).resolve_left da).resolve_left (fun h => yb (h ▸ yd))
  have ec : e = c := ((cover e me).resolve_left ea).resolve_left (fun h => ae (h.symm ▸ ab))
  exact zd ((ec.trans dc.symm) ▸ ze)

lemma pivot_cost (free : Free G S) (stable : Stable G S) (ha : a ∈ S) :
    ∑ x ∈ Q G S a, (4 - weight G S x) ≤ 2 := by
  by_cases light : ∃ x ∈ Q G S a, weight G S x < 4
  · obtain ⟨x,hx,low⟩ := light
    by_cases second : ∃ y ∈ Q G S a, x ≠ y
    · obtain ⟨y,hy,xy⟩ := second
      obtain ⟨high, sub⟩ := shared free stable ha hx hy xy
      have high' := (shared free stable ha hy hx xy.symm).1
      have eq : Q G S a = {x,y} :=
        Subset.antisymm (sub low) (insert_subset hx (singleton_subset_iff.mpr hy))
      rw [eq, sum_pair xy]
      omega
    · push Not at second
      have eq : Q G S a = {x} := by
        ext y
        rw [mem_singleton]
        exact ⟨fun hy => (second y hy).symm, fun h => h.symm ▸ hx⟩
      have lo := two_weight free stable ha hx
      rw [eq, sum_singleton]
      omega
  · push Not at light
    rw [sum_eq_zero (fun x hx => Nat.sub_eq_zero_of_le (light x hx))]
    exact Nat.zero_le _

lemma old_block_add (free : Free G S) (stable : ∀ x ∉ S, ¬ Free G (insert x S)) (ha : a ∈ S)
    (hx : x ∈ Q G S a) :
    a ∈ S.filter (G.Adj x) ∧
      ∀ z, G.Adj x z → G.Adj a z →
        ∃ b ∈ S.filter (G.Adj x), b ≠ a ∧ G.Adj a b ∧ ¬ G.Adj z b := by
  obtain ⟨out, rep⟩ := mem_filter.mp hx
  have xout := mem_compl.mp out
  obtain ⟨t,ht,sub,xt⟩ := blocked free (Subset.refl _) (stable x xout)
  have at' : a ∈ t := by
    by_contra absent
    apply rep t ht
    intro u hu
    rcases mem_insert.mp (sub hu) with h | h
    · exact mem_insert.mpr (.inl h)
    · exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => absent (e ▸ hu),h⟩)
  refine ⟨mem_filter.mpr ⟨ha,ht.1.1 xt at' (fun e => xout (e.symm ▸ ha))⟩, ?_⟩
  intro z xz az
  obtain ⟨b,bt,miss⟩ := misses ht z
  have xb : x ≠ b := fun h => miss (h ▸ xz.symm)
  have ab : a ≠ b := fun h => miss (h ▸ az.symm)
  exact ⟨b, mem_filter.mpr ⟨(mem_insert.mp (sub bt)).resolve_left xb.symm,
    ht.1.1 xt bt xb⟩, ab.symm, ht.1.1 at' bt ab, miss⟩

lemma two_weight_add (free : Free G S) (stable : ∀ x ∉ S, ¬ Free G (insert x S)) (ha : a ∈ S)
    (hx : x ∈ Q G S a) : 2 ≤ weight G S x := by
  obtain ⟨ma, more⟩ := old_block_add free stable ha hx
  by_cases act : Active G x a
  · obtain ⟨_, z, xz, az⟩ := act
    obtain ⟨b,mb,ba,_⟩ := more z xz az
    have sub : ({a,b} : Finset (Fin n)) ⊆ S.filter (G.Adj x) :=
      insert_subset ma (singleton_subset_iff.mpr mb)
    exact (card_pair ba.symm).ge.trans ((card_le_card sub).trans (weight_lower G S x))
  · exact le_trans (Nat.succ_le_succ (card_pos.mpr ⟨_,ma⟩)) (lone_lower ma act)


end Weighted151.P65

namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical
lemma stableCap65 {n b : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (cap : ∀ T : Finset (Fin n), Free G T → T.card ≤ b) (full : S.card = b) :
    Stable G S := by
  constructor
  · intro x hx fr
    have bound := cap _ fr
    rw [card_insert_of_notMem hx,full] at bound
    omega
  · intro a ha x hx y hy ne fr
    have bound := cap _ fr
    have no_y : y ∉ S.erase a := fun h => hy (mem_of_mem_erase h)
    have no_x : x ∉ insert y (S.erase a) := by
      intro h
      exact hx (mem_of_mem_erase ((mem_insert.mp h).resolve_left ne))
    rw [card_insert_of_notMem no_x, card_insert_of_notMem no_y,
      card_erase_of_mem ha,full] at bound
    omega

lemma starCap65 {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    Free G (univ.filter (G.Adj v)) := by
  intro t ht sub
  have all (x : Fin n) (hx : x ∈ t) := (mem_filter.mp (sub hx)).2
  have cl : G.IsClique (↑(insert v t) : Set (Fin n)) := by
    rw [coe_insert]
    exact ht.1.1.insert (fun x hx _ => all x hx)
  have hv : v ∈ t := ht.1.2 cl (subset_insert v t) (mem_insert_self v t)
  exact G.irrefl (all _ hv)

/-- A unique active contact with a neighbourhood implies room for another vertex. -/
lemma private_deficit {n : ℕ} (G : SimpleGraph (Fin n))
    (cap : ∀ T, Free G T → T.card ≤ 12)
    (v a y : Fin n) (vy : ¬ G.Adj v y)
    (act : Active G v a)
    (one : ∀ b, G.Adj v b → G.Adj y b → b = a) :
    (univ.filter (G.Adj y)).card < 12 := by
  let N := univ.filter (G.Adj y)
  have nv : v ∉ N := fun h => vy (mem_filter.mp h).2.symm
  have fr : Free G (insert v N) := by
    intro t ht sub
    have vt : v ∈ t := by
      by_contra h
      exact starCap65 G y t ht fun x hx => (mem_insert.mp (sub hx)).resolve_left
        (fun e => h (e ▸ hx))
    have incl : ∀ x ∈ t, x = v ∨ x = a := by
      intro x hx
      rcases mem_insert.mp (sub hx) with e|h
      · exact .inl e
      refine .inr (one x (ht.1.1 vt hx ?_) (mem_filter.mp h).2)
      exact fun e => nv (e.symm ▸ h)
    obtain ⟨_,z,vz,az⟩ := act
    have cl : G.IsClique (↑(insert z t) : Set (Fin n)) := by
      rw [coe_insert]
      refine ht.1.1.insert fun x hx _ => ?_
      rcases incl x hx with e|e
      · exact e.symm ▸ vz.symm
      · exact e.symm ▸ az.symm
    have zt : z ∈ t := ht.1.2 cl (subset_insert z t) (mem_insert_self z t)
    exact (incl z zt).elim vz.ne.symm az.ne.symm
  have ub := cap _ fr
  rw [card_insert_of_notMem nv] at ub
  exact ub
end Weighted151.P65

/- Private charges across two incident stars. -/
namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical
noncomputable def charge {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (a : Fin n) : ℕ :=
  if ∃ y ∉ S, G.Adj y a ∧ ¬ Active G y a ∧ ∀ b ∈ S, G.Adj y b → b = a then 1 else 0
end Weighted151.P65

/- Equality in the weighted pivot count forces a private lone mate at every pivot. -/

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {x y a : Fin n}

lemma exact_shared (free : Free G S) (stable : Stable G S) (ha : a ∈ S)
    (hx : x ∈ Q G S a) (low : weight G S x < 4)
    (hy : y ∈ Q G S a) (xy : x ≠ y) :
    ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b := by
  obtain ⟨ma, old⟩ := old_block free stable ha hx
  have xa := (mem_filter.mp ma).2
  have ya := (mem_filter.mp (old_block free stable ha hy).1).2
  obtain ⟨edge, new⟩ := joined stable ha hx hy xy
  obtain ⟨b,mb,ba,ab,_⟩ := old y edge ya.symm
  obtain ⟨c,mc,ca,_,ac⟩ := new a xa ya
  have bc : b ≠ c := fun e => ac (e ▸ ab)
  obtain ⟨lo, cover⟩ := triple ma mb mc ba.symm ca.symm bc
  have all := cover ((weight_lower G S x).trans (by omega))
  refine ⟨b, (mem_filter.mp mb).1, ba.symm,
    mem_filter.mpr ⟨(mem_filter.mp hx).1, ?_⟩⟩
  by_contra bad
  obtain ⟨d,md,db,miss,more⟩ := failed free mb bad
  have dc : d = c := ((all d md).resolve_left
    (fun h => miss (h.symm ▸ ab.symm))).resolve_left db
  have active : Active G x d := by
    by_contra lone
    have := lone_lower md lone
    omega
  obtain ⟨e,me,eb,de⟩ := more active
  have ea : e = a := (all e me).resolve_right (fun h =>
    de.ne (dc.trans (h.resolve_left eb).symm))
  subst d
  subst e
  exact ac de.symm

end Weighted151.P65

/- Partners for pure anchors in an equality star. -/
namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ}
def Private (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (s u : Fin n) : Prop :=
  u ∉ S ∧ G.Adj u s ∧ ¬ Active G u s ∧ ∀ b ∈ S, G.Adj u b → b = s
def Pure (G : SimpleGraph (Fin n)) (s : Fin n) : Prop := ∀ b, ¬ Active G s b
def Row (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (s t x : Fin n) : Prop :=
  x ∉ S ∧ G.Adj x s ∧ G.Adj x t ∧
    ∀ b ∈ S, b ≠ s → b ≠ t → G.Adj x b → G.Adj t b
def Partner (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (s t : Fin n) : Prop :=
  t ∈ S ∧ s ≠ t ∧ ∃ x, Row G S s t x
noncomputable def partners (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (s : Fin n) :=
  S.filter (Partner G S s)
end Weighted151.P65

/- Count charges at their private mates and bound the number of centres per mate. -/

namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical

/-- All centres using the same mate at one anchor can replace that anchor
simultaneously in the neighbourhood of the mate. -/
lemma same_centres {n : ℕ} {G : SimpleGraph (Fin n)}
    (cap : ∀ T, Free G T → T.card ≤ 12)
    {v y : Fin n} (yv : G.Adj y v) (C : Finset (Fin n))
    (centres : ∀ x ∈ C, Active G x v ∧ ¬ G.Adj x y ∧
      ∀ b, G.Adj x b → G.Adj y b → b = v) :
    C.card ≤ 2 * (12 - (univ.filter (G.Adj y)).card) := by
  by_cases empty : C = ∅
  · simp [empty]
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr empty
  obtain ⟨act,miss,only⟩ := centres x hx
  have low := private_deficit G cap x v y miss act only
  let N := univ.filter (G.Adj y)
  have vin : v ∈ N := mem_filter.mpr ⟨mem_univ _,yv⟩
  have apart (u : Fin n) (hu : u ∈ C) : u ∉ N :=
    fun h => (centres u hu).2.1 (mem_filter.mp h).2.symm
  have sep : Disjoint C (N.erase v) :=
    disjoint_left.mpr (fun u hu h => apart u hu (mem_of_mem_erase h))
  have free : Free G (C ∪ N.erase v) := by
    intro t ht incl
    by_cases inside : t ⊆ N
    · exact starCap65 G y t ht inside
    obtain ⟨u,ut,un⟩ := not_subset.mp inside
    have uc := (mem_union.mp (incl ut)).resolve_right (fun h => un (mem_of_mem_erase h))
    apply starCap65 G v t ht
    intro b hb
    rcases mem_union.mp (incl hb) with h|h
    · exact mem_filter.mpr ⟨mem_univ _,(centres b h).1.1.symm⟩
    obtain ⟨bv,bn⟩ := mem_erase.mp h
    have ub : u ≠ b := fun e => un (e.symm ▸ bn)
    exact (bv ((centres u uc).2.2 b (ht.1.1 ut hb ub) (mem_filter.mp bn).2)).elim
  have size := cap _ free
  rw [card_union_of_disjoint sep,card_erase_of_mem vin] at size
  change N.card < 12 at low
  change C.card ≤ 2 * (12 - N.card)
  omega

end Weighted151.P65

/- Forced lone edges between the mates of a pure anchor and a partner. -/

namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical

lemma priv_Q {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (free : Free G S) (s u : Fin n) (priv : Private G S s u) : u ∈ Q G S s := by
  refine mem_filter.mpr ⟨mem_compl.mpr priv.1,?_⟩
  by_contra bad
  obtain ⟨T,ht,sub,ut⟩ := blocked free (erase_subset _ _) bad
  obtain ⟨b,bt,bu⟩ := exists_mem_ne ht.2 u
  obtain ⟨bs,hb⟩ := mem_erase.mp ((mem_insert.mp (sub bt)).resolve_left bu)
  exact bs (priv.2.2.2 b hb (ht.1.1 ut bt bu.symm))

end Weighted151.P65

/- Partner rows away from the star centre, including rows of weight five
with two lone contacts and at most one residual active contact. -/
namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ}

def Row62 (G : SimpleGraph (Fin n)) (v : Fin n) (S : Finset (Fin n)) (s t x : Fin n) : Prop :=
  x ≠ v ∧ x ∉ S ∧ x ∉ Q G S s ∧ G.Adj x s ∧ G.Adj x t ∧
    ((¬ Active G x t ∧ (∃ A : Finset (Fin n), A.card ≤ 1 ∧
      ∀ b ∈ S, b ≠ s → b ≠ t → G.Adj x b → b ∈ A ∧ Active G x b)) ∨
      (∀ b ∈ S, b ≠ s → b ≠ t → G.Adj x b → G.Adj t b))

def Partner62 (G : SimpleGraph (Fin n)) (v : Fin n) (S : Finset (Fin n)) (s t : Fin n) : Prop :=
  t ∈ S ∧ s ≠ t ∧ ∃ x, Row62 G v S s t x

noncomputable def partners62 (G : SimpleGraph (Fin n)) (v : Fin n) (S : Finset (Fin n)) (s : Fin n) :=
  S.filter (Partner62 G v S s)

noncomputable def skipped62 (G : SimpleGraph (Fin n)) (v : Fin n) (S : Finset (Fin n)) (s : Fin n) :=
  univ.filter fun x => G.Adj s x ∧ x ∉ S ∧ x ≠ v ∧ 5 ≤ weight G S x ∧
    ¬ (weight G S x = 5 ∧ ∃ b ∈ S, b ≠ s ∧ G.Adj x b ∧ ¬ Active G x b)

end Weighted151.P65

/- Sharpen the pivot budget by retaining empty and low-cost columns.
The estimate works even when S minus P contains non-pure vertices. -/

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

/-- A good anchor has at least one replacement of weight at most three. -/
def Good (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (a : Fin n) : Prop :=
  ∃ x ∈ Q G S a, weight G S x ≤ 3

/-- An active light replacement that has a contact missing its anchor has
weight three and can replace a second anchor. -/
private lemma second62 {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {x a c : Fin n} (free : Free G S) (stable : Stable G S) (ha : a ∈ S)
    (hx : x ∈ Q G S a) (low : weight G S x ≤ 3) (act : Active G x a)
    (hc : c ∈ S) (ca : c ≠ a) (xc : G.Adj x c) (ac : ¬ G.Adj a c) :
    3 ≤ weight G S x ∧ ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b := by
  obtain ⟨ma,old⟩ := old_block free stable ha hx
  obtain ⟨_,z,xz,az⟩ := act
  obtain ⟨b,mb,ba,ab,_⟩ := old z xz az
  have mc : c ∈ S.filter (G.Adj x) := mem_filter.mpr ⟨hc,xc⟩
  have bc : b ≠ c := fun e => ac (e ▸ ab)
  obtain ⟨lo,cover⟩ := triple ma mb mc ba.symm ca.symm bc
  have all := cover ((weight_lower G S x).trans low)
  refine ⟨lo.trans (weight_lower G S x),b,(mem_filter.mp mb).1,ba.symm,
    mem_filter.mpr ⟨(mem_filter.mp hx).1,?_⟩⟩
  by_contra bad
  obtain ⟨d,md,db,miss,more⟩ := failed free mb bad
  have dc : d = c := ((all d md).resolve_left
    (fun h => miss (h.symm ▸ ab.symm))).resolve_left db
  have active : Active G x d := by
    by_contra lone
    have := lone_lower md lone
    omega
  obtain ⟨e,me,eb,de⟩ := more active
  have ea : e = a := (all e me).resolve_right (fun h =>
    de.ne (dc.trans (h.resolve_left eb).symm))
  subst d
  subst e
  exact ac de.symm

/-- Count missed contributions at all anchors, separating the extra
allowance on S minus P. At equality every singleton replacement in P
is light and harmless. -/
lemma save62 (G : SimpleGraph (Fin n)) (S P : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (sub : P ⊆ S) :
    let L := S \ P
    let D := (∑ x ∈ Sᶜ, (4 - weight G S x)) + P.card +
      2 * (L.filter fun a => ¬ Good G S a).card +
      (L.filter fun a => Good G S a ∧ ¬ ∃ u, Private G S a u).card +
      (P.filter fun a => Q G S a = ∅).card
    let B := 2 * S.card + ∑ a ∈ P, charge G S a
    D ≤ B ∧ (B ≤ D → ∀ a ∈ P, ∀ x, Q G S a = {x} →
      weight G S x ≤ 3 ∧
      (¬ Active G x a ∨ ∀ b ∈ S, b ≠ a → G.Adj x b → G.Adj a b)) := by
  intro L D B
  let cost := fun (x a : Fin n) =>
    if ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b then 4 - weight G S x else 2 * (4 - weight G S x)
  let f := fun (x a : Fin n) =>
    if Free G (insert x (S.erase a)) then cost x a else 0
  have row (x : Fin n) (hx : x ∈ Sᶜ) :
      2 * (4 - weight G S x) ≤ ∑ a ∈ S, f x a := by
    by_cases low : weight G S x < 4
    · obtain ⟨a,ha,rep⟩ := replace free (stable.1 x (mem_compl.mp hx)) low
      by_cases more : ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b
      · obtain ⟨b,hb,ab,xb⟩ := more
        have pair : ({a,b} : Finset (Fin n)) ⊆ S :=
          insert_subset ha (singleton_subset_iff.mpr hb)
        apply le_trans _ (sum_le_sum_of_subset pair (f := f x))
        rw [sum_pair ab]
        have lo (u : Fin n) : 4 - weight G S x ≤ cost x u := by
          unfold cost
          split <;> omega
        simp only [f, if_pos rep, if_pos (mem_filter.mp xb).2]
        rw [two_mul]
        exact Nat.add_le_add (lo a) (lo b)
      · have le := single_le_sum (f := f x) (fun _ _ => Nat.zero_le _) ha
        simpa only [f, if_pos rep, cost, if_neg more] using le
    · rw [Nat.sub_eq_zero_of_le (le_of_not_gt low),mul_zero]
      exact Nat.zero_le _
  have col (a : Fin n) (ha : a ∈ S) :
      (∑ x ∈ Q G S a, cost x a) ≤ 2 + 2 * charge G S a := by
    by_cases special : ∃ x ∈ Q G S a, weight G S x < 4 ∧ ¬ ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b
    · obtain ⟨x,hx,low,only⟩ := special
      have singleton : Q G S a = {x} := by
        ext y
        rw [mem_singleton]
        refine ⟨?_,fun h => h.symm ▸ hx⟩
        intro hy
        by_contra yx
        exact only (exact_shared free stable ha hx low hy (Ne.symm yx))
      rw [singleton, sum_singleton]
      simp only [cost, if_neg only]
      have lower := two_weight free stable ha hx
      by_cases small : weight G S x ≤ 2
      · obtain ⟨ma,old⟩ := old_block free stable ha hx
        have bound := weight_lower G S x
        have lone : ¬ Active G x a := by
          rintro ⟨_,z,xz,az⟩
          obtain ⟨b,mb,ba,ab,_⟩ := old z xz az
          apply only
          refine ⟨b,(mem_filter.mp mb).1,ba.symm,mem_filter.mpr ⟨(mem_filter.mp hx).1,?_⟩⟩
          by_contra bad
          obtain ⟨c,mc,cb,miss,_⟩ := failed free mb bad
          have ca : c ≠ a := fun h => miss (h.symm ▸ ab.symm)
          have := (triple ma mb mc ba.symm ca.symm cb.symm).1
          omega
        have one : charge G S a = 1 := by
          unfold charge
          apply if_pos
          refine ⟨x,mem_compl.mp (mem_filter.mp hx).1,(mem_filter.mp ma).2,lone,?_⟩
          have := lone_lower ma lone
          have few : (S.filter (G.Adj x)).card ≤ 1 := by omega
          exact fun b hb xb => card_le_one.mp few b (mem_filter.mpr ⟨hb, xb⟩) a ma
        omega
      · omega
    · apply le_trans _ ((pivot_cost free stable ha).trans (Nat.le_add_right _ _))
      apply sum_le_sum
      intro x hx
      by_cases low : weight G S x < 4
      · have more : ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b := by
          by_contra none
          exact special ⟨x,hx,low,none⟩
        simp only [cost, if_pos more, le_refl]
      · simp [cost, Nat.sub_eq_zero_of_le (le_of_not_gt low)]
  let pay := fun a => ∑ x ∈ Q G S a, cost x a
  have lower : 2 * (∑ x ∈ Sᶜ, (4 - weight G S x)) ≤ ∑ a ∈ S, pay a := by
    rw [mul_sum]
    simpa only [pay, Q, sum_filter, f] using (sum_le_sum row).trans_eq sum_comm
  have onP (a : Fin n) (ha : a ∈ P) :
      pay a + (if Q G S a = ∅ then 2 else 0) ≤ 2 + 2 * charge G S a := by
    split
    next empty => simp [pay, empty]
    next => simpa only [add_zero] using col a (sub ha)
  have onL (a : Fin n) (ha : a ∈ L) :
      pay a + (if ¬ Good G S a then 4 else 0) +
        (if Good G S a ∧ ¬ ∃ u, Private G S a u then 2 else 0) ≤ 4 := by
    by_cases good : Good G S a
    · have upper : pay a ≤ 2 + 2 * charge G S a := col a (mem_sdiff.mp ha).1
      by_cases mate : ∃ u, Private G S a u
      · have one : charge G S a = 1 := if_pos (show ∃ y ∉ S, G.Adj y a ∧ ¬ Active G y a ∧
            ∀ b ∈ S, G.Adj y b → b = a from mate)
        simp only [good, mate, not_true_eq_false, and_false, if_false]
        omega
      · have zero : charge G S a = 0 := by
          apply if_neg
          exact fun ⟨u,h⟩ => mate ⟨u,h⟩
        simp only [good, mate, not_true_eq_false, not_false_eq_true, and_self, if_true, if_false]
        omega
    · have zero : pay a = 0 := by
        apply sum_eq_zero
        intro x hx
        have high : 4 ≤ weight G S x := by
          by_contra h
          exact good ⟨x,hx,by omega⟩
        simp [cost,Nat.sub_eq_zero_of_le high]
      simp [good,zero]
  have lsum := sum_le_sum onL
  have psum := sum_le_sum onP
  simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, ← mul_sum] at lsum psum
  have split : (∑ a ∈ L, pay a) + (∑ a ∈ P, pay a) = ∑ a ∈ S, pay a := sum_sdiff sub
  have cards : L.card + P.card = S.card := card_sdiff_add_card_eq_card sub
  constructor
  · unfold D B
    omega
  intro eq a ha x single
  have enough : 2 ≤ pay a := by
    by_contra low
    have strict : pay a + (if Q G S a = ∅ then 2 else 0) < 2 + 2 * charge G S a := by
      rw [if_neg (by simp [single])]
      omega
    have total := sum_lt_sum onP ⟨a,ha,strict⟩
    simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, ← mul_sum] at total
    unfold D B at eq
    omega
  unfold pay at enough
  rw [single, sum_singleton] at enough
  have low : weight G S x ≤ 3 := by
    unfold cost at enough
    split at enough <;> omega
  refine ⟨low,?_⟩
  by_cases act : Active G x a
  swap
  · exact Or.inl act
  right
  intro b hb ba xb
  by_contra ab
  have hx : x ∈ Q G S a := by simp [single]
  obtain ⟨high,more⟩ := second62 free stable (sub ha) hx low act hb ba xb ab
  simp only [cost, if_pos more] at enough
  omega

end Weighted151.P65

/- Counting partners for a pure anchor with any replacement. Rows with
two lone contacts are retained up to weight five. -/
namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {S T : Finset (Fin n)}
    {s t u v x y : Fin n}

private lemma separates62 (pure : Pure G s) (xs : G.Adj x s) (ys : G.Adj y s) :
    ¬ G.Adj x y := fun xy => pure x ⟨xs.symm, y, ys.symm, xy⟩

/-- Two lone contacts consume four units of weight. At most one more
contact survives, and that one must be active. -/
private lemma residual62 (ms : s ∈ S.filter (G.Adj x)) (mt : t ∈ S.filter (G.Adj x))
    (st : s ≠ t) (ls : ¬ Active G x s) (lt : ¬ Active G x t) (low : weight G S x ≤ 5) :
    ∃ A : Finset (Fin n), A.card ≤ 1 ∧
      ∀ b ∈ S, b ≠ s → b ≠ t → G.Adj x b → b ∈ A ∧ Active G x b := by
  let C := S.filter (G.Adj x)
  let A := S.filter (Active G x)
  have sub : ({s,t} : Finset (Fin n)) ⊆ C :=
    insert_subset ms (singleton_subset_iff.mpr mt)
  have incl : A ⊆ C \ {s,t} := by
    intro z hz
    obtain ⟨h,az⟩ := mem_filter.mp hz
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨h,az.1⟩,?_⟩
    rw [mem_insert,mem_singleton]
    exact fun h => h.elim (fun e => ls (e ▸ az)) (fun e => lt (e ▸ az))
  have hi := card_le_card incl
  have count := card_sdiff_add_card_eq_card sub
  rw [card_pair st] at count
  change 2*C.card - A.card ≤ 5 at low
  refine ⟨A,by omega,?_⟩
  intro b hb bs bt xb
  have left : b ∈ C \ {s,t} := mem_sdiff.mpr ⟨mem_filter.mpr ⟨hb,xb⟩, by simp [bs,bt]⟩
  have pos := card_pos.mpr ⟨_,left⟩
  have eq : A = C \ {s,t} := eq_of_subset_of_card_le incl (by omega)
  have mem : b ∈ A := eq.symm ▸ left
  exact ⟨mem,(mem_filter.mp mem).2⟩

private lemma find_partner62 (free : Free G S) (stable : Stable G S)
    (hs : s ∈ S) (pure : Pure G s) (mate : u ∈ Q G S s)
    (xv : x ≠ v) (hx : x ∉ S) (xs : G.Adj x s) (xu : x ≠ u)
    (kept : x ∉ skipped62 G v S s) :
    ∃ t ∈ partners62 G v S s, Row62 G v S s t x := by
  have us := (mem_filter.mp (old_block free stable hs mate).1).2
  have no : x ∉ Q G S s := fun rep =>
    separates62 pure xs us (joined stable hs rep mate xu).1
  have ms : s ∈ S.filter (G.Adj x) := mem_filter.mpr ⟨hs,xs⟩
  have lone : ¬ Active G x s := by
    rintro ⟨_,z,xz,sz⟩
    exact pure x ⟨xs.symm,z,sz,xz⟩
  have heavy (h : 5 ≤ weight G S x) : weight G S x = 5 ∧
      ∃ b ∈ S, b ≠ s ∧ G.Adj x b ∧ ¬ Active G x b := by
    by_contra absent
    exact kept (mem_filter.mpr ⟨mem_univ _,xs.symm,hx,xv,h,absent⟩)
  by_cases two : ∃ b ∈ S, b ≠ s ∧ G.Adj x b ∧ ¬ Active G x b
  · obtain ⟨t,ht,ts,xt,nt⟩ := two
    have low : weight G S x ≤ 5 := by
      by_cases h : 5 ≤ weight G S x
      · exact (heavy h).1.le
      omega
    have mt : t ∈ S.filter (G.Adj x) := mem_filter.mpr ⟨ht,xt⟩
    have row : Row62 G v S s t x :=
      ⟨xv,hx,no,xs,xt,.inl ⟨nt,residual62 ms mt ts.symm lone nt low⟩⟩
    exact ⟨t,mem_filter.mpr ⟨ht,ht,ts.symm,x,row⟩,row⟩
  have low : weight G S x < 5 := lt_of_not_ge (fun h => two (heavy h).2)
  have bad : ¬ Free G (insert x (S.erase s)) :=
    fun f => no (mem_filter.mpr ⟨mem_compl.mpr hx,f⟩)
  obtain ⟨t,mt,ts,_,more⟩ := failed free ms bad
  obtain ⟨ht,xt⟩ := mem_filter.mp mt
  have act : Active G x t := by
    by_contra absent
    exact two ⟨t,ht,ts,xt,absent⟩
  obtain ⟨c,mc,cs,tc⟩ := more act
  have lower := lone_lower ms lone
  have cover := (triple ms mt mc ts.symm cs.symm tc.ne).2 (by omega)
  have row : Row62 G v S s t x := by
    refine ⟨xv,hx,no,xs,xt,.inr ?_⟩
    intro b hb bs bt xb
    have eq := ((cover b (mem_filter.mpr ⟨hb,xb⟩)).resolve_left bs).resolve_left bt
    exact eq.symm ▸ tc
  exact ⟨t,mem_filter.mpr ⟨ht,ht,ts.symm,x,row⟩,row⟩

/-- A blocker either extends by the other contact or would require two
distinct residual contacts. -/
private lemma insert_partner62 (pure : Pure G s) (row : Row62 G v S s t x)
    (free : Free G T) (sub : ∀ z ∈ T, G.Adj z s ∨ z ∈ (S.erase s).erase t) :
    Free G (insert x T) := by
  obtain ⟨_,_,_,xs,xt,prop⟩ := row
  by_contra bad
  obtain ⟨C,cl,incl,xc⟩ := blocked free (Subset.refl _) bad
  have keep (z : Fin n) (hz : z ∈ C) (zx : z ≠ x) :
      z ∈ S ∧ z ≠ s ∧ z ≠ t ∧ G.Adj x z := by
    have xz := cl.1.1 xc hz zx.symm
    rcases sub z ((mem_insert.mp (incl hz)).resolve_left zx) with zs | h
    · exact (separates62 pure xs zs xz).elim
    obtain ⟨zt,h⟩ := mem_erase.mp h
    obtain ⟨zs,mem⟩ := mem_erase.mp h
    exact ⟨mem,zs,zt,xz⟩
  obtain ⟨z,hz,miss⟩ := misses cl t
  have zx : z ≠ x := fun e => miss (e.symm ▸ xt.symm)
  obtain ⟨mem,zs,zt,xz⟩ := keep z hz zx
  rcases prop with ⟨_,A,small,active⟩ | all
  · obtain ⟨za,_,b,xb,zb⟩ := active z mem zs zt xz
    obtain ⟨w,hw,bw⟩ := misses cl b
    have wx : w ≠ x := fun e => bw (e.symm ▸ xb.symm)
    obtain ⟨m,ws,wt,xw⟩ := keep w hw wx
    have wa := (active w m ws wt xw).1
    have wz := card_le_one.mp small w wa z za
    exact bw (wz.symm ▸ zb.symm)
  exact miss (all z mem zs zt xz)

/-- Two rows with the same partner would give an improving exchange. -/
private lemma partner_unique62 (free : Free G S) (cap : ∀ T, Free G T → T.card ≤ S.card)
    (hs : s ∈ S) (pure : Pure G s) (mate : u ∈ Q G S s) (us : G.Adj u s)
    (ht : t ∈ S) (st : s ≠ t) (rx : Row62 G v S s t x) (ry : Row62 G v S s t y) : x = y := by
  by_contra xy
  let R := (S.erase s).erase t
  have sub : R ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have fr : Free G R := fun C hc h => free C hc (h.trans sub)
  have fx : Free G (insert x R) := insert_partner62 pure rx fr (fun _ h => Or.inr h)
  have fy : Free G (insert y (insert x R)) := by
    apply insert_partner62 pure ry fx
    intro z hz
    rcases mem_insert.mp hz with rfl | h
    · exact Or.inl rx.2.2.2.1
    · exact Or.inr h
  have fu : Free G (insert u (insert y (insert x R))) := by
    by_contra bad
    obtain ⟨C,cl,incl,uc⟩ := blocked fy (Subset.refl _) bad
    apply (mem_filter.mp mate).2 C cl
    intro z hz
    rcases mem_insert.mp (incl hz) with e | h
    · exact mem_insert.mpr (.inl e)
    by_cases zu : z = u
    · exact mem_insert.mpr (.inl zu)
    have uz := cl.1.1 uc hz (Ne.symm zu)
    rcases mem_insert.mp h with rfl | h
    · exact (separates62 pure us ry.2.2.2.1 uz).elim
    rcases mem_insert.mp h with rfl | h
    · exact (separates62 pure us rx.2.2.2.1 uz).elim
    exact mem_insert_of_mem (mem_of_mem_erase h)
  have ux : u ≠ x := fun e => rx.2.2.1 (e ▸ mate)
  have uy : u ≠ y := fun e => ry.2.2.1 (e ▸ mate)
  have xo : x ∉ R := fun h => rx.2.1 (sub h)
  have yo : y ∉ insert x R := fun h =>
    ry.2.1 (sub ((mem_insert.mp h).resolve_left (Ne.symm xy)))
  have uo : u ∉ insert y (insert x R) := fun h =>
    mem_compl.mp (mem_filter.mp mate).1
      (sub ((mem_insert.mp ((mem_insert.mp h).resolve_left uy)).resolve_left ux))
  have size : R.card + 1 = (S.erase s).card :=
    card_erase_add_one (mem_erase.mpr ⟨st.symm,ht⟩)
  have := card_erase_add_one hs
  have bound := cap _ fu
  rw [card_insert_of_notMem uo,card_insert_of_notMem yo,card_insert_of_notMem xo] at bound
  omega

/-- Apart from v, u and the skipped rows, every neighbour of s contributes
a distinct partner witnessed away from the centre. -/
lemma partner_count62 (G : SimpleGraph (Fin n)) (v : Fin n) (S : Finset (Fin n))
    (star : S = univ.filter (G.Adj v)) (free : Free G S) (stable : Stable G S)
    (cap : ∀ T, Free G T → T.card ≤ S.card)
    (s u : Fin n) (hs : s ∈ S) (pure : Pure G s) (mate : u ∈ Q G S s) :
    (univ.filter (G.Adj s)).card ≤ (partners62 G v S s).card + (skipped62 G v S s).card + 2 := by
  let N := univ.filter (G.Adj s)
  let X := (N \ {v,u}) \ skipped62 G v S s
  have vs : G.Adj v s := (mem_filter.mp (show s ∈ univ.filter (G.Adj v) from star ▸ hs)).2
  have us := (mem_filter.mp (old_block free stable hs mate).1).2
  have hits (x : Fin n) (hx : x ∈ X) :
      ∃ t ∈ partners62 G v S s, Row62 G v S s t x := by
    obtain ⟨h,keep⟩ := mem_sdiff.mp hx
    obtain ⟨xn,hx⟩ := mem_sdiff.mp h
    rw [mem_insert, mem_singleton, not_or] at hx
    have xs := (mem_filter.mp xn).2.symm
    have out : x ∉ S := by
      rw [star]
      exact fun h => separates62 pure vs xs (mem_filter.mp h).2
    exact find_partner62 free stable hs pure mate hx.1 out xs hx.2 keep
  have : Nonempty (Fin n) := ⟨v⟩
  choose! f hf using hits
  have inject : X.card ≤ (partners62 G v S s).card := by
    apply card_le_card_of_injOn f
    · exact fun x hx => (hf x hx).1
    intro x hx y hy eq
    obtain ⟨ht,st,_⟩ : Partner62 G v S s (f x) := (mem_filter.mp (hf x hx).1).2
    exact partner_unique62 free cap hs pure mate us ht st (hf x hx).2 (eq.symm ▸ (hf y hy).2)
  have small : ({v,u} : Finset (Fin n)).card ≤ 2 := by
    by_cases ne : v = u
    · simp [ne]
    · exact (card_pair ne).le
  have cover : N ⊆ (X ∪ skipped62 G v S s) ∪ {v,u} := by
    intro x hx
    by_cases h : x ∈ ({v,u} : Finset (Fin n))
    · exact mem_union_right _ h
    apply mem_union_left
    by_cases k : x ∈ skipped62 G v S s
    · exact mem_union_right _ k
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hx,h⟩,k⟩)
  exact (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_right inject _)) small))

end Weighted151.P65

/- A maximal clique forced by a partner, allowing an additional contact at the first mate. -/

namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical

/-- The two mates are adjacent, and an obstructing clique uses them both. -/
lemma force62 {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (S : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (cap : ∀ T, Free G T → T.card ≤ S.card)
    (s u t w : Fin n) (hs : s ∈ S) (pure : Pure G s) (um : u ∈ Q G S s)
    (ht : Partner62 G v S s t) (mate : w ∈ Q G S t) :
    G.Adj u w ∧ ∃ T, G.IsBigMaximalClique T ∧ u ∈ T ∧ w ∈ T ∧
      T ⊆ insert u (insert w ((S.erase t).erase s)) := by
  obtain ⟨ts,st,x,_,xout,notmate,xs,xt,row⟩ := ht
  have wt := (mem_filter.mp (old_block free stable ts mate).1).2
  obtain ⟨wc,rep⟩ := mem_filter.mp mate
  have wout := mem_compl.mp wc
  have sw : ¬ G.Adj s w := fun h => pure w (internal_active G _ rep
    (mem_insert_of_mem (mem_erase.mpr ⟨st,hs⟩)) (mem_insert_self _ _) h)
  have us := (mem_filter.mp (old_block free stable hs um).1).2
  have uout := mem_compl.mp (mem_filter.mp um).1
  have xu : x ≠ u := fun e => notmate (e.symm ▸ um)
  have uw : u ≠ w := fun e => sw (e ▸ us.symm)
  have xw : x ≠ w := fun e => sw (e ▸ xs.symm)
  have miss : ¬ G.Adj x u := fun e => pure x ⟨xs.symm,u,us.symm,e⟩
  let B := (S.erase t).erase s
  have bs : B ⊆ S.erase t := erase_subset _ _
  have sub : B ⊆ S := bs.trans (erase_subset _ _)
  have no : ¬ Free G (insert x (insert u (insert w B))) := by
    intro yes
    have ub := cap _ yes
    have wB : w ∉ B := fun h => wout (sub h)
    have uB : u ∉ insert w B :=
      fun h => uout (sub ((mem_insert.mp h).resolve_left uw))
    have xB : x ∉ insert u (insert w B) :=
      fun h => xout (sub ((mem_insert.mp ((mem_insert.mp h).resolve_left xu)).resolve_left xw))
    have bc : B.card = S.card - 1 - 1 := by
      unfold B
      rw [card_erase_of_mem (mem_erase.mpr ⟨st,hs⟩),card_erase_of_mem ts]
    rw [card_insert_of_notMem xB,card_insert_of_notMem uB,card_insert_of_notMem wB,bc] at ub
    omega
  unfold Free at no
  push Not at no
  obtain ⟨T,cl,inside⟩ := no
  have nx : x ∉ T := by
    intro hx
    have rem (b : Fin n) (bt : b ∈ T) (bx : b ≠ x) :
        b = w ∨ b ∈ B := by
      have h := (mem_insert.mp (inside bt)).resolve_left bx
      have bu : b ≠ u := fun e => miss (cl.1.1 hx (e ▸ bt) xu)
      exact mem_insert.mp ((mem_insert.mp h).resolve_left bu)
    rcases row with ⟨alone,A,small,star⟩ | ext
    · have info (b : Fin n) (bt : b ∈ T) (bx : b ≠ x) : b ∈ A ∧ Active G x b := by
        have xb := cl.1.1 hx bt bx.symm
        have h := (rem b bt bx).resolve_left
          (fun e => alone ⟨xt,w,e ▸ xb,wt.symm⟩)
        exact star b (sub h) (mem_erase.mp h).1 (mem_erase.mp (bs h)).1 xb
      obtain ⟨b,bt,bx⟩ := exists_mem_ne cl.2 x
      obtain ⟨ba,_,z,xz,bz⟩ := info b bt bx
      obtain ⟨d,dt,zd⟩ := misses cl z
      have dx : d ≠ x := fun e => zd (e.symm ▸ xz.symm)
      exact zd ((card_le_one.mp small d (info d dt dx).1 b ba).symm ▸ bz.symm)
    obtain ⟨b,bt,tb⟩ := misses cl t
    have bx : b ≠ x := fun e => tb (e.symm ▸ xt.symm)
    have h := (rem b bt bx).resolve_left (fun e => tb (e.symm ▸ wt.symm))
    exact tb (ext b (sub h) (mem_erase.mp h).1 (mem_erase.mp (bs h)).1
      (cl.1.1 hx bt bx.symm))
  have ut : u ∈ T := by
    by_contra absent
    apply rep T cl
    intro b bt
    have h := (mem_insert.mp (inside bt)).resolve_left (fun e => nx (e ▸ bt))
    have h' := (mem_insert.mp h).resolve_left (fun e => absent (e ▸ bt))
    exact (mem_insert.mp h').elim (fun e => mem_insert.mpr (.inl e))
      (fun hb => mem_insert_of_mem (bs hb))
  have within : T ⊆ insert u (insert w B) := fun b bt =>
    (mem_insert.mp (inside bt)).resolve_left (fun e => nx (e ▸ bt))
  have win : w ∈ T := by
    by_contra absent
    apply (mem_filter.mp um).2 T cl
    intro b bt
    rcases mem_insert.mp (within bt) with h|h
    · exact mem_insert.mpr (.inl h)
    obtain ⟨ne,bm⟩ := mem_erase.mp ((mem_insert.mp h).resolve_left (fun e => absent (e ▸ bt)))
    exact mem_insert_of_mem (mem_erase.mpr ⟨ne,mem_of_mem_erase bm⟩)
  exact ⟨cl.1.1 ut win uw,T,cl,ut,win,within⟩

end Weighted151.P65

/- A triangle of mates is incompatible with two maximal cliques at a light mate. -/

namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
  {s u t w r z : Fin n}

/-- If a third mate sees both endpoints of a forced edge, it must miss
a remaining neighbour of the first endpoint. -/
lemma trace62 {T : Finset (Fin n)} (cl : G.IsBigMaximalClique T)
    (ut : u ∈ T) (wt : w ∈ T) (sub : T ⊆ insert u (insert w ((S.erase t).erase s)))
    (uz : G.Adj u z) (wz : G.Adj w z) :
    ∃ b ∈ S.filter (G.Adj u), b ≠ s ∧ G.Adj w b ∧ ¬ G.Adj z b := by
  obtain ⟨b,bt,zb⟩ := misses cl z
  have bu : b ≠ u := fun e => zb (e.symm ▸ uz.symm)
  have bw : b ≠ w := fun e => zb (e.symm ▸ wz.symm)
  have rem := (mem_insert.mp ((mem_insert.mp (sub bt)).resolve_left bu)).resolve_left bw
  obtain ⟨bs,bm⟩ := mem_erase.mp rem
  exact ⟨b,mem_filter.mpr ⟨mem_of_mem_erase bm,cl.1.1 ut bt bu.symm⟩,
    bs,cl.1.1 wt bt bw.symm,zb⟩

/-- Two pure anchors with a common supported partner cannot themselves be
partners if the first mate is light. The second mate need not be light. -/
lemma exclude62_pair {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (S : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (cap : ∀ T, Free G T → T.card ≤ S.card)
    (s u t w r z : Fin n) (hs : s ∈ S) (pure : Pure G s) (um : u ∈ Q G S s)
    (light : weight G S u ≤ 3) (ht : t ∈ S) (also : Pure G t) (wm : w ∈ Q G S t)
    (sr : Partner62 G v S s r) (tr : Partner62 G v S t r) (zm : z ∈ Q G S r) :
    ¬ Partner62 G v S s t := by
  intro st
  obtain ⟨uw,A,acl,ua,wa,asub⟩ := force62 G v S free stable cap s u t w hs pure um st wm
  obtain ⟨uz,B,bcl,ub,zb,bsub⟩ := force62 G v S free stable cap s u r z hs pure um sr zm
  have wz := (force62 G v S free stable cap t w r z ht also wm tr zm).1
  obtain ⟨a,ma,as',wa',_⟩ := trace62 acl ua wa asub uz wz
  obtain ⟨b,mb,bs,_,wb⟩ := trace62 bcl ub zb bsub uw wz.symm
  have ms := (old_block free stable hs um).1
  have lone : ¬ Active G u s := by
    rintro ⟨us,d,ud,sd⟩
    exact pure u ⟨us.symm,d,sd,ud⟩
  have bound := lone_lower ms lone
  have ab : a ≠ b := fun e => wb (e ▸ wa')
  have three := (triple ms ma mb as'.symm bs.symm ab).1
  omega

end Weighted151.P65

/- Charge omitted partner rows to the excess above weight four. -/

namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical

/-- At weight five a second pure contact would retain the row. Above
weight five, every pure contact costs two units of weight. -/
lemma skip_row62 {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (S T : Finset (Fin n)) (sub : T ⊆ S) (pure : ∀ s ∈ T, Pure G s)
    (x : Fin n) :
    let k := (T.filter fun s => x ∈ skipped62 G v S s).card
    let w := weight G S x
    (T.card ≤ 2 → k ≤ w - 4) ∧
    2*k ≤ 3*(w - 4) ∧
    (w - 4 < k → w = 6 ∧ 3 ≤ (T.filter (G.Adj x)).card) := by
  let D := T.filter fun s => x ∈ skipped62 G v S s
  let B := T.filter (G.Adj x)
  let A := S.filter (Active G x)
  have lone (s : Fin n) (hs : s ∈ T) : ¬ Active G x s := by
    rintro ⟨xs,y,xy,sy⟩
    exact pure s hs x ⟨xs.symm,y,sy,xy⟩
  have sep : Disjoint B A := by
    refine disjoint_left.mpr ?_
    intro s sb sa
    exact lone s (mem_filter.mp sb).1 (mem_filter.mp sa).2
  have inc : B ∪ A ⊆ S.filter (G.Adj x) := by
    intro s h
    rcases mem_union.mp h with hb|ha
    · obtain ⟨st,xs⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨sub st,xs⟩
    obtain ⟨ss,active⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨ss,active.1⟩
  have twice : 2 * B.card ≤ weight G S x := by
    have count := card_le_card inc
    rw [card_union_of_disjoint sep] at count
    change 2 * B.card ≤ 2 * (S.filter (G.Adj x)).card - A.card
    omega
  have seen : D ⊆ B := by
    intro s h
    obtain ⟨st,skipped⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨st,(mem_filter.mp skipped).2.1.symm⟩
  have high : 1 ≤ D.card → 5 ≤ weight G S x := by
    intro pos
    obtain ⟨s,h⟩ := card_pos.mp pos
    exact (mem_filter.mp (mem_filter.mp h).2).2.2.2.2.1
  have five : weight G S x = 5 → D.card ≤ 1 := by
    intro eq
    by_contra! many
    obtain ⟨s,hs,t,ht,st⟩ := one_lt_card.mp many
    obtain ⟨tt,xt⟩ := mem_filter.mp (seen ht)
    have no := (mem_filter.mp (mem_filter.mp hs).2).2.2.2.2.2
    exact no ⟨eq,t,sub tt,st.symm,xt,lone t tt⟩
  have := card_le_card seen
  have := card_le_card (show D ⊆ T from filter_subset _ _)
  change (T.card ≤ 2 → D.card ≤ weight G S x - 4) ∧
    2 * D.card ≤ 3 * (weight G S x - 4) ∧
    (weight G S x - 4 < D.card → weight G S x = 6 ∧ 3 ≤ B.card)
  omega

/-- The two-anchor bound, the general bound, and the only possible
exception to charging one unit of excess per omission. -/
lemma skip62 {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (S T : Finset (Fin n)) (sub : T ⊆ S) (pure : ∀ s ∈ T, Pure G s) :
    let E := ∑ x ∈ Sᶜ.erase v, (weight G S x - 4)
    let m := ∑ s ∈ T, (skipped62 G v S s).card
    (T.card ≤ 2 → m ≤ E) ∧
    2*m ≤ 3*E ∧
    (E < m → ∃ x ∈ Sᶜ.erase v, weight G S x = 6 ∧ 3 ≤ (T.filter (G.Adj x)).card) := by
  have incl (s) (_ : s ∈ T) : skipped62 G v S s ⊆ Sᶜ.erase v := by
    intro x hx
    obtain ⟨_,out,ne,_⟩ := (mem_filter.mp hx).2
    exact mem_erase.mpr ⟨ne,mem_compl.mpr out⟩
  dsimp only
  rw [← Block151.flip_mem (skipped62 G v S) incl]
  have row := skip_row62 G v S T sub pure
  refine ⟨fun two => sum_le_sum (fun x _ => (row x).1 two),?_,?_⟩
  · rw [mul_sum,mul_sum]
    exact sum_le_sum fun x _ => (row x).2.1
  intro more
  by_contra absent
  apply more.not_ge
  refine sum_le_sum ?_
  intro x hx
  by_contra! bad
  exact absent ⟨x,hx,(row x).2.2 bad⟩

end Weighted151.P65

/- Cover all weight-at-most-four rows confined to a set of anchors
with harmless, mutually nonadjacent mates. -/

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {S T : Finset (Fin n)}
    {x y a b : Fin n}

/-- Two pivots of one row must lie in every original blocker of that row. -/
private lemma commonMate62 (stable : Stable G S) (xa : x ∈ Q G S a) (xb : x ∈ Q G S b)
    (ab : a ≠ b) : G.Adj a b := by
  have bad := stable.1 x (mem_compl.mp (mem_filter.mp xa).1)
  unfold Free at bad
  push Not at bad
  obtain ⟨C,cl,sub⟩ := bad
  have both {u} (h : x ∈ Q G S u) : u ∈ C := by
    by_contra out
    apply (mem_filter.mp h).2 C cl
    intro z hz
    rcases mem_insert.mp (sub hz) with eq | m
    · exact mem_insert.mpr (.inl eq)
    · exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => out (e ▸ hz),m⟩)
  exact cl.1.1 (both xa) (both xb) ab

/-- Insert a harmless mate in the presence of a new vertex y seeing the anchor.
Any other vertex added outside the old star must miss the mate. -/
private lemma add62 (free : Free G T) (xa : x ∈ Q G S a) (edge : G.Adj x a)
    (safe : ¬ Active G x a ∨ ∀ b ∈ S, b ≠ a → G.Adj x b → G.Adj a b)
    (ya : G.Adj y a) (near : ∀ z ∈ T, G.Adj x z → z = y ∨ z ∈ S.erase a) :
    Free G (insert x T) := by
  by_contra bad
  obtain ⟨C,cl,sub,xc⟩ := blocked free (Subset.refl _) bad
  have step {z} (hz : z ∈ C) (zx : z ≠ x) : z = y ∨ z ∈ S.erase a :=
    near z ((mem_insert.mp (sub hz)).resolve_left zx) (cl.1.1 xc hz zx.symm)
  obtain ⟨z,hz,az⟩ := misses cl a
  have zx : z ≠ x := fun e => az (e.symm ▸ edge.symm)
  have zy : z ≠ y := fun e => az (e.symm ▸ ya.symm)
  obtain ⟨za,mem⟩ := mem_erase.mp ((step hz zx).resolve_left zy)
  rcases safe with lone | rest
  · apply (mem_filter.mp xa).2 C cl
    intro w hw
    by_cases wx : w = x
    · exact mem_insert.mpr (.inl wx)
    apply mem_insert_of_mem
    apply (step hw wx).resolve_left
    rintro rfl
    exact lone ⟨edge,w,cl.1.1 xc hw (Ne.symm wx),ya.symm⟩
  · exact az (rest z mem za (cl.1.1 xc hz zx.symm))

/-- If every single deletion fails and no independent pair works, the
four contacts would have to induce both an independent triple and an
edge inside that same triple. -/
private lemma pair62 (free : Free G S) (stable : Stable G S) (out : x ∉ S)
    (low : weight G S x ≤ 4)
    (no : ∀ a ∈ S.filter (G.Adj x), ¬ Free G (insert x (S.erase a))) :
    ∃ a ∈ S.filter (G.Adj x), ∃ b ∈ S.filter (G.Adj x),
      a ≠ b ∧ ¬ G.Adj a b ∧ Free G (insert x ((S.erase a).erase b)) := by
  let N := S.filter (G.Adj x)
  have existsA : ∃ a ∈ N, ∀ c ∈ N, ¬ Active G x c → ¬ Active G x a := by
    by_cases h : ∃ a ∈ N, ¬ Active G x a
    · obtain ⟨a,ha,h⟩ := h
      exact ⟨a,ha,fun _ _ _ => h⟩
    obtain ⟨a,ha⟩ := neighbor free (stable.1 x out)
    exact ⟨a,ha,fun c hc nc => (h ⟨c,hc,nc⟩).elim⟩
  obtain ⟨a,ma,first⟩ := existsA
  obtain ⟨b,mb,ba,ab,_⟩ := failed free ma (no a ma)
  by_contra! none
  have erased : (S.erase a).erase b ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  obtain ⟨C,cl,sub,xc⟩ := blocked free erased (none a ma b mb ba.symm ab)
  have kept {z} (hz : z ∈ C) (zx : z ≠ x) : z ∈ N ∧ z ≠ a ∧ z ≠ b := by
    obtain ⟨zb,h⟩ := mem_erase.mp ((mem_insert.mp (sub hz)).resolve_left zx)
    obtain ⟨za,m⟩ := mem_erase.mp h
    exact ⟨mem_filter.mpr ⟨m,cl.1.1 xc hz zx.symm⟩,za,zb⟩
  obtain ⟨c,cc,ac⟩ := misses cl a
  have cx : c ≠ x := fun e => ac (e.symm ▸ (mem_filter.mp ma).2.symm)
  obtain ⟨mc,ca,cb⟩ := kept cc cx
  have act : Active G x c := by
    by_contra nc
    have na := first c mc nc
    have bound : N.card + 1 ≤ weight G S x := lone_lower ma na
    obtain ⟨lo,cover⟩ := triple ma mb mc ba.symm ca.symm cb.symm
    have all := cover (show N.card ≤ 3 by omega)
    have sup : S.filter (Active G x) ⊆ {b} := by
      intro z hz
      obtain ⟨m,hz⟩ := mem_filter.mp hz
      rw [mem_singleton]
      rcases all z (mem_filter.mpr ⟨m,hz.1⟩) with e | e | e
      · exact (na (e ▸ hz)).elim
      · exact e
      · exact (nc (e ▸ hz)).elim
    have small := card_le_card sup
    rw [card_singleton] at small
    change 2 * N.card - (S.filter (Active G x)).card ≤ 4 at low
    omega
  obtain ⟨_,z,xz,cz⟩ := act
  obtain ⟨d,dc,zd⟩ := misses cl z
  have dx : d ≠ x := fun e => zd (e.symm ▸ xz.symm)
  have dnc : d ≠ c := fun e => zd (e.symm ▸ cz.symm)
  obtain ⟨md,da,db⟩ := kept dc dx
  have size : ({a,b,c,d} : Finset (Fin n)).card = 4 := by
    rw [card_insert_of_notMem (by simp [Ne.symm ba,Ne.symm ca,Ne.symm da]),
      card_insert_of_notMem (by simp [Ne.symm cb,Ne.symm db]),card_pair dnc.symm]
  have eq : ({a,b,c,d} : Finset (Fin n)) = N := by
    apply eq_of_subset_of_card_le
    · exact insert_subset ma (insert_subset mb (insert_subset mc (singleton_subset_iff.mpr md)))
    rw [size]
    exact (weight_lower G S x).trans low
  have all (u) (h : u ∈ N) : u = a ∨ u = b ∨ u = c ∨ u = d := by
    rw [← eq] at h
    simpa only [mem_insert,mem_singleton] using h
  have active (u) (h : u ∈ N) : Active G x u := by
    by_contra nu
    have ub : N.card + 1 ≤ weight G S x := lone_lower h nu
    rw [← eq,size] at ub
    omega
  have bd : G.Adj b d := by
    have fr : Free G (S.erase a) := fun t ht h => free t ht (h.trans (erase_subset _ _))
    have cc' : c ∈ (S.erase a).filter (G.Adj x) := mem_filter.mpr
      ⟨mem_erase.mpr ⟨ca,(mem_filter.mp mc).1⟩,(mem_filter.mp mc).2⟩
    have rem {u} (h : u ∈ (S.erase a).filter (G.Adj x)) : u ∈ N ∧ u ≠ a := by
      obtain ⟨m,xu⟩ := mem_filter.mp h
      obtain ⟨ua,m⟩ := mem_erase.mp m
      exact ⟨mem_filter.mpr ⟨m,xu⟩,ua⟩
    have classify {u} (h : u ∈ (S.erase a).filter (G.Adj x)) (uc : u ≠ c) :
        u = b ∨ u = d :=
      ((all u (rem h).1).resolve_left (rem h).2).imp_right fun k => k.resolve_left uc
    obtain ⟨e,me,ec,_,ext⟩ := failed fr cc' (none a ma c mc ca.symm ac)
    obtain ⟨f,mf,fc,ef⟩ := ext (active e (rem me).1)
    rcases classify me ec with rfl | rfl <;> rcases classify mf fc with rfl | rfl <;>
      first | exact (G.irrefl ef).elim | exact ef | exact ef.symm
  have bc : ¬ G.Adj b c := by
    obtain ⟨e,ec,be⟩ := misses cl b
    have ex : e ≠ x := fun h => be (h.symm ▸ (mem_filter.mp mb).2.symm)
    obtain ⟨me,ea,eb⟩ := kept ec ex
    have eqc : e = c := (((all e me).resolve_left ea).resolve_left eb).resolve_right
      (fun h => be (h.symm ▸ bd))
    exact eqc ▸ be
  obtain ⟨e,me,ed,_,ext⟩ := failed free md (no d md)
  obtain ⟨f,mf,fd,ef⟩ := ext (active e me)
  have tri {u} (h : u ∈ N) (ud : u ≠ d) : u = a ∨ u = b ∨ u = c :=
    (all u h).imp_right (fun k => k.imp_right (fun h => h.resolve_right ud))
  rcases tri me ed with rfl | rfl | rfl <;> rcases tri mf fd with rfl | rfl | rfl <;>
    first | exact G.irrefl ef | exact ab ef | exact ab ef.symm | exact ac ef |
      exact ac ef.symm | exact bc ef | exact bc ef.symm

/-- A row of weight at most four confined to the indicated anchors is itself
one of their mates. Otherwise two anchors can be exchanged for three vertices. -/
lemma cover62 (G : SimpleGraph (Fin n)) (S P : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (cap : ∀ T, Free G T → T.card ≤ S.card)
    (sub : P ⊆ S) (m : Fin n → Fin n) (unique : ∀ a ∈ P, Q G S a = {m a})
    (safe : ∀ a ∈ P, ¬ Active G (m a) a ∨ ∀ b ∈ S, b ≠ a → G.Adj (m a) b → G.Adj a b)
    (ind : ∀ a ∈ P, ∀ b ∈ P, ¬ G.Adj (m a) (m b))
    (x : Fin n) (out : x ∉ S) (low : weight G S x ≤ 4)
    (inside : ∀ a ∈ S, G.Adj x a → a ∈ P) : ∃ a ∈ P, x = m a := by
  by_contra! none
  have no (a : Fin n) (ma : a ∈ S.filter (G.Adj x)) : ¬ Free G (insert x (S.erase a)) := by
    intro yes
    have ha := inside a (mem_filter.mp ma).1 (mem_filter.mp ma).2
    have hx : x ∈ Q G S a := mem_filter.mpr ⟨mem_compl.mpr out,yes⟩
    rw [unique a ha] at hx
    exact none a ha (mem_singleton.mp hx)
  obtain ⟨a,ma,b,mb,ab,miss,fr⟩ := pair62 free stable out low no
  have xa := (mem_filter.mp ma).2
  have xb := (mem_filter.mp mb).2
  have ha := inside a (mem_filter.mp ma).1 xa
  have hb := inside b (mem_filter.mp mb).1 xb
  have ua : m a ∈ Q G S a := by rw [unique a ha]; exact mem_singleton_self _
  have ub : m b ∈ Q G S b := by rw [unique b hb]; exact mem_singleton_self _
  have lone : m a ≠ m b := fun e => miss (commonMate62 stable ua (e.symm ▸ ub) ab)
  let R := (S.erase a).erase b
  have rs : R ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have aedge := (mem_filter.mp (old_block free stable (sub ha) ua).1).2
  have bedge := (mem_filter.mp (old_block free stable (sub hb) ub).1).2
  have fa : Free G (insert (m a) (insert x R)) := by
    apply add62 fr ua aedge (safe a ha) xa
    intro z hz _
    exact (mem_insert.mp hz).imp_right mem_of_mem_erase
  have fb : Free G (insert (m b) (insert (m a) (insert x R))) := by
    apply add62 fa ub bedge (safe b hb) xb
    intro z hz bz
    have h := (mem_insert.mp hz).resolve_left (fun e => ind b hb a ha (e ▸ bz))
    rcases mem_insert.mp h with eq | zr
    · exact .inl eq
    · exact .inr (mem_erase.mpr ⟨(mem_erase.mp zr).1,rs zr⟩)
  have ox : x ∉ R := fun h => out (rs h)
  have outside (z : Fin n) (hz : z ∈ P) (mem : m z ∈ Q G S z) :
      m z ∉ insert x R := fun h => mem_compl.mp (mem_filter.mp mem).1
        (rs ((mem_insert.mp h).resolve_left (none z hz).symm))
  have ob : m b ∉ insert (m a) (insert x R) := fun h =>
    outside b hb ub ((mem_insert.mp h).resolve_left lone.symm)
  have first := card_erase_add_one (sub ha)
  have last : R.card + 1 = (S.erase a).card :=
    card_erase_add_one (mem_erase.mpr ⟨ab.symm,sub hb⟩)
  have bound := cap _ fb
  rw [card_insert_of_notMem ob,card_insert_of_notMem (outside a ha ua),
    card_insert_of_notMem ox] at bound
  omega

end Weighted151.P65

/- A common supported partner separates private mates of pure anchors.
Three such anchors cannot share a row of weight six. -/

namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical

/-- A private mate and any mate at a partner form a maximal pair. -/
lemma force_lone62 {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (S : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (cap : ∀ T, Free G T → T.card ≤ S.card)
    (s u r z : Fin n) (hs : s ∈ S) (pure : Pure G s) (priv : Private G S s u)
    (hr : Partner62 G v S s r) (mate : z ∈ Q G S r) : G.Adj u z ∧ ¬ Active G u z := by
  have um := priv_Q G S free s u priv
  obtain ⟨uz,T,cl,ut,zt,sub⟩ := force62 G v S free stable cap s u r z hs pure um hr mate
  refine ⟨uz,?_⟩
  rintro ⟨_,w,uw,zw⟩
  obtain ⟨b,bm,bs,_⟩ := trace62 cl ut zt sub uw zw
  exact bs (priv.2.2.2 b (mem_filter.mp bm).1 (mem_filter.mp bm).2)

/-- A weight-six row on three pure anchors would replace them simultaneously
with that row and their three private mates. -/
lemma three62 {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (S T : Finset (Fin n))
    (_star : S = univ.filter (G.Adj v)) (sub : T ⊆ S) (size : T.card = 3)
    (pure : ∀ s ∈ T, Pure G s) (priv : ∀ s ∈ T, ∃ u, Private G S s u)
    (free : Free G S) (stable : Stable G S) (cap : ∀ U, Free G U → U.card ≤ S.card)
    (common : ∀ s ∈ T, ∀ t ∈ T, s ≠ t →
      ∃ r, Partner62 G v S s r ∧ Partner62 G v S t r ∧ (Q G S r).Nonempty)
    (row : ∃ x ∈ Sᶜ.erase v, weight G S x = 6 ∧ 3 ≤ (T.filter (G.Adj x)).card) :
    False := by
  obtain ⟨x,xout,wt,high⟩ := row
  have xS := mem_compl.mp (mem_of_mem_erase xout)
  have eq : T.filter (G.Adj x) = T :=
    eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  have sees (s : Fin n) (st : s ∈ T) : G.Adj x s :=
    (mem_filter.mp (show s ∈ T.filter (G.Adj x) by rw [eq]; exact st)).2
  have unique : S.filter (G.Adj x) = T := by
    let A := S.filter (Active G x)
    have sep : Disjoint T A := by
      refine disjoint_left.mpr ?_
      intro s st sa
      obtain ⟨xs,y,xy,sy⟩ := (mem_filter.mp sa).2
      exact pure s st x ⟨xs.symm,y,sy,xy⟩
    have inc : T ∪ A ⊆ S.filter (G.Adj x) := by
      intro s h
      rcases mem_union.mp h with st|sa
      · exact mem_filter.mpr ⟨sub st,sees s st⟩
      exact mem_filter.mpr ⟨(mem_filter.mp sa).1,(mem_filter.mp sa).2.1⟩
    have count := card_le_card inc
    rw [card_union_of_disjoint sep] at count
    change 2*(S.filter (G.Adj x)).card - A.card = 6 at wt
    exact (eq_of_subset_of_card_le (fun s st => mem_filter.mpr ⟨sub st,sees s st⟩)
      (by omega : (S.filter (G.Adj x)).card ≤ T.card)).symm
  let : Nonempty (Fin n) := ⟨v⟩
  choose! f hf using priv
  have separate (s : Fin n) (st : s ∈ T) (t : Fin n) (tt : t ∈ T) :
      ¬ G.Adj (f s) (f t) := by
    intro edge
    have ne : s ≠ t := fun h => edge.ne (congrArg f h)
    obtain ⟨r,sr,tr,z,zm⟩ := common s st t tt ne
    obtain ⟨uz,lone⟩ := force_lone62 G v S free stable cap s (f s) r z
      (sub st) (pure s st) (hf s st) sr zm
    have wz := (force_lone62 G v S free stable cap t (f t) r z
      (sub tt) (pure t tt) (hf t tt) tr zm).1
    exact lone ⟨uz,f t,edge,wz.symm⟩
  let R := insert x (T.image f)
  have outside (u : Fin n) (ur : u ∈ R) : u ∉ S := by
    rcases mem_insert.mp ur with rfl|m
    · exact xS
    obtain ⟨s,st,rfl⟩ := mem_image.mp m
    exact (hf s st).1
  have iso (u : Fin n) (ur : u ∈ R) (w : Fin n) (wr : w ∈ R) : ¬ G.Adj u w := by
    have xm (s : Fin n) (st : s ∈ T) : ¬ G.Adj x (f s) := by
      intro e
      exact pure s st x ⟨(sees s st).symm, f s,(hf s st).2.1.symm,e⟩
    rcases mem_insert.mp ur with e|m
    · rw [e]
      rcases mem_insert.mp wr with h|m
      · rw [h]; exact G.irrefl
      obtain ⟨s,st,rfl⟩ := mem_image.mp m
      exact xm s st
    obtain ⟨s,st,rfl⟩ := mem_image.mp m
    rcases mem_insert.mp wr with h|m
    · rw [h]; exact fun e => xm s st e.symm
    obtain ⟨t,tt,rfl⟩ := mem_image.mp m
    exact separate s st t tt
  have good : Free G ((S \ T) ∪ R) := by
    intro K cl inside
    apply free K cl
    intro u uk
    rcases mem_union.mp (inside uk) with hu|ur
    · exact (mem_sdiff.mp hu).1
    obtain ⟨w,wk,wu⟩ := exists_mem_ne cl.2 u
    have e := cl.1.1 uk wk wu.symm
    exfalso
    rcases mem_union.mp (inside wk) with hw|wr
    · obtain ⟨ws,nt⟩ := mem_sdiff.mp hw
      apply nt
      rcases mem_insert.mp ur with h|m
      · rw [← unique]
        exact mem_filter.mpr ⟨ws,h ▸ e⟩
      obtain ⟨s,st,rfl⟩ := mem_image.mp m
      exact ((hf s st).2.2.2 w ws e).symm ▸ st
    exact iso u ur w wr e
  have inject : Set.InjOn f (T : Set (Fin n)) := by
    intro s st t tt e
    exact (hf t tt).2.2.2 s (sub st) (e ▸ (hf s st).2.1)
  have fresh : x ∉ T.image f := by
    intro m
    obtain ⟨s,st,e⟩ := mem_image.mp m
    obtain ⟨t,tt,ts⟩ := exists_mem_ne (show 1 < T.card by omega) s
    exact ts ((hf s st).2.2.2 t (sub tt) (e.symm ▸ sees t tt))
  have dis : Disjoint (S \ T) R :=
    disjoint_left.mpr (fun u h ur => outside u ur (mem_sdiff.mp h).1)
  have bound := cap _ good
  have rc : R.card = T.card + 1 := by
    unfold R
    rw [card_insert_of_notMem fresh,card_image_of_injOn inject]
  rw [card_union_of_disjoint dis,rc,card_sdiff_of_subset sub] at bound
  omega

end Weighted151.P65

/- Good pure anchors have a common partner with a mate. -/

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical

/-- The partner lists of two good anchors overlap in more entries than
the number of unsupported anchors. Thus the two anchors cannot themselves
be partners. -/
lemma common62 {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (S P T : Finset (Fin n)) (size : S.card = 12) (sub : P ⊆ S) (q : P.card = 8)
    (free : Free G S) (stable : Stable G S) (cap : ∀ U, Free G U → U.card ≤ S.card)
    (eq : T = (S \ P).filter (Good G S)) (pure : ∀ s ∈ S \ P, Pure G s)
    (f : Fin n → ℕ)
    (budget :
      let E := ∑ x ∈ Sᶜ.erase v, (weight G S x - 4)
      let K := (P.filter fun a => Q G S a = ∅).card
      2*(4 - T.card) + K + E + (∑ s ∈ S \ P, f s) ≤ 4)
    (count : ∀ s ∈ T, 9 ≤ (partners62 G v S s).card + f s + (skipped62 G v S s).card) :
    (∀ s ∈ T, ∀ t ∈ T, s ≠ t →
      ∃ r, Partner62 G v S s r ∧ Partner62 G v S t r ∧ (Q G S r).Nonempty) ∧
    (∀ s ∈ T, Disjoint (partners62 G v S s) T) := by
  let L := S \ P
  let K := P.filter fun a => Q G S a = ∅
  let E := ∑ x ∈ Sᶜ.erase v, (weight G S x - 4)
  have ls : L.card = 4 := by
    unfold L
    rw [card_sdiff_of_subset sub,size,q]
  have tl : T ⊆ L := by rw [eq]; exact filter_subset _ _
  have ts : T ⊆ S := tl.trans sdiff_subset
  have good (s) (st : s ∈ T) : Good G S s :=
    (mem_filter.mp (show s ∈ (S \ P).filter (Good G S) by rw [← eq]; exact st)).2
  have ps (s) : partners62 G v S s ⊆ S := filter_subset _ _
  have common (s) (st : s ∈ T) (t) (tt : t ∈ T) (ne : s ≠ t) :
      ∃ r, Partner62 G v S s r ∧ Partner62 G v S t r ∧ (Q G S r).Nonempty := by
    have pair : ({s,t} : Finset (Fin n)) ⊆ L :=
      insert_subset (tl st) (singleton_subset_iff.mpr (tl tt))
    have fees := sum_le_sum_of_subset pair (f := f)
    rw [sum_pair ne] at fees
    have omitBound : (skipped62 G v S s).card + (skipped62 G v S t).card ≤ E := by
      have inc : ({s,t} : Finset (Fin n)) ⊆ S := pair.trans sdiff_subset
      have h := (skip62 G v S {s,t} inc (fun a ha => pure a (pair ha))).1 (card_pair ne).le
      rw [sum_pair ne] at h
      exact h
    by_contra none
    have inc : partners62 G v S s ∩ partners62 G v S t ⊆ K ∪ (L \ T) := by
      intro a ha
      obtain ⟨sa,ta⟩ := mem_inter.mp ha
      have empty : Q G S a = ∅ := by
        apply not_nonempty_iff_eq_empty.mp
        exact fun has => none ⟨a,(mem_filter.mp sa).2,(mem_filter.mp ta).2,has⟩
      by_cases ap : a ∈ P
      · exact mem_union_left _ (mem_filter.mpr ⟨ap,empty⟩)
      refine mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ps s sa,ap⟩,?_⟩)
      intro at'
      obtain ⟨x,xa,_⟩ := good a at'
      exact not_nonempty_iff_eq_empty.mpr empty ⟨x,xa⟩
    have both := (card_le_card inc).trans (card_union_le _ _)
    rw [card_sdiff_of_subset tl] at both
    have either := card_le_card (union_subset (ps s) (ps t))
    have total := card_union_add_card_inter (partners62 G v S s) (partners62 G v S t)
    have left := count s st
    have right := count t tt
    change 2*(4 - T.card) + K.card + E + (∑ a ∈ L, f a) ≤ 4 at budget
    have := card_le_card tl
    omega
  refine ⟨common,?_⟩
  intro s st
  refine disjoint_left.mpr ?_
  intro t tp tt
  have part := (mem_filter.mp tp).2
  obtain ⟨r,sr,tr,z,zm⟩ := common s st t tt part.2.1
  obtain ⟨u,um,light⟩ := good s st
  obtain ⟨w,wm,_⟩ := good t tt
  exact exclude62_pair G v S free stable cap s u t w r z
    (ts st) (pure s (tl st)) um light (ts tt) (pure t (tl tt)) wm sr tr zm part

end Weighted151.P65

/- The partner counts and four-unit budget force two good pure anchors. -/
namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical

lemma totals62 {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (S P T : Finset (Fin n))
    (size : S.card = 12) (sub : P ⊆ S) (q : P.card = 8)
    (good : T = (S \ P).filter (Good G S))
    (free : Free G S) (stable : Stable G S) (cap : ∀ U, Free G U → U.card ≤ S.card)
    (pure : ∀ s ∈ S \ P, Pure G s) (star : S = univ.filter (G.Adj v))
    (common : ∀ s ∈ T, ∀ t ∈ T, s ≠ t →
      ∃ r, Partner62 G v S s r ∧ Partner62 G v S t r ∧ (Q G S r).Nonempty)
    (f : Fin n → ℕ) :
    let L := S \ P
    let E := ∑ x ∈ Sᶜ.erase v, (weight G S x - 4)
    let B := (L.filter fun a => Good G S a ∧ ¬ ∃ u, Private G S a u).card +
      (P.filter fun a => Q G S a = ∅).card
    2 * (4 - T.card) + B + E + (∑ s ∈ L, f s) ≤ 4 →
    (∀ s ∈ T, T.card ≤ 2 + f s + (skipped62 G v S s).card) →
    T.card = 2 ∧ (∀ s ∈ T, ∃ u, Private G S s u) ∧ E = 0 ∧
      (∑ s ∈ L, f s) = 0 ∧ (∀ a ∈ P, (Q G S a).Nonempty) := by
  intro L E B budget lower
  have tl : T ⊆ L := by rw [good]; exact filter_subset _ _
  have ts : T ⊆ S := tl.trans sdiff_subset
  have small : T.card ≤ 4 := by
    have eq : L.card + P.card = S.card := card_sdiff_add_card_eq_card sub
    have := card_le_card tl
    omega
  have all (s : Fin n) (hs : s ∈ T) := pure s (tl hs)
  have mates (zero : B = 0) (s : Fin n) (hs : s ∈ T) : ∃ u, Private G S s u := by
    by_contra absent
    have gs : Good G S s := (mem_filter.mp (good ▸ hs)).2
    have pos : 0 < (L.filter fun a => Good G S a ∧ ¬ ∃ u, Private G S a u).card :=
      card_pos.mpr ⟨s,mem_filter.mpr ⟨tl hs,gs,absent⟩⟩
    unfold B at zero
    omega
  have total := sum_le_sum lower
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at total
  have spent := sum_le_sum_of_subset tl (f := f)
  obtain ⟨_,skip,exception⟩ := skip62 G v S T ts all
  let m := ∑ s ∈ T, (skipped62 G v S s).card
  change 2*m ≤ 3*E at skip
  change T.card * T.card ≤ T.card * 2 + (∑ s ∈ T, f s) + m at total
  have two : T.card = 2 := by
    by_contra ne
    by_cases four : T.card = 4
    · rw [four] at total
      omega
    have three : T.card = 3 := by omega
    rw [three] at total
    have sharp : B = 0 ∧ E = 2 ∧ m = 3 := by
      clear exception
      omega
    have more : E < m := by omega
    exact three62 G v S T star ts three all (mates sharp.1)
      free stable cap common (exception more)
  have zero : B = 0 := by omega
  refine ⟨two,mates zero,by omega,by omega,?_⟩
  intro a ha
  by_contra absent
  have pos : 0 < (P.filter fun a => Q G S a = ∅).card :=
    card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,not_nonempty_iff_eq_empty.mp absent⟩⟩
  unfold B at zero
  omega

end Weighted151.P65

/- Transpose the private charges and reserve the unused allowance at
each anchor. Centres blocking an anchor cannot be its partners. -/
namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ}

noncomputable def blocked62 (G : SimpleGraph (Fin n)) (v : Fin n) (P : Finset (Fin n))
    (s : Fin n) : Finset (Fin n) :=
  P.filter fun x => ¬ G.Adj x s ∧ ∀ b, G.Adj x b → G.Adj s b → b = v

noncomputable def fee62 (G : SimpleGraph (Fin n)) (v : Fin n) (P : Finset (Fin n))
    (s : Fin n) : ℕ :=
  2 * (12 - (univ.filter (G.Adj s)).card) - (blocked62 G v P s).card

lemma blocked_bound62 (G : SimpleGraph (Fin n)) (v : Fin n) (S P : Finset (Fin n))
    (star : S = univ.filter (G.Adj v)) (hp : P = univ.filter (Active G v))
    (cap : ∀ T, Free G T → T.card ≤ 12) (s : Fin n) (hs : s ∈ S \ P) :
    (blocked62 G v P s).card ≤ 2 * (12 - (univ.filter (G.Adj s)).card) ∧
    (blocked62 G v P s).card ≤ 1 + (12 - (univ.filter (G.Adj s)).card) ∧
    Disjoint (blocked62 G v P s) (partners62 G v S s) := by
  let C := blocked62 G v P s
  let N := univ.filter (G.Adj s)
  have sv : G.Adj s v := (mem_filter.mp (show s ∈ univ.filter (G.Adj v)
    from star ▸ (mem_sdiff.mp hs).1)).2.symm
  have centres (x) (hx : x ∈ C) : Active G x v ∧ ¬ G.Adj x s ∧
      ∀ b, G.Adj x b → G.Adj s b → b = v := by
    obtain ⟨xp,rest⟩ := mem_filter.mp hx
    rw [hp] at xp
    obtain ⟨vx,z,vz,xz⟩ := (mem_filter.mp xp).2
    exact ⟨⟨vx.symm,z,xz,vz⟩,rest⟩
  have apart : Disjoint C (partners62 G v S s) := by
    apply Finset.disjoint_left.mpr
    intro x hx h
    obtain ⟨_,_,y,yv,_,_,ys,yx,_⟩ := (mem_filter.mp h).2
    exact yv ((centres x hx).2.2 y yx.symm ys.symm)
  refine ⟨same_centres cap sv C centres,?_,apart⟩
  have vin : v ∈ N := mem_filter.mpr ⟨mem_univ _,sv⟩
  have sep : Disjoint C (N.erase v) := by
    apply Finset.disjoint_left.mpr
    intro x hx h
    exact (centres x hx).2.1 (mem_filter.mp (mem_of_mem_erase h)).2.symm
  have free : Free G (C ∪ N.erase v) := by
    intro t ht incl
    by_cases inside : t ⊆ N
    · exact starCap65 G s t ht inside
    obtain ⟨u,ut,un⟩ := not_subset.mp inside
    have uc := (mem_union.mp (incl ut)).resolve_right (fun h => un (mem_of_mem_erase h))
    apply starCap65 G v t ht
    intro b hb
    rcases mem_union.mp (incl hb) with h|h
    · exact mem_filter.mpr ⟨mem_univ _,(centres b h).1.1.symm⟩
    obtain ⟨bv,bn⟩ := mem_erase.mp h
    have ub : u ≠ b := fun e => un (e.symm ▸ bn)
    exact (bv ((centres u uc).2.2 b (ht.1.1 ut hb ub) (mem_filter.mp bn).2)).elim
  have size := cap _ free
  rw [card_union_of_disjoint sep,card_erase_of_mem vin] at size
  change C.card ≤ 1 + (12 - N.card)
  omega

lemma payment62 (G : SimpleGraph (Fin n)) (v : Fin n) (S P : Finset (Fin n))
    (star : S = univ.filter (G.Adj v)) (hp : P = univ.filter (Active G v))
    (cap : ∀ T, Free G T → T.card ≤ 12) :
    (∑ x ∈ P, charge G (univ.filter (G.Adj x)) v) + (∑ s ∈ S \ P, fee62 G v P s) ≤
      2 * ∑ s ∈ S \ P, (12 - (univ.filter (G.Adj s)).card) := by
  let R := fun x s => ¬ G.Adj x s ∧ ∀ b, G.Adj x b → G.Adj s b → b = v
  have transpose : (∑ x ∈ P, charge G (univ.filter (G.Adj x)) v) ≤
      ∑ s ∈ S \ P, (blocked62 G v P s).card := by
    calc
      _ ≤ ∑ x ∈ P, ((S \ P).filter (R x)).card := by
        apply sum_le_sum
        intro x _
        unfold charge
        split
        · rename_i has
          obtain ⟨s,out,sv,lone,only⟩ := has
          have h : s ∈ S := by
            rw [star]
            exact mem_filter.mpr ⟨mem_univ _,sv.symm⟩
          have no : s ∉ P := by
            rw [hp]
            intro m
            obtain ⟨_,z,vz,sz⟩ := (mem_filter.mp m).2
            exact lone ⟨sv,z,sz,vz⟩
          have rel : R x s :=
            ⟨fun xs => out (mem_filter.mpr ⟨mem_univ _,xs⟩),
              fun b xb => only b (mem_filter.mpr ⟨mem_univ _,xb⟩)⟩
          exact card_pos.mpr ⟨s,mem_filter.mpr ⟨mem_sdiff.mpr ⟨h,no⟩,rel⟩⟩
        exact Nat.zero_le _
      _ = _ := (Block151.flip_count (S \ P) P R).symm
  refine (Nat.add_le_add_right transpose _).trans ?_
  rw [← sum_add_distrib,mul_sum]
  exact sum_le_sum fun s hs =>
    (Nat.add_sub_of_le (blocked_bound62 G v S P star hp cap s hs).1).le

end Weighted151.P65

/- Good anchors have many partners. Disjointness from the good set
improves the bound by retaining the blocked centres as well. -/

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (S P T : Finset (Fin n))
    (size : S.card = 12) (star : S = univ.filter (G.Adj v))
    (hp : P = univ.filter (Active G v))
    (cap : ∀ U, Free G U → U.card ≤ 12)
    (deg : ∀ x, (univ.filter (G.Adj x)).card ≤ 12)
    (good : T = (S \ P).filter (Good G S))
    (pure : ∀ s ∈ S \ P, Pure G s)

include size star hp cap deg good pure

/-- Retaining the degree deficit on the left lets us recover full
degree when the allowance for this anchor is exhausted. -/
private lemma span62 (s : Fin n) (st : s ∈ T) :
    (9 ≤ (partners62 G v S s).card + fee62 G v P s + (skipped62 G v S s).card) ∧
    ((univ.filter (G.Adj s)).card ≤
      (partners62 G v S s).card + (skipped62 G v S s).card + 2) ∧
    (Disjoint (partners62 G v S s) T →
      T.card + (12 - (univ.filter (G.Adj s)).card) ≤
        2 + fee62 G v P s + (skipped62 G v S s).card) := by
  have tl : T ⊆ S \ P := by rw [good]; exact filter_subset _ _
  have ts : T ⊆ S := tl.trans sdiff_subset
  obtain ⟨u,mate,_⟩ : Good G S s := (mem_filter.mp (good ▸ st)).2
  have free : Free G S := by rw [star]; exact starCap65 G v
  have row := partner_count62 G v S star free (stableCap65 cap size)
    (fun U h => (cap U h).trans_eq size.symm) s u (ts st) (pure s (tl st)) mate
  obtain ⟨doubled,plus,sep⟩ := blocked_bound62 G v S P star hp cap s (tl st)
  have ds := deg s
  unfold fee62
  refine ⟨by omega,row,?_⟩
  intro apart
  have inc : blocked62 G v P s ∪ partners62 G v S s ⊆ S \ T := by
    intro x hx
    rcases mem_union.mp hx with b|p
    · have xp := (mem_filter.mp b).1
      have xs : x ∈ S := by
        rw [star]
        rw [hp] at xp
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp xp).2.1⟩
      exact mem_sdiff.mpr ⟨xs,fun xt => (mem_sdiff.mp (tl xt)).2 xp⟩
    exact mem_sdiff.mpr ⟨(mem_filter.mp p).1,Finset.disjoint_left.mp apart p⟩
  have bound := card_le_card inc
  rw [card_union_of_disjoint sep,card_sdiff_of_subset ts] at bound
  have := card_le_card ts
  omega

lemma count62 :
    ∀ s ∈ T, 9 ≤ (partners62 G v S s).card + fee62 G v P s + (skipped62 G v S s).card :=
  fun s st => (span62 G v S P T size star hp cap deg good pure s st).1

lemma limit62 (apart : ∀ s ∈ T, Disjoint (partners62 G v S s) T) :
    ∀ s ∈ T, T.card ≤ 2 + fee62 G v P s + (skipped62 G v S s).card := by
  intro s st
  have := (span62 G v S P T size star hp cap deg good pure s st).2.2 (apart s st)
  omega

lemma full_partners62 (apart : ∀ s ∈ T, Disjoint (partners62 G v S s) T)
    (two : T.card = 2)
    (fees_zero : (∑ s ∈ S \ P, fee62 G v P s) = 0)
    (E_zero : (∑ x ∈ Sᶜ.erase v, (weight G S x - 4)) = 0) :
    ∀ s ∈ T, ∀ a ∈ S \ T, Partner62 G v S s a := by
  have tl : T ⊆ S \ P := by rw [good]; exact filter_subset _ _
  have ts : T ⊆ S := tl.trans sdiff_subset
  have skip := (skip62 G v S T ts (fun s st => pure s (tl st))).1 two.le
  intro s st
  have f := single_le_sum (f := fee62 G v P) (fun _ _ => Nat.zero_le _) (tl st)
  have k := single_le_sum (f := fun x => (skipped62 G v S x).card) (fun _ _ => Nat.zero_le _) st
  obtain ⟨_,row,extend⟩ := span62 G v S P T size star hp cap deg good pure s st
  have limit := extend (apart s st)
  have inc : partners62 G v S s ⊆ S \ T := fun _ h =>
    mem_sdiff.mpr ⟨(mem_filter.mp h).1,Finset.disjoint_left.mp (apart s st) h⟩
  have all : partners62 G v S s = S \ T := by
    apply eq_of_subset_of_card_le inc
    rw [card_sdiff_of_subset ts]
    omega
  intro a ha
  exact (mem_filter.mp (show a ∈ partners62 G v S s from all.symm ▸ ha)).2

end Weighted151.P65

/- The four units remaining after charging the active anchors and their private mates. -/

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical

lemma budget62 {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 62 ≤ n)
    (cap : ∀ T, Free G T → T.card ≤ 12)
    (pos : ∀ v, (univ.filter (Active G v)).card = 0 ∨ 5 ≤ (univ.filter (Active G v)).card)
    (v : Fin n) (S P : Finset (Fin n))
    (star : S = univ.filter (G.Adj v)) (hp : P = univ.filter (Active G v))
    (size : S.card = 12) (q : P.card = 8)
    (money :
      let r := ∑ x ∈ P, charge G (univ.filter (G.Adj x)) v
      let t := ∑ x ∈ P, charge G S x
      let loss := ∑ x ∈ S \ P, (12 - (univ.filter (G.Adj x)).card)
      4*n + t + (∑ y ∈ Sᶜ, (weight G S y - 4)) +
        (∑ x ∈ S \ P, (univ.filter (Active G x)).card) + 2*loss ≤
        248 + r + ∑ y ∈ Sᶜ, (4 - weight G S y)) :
    let L := S \ P
    let T := L.filter (Good G S)
    let E := ∑ x ∈ Sᶜ.erase v, (weight G S x - 4)
    let B := (L.filter fun a => Good G S a ∧ ¬ ∃ u, Private G S a u).card +
      (P.filter fun a => Q G S a = ∅).card
    (∀ s ∈ L, Pure G s) ∧
    2*(4 - T.card) + B + E + (∑ s ∈ L, fee62 G v P s) ≤ 4 ∧
    (T.card = 2 → ∀ a ∈ P, ∀ x, Q G S a = {x} →
      weight G S x ≤ 3 ∧
      (¬ Active G x a ∨ ∀ b ∈ S, b ≠ a → G.Adj x b → G.Adj a b)) := by
  intro L T E B
  have sub : P ⊆ S := by
    rw [hp,star]
    exact fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
  have free : Free G S := by rw [star]; exact starCap65 G v
  obtain ⟨saved,tight⟩ := save62 G S P free (stableCap65 cap size) sub
  have paid := payment62 G v S P star hp cap
  have cards : L.card + P.card = S.card := card_sdiff_add_card_eq_card sub
  have split : T.card + (L.filter fun a => ¬ Good G S a).card = L.card :=
    card_filter_add_card_filter_not (s := L) (Good G S)
  have out : v ∈ Sᶜ := by
    rw [star]
    exact mem_compl.mpr (fun h => G.irrefl (mem_filter.mp h).2)
  have wv : weight G S v - 4 = 12 := by
    have one : S.filter (G.Adj v) = S := by
      rw [star]
      exact filter_true_of_mem fun _ h => (mem_filter.mp h).2
    have two : S.filter (Active G v) = P := by
      ext y
      constructor
      · intro h
        rw [hp]
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
      · intro h
        apply mem_filter.mpr
        refine ⟨sub h,?_⟩
        rw [hp] at h
        exact (mem_filter.mp h).2
    unfold weight
    rw [one,two,size,q]
  have excess : E + (weight G S v - 4) = ∑ y ∈ Sᶜ, (weight G S y - 4) :=
    sum_erase_add _ _ out
  dsimp only at money
  rw [show S \ P = L from rfl] at paid money saved tight
  have bound : 2*(4 - T.card) + B + E + (∑ s ∈ L, fee62 G v P s) +
      (∑ s ∈ L, (univ.filter (Active G s)).card) ≤ 4 := by
    unfold B
    omega
  refine ⟨?_,by omega,?_⟩
  · intro s sl b sb
    have enough := single_le_sum (s := L) (f := fun a => (univ.filter (Active G a)).card)
      (fun _ _ => Nat.zero_le _) sl
    have high : 0 < (univ.filter (Active G s)).card :=
      card_pos.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,sb⟩⟩
    have := pos s
    omega
  · intro two
    apply tight
    omega

end Weighted151.P65

/- Bound the rows missing every pure anchor by the number of active anchors. -/
namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical

lemma missing62 {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (S P : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (cap : ∀ T, Free G T → T.card ≤ S.card)
    (sub : P ⊆ S) (size : P.card = 8)
    (s u : Fin n) (hs : s ∈ S) (pure : Pure G s) (priv : Private G S s u)
    (part : ∀ a ∈ P, Partner62 G v S s a)
    (support : ∀ a ∈ P, (Q G S a).Nonempty)
    (safe : ∀ a ∈ P, ∀ x, Q G S a = {x} → weight G S x ≤ 3 ∧
      (¬ Active G x a ∨ ∀ b ∈ S, b ≠ a → G.Adj x b → G.Adj a b))
    (light : ∀ x ∈ Sᶜ.erase v, weight G S x ≤ 4) :
    ((Sᶜ.erase v).filter fun x => ∀ y ∈ S \ P, ¬ G.Adj x y).card ≤ 8 := by
  have sep (a : Fin n) (ha : a ∈ P) (b : Fin n) (hb : b ∈ P)
      (x y : Fin n) (hx : x ∈ Q G S a) (hy : y ∈ Q G S b) : ¬ G.Adj x y := by
    obtain ⟨ux,lone⟩ := force_lone62 G v S free stable cap s u a x hs pure priv (part a ha) hx
    have uy := (force_lone62 G v S free stable cap s u b y hs pure priv (part b hb) hy).1
    exact fun xy => lone ⟨ux,y,uy,xy⟩
  have pick (a : Fin n) (ha : a ∈ P) : ∃ x, x ∈ Q G S a := support a ha
  have : Nonempty (Fin n) := ⟨v⟩
  choose! m hm using pick
  have unique (a : Fin n) (ha : a ∈ P) : Q G S a = {m a} := by
    ext x
    rw [mem_singleton]
    refine ⟨?_,fun e => e.symm ▸ hm a ha⟩
    intro hx
    by_contra ne
    exact sep a ha a ha x (m a) hx (hm a ha) (joined stable (sub ha) hx (hm a ha) ne).1
  have all := cover62 G S P free stable cap sub m unique
    (fun a ha => (safe a ha _ (unique a ha)).2)
    (fun a ha b hb => sep a ha b hb _ _ (hm a ha) (hm b hb))
  apply le_trans _ (card_image_le.trans size.le : (P.image m).card ≤ 8)
  apply card_le_card
  intro x hx
  obtain ⟨out,miss⟩ := mem_filter.mp hx
  have inside (a : Fin n) (ha : a ∈ S) (xa : G.Adj x a) : a ∈ P := by
    by_contra hp
    exact miss a (mem_sdiff.mpr ⟨ha,hp⟩) xa
  obtain ⟨a,ha,eq⟩ := all x (mem_compl.mp (mem_of_mem_erase out)) (light x out) inside
  exact mem_image.mpr ⟨a,ha,eq.symm⟩

end Weighted151.P65

/- The final incidence count. Cross-pairs of the two classes of pure
anchors need distinct witnesses, each using two incidences. -/
namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

/-- Every further contact in either type of partner row is active. -/
private lemma only_two62 {G : SimpleGraph (Fin n)} {v s t x b : Fin n}
    {S : Finset (Fin n)} (row : Row62 G v S s t x) (hb : b ∈ S)
    (pure : Pure G b) (xb : G.Adj x b) : b = s ∨ b = t := by
  by_contra! other
  obtain ⟨_,_,_,_,xt,prop⟩ := row
  apply pure x
  rcases prop with ⟨_,_,_,extra⟩ | extra
  · obtain ⟨_,z,xz,bz⟩ := (extra b hb other.1 other.2 xb).2
    exact ⟨xb.symm,z,bz,xz⟩
  exact ⟨xb.symm,t,(extra b hb other.1 other.2 xb).symm,xt⟩

private lemma doubles62 (G : SimpleGraph (Fin n)) (v : Fin n) (S L T : Finset (Fin n))
    (sub : L ⊆ S) (pure : ∀ s ∈ L, Pure G s) (inc : T ⊆ L)
    (pairs : ∀ s ∈ T, ∀ t ∈ L \ T, Partner62 G v S s t) :
    T.card * (L \ T).card ≤
      ((Sᶜ.erase v).filter fun x => 2 ≤ (L.filter (G.Adj x)).card).card := by
  let B := T ×ˢ (L \ T)
  have witnesses (p : Fin n × Fin n) (hp : p ∈ B) : ∃ x, Row62 G v S p.1 p.2 x :=
    (pairs p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2).2.2
  have : Nonempty (Fin n) := ⟨v⟩
  choose! f hf using witnesses
  rw [← card_product]
  apply card_le_card_of_injOn f
  · intro p hp
    obtain ⟨a,b⟩ := mem_product.mp hp
    obtain ⟨bl,bt⟩ := mem_sdiff.mp b
    obtain ⟨xv,out,_,xs,xt,_⟩ := hf p hp
    have ne : p.1 ≠ p.2 := fun e => bt (e ▸ a)
    have two : ({p.1,p.2} : Finset (Fin n)) ⊆ L.filter (G.Adj (f p)) :=
      insert_subset (mem_filter.mpr ⟨inc a,xs⟩) (singleton_subset_iff.mpr
        (mem_filter.mpr ⟨bl,xt⟩))
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨xv,mem_compl.mpr out⟩,
      (card_pair ne).ge.trans (card_le_card two)⟩
  intro p hp q hq eq
  obtain ⟨a,b⟩ := mem_product.mp hp
  obtain ⟨bl,bt⟩ := mem_sdiff.mp b
  obtain ⟨c,d⟩ := mem_product.mp hq
  have row : Row62 G v S q.1 q.2 (f p) := eq.symm ▸ hf q hq
  obtain ⟨_,_,_,xs,xt,_⟩ := hf p hp
  apply Prod.ext
  · exact (only_two62 row (sub (inc a)) (pure _ (inc a)) xs).resolve_right
      (fun e => (mem_sdiff.mp d).2 (e ▸ a))
  exact (only_two62 row (sub bl) (pure _ bl) xt).resolve_left (fun e => bt (e.symm ▸ c))

theorem final62 (G : SimpleGraph (Fin n)) (hn : 62 ≤ n)
    (v : Fin n) (S P : Finset (Fin n))
    (star : S = univ.filter (G.Adj v)) (size : S.card = 12)
    (sub : P ⊆ S) (q : P.card = 8) (pure : ∀ s ∈ S \ P, Pure G s)
    (deg : ∀ x, (univ.filter (G.Adj x)).card ≤ 12)
    (miss : ((Sᶜ.erase v).filter fun x => ∀ s ∈ S \ P, ¬ G.Adj x s).card ≤ 8)
    (T : Finset (Fin n)) (inc : T ⊆ S \ P) (two : T.card = 2)
    (pairs : ∀ s ∈ T, ∀ t ∈ (S \ P) \ T, Partner62 G v S s t) : False := by
  let L := S \ P
  let X := Sᶜ.erase v
  let d := fun x => (L.filter (G.Adj x)).card
  have four : L.card = 4 := by
    have := card_sdiff_add_card_eq_card sub
    unfold L
    omega
  have other : (L \ T).card = 2 := by
    have := card_sdiff_add_card_eq_card (show T ⊆ L from inc)
    omega
  have many := doubles62 G v S L T sdiff_subset pure inc pairs
  rw [two,other] at many
  have out : v ∈ Sᶜ := by
    rw [star]
    exact mem_compl.mpr (fun h => G.irrefl (mem_filter.mp h).2)
  have lo : 49 ≤ X.card := by
    have eq := card_erase_add_one out
    rw [card_compl,Fintype.card_fin] at eq
    unfold X
    omega
  have col (s) (hs : s ∈ L) : (X.filter (fun x => G.Adj x s)).card ≤ 11 := by
    have vs : G.Adj v s := (mem_filter.mp (show s ∈ univ.filter (G.Adj v)
      from star ▸ (mem_sdiff.mp hs).1)).2
    have hit : insert v (X.filter (fun x => G.Adj x s)) ⊆ univ.filter (G.Adj s) := by
      apply insert_subset (mem_filter.mpr ⟨mem_univ _,vs.symm⟩)
      exact fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.symm⟩
    have absent : v ∉ X.filter (fun x => G.Adj x s) :=
      fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
    have bound := (card_le_card hit).trans (deg s)
    rw [card_insert_of_notMem absent] at bound
    omega
  have hi : (∑ x ∈ X, d x) ≤ 44 := by
    calc
      _ = ∑ s ∈ L, (X.filter fun x => G.Adj x s).card :=
        (Block151.flip_count L X G.Adj).symm
      _ ≤ ∑ _s ∈ L, 11 := sum_le_sum col
      _ = _ := by simp [four]
  have count : X.card + (X.filter fun x => 2 ≤ d x).card ≤
      (∑ x ∈ X, d x) + (X.filter fun x => ∀ s ∈ L, ¬ G.Adj x s).card := by
    rw [card_filter,card_filter]
    have one : X.card = ∑ _x ∈ X, (1 : ℕ) := by simp
    rw [one,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum ?_
    intro x _
    by_cases none : ∀ s ∈ L, ¬ G.Adj x s
    · simp only [if_pos none]
      split <;> omega
    push Not at none
    obtain ⟨s,h,xs⟩ := none
    have pos : 0 < d x := card_pos.mpr ⟨s,mem_filter.mpr ⟨h,xs⟩⟩
    split <;> split <;> omega
  change 2 * 2 ≤ (X.filter fun x => 2 ≤ d x).card at many
  change (X.filter fun x => ∀ s ∈ L, ¬ G.Adj x s).card ≤ 8 at miss
  omega

end Weighted151.P65

/- At order 62 the good anchors exhaust the partner lists. -/
namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical

set_option maxHeartbeats 800000 in
theorem cut62 {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 62 ≤ n)
    (cap : ∀ T, Free G T → T.card ≤ 12)
    (deg : ∀ x, (univ.filter (G.Adj x)).card ≤ 12)
    (pos : ∀ x, (univ.filter (Active G x)).card = 0 ∨ 5 ≤ (univ.filter (Active G x)).card)
    (v : Fin n) (S P : Finset (Fin n))
    (star : S = univ.filter (G.Adj v)) (hp : P = univ.filter (Active G v))
    (size : S.card = 12) (q : P.card = 8)
    (money :
      let r := ∑ x ∈ P, charge G (univ.filter (G.Adj x)) v
      let t := ∑ x ∈ P, charge G S x
      let loss := ∑ x ∈ S \ P, (12 - (univ.filter (G.Adj x)).card)
      4*n + t + (∑ y ∈ Sᶜ, (weight G S y - 4)) +
        (∑ x ∈ S \ P, (univ.filter (Active G x)).card) + 2*loss ≤
        248 + r + ∑ y ∈ Sᶜ, (4 - weight G S y)) : False := by
  let L := S \ P
  let T := L.filter (Good G S)
  have sub : P ⊆ S := by
    rw [star,hp]
    exact fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
  have free : Free G S := star ▸ starCap65 G v
  have stable := stableCap65 cap size
  have maxi (U) (u : Free G U) := (cap U u).trans_eq size.symm
  obtain ⟨pure,budget,safe⟩ := budget62 G hn cap pos v S P star hp size q money
  have count := count62 G v S P T size star hp cap deg rfl pure
  obtain ⟨common,apart⟩ := common62 G v S P T size sub q free stable maxi rfl pure
    (fee62 G v P) (by dsimp only [T,L]; omega) count
  have limit := limit62 G v S P T size star hp cap deg rfl pure apart
  obtain ⟨two,priv,light,fees,support⟩ := totals62 G v S P T size sub q rfl free stable
    maxi pure star common (fee62 G v P) budget limit
  have parts := full_partners62 G v S P T size star hp cap deg rfl pure apart two fees light
  obtain ⟨s,st⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨u,pr⟩ := priv s st
  have sl : s ∈ L := (mem_filter.mp st).1
  have avoid (a) (ha : a ∈ P) : a ∈ S \ T := mem_sdiff.mpr
    ⟨sub ha,fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 ha⟩
  have miss := missing62 G v S P free stable maxi sub q s u (mem_sdiff.mp sl).1
    (pure _ sl) pr (fun a ha => parts s st a (avoid a ha)) support (safe two) (by
      intro x hx
      have le := single_le_sum (f := fun y => weight G S y - 4) (fun _ _ => Nat.zero_le _) hx
      omega)
  refine final62 G hn v S P star size sub q pure deg miss T (filter_subset _ _) two ?_
  intro x hx y hy
  obtain ⟨yl,yt⟩ := mem_sdiff.mp hy
  exact parts x hx y (mem_sdiff.mpr ⟨(mem_sdiff.mp yl).1,yt⟩)

end Weighted151.P65


open scoped Classical

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n G _V _N _A _p _c hn cap deg pos witness
  have eq (T : Finset (Fin n)) (x : Fin n) :
      T.filter (_A x) = T.filter (Weighted151.Active G x) := by
    ext y
    simp only [Finset.mem_filter]
    rfl
  have ceq (a b : Fin n) : _c a b = Weighted151.P65.charge G (_N a) b := by
    unfold Weighted151.P65.charge
    dsimp only [_c]
    split <;> rename_i h <;> split <;> first | rfl | contradiction
  simp only [_p,eq,ceq,_N] at pos witness
  obtain ⟨v,size,q,money⟩ := witness
  exact Weighted151.P65.cut62 G hn cap deg pos v _ _ rfl rfl size q money
