import OMAReductions.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
-- Credit: @ThatServerGuy

/-!
# Nine or ten active anchors at order 61

Assume the contact bound fails. Charge a missing private mate, a missing
replacement and a missed row separately. The small budget first implies
that the remaining anchors are pure, so this is a full neighbourhood.

For two or more pure anchors with light replacements, count their common
partners against the unused degree of their replacements. With three
anchors the count is impossible. With two it forces equality, so all
excess rows meet pure anchors and all pivots have private mates. Count
the pairs covered by these private mates to obtain a contradiction.

With one good anchor the same pair estimate forces every active anchor
to be its partner. A final covering count leaves fewer than 48 rows.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383470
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

end Weighted151.P65

namespace Weighted151

open Finset SimpleGraph
open scoped Classical

theorem weighted_exact65 {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (free : Free G S) :
    4*n + (∑ x ∈ S, (univ.filter (Active G x)).card) + (∑ x ∈ S, (S.filter (G.Adj x)).card) +
      (∑ y ∈ Sᶜ, (weight G S y - 4)) = (∑ y ∈ Sᶜ, (4 - weight G S y)) +
        4*S.card + 2*(∑ x ∈ S, (univ.filter (G.Adj x)).card) := by
  have add (y : Fin n) :
      weight G S y + (S.filter (Active G y)).card = 2 * (S.filter (G.Adj y)).card := by
    have e : S.filter (Active G y) ⊆ S.filter (G.Adj y) := by
      intro z hz
      obtain ⟨h,a⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨h,a.1⟩
    have := card_le_card e
    unfold weight
    omega
  have mid : (∑ y ∈ S, weight G S y) = ∑ x ∈ S, (S.filter (G.Adj x)).card := by
    refine sum_congr rfl ?_
    intro x hx
    have eq : S.filter (Active G x) = S.filter (G.Adj x) := by
      ext z
      simp only [mem_filter]
      exact ⟨fun ⟨a,b⟩ => ⟨a,b.1⟩,fun ⟨a,b⟩ => ⟨a,internal_active G S free hx a b⟩⟩
    have e := add x
    rw [eq] at e
    omega
  have sy (x y : Fin n) : Active G x y ↔ Active G y x :=
    ⟨fun ⟨h,z,a,b⟩ => ⟨h.symm,z,b,a⟩,fun ⟨h,z,a,b⟩ => ⟨h.symm,z,b,a⟩⟩
  have swap (R : Fin n → Fin n → Prop) [DecidableRel R] (sym : ∀ a b, R a b ↔ R b a) :
      (∑ y, (S.filter (R y)).card) = ∑ x ∈ S, (univ.filter (R x)).card := by
    simp only [card_filter]
    rw [sum_comm]
    simp only [sym]
  have tot := sum_congr (s₁ := univ) rfl (fun y _ => add y)
  rw [sum_add_distrib,← mul_sum,swap (Active G) sy,swap G.Adj G.adj_comm,
      ← sum_add_sum_compl S (weight G S),mid] at tot
  have diff (y : Fin n) : weight G S y + (4 - weight G S y) =
      4 + (weight G S y - 4) := by omega
  have bal := sum_congr (s₁ := Sᶜ) rfl (fun y _ => diff y)
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,card_compl,Fintype.card_fin] at bal
  have h := card_le_univ S
  rw [Fintype.card_fin] at h
  omega

end Weighted151

/- Equality in the weighted pivot count forces a private lone mate at every pivot. -/

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {x y a : Fin n}

/-- At equality every pivot carries two units, and every positive contribution
occurs at only one pivot. -/
lemma exact_count (free : Free G S) (stable : Stable G S)
    (tight : 2 * S.card ≤ ∑ x ∈ Sᶜ, (4 - weight G S x)) :
    (∀ a ∈ S, (∑ x ∈ Q G S a, (4 - weight G S x)) = 2) ∧
    (∀ x, weight G S x < 4 → ∀ a ∈ S, x ∈ Q G S a →
      ∀ b ∈ S, x ∈ Q G S b → a = b) := by
  let f := fun (x a : Fin n) =>
    if Free G (insert x (S.erase a)) then 4 - weight G S x else 0
  have row (x : Fin n) (hx : x ∈ Sᶜ) :
      4 - weight G S x ≤ ∑ a ∈ S, f x a := by
    by_cases low : weight G S x < 4
    · obtain ⟨a,ha,rep⟩ := replace free (stable.1 x (mem_compl.mp hx)) low
      have le := single_le_sum (f := f x) (fun _ _ => Nat.zero_le _) ha
      simpa [f, rep] using le
    · exact (Nat.sub_eq_zero_of_le (le_of_not_gt low)).le.trans (Nat.zero_le _)
  have col (a : Fin n) (ha : a ∈ S) :
      (∑ x ∈ Sᶜ, f x a) ≤ 2 := by
    simpa only [Q, sum_filter, f] using pivot_cost free stable ha
  have total : (∑ _a ∈ S, 2) ≤ ∑ x ∈ Sᶜ, (4 - weight G S x) := by
    simpa [mul_comm] using tight
  constructor
  · intro a ha
    have bound := total.trans (sum_le_sum row)
    rw [sum_comm (s := Sᶜ)] at bound
    have eq : (∑ x ∈ Sᶜ, f x a) = 2 := by
      by_contra ne
      exact bound.not_gt (sum_lt_sum col ⟨a, ha, (col a ha).lt_of_ne ne⟩)
    simpa only [Q, sum_filter, f] using eq
  intro x low a ha xa b hb xb
  by_contra ab
  have bound := (sum_le_sum col).trans total
  rw [sum_comm (s := S)] at bound
  apply bound.not_gt
  apply sum_lt_sum row
  refine ⟨x,(mem_filter.mp xa).1,?_⟩
  have sub : ({a,b} : Finset (Fin n)) ⊆ S :=
    insert_subset ha (singleton_subset_iff.mpr hb)
  apply lt_of_lt_of_le _ (sum_le_sum_of_subset sub (f := f x))
  rw [sum_pair ab]
  simp only [f, if_pos (mem_filter.mp xa).2, if_pos (mem_filter.mp xb).2]
  omega

/-- A saturated pivot gets its two units from a single vertex, whose only
neighbour in the free set is the pivot itself, by a lone edge. -/
lemma exact_mate (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (free : Free G S) (stable : Stable G S)
    (tight : 2 * S.card ≤ ∑ x ∈ Sᶜ, (4 - weight G S x))
    (a : Fin n) (ha : a ∈ S) :
    ∃ y ∉ S, G.Adj y a ∧ ¬ Active G y a ∧ ∀ b ∈ S, G.Adj y b → b = a := by
  obtain ⟨cost, unique⟩ := exact_count free stable tight
  have pay := cost a ha
  have light : ∃ x ∈ Q G S a, weight G S x < 4 := by
    by_contra! none
    rw [sum_eq_zero (fun x hx => Nat.sub_eq_zero_of_le (none x hx))] at pay
    contradiction
  obtain ⟨x,hx,low⟩ := light
  have singleton : Q G S a = {x} := by
    ext y
    rw [mem_singleton]
    refine ⟨?_, fun h => h.symm ▸ hx⟩
    intro hy
    by_contra yx
    obtain ⟨b,hb,ab,xb⟩ := exact_shared free stable ha hx low hy (Ne.symm yx)
    exact ab (unique x low a ha hx b hb xb)
  rw [singleton, sum_singleton] at pay
  obtain ⟨ma,old⟩ := old_block free stable ha hx
  have lower := weight_lower G S x
  have lone : ¬ Active G x a := by
    rintro ⟨_, z, xz, az⟩
    obtain ⟨b,mb,ba,ab,_⟩ := old z xz az
    apply ba.symm
    apply unique x low a ha hx b (mem_filter.mp mb).1
    refine mem_filter.mpr ⟨(mem_filter.mp hx).1, ?_⟩
    by_contra bad
    obtain ⟨c,mc,cb,miss,_⟩ := failed free mb bad
    have ca : c ≠ a := fun h => miss (h.symm ▸ ab.symm)
    have := (triple ma mb mc ba.symm ca.symm cb.symm).1
    omega
  refine ⟨x, mem_compl.mp (mem_filter.mp hx).1, (mem_filter.mp ma).2, lone, ?_⟩
  have := lone_lower ma lone
  have small : (S.filter (G.Adj x)).card ≤ 1 := by omega
  exact fun b hb xb => card_le_one.mp small b (mem_filter.mpr ⟨hb, xb⟩) a ma

end Weighted151.P65

/- A pivot lacking a private lone mate saves one unit in the total deficit. -/

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

/-- Count the deficit twice. A replacement with two or more possible pivots
charges its deficit once at each of them. A light replacement with only one
pivot charges twice there, and no other replacement can use that pivot. -/
lemma save (G : SimpleGraph (Fin n)) (S P : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (sub : P ⊆ S) :
    (∑ x ∈ Sᶜ, (4 - weight G S x)) + P.card ≤ 2*S.card + ∑ a ∈ P, charge G S a := by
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
  have total : 2 * (∑ x ∈ Sᶜ, (4 - weight G S x)) ≤
      2 * S.card + 2 * ∑ a ∈ S, charge G S a := by
    calc
      _ ≤ ∑ x ∈ Sᶜ, ∑ a ∈ S, f x a := by rw [mul_sum]; exact sum_le_sum row
      _ = ∑ a ∈ S, ∑ x ∈ Sᶜ, f x a := sum_comm
      _ ≤ ∑ a ∈ S, (2 + 2 * charge G S a) := by
        apply sum_le_sum
        intro a ha
        simpa only [Q, sum_filter, f] using col a ha
      _ = _ := by rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, mul_comm S.card]
  have split : (∑ a ∈ S \ P, charge G S a) + (∑ a ∈ P, charge G S a) =
      ∑ a ∈ S, charge G S a := sum_sdiff sub
  have rest : (∑ a ∈ S \ P, charge G S a) ≤ S.card - P.card := by
    calc
      _ ≤ ∑ _a ∈ S \ P, (1 : ℕ) := by
        apply sum_le_sum
        intro a _
        unfold charge
        split <;> omega
      _ = _ := by simp [card_sdiff_of_subset sub]
  have := card_le_card sub
  omega

end Weighted151.P65

/- The total charge allowed for missing private mates and for skipped rows. -/
namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

noncomputable def missed61 (G : SimpleGraph (Fin n)) (S P : Finset (Fin n)) :=
  P.filter fun a => ¬ ∃ x, Private G S a x

noncomputable def deficit61 (G : SimpleGraph (Fin n)) (s : Fin n) :=
  12 - (univ.filter (G.Adj s)).card

noncomputable def excess61 (G : SimpleGraph (Fin n)) (v : Fin n) (S : Finset (Fin n)) :=
  ∑ x ∈ Sᶜ.erase v, (weight G S x - 4)

lemma charged61 (G : SimpleGraph (Fin n)) (S P : Finset (Fin n)) :
    (∑ a ∈ P, charge G S a) + (missed61 G S P).card = P.card := by
  have pos : ∑ a ∈ P, charge G S a = (P.filter fun a => ∃ x, Private G S a x).card := by
    rw [card_filter]
    apply sum_congr rfl
    intro a _
    unfold charge Private
    split <;> rfl
  rw [pos]
  exact card_filter_add_card_filter_not (s := P) (fun a => ∃ x, Private G S a x)

lemma count61 (G : SimpleGraph (Fin n)) (v : Fin n) (S P : Finset (Fin n))
    (size : S.card = 12) (free : Free G S) (stable : Stable G S) (sub : P ⊆ S)
    (short :
      P.card + 24 + excess61 G v S +
        (∑ x ∈ S \ P, (min 4 (univ.filter (Active G x)).card + 2*deficit61 G x)) <
        15 + ∑ y ∈ Sᶜ, (4 - weight G S y)) :
    let L := S \ P
    let T := L.filter (Good G S)
    let C := missed61 G S P
    let K := P.filter fun a => Q G S a = ∅
    let H := (L.filter fun a => Good G S a ∧ ¬ ∃ u, Private G S a u)
    let fee := ∑ x ∈ L, min 4 (univ.filter (Active G x)).card
    let D := ∑ x ∈ L, deficit61 G x
    let total := P.card + 2*(L.card - T.card) + C.card + K.card + H.card +
      excess61 G v S + fee + 2*D
    total ≤ 14 ∧ (total = 14 → ∀ a ∈ P, ∀ x, Q G S a = {x} →
      weight G S x ≤ 3 ∧ (¬ Active G x a ∨ ∀ b ∈ S, b ≠ a → G.Adj x b → G.Adj a b)) := by
  intro L T C K H fee D total
  obtain ⟨saved,tight⟩ := save62 G S P free stable sub
  have m := charged61 G S P
  have part : T.card + (L.filter fun a => ¬ Good G S a).card = L.card :=
    card_filter_add_card_filter_not (s := L) (Good G S)
  rw [sum_add_distrib,← mul_sum] at short
  dsimp only [total,D,fee,K,C,H,L] at *
  constructor
  · omega
  intro eq
  apply tight
  omega

end Weighted151.P65

/- A private replacement excludes any second replacement at the same anchor. -/
namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical

lemma notPrivatePivot61 {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (a x u : Fin n)
    (ha : a ∈ S) (priv : Private G S a u) (ne : x ≠ u) : x ∉ Q G S a := by
  intro hx
  have qu : u ∈ Q G S a := by
    refine mem_filter.mpr ⟨mem_compl.mpr priv.1,?_⟩
    by_contra bad
    obtain ⟨y,my,ya,_,_⟩ := failed free (mem_filter.mpr ⟨ha,priv.2.1⟩) bad
    exact ya (priv.2.2.2 y (mem_filter.mp my).1 (mem_filter.mp my).2)
  exact priv.2.2.1 ⟨priv.2.1,x,(joined stable ha hx qu ne).1.symm,
    (mem_filter.mp (old_block free stable ha hx).1).2.symm⟩

end Weighted151.P65

/- Two-element covers of the blocking cliques of a row of weight four. -/
namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ}

def Cover61 (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x : Fin n) (T : Finset (Fin n)) : Prop :=
  T.card = 2 ∧ T ⊆ S.filter (G.Adj x) ∧
  Free G (insert x (S \ T)) ∧
  G.IsIndepSet (((S \ T).filter (G.Adj x)) : Set (Fin n)) ∧
  ∀ y ∈ (S \ T).filter (G.Adj x), ∃ a ∈ T, G.Adj y a

private lemma residual61 {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {x : Fin n}
    (free : Free G S) (R : Finset (Fin n)) (inc : R ⊆ S.filter (G.Adj x))
    (size : (S.filter (G.Adj x)).card = R.card + 2)
    (ind : G.IsIndepSet (R : Set (Fin n)))
    (near : ∀ y ∈ R, ∃ a ∈ S.filter (G.Adj x), G.Adj y a) :
    Cover61 G S x (S.filter (G.Adj x) \ R) := by
  let N := S.filter (G.Adj x)
  let T := N \ R
  have eq : (S \ T).filter (G.Adj x) = R := by
    ext y
    constructor
    · intro h
      obtain ⟨ys,xy⟩ := mem_filter.mp h
      obtain ⟨ys,yt⟩ := mem_sdiff.mp ys
      by_contra yr
      exact yt (mem_sdiff.mpr ⟨mem_filter.mpr ⟨ys,xy⟩,yr⟩)
    · intro h
      obtain ⟨ys,xy⟩ := mem_filter.mp (inc h)
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨ys,fun t => (mem_sdiff.mp t).2 h⟩,xy⟩
  have hit (y : Fin n) (hy : y ∈ R) : ∃ a ∈ T, G.Adj y a := by
    obtain ⟨a,ha,ya⟩ := near y hy
    exact ⟨a,mem_sdiff.mpr ⟨ha,fun ar => ind hy ar ya.ne ya⟩,ya⟩
  refine ⟨by rw [card_sdiff_of_subset inc,size]; omega,sdiff_subset,?_,?_,?_⟩
  · by_contra bad
    obtain ⟨C,cl,sub,xc⟩ := blocked free sdiff_subset bad
    have kept {y} (yc : y ∈ C) (yx : y ≠ x) : y ∈ R := by
      rw [← eq]
      exact mem_filter.mpr ⟨(mem_insert.mp (sub yc)).resolve_left yx,cl.1.1 xc yc yx.symm⟩
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (C.erase x).card by
      rw [card_erase_of_mem xc]; have := cl.2; omega)
    obtain ⟨yx,yc⟩ := mem_erase.mp hy
    have yr := kept yc yx
    obtain ⟨a,ha,ya⟩ := hit y yr
    obtain ⟨z,zc,az⟩ := misses cl a
    have zx : z ≠ x := fun e => az (e.symm ▸ (mem_filter.mp (mem_sdiff.mp ha).1).2.symm)
    have zy : z ≠ y := fun e => az (e.symm ▸ ya.symm)
    exact ind (kept zc zx) yr zy (cl.1.1 zc yc zy)
  · rw [eq]; exact ind
  · rw [eq]; exact hit

/-- With four active neighbours, every one of them has a neighbour within the four. -/
private lemma noIso61 {G : SimpleGraph (Fin n)} {N : Finset (Fin n)}
    (size : N.card = 4)
    (step : ∀ a ∈ N, ∃ c ∈ N, c ≠ a ∧ ¬ G.Adj a c ∧ ∃ b ∈ N, b ≠ a ∧ G.Adj c b) :
    ∀ a ∈ N, ∃ b ∈ N, G.Adj a b := by
  intro a ha
  by_contra! iso
  obtain ⟨c,hc,ca,_,b,hb,ba,cb⟩ := step a ha
  obtain ⟨d,hd,db,bd,e,he,eb,de⟩ := step b hb
  have da : d ≠ a := fun h => iso e he (h ▸ de)
  have dc : d ≠ c := fun h => bd (h.symm ▸ cb.symm)
  have all : N = {a,b,c,d} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset ha (insert_subset hb
      (insert_subset hc (singleton_subset_iff.mpr hd))))
    rw [size,card_insert_of_notMem (by simp [ba.symm,ca.symm,da.symm]),
      card_insert_of_notMem (by simp [cb.ne.symm,db.symm]),card_pair dc.symm]
  obtain ⟨u,hu,uc,_,w,hw,wc,uw⟩ := step c hc
  have ua : u ≠ a := fun h => iso w hw (h ▸ uw)
  have wa : w ≠ a := fun h => iso u hu (h ▸ uw.symm)
  simp only [all,mem_insert,mem_singleton,ua,wa,uc,wc,false_or] at hu hw
  rcases hu with rfl | rfl <;> rcases hw with rfl | rfl <;>
    first | exact G.irrefl uw | exact bd uw | exact bd uw.symm

lemma pairCover61 (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x : Fin n)
    (free : Free G S) (stable : Stable G S) (out : x ∉ S) (wt : weight G S x = 4)
    (no : ∀ a ∈ S, x ∉ Q G S a) :
    ∃ T, Cover61 G S x T ∧ G.IsIndepSet (T : Set (Fin n)) ∧
      ((∃ a ∈ S, Active G x a) → ∃ U, Cover61 G S x U ∧ G.IsIndepSet (U : Set (Fin n)) ∧ U ≠ T) := by
  let N := S.filter (G.Adj x)
  let A := S.filter (Active G x)
  have ia : A ⊆ N := fun _ h =>
    mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
  have size : N.card ≤ 4 := (weight_lower G S x).trans wt.le
  change 2*N.card - A.card = 4 at wt
  have step (a) (ha : a ∈ N) := failed free ha (fun good =>
    no a (mem_filter.mp ha).1 (mem_filter.mpr ⟨mem_compl.mpr out,good⟩))
  obtain ⟨a,ha⟩ := neighbor free (stable.1 x out)
  have edgeA {u v : Fin n} (hu : u ∈ N) (hv : v ∈ N) (uv : G.Adj u v) : u ∈ A := by
    obtain ⟨us,xu⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨us,xu,v,(mem_filter.mp hv).2,uv⟩
  by_cases two : N.card = 2
  · have sz : N.card = (∅ : Finset (Fin n)).card + 2 := by simp [two]
    refine ⟨_,residual61 free ∅ (empty_subset _) sz ?_ ?_,?_,?_⟩
    · exact fun _ h => (notMem_empty _ h).elim
    · simp
    · intro y hy z hz _ yz
      have : 0 < A.card := card_pos.mpr ⟨y,edgeA (mem_sdiff.mp hy).1 (mem_sdiff.mp hz).1 yz⟩
      omega
    rintro ⟨z,hz,xz⟩
    have : 0 < A.card := card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,xz⟩⟩
    omega
  by_cases three : N.card = 3
  · have diff : (N \ A).card = 1 := by
      rw [card_sdiff_of_subset ia]
      omega
    obtain ⟨d,eq⟩ := card_eq_one.mp diff
    have hd : d ∈ N := (mem_sdiff.mp (show d ∈ N \ A by simp [eq])).1
    obtain ⟨c,hc,cd,_,ext⟩ := step d hd
    have ac : Active G x c := by
      by_contra miss
      have m : c ∈ N \ A := mem_sdiff.mpr ⟨hc,fun h => miss (mem_filter.mp h).2⟩
      exact cd (mem_singleton.mp (eq ▸ m))
    obtain ⟨b,hb,_,cb⟩ := ext ac
    have keep (u : Fin n) (hu : u ∈ N) (v : Fin n) (hv : v ∈ N) (uv : G.Adj u v) :
        Cover61 G S x (N \ {u}) := by
      apply residual61 free {u} (singleton_subset_iff.mpr hu)
      · change N.card = _
        simp [three]
      · intro y hy z hz ne
        exact (ne ((mem_singleton.mp hy).trans (mem_singleton.mp hz).symm)).elim
      · intro y hy
        obtain rfl := mem_singleton.mp hy
        exact ⟨v,hv,uv⟩
    have safe (u : Fin n) (hu : u ∈ A) : G.IsIndepSet (↑(N \ {u}) : Set (Fin n)) := by
      intro y hy z hz yz e
      obtain ⟨ym,ny⟩ := mem_sdiff.mp hy
      obtain ⟨zm,nz⟩ := mem_sdiff.mp hz
      have big := (triple (edgeA ym zm e) (edgeA zm ym e.symm) hu yz
        (fun h => ny (mem_singleton.mpr h)) (fun h => nz (mem_singleton.mpr h))).1
      omega
    refine ⟨_,keep c hc b hb cb,safe c (edgeA hc hb cb),
      fun _ => ⟨_,keep b hb c hc cb.symm,safe b (edgeA hb hc cb.symm),?_⟩⟩
    intro e
    have m : c ∈ N \ {b} := mem_sdiff.mpr ⟨hc,fun h => cb.ne (mem_singleton.mp h)⟩
    rw [e] at m
    exact (mem_sdiff.mp m).2 (mem_singleton_self _)
  have four : N.card = 4 := by omega
  have step4 : ∀ d ∈ N, ∃ c ∈ N, c ≠ d ∧ ¬ G.Adj d c ∧
      ∃ b ∈ N, b ≠ d ∧ G.Adj c b := by
    intro d hd
    obtain ⟨c,hc,cd,dc,f⟩ := step d hd
    refine ⟨c,hc,cd,dc,f ?_⟩
    by_contra miss
    have h : N.card + 1 ≤ weight G S x := lone_lower hc miss
    change N.card + 1 ≤ 2*N.card - A.card at h
    omega
  have near := noIso61 four step4
  have keep (u v : Fin n) (hu : u ∈ N) (hv : v ∈ N) (uv : u ≠ v) (miss : ¬G.Adj u v) :
      Cover61 G S x (N \ {u,v}) := by
    have inc : ({u,v} : Finset (Fin n)) ⊆ N :=
      insert_subset hu (singleton_subset_iff.mpr hv)
    apply residual61 free {u,v} inc
    · change N.card = _
      rw [four,card_pair uv]
    · intro y hy z hz _ yz
      simp only [mem_coe,mem_insert,mem_singleton] at hy hz
      rcases hy with rfl|rfl <;> rcases hz with rfl|rfl <;>
        first | exact G.irrefl yz | exact miss yz | exact miss yz.symm
    · exact fun y hy => near y (inc hy)
  obtain ⟨c,hc,ca,ac,b,hb,ba,cb⟩ := step4 a ha
  have sz : ({a,b,c} : Finset (Fin n)).card = 3 := by
    rw [card_insert_of_notMem (by simp [ba.symm,ca.symm]),card_pair cb.ne.symm]
  obtain ⟨d,hd,miss⟩ := not_subset.mp (show ¬N ⊆ {a,b,c} from fun h => by
    have := card_le_card h; omega)
  simp only [mem_insert,mem_singleton,not_or] at miss
  obtain ⟨da,db,dc⟩ : d ≠ a ∧ d ≠ b ∧ d ≠ c := miss
  have all : N = {a,b,c,d} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset ha (insert_subset hb
      (insert_subset hc (singleton_subset_iff.mpr hd))))
    rw [four,card_insert_of_notMem (by simp [ba.symm,ca.symm,da.symm]),
      card_insert_of_notMem (by simp [cb.ne.symm,db.symm]),card_pair dc.symm]
  have matchPair (u v w z : Fin n) (hu : u ∈ N) (hv : v ∈ N) (hw : w ∈ N) (hz : z ∈ N)
      (uv : u ≠ v) (wz : w ≠ z) (uw : u ≠ w) (uz : u ≠ z) (vw : v ≠ w) (vz : v ≠ z)
      (e : ¬G.Adj u v) (f : ¬G.Adj w z) :
      ∃ T, Cover61 G S x T ∧ G.IsIndepSet (T : Set (Fin n)) ∧
        ((∃ a ∈ S, Active G x a) → ∃ U, Cover61 G S x U ∧ G.IsIndepSet (U : Set (Fin n)) ∧ U ≠ T) := by
    have eq1 : N \ {u,v} = {w,z} := by
      symm
      have one := keep u v hu hv uv e
      apply eq_of_subset_of_card_le
      · exact insert_subset (mem_sdiff.mpr ⟨hw,by simp [uw.symm,vw.symm]⟩)
          (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hz,by simp [uz.symm,vz.symm]⟩))
      rw [one.1,card_pair wz]
    have eq2 : N \ {w,z} = {u,v} := by
      symm
      have one := keep w z hw hz wz f
      apply eq_of_subset_of_card_le
      · exact insert_subset (mem_sdiff.mpr ⟨hu,by simp [uw,uz]⟩)
          (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hv,by simp [vw,vz]⟩))
      rw [one.1,card_pair uv]
    have ind (r t : Fin n) (miss : ¬G.Adj r t) :
        G.IsIndepSet (↑({r,t} : Finset (Fin n)) : Set (Fin n)) := by
      intro y hy z hz _ yz
      simp only [mem_coe,mem_insert,mem_singleton] at hy hz
      rcases hy with rfl|rfl <;> rcases hz with rfl|rfl <;>
        first | exact G.irrefl yz | exact miss yz | exact miss yz.symm
    refine ⟨_,keep u v hu hv uv e,eq1.symm ▸ ind w z f,
      fun _ => ⟨_,keep w z hw hz wz f,eq2.symm ▸ ind u v e,?_⟩⟩
    intro same
    rw [eq1,eq2] at same
    have : u ∈ ({w,z} : Finset (Fin n)) := same ▸ mem_insert_self _ _
    simp [uw,uz] at this
  by_cases bd : G.Adj b d
  · have ab : ¬G.Adj a b := by
      obtain ⟨u,hu,ub,bu,_⟩ := step4 b hb
      simp only [all,mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl|rfl|rfl
      · exact fun h => bu h.symm
      · exact (ub rfl).elim
      · exact (bu cb.symm).elim
      · exact (bu bd).elim
    have ad : G.Adj a d := by
      obtain ⟨u,hu,au⟩ := near a ha
      simp only [all,mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl|rfl|rfl <;>
        first | exact (G.irrefl au).elim | exact (ab au).elim | exact (ac au).elim | exact au
    have cd : ¬G.Adj c d := by
      obtain ⟨u,hu,ud,du,_⟩ := step4 d hd
      simp only [all,mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl|rfl|rfl <;>
        first | exact (ud rfl).elim | exact (du ad.symm).elim | exact (du bd.symm).elim |
          exact fun h => du h.symm
    exact matchPair a b c d ha hb hc hd ba.symm dc.symm ca.symm da.symm cb.ne.symm db.symm ab cd
  exact matchPair a c b d ha hc hb hd ca.symm db.symm ba.symm da.symm cb.ne dc.symm ac bd

end Weighted151.P65

/- Pair exchanges at two covered anchors. -/
namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ}

private lemma tripleBlocked61 {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (cap : ∀ T, Free G T → T.card ≤ S.card) {x a b u w : Fin n}
    (out : x ∉ S) (cov : Cover61 G S x {a,b}) (uo : u ∉ S) (wo : w ∉ S)
    (xu : x ≠ u) (xw : x ≠ w) (uw : u ≠ w) :
    ∃ T, G.IsBigMaximalClique T ∧ ∀ d ∈ T, d = x ∨ d = u ∨ d = w ∨ d ∈ S \ {a,b} := by
  let B := S \ {a,b}
  have sub : B ⊆ S := sdiff_subset
  have inc : ({a,b} : Finset (Fin n)) ⊆ S := cov.2.1.trans (filter_subset _ _)
  have no : ¬ Free G (insert x (insert u (insert w B))) := by
    intro yes
    have ub := cap _ yes
    have wb : w ∉ B := fun h => wo (sub h)
    have ub' : u ∉ insert w B := fun h => uo (sub ((mem_insert.mp h).resolve_left uw))
    have xb : x ∉ insert u (insert w B) := fun h =>
      out (sub ((mem_insert.mp ((mem_insert.mp h).resolve_left xu)).resolve_left xw))
    have size : B.card = S.card - 2 := by
      unfold B
      rw [card_sdiff_of_subset inc,cov.1]
    rw [card_insert_of_notMem xb,card_insert_of_notMem ub',card_insert_of_notMem wb,size] at ub
    omega
  unfold Free at no
  push Not at no
  obtain ⟨T,cl,inside⟩ := no
  exact ⟨T,cl,fun d ht => by simpa only [mem_insert] using inside ht⟩

/-- A private mate sees neither a covering row nor a remaining anchor. -/
private lemma privateMiss61 {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {x a b u : Fin n} (cov : Cover61 G S x {a,b}) (pa : Private G S a u) :
    x ≠ u ∧ ¬ G.Adj u x ∧ ∀ d ∈ S \ {a,b}, ¬ G.Adj u d := by
  have ab : a ≠ b := by
    intro eq
    have := cov.1
    simp [eq] at this
  obtain ⟨bs,xb⟩ := mem_filter.mp (cov.2.1 (by simp : b ∈ ({a,b} : Finset (Fin n))))
  have xa := (mem_filter.mp (cov.2.1 (mem_insert_self _ _))).2
  refine ⟨fun h => ab (pa.2.2.2 b bs (h ▸ xb)).symm,
    fun h => pa.2.2.1 ⟨pa.2.1,x,h,xa.symm⟩,?_⟩
  intro d hd ud
  obtain ⟨ds,dn⟩ := mem_sdiff.mp hd
  exact dn (mem_insert.mpr (.inl (pa.2.2.2 d ds ud)))

/-- Every covered pair of private anchors requires a lone edge of mates. -/
lemma forcePair61 (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (cap : ∀ T, Free G T → T.card ≤ S.card) (x a b u w : Fin n)
    (out : x ∉ S) (cov : Cover61 G S x {a,b}) (pa : Private G S a u)
    (pb : Private G S b w) : G.Adj u w ∧ ¬ Active G u w := by
  have bs := (mem_filter.mp (cov.2.1 (by simp : b ∈ ({a,b} : Finset (Fin n))))).1
  have ab : a ≠ b := by
    intro eq
    have := cov.1
    simp [eq] at this
  have uw : u ≠ w := fun h => ab (pa.2.2.2 b bs (h.symm ▸ pb.2.1)).symm
  obtain ⟨xu,mx,mu⟩ := privateMiss61 cov pa
  have rev : Cover61 G S x {b,a} := by rw [pair_comm]; exact cov
  obtain ⟨xw,mx',mw⟩ := privateMiss61 rev pb
  rw [pair_comm b a] at mw
  obtain ⟨T,cl,inside⟩ := tripleBlocked61 cap out cov pa.1 pb.1 xu xw uw
  have allU (ut : u ∈ T) (d : Fin n) (dt : d ∈ T) (du : d ≠ u) : d = w := by
    have ud := cl.1.1 ut dt du.symm
    rcases inside d dt with rfl | h | h | h
    · exact (mx ud).elim
    · exact (du h).elim
    · exact h
    · exact (mu d h ud).elim
  have ut : u ∈ T := by
    by_contra nu
    have wt : w ∈ T := by
      by_contra nw
      apply cov.2.2.1 T cl
      intro d dt
      rcases inside d dt with h | h | h | h
      · exact mem_insert.mpr (.inl h)
      · exact (nu (h ▸ dt)).elim
      · exact (nw (h ▸ dt)).elim
      · exact mem_insert_of_mem h
    obtain ⟨d,dt,dw⟩ := exists_mem_ne cl.2 w
    have wd := cl.1.1 wt dt dw.symm
    rcases inside d dt with rfl | h | h | h
    · exact mx' wd
    · exact nu (h ▸ dt)
    · exact dw h
    · exact mw d h wd
  obtain ⟨d,dt,du⟩ := exists_mem_ne cl.2 u
  have wt : w ∈ T := allU ut d dt du ▸ dt
  refine ⟨cl.1.1 ut wt uw,?_⟩
  rintro ⟨_,z,uz,wz⟩
  obtain ⟨c,ct,zc⟩ := misses cl z
  have cu : c ≠ u := fun h => zc (h.symm ▸ uz.symm)
  exact zc ((allU ut c ct cu).symm ▸ wz.symm)

/-- Two distinct rows cannot use the same pair if even one endpoint is private. -/
lemma distinctPair61 (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (cap : ∀ T, Free G T → T.card ≤ S.card) (x y a b u : Fin n)
    (outx : x ∉ S) (outy : y ∉ S) (covx : Cover61 G S x {a,b})
    (covy : Cover61 G S y {a,b}) (pa : Private G S a u) : x = y := by
  by_contra xy
  obtain ⟨xu,mx,mu⟩ := privateMiss61 covx pa
  obtain ⟨yu,my,_⟩ := privateMiss61 covy pa
  obtain ⟨T,cl,inside⟩ := tripleBlocked61 cap outx covx outy pa.1 xy xu yu
  have nu : u ∉ T := by
    intro ut
    obtain ⟨d,dt,du⟩ := exists_mem_ne cl.2 u
    have ud := cl.1.1 ut dt du.symm
    rcases inside d dt with rfl | rfl | h | h
    · exact mx ud
    · exact my ud
    · exact du h
    · exact mu d h ud
  have xt : x ∈ T := by
    by_contra nx
    apply covy.2.2.1 T cl
    intro d dt
    rcases inside d dt with h | h | h | h
    · exact (nx (h ▸ dt)).elim
    · exact mem_insert.mpr (.inl h)
    · exact (nu (h ▸ dt)).elim
    · exact mem_insert_of_mem h
  have rem (d : Fin n) (dt : d ∈ T) (dx : d ≠ x) (dy : d ≠ y) :
      d ∈ (S \ {a,b}).filter (G.Adj x) :=
    mem_filter.mpr ⟨(((inside d dt).resolve_left dx).resolve_left dy).resolve_left
      (fun e => nu (e ▸ dt)),cl.1.1 xt dt dx.symm⟩
  have pick : ∃ p ∈ ({a,b} : Finset (Fin n)), ∀ d ∈ T, d ≠ x → d ≠ y → G.Adj d p := by
    by_cases someLeft : ∃ z ∈ T, z ≠ x ∧ z ≠ y
    · obtain ⟨z,zt,zx,zy⟩ := someLeft
      have zr := rem z zt zx zy
      obtain ⟨p,hp,zp⟩ := covx.2.2.2.2 z zr
      refine ⟨p,hp,?_⟩
      intro d dt dx dy
      by_cases dz : d = z
      · exact dz.symm ▸ zp
      exact (covx.2.2.2.1 (rem d dt dx dy) zr dz (cl.1.1 dt zt dz)).elim
    exact ⟨a,mem_insert_self _ _,fun d dt dx dy => (someLeft ⟨d,dt,dx,dy⟩).elim⟩
  obtain ⟨p,hp,all⟩ := pick
  obtain ⟨d,dt,pd⟩ := misses cl p
  have dx : d ≠ x := fun e => pd (e.symm ▸ (mem_filter.mp (covx.2.1 hp)).2.symm)
  have dy : d ≠ y := fun e => pd (e.symm ▸ (mem_filter.mp (covy.2.1 hp)).2.symm)
  exact pd (all d dt dx dy).symm

/-- A mate of two different anchors would force them both into the same
maximal clique on adding that mate. -/
lemma mates_ne61 {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {a b u w : Fin n}
    (free : Free G S) (stable : Stable G S) (ne : a ≠ b) (ab : ¬ G.Adj a b)
    (um : u ∈ Q G S a) (wm : w ∈ Q G S b) : u ≠ w := by
  intro eq
  subst w
  have uo := mem_compl.mp (mem_filter.mp um).1
  obtain ⟨T,cl,inside,_⟩ := blocked free (Subset.refl _) (stable.1 u uo)
  have need (c : Fin n) (cm : u ∈ Q G S c) : c ∈ T := by
    by_contra absent
    apply (mem_filter.mp cm).2 T cl
    intro d dt
    rcases mem_insert.mp (inside dt) with h|h
    · exact mem_insert.mpr (.inl h)
    exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => absent (e ▸ dt),h⟩)
  exact ab (cl.1.1 (need a um) (need b wm) ne)

/-- Inserting the covering row and one harmless mate is safe. -/
private lemma mixFree61 {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {x a b u : Fin n}
    (free : Free G S) (stable : Stable G S) (cov : Cover61 G S x {a,b})
    (xu : x ≠ u) (um : u ∈ Q G S a)
    (hu : ¬ Active G u a ∨ ∀ d ∈ S, d ≠ a → G.Adj u d → G.Adj a d) :
    Free G (insert x (insert u (S \ {a,b}))) := by
  obtain ⟨hs,xa⟩ := mem_filter.mp (cov.2.1 (mem_insert_self _ _))
  have ua := (mem_filter.mp (old_block free stable hs um).1).2
  intro T cl inside
  have ut : u ∈ T := by
    by_contra nu
    apply cov.2.2.1 T cl
    intro d dt
    rcases mem_insert.mp (inside dt) with h|h
    · exact mem_insert.mpr (.inl h)
    exact mem_insert_of_mem ((mem_insert.mp h).resolve_left (fun e => nu (e ▸ dt)))
  have xt : x ∈ T := by
    by_contra nx
    apply (mem_filter.mp um).2 T cl
    intro d dt
    rcases mem_insert.mp ((mem_insert.mp (inside dt)).resolve_left (fun e => nx (e ▸ dt))) with h|h
    · exact mem_insert.mpr (.inl h)
    obtain ⟨ds,dn⟩ := mem_sdiff.mp h
    exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => dn (mem_insert.mpr (.inl e)),ds⟩)
  have adj := hu.resolve_left (fun na => na ⟨ua,x,cl.1.1 ut xt xu.symm,xa.symm⟩)
  obtain ⟨d,dt,ad⟩ := misses cl a
  have dx : d ≠ x := fun e => ad (e.symm ▸ xa.symm)
  have du : d ≠ u := fun e => ad (e.symm ▸ ua.symm)
  have rem := (mem_insert.mp ((mem_insert.mp (inside dt)).resolve_left dx)).resolve_left du
  obtain ⟨ds,dn⟩ := mem_sdiff.mp rem
  exact ad (adj d ds (fun e => dn (mem_insert.mpr (.inl e))) (cl.1.1 ut dt du.symm))

/-- A covered independent pair forces adjacency of any two harmless mates
distinct from the covering row. -/
lemma harmlessPair61 (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (cap : ∀ T, Free G T → T.card ≤ S.card)
    (x a b u w : Fin n) (out : x ∉ S) (cov : Cover61 G S x {a,b})
    (ab : ¬ G.Adj a b) (xu : x ≠ u) (xw : x ≠ w)
    (um : u ∈ Q G S a) (wm : w ∈ Q G S b)
    (hu : ¬ Active G u a ∨ ∀ d ∈ S, d ≠ a → G.Adj u d → G.Adj a d)
    (hw : ¬ Active G w b ∨ ∀ d ∈ S, d ≠ b → G.Adj w d → G.Adj b d) : G.Adj u w := by
  have ne : a ≠ b := by
    intro eq
    have := cov.1
    simp [eq] at this
  have uw := mates_ne61 free stable ne ab um wm
  have uo := mem_compl.mp (mem_filter.mp um).1
  have wo := mem_compl.mp (mem_filter.mp wm).1
  obtain ⟨T,cl,inside⟩ := tripleBlocked61 cap out cov uo wo xu xw uw
  have rev : Cover61 G S x {b,a} := by rw [pair_comm]; exact cov
  have ut : u ∈ T := by
    by_contra absent
    have yes := mixFree61 free stable rev xw wm hw
    rw [pair_comm b a] at yes
    apply yes T cl
    intro d dt
    simp only [mem_insert]
    rcases inside d dt with h | h | h | h
    · exact .inl h
    · exact (absent (h ▸ dt)).elim
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  have wt : w ∈ T := by
    by_contra absent
    apply mixFree61 free stable cov xu um hu T cl
    intro d dt
    simp only [mem_insert]
    rcases inside d dt with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact (absent (h ▸ dt)).elim
    · exact .inr (.inr h)
  exact cl.1.1 ut wt uw

end Weighted151.P65

/- Count the ordered covers supported on private anchors by a triangle-free relation. -/
namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ}

private lemma crossCount61 (K I : Finset (Fin n)) (E : Fin n → Fin n → Prop)
    (sym : ∀ a b, E a b → E b a) (sub : I ⊆ K)
    (ind : ∀ a ∈ I, ∀ b ∈ I, ¬ E a b) :
    ((K ×ˢ K).filter fun p => E p.1 p.2).card ≤ 2 * ∑ a ∈ K \ I, (K.filter (E a)).card := by
  have small : (∑ a ∈ I, (K.filter (E a)).card) ≤ ∑ a ∈ K \ I, (K.filter (E a)).card := by
    calc
      _ = ∑ a ∈ I, ((K \ I).filter (E a)).card := by
        refine sum_congr rfl ?_
        intro a ha
        congr 1
        ext b
        simp only [mem_filter,mem_sdiff]
        exact ⟨fun h => ⟨⟨h.1,fun hb => ind a ha b hb h.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
      _ = ∑ b ∈ K \ I, (I.filter (E b)).card := by
        simp only [card_filter]
        rw [sum_comm]
        exact sum_congr rfl fun b _ => sum_congr rfl fun a _ =>
          if_congr ⟨sym a b,sym b a⟩ rfl rfl
      _ ≤ _ := sum_le_sum fun _ _ => card_le_card (filter_subset_filter _ sub)
  have total := sum_sdiff (f := fun a => (K.filter (E a)).card) sub
  have count : ((K ×ˢ K).filter fun p => E p.1 p.2).card = ∑ a ∈ K, (K.filter (E a)).card := by
    simp only [card_filter,sum_product]
  omega

private lemma mantelCount61 (K : Finset (Fin n)) (E : Fin n → Fin n → Prop)
    (sym : ∀ a b, E a b → E b a)
    (tri : ∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K, E a b → E a c → E b c → False) :
    2 * ((K ×ˢ K).filter fun p => E p.1 p.2).card ≤ K.card * K.card := by
  rcases K.eq_empty_or_nonempty with h | h
  · simp [h]
  obtain ⟨x,hx,mx⟩ := K.exists_max_image (fun a => (K.filter (E a)).card) h
  let I := K.filter (E x)
  have sub : I ⊆ K := filter_subset _ _
  have ind : ∀ a ∈ I, ∀ b ∈ I, ¬ E a b := fun a ha b hb =>
    tri x hx a (sub ha) b (sub hb) (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have maxsum : (∑ a ∈ K \ I, (K.filter (E a)).card) ≤ (K \ I).card * I.card := by
    simpa only [sum_const, smul_eq_mul] using
      (sum_le_sum (s := K \ I) (g := fun _ => I.card) (fun a ha => mx a (mem_sdiff.mp ha).1))
  have quad (a b : ℕ) : 4 * (a * b) ≤ (a + b) * (a + b) := by
    rcases le_total a b with h|h
    · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith
    · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith
  have eq := quad (K \ I).card I.card
  rw [card_sdiff_add_card_eq_card sub] at eq
  have := crossCount61 K I E sym sub ind
  omega

private lemma twoCount61 (K I : Finset (Fin n)) (E : Fin n → Fin n → Prop)
    (sym : ∀ a b, E a b → E b a)
    (tri : ∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K, E a b → E a c → E b c → False)
    (sub : I ⊆ K) (size : K.card = 10) (eight : I.card = 8)
    (ind : ∀ a ∈ I, ∀ b ∈ I, ¬ E a b) :
    ((K ×ˢ K).filter fun p => E p.1 p.2).card ≤ 32 := by
  apply (crossCount61 K I E sym sub ind).trans
  have two : (K \ I).card = 2 := by rw [card_sdiff_of_subset sub,size,eight]
  by_cases has : ∃ a ∈ K \ I, ∃ b ∈ K \ I, E a b
  · obtain ⟨a,ha,b,hb,ab⟩ := has
    have ak := (mem_sdiff.mp ha).1
    have bk := (mem_sdiff.mp hb).1
    have ne : a ≠ b := by
      rintro rfl
      exact tri a ak a ak a ak ab ab ab
    have pair : K \ I = {a,b} := by
      symm
      exact eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb))
        (by rw [two,card_pair ne])
    have dis : Disjoint (K.filter (E a)) (K.filter (E b)) := by
      exact disjoint_left.mpr fun c ha' hb' =>
        tri a ak b bk c (mem_filter.mp ha').1 ab (mem_filter.mp ha').2 (mem_filter.mp hb').2
    have ub := card_le_card (union_subset (filter_subset (E a) K) (filter_subset (E b) K))
    rw [card_union_of_disjoint dis,size] at ub
    rw [pair,sum_pair ne]
    omega
  · have bound : (∑ a ∈ K \ I, (K.filter (E a)).card) ≤ ∑ _a ∈ K \ I, I.card := by
      refine sum_le_sum fun a ha => card_le_card ?_
      intro b hb
      by_contra miss
      exact has ⟨a,ha,b,mem_sdiff.mpr ⟨(mem_filter.mp hb).1,miss⟩,(mem_filter.mp hb).2⟩
    rw [sum_const,smul_eq_mul,two,eight] at bound
    omega

private lemma coverCost61 (G : SimpleGraph (Fin n)) (S K : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (priv : ∀ a ∈ K, ∃ u, Private G S a u)
    (x : Fin n) (out : x ∉ S) (wt : weight G S x = 4) (near : ∀ a ∈ S, G.Adj x a → a ∈ K) :
    2 + (if ∃ a ∈ S, Active G x a then 2 else 0) ≤
      ((K ×ˢ K).filter fun p => Cover61 G S x {p.1,p.2}).card := by
  have no (a) (ha : a ∈ S) (hx : x ∈ Q G S a) : False := by
    obtain ⟨u,pu⟩ := priv a (near a ha (mem_filter.mp (old_block free stable ha hx).1).2)
    apply notPrivatePivot61 G S free stable a x u ha pu _ hx
    rintro rfl
    have one : (S.filter (G.Adj x)).card ≤ 1 := by
      rw [← card_singleton a]
      exact card_le_card fun y hy =>
        mem_singleton.mpr (pu.2.2.2 y (mem_filter.mp hy).1 (mem_filter.mp hy).2)
    change 2 * (S.filter (G.Adj x)).card - (S.filter (Active G x)).card = 4 at wt
    omega
  let C := (K ×ˢ K).filter fun p => Cover61 G S x {p.1,p.2}
  have orient (T) (cov : Cover61 G S x T) :
      ∃ F : Finset (Fin n × Fin n), F.card = 2 ∧ F ⊆ C ∧ ∀ p ∈ F, ({p.1,p.2} : Finset _) = T := by
    obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp cov.1
    have sub : ({a,b} : Finset (Fin n)) ⊆ K := fun c hc =>
      near c (mem_filter.mp (cov.2.1 hc)).1 (mem_filter.mp (cov.2.1 hc)).2
    have ha := sub (mem_insert_self _ _)
    have hb := sub (show b ∈ ({a,b} : Finset (Fin n)) by simp)
    have flip : ({b,a} : Finset (Fin n)) = {a,b} := pair_comm b a
    refine ⟨{(a,b),(b,a)},card_pair (fun h => ne (congrArg Prod.fst h)),?_,?_⟩
    · intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,cov⟩
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨hb,ha⟩,show Cover61 G S x {b,a} by rw [flip]; exact cov⟩
    · intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl
      · rfl
      · exact flip
  obtain ⟨T,ct,_,more⟩ := pairCover61 G S x free stable out wt no
  obtain ⟨F,sizeF,incF,eqF⟩ := orient T ct
  split
  · rename_i act
    obtain ⟨U,cu,_,ne⟩ := more act
    obtain ⟨H,sizeH,incH,eqH⟩ := orient U cu
    have dis : Disjoint F H := disjoint_left.mpr fun p f h =>
      ne ((eqH p h).symm.trans (eqF p f))
    have le := card_le_card (union_subset incF incH)
    rw [card_union_of_disjoint dis,sizeF,sizeH] at le
    exact le
  · simpa [sizeF] using card_le_card incF

/-- Each row consumes at least two ordered pairs. An active contact needs four. -/
private lemma pairCount61 (G : SimpleGraph (Fin n)) (S R K : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (cap : ∀ T, Free G T → T.card ≤ S.card)
    (priv : ∀ a ∈ K, ∃ u, Private G S a u) (out : ∀ x ∈ R, x ∉ S)
    (wt : ∀ x ∈ R, weight G S x = 4) (near : ∀ x ∈ R, ∀ a ∈ S, G.Adj x a → a ∈ K) :
    ∃ E : Fin n → Fin n → Prop, (∀ a b, E a b → E b a) ∧
      (∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K, E a b → E a c → E b c → False) ∧
      (∀ a b, E a b → a ≠ b ∧ ∀ u w, Private G S a u → Private G S b w → G.Adj u w) ∧
      2 * (R.card + (R.filter (fun x => ∃ a ∈ S, Active G x a)).card) ≤
        ((K ×ˢ K).filter fun p => E p.1 p.2).card := by
  let E := fun a b => ∃ x ∈ R, Cover61 G S x {a,b}
  have lone (a b) (h : E a b) (u w) (pa : Private G S a u) (pb : Private G S b w) :
      G.Adj u w ∧ ¬ Active G u w := by
    obtain ⟨x,hx,cov⟩ := h
    exact forcePair61 G S cap x a b u w (out x hx) cov pa pb
  refine ⟨E,?_,?_,?_,?_⟩
  · intro a b h
    obtain ⟨x,hx,cov⟩ := h
    exact ⟨x,hx,by rw [pair_comm]; exact cov⟩
  · intro a ha b hb c hc ab ac bc
    obtain ⟨u,pu⟩ := priv a ha
    obtain ⟨w,pw⟩ := priv b hb
    obtain ⟨z,pz⟩ := priv c hc
    obtain ⟨uw,no⟩ := lone a b ab u w pu pw
    exact no ⟨uw,z,(lone a c ac u z pu pz).1,(lone b c bc w z pw pz).1⟩
  · intro a b h
    refine ⟨?_,fun u w pa pb => (lone a b h u w pa pb).1⟩
    rintro rfl
    obtain ⟨x,_,cov⟩ := h
    have := cov.1
    simp at this
  let C := fun x => (K ×ˢ K).filter fun p => Cover61 G S x {p.1,p.2}
  have dis : (R : Set (Fin n)).PairwiseDisjoint C := by
    intro x hx y hy xy
    refine disjoint_left.mpr fun p px py => xy ?_
    obtain ⟨u,pu⟩ := priv p.1 (mem_product.mp (mem_filter.mp px).1).1
    exact distinctPair61 G S cap x y p.1 p.2 u (out x hx) (out y hy)
      (mem_filter.mp px).2 (mem_filter.mp py).2 pu
  have ex (a b) : (∃ x ∈ R, Cover61 G S x {a,b}) → E a b := fun h => h
  clear_value E
  refine le_trans (b := (R.biUnion C).card) ?_ (card_le_card ?_)
  swap
  · intro p hp
    obtain ⟨x,hx,cov⟩ := mem_biUnion.mp hp
    exact mem_filter.mpr ⟨(mem_filter.mp cov).1,ex _ _ ⟨x,hx,(mem_filter.mp cov).2⟩⟩
  rw [card_biUnion dis]
  calc
    _ = ∑ x ∈ R, (2 + if ∃ a ∈ S, Active G x a then 2 else 0) := by
      rw [sum_add_distrib, ← sum_filter]
      simp only [sum_const,smul_eq_mul]
      ring
    _ ≤ _ := sum_le_sum fun x hx => coverCost61 G S K free stable priv x (out x hx)
      (wt x hx) (near x hx)

/-- Every active row has two distinct covers, and every other row has one.
The induced graph of covers on the private anchors is triangle-free. -/
lemma mantel61 (G : SimpleGraph (Fin n)) (S R K : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (cap : ∀ T, Free G T → T.card ≤ S.card)
    (_sub : K ⊆ S) (priv : ∀ a ∈ K, ∃ u, Private G S a u) (out : ∀ x ∈ R, x ∉ S)
    (wt : ∀ x ∈ R, weight G S x = 4) (near : ∀ x ∈ R, ∀ a ∈ S, G.Adj x a → a ∈ K) :
    4 * (R.card + (R.filter (fun x => ∃ a ∈ S, Active G x a)).card) ≤ K.card * K.card := by
  obtain ⟨E,sym,tri,_,cost⟩ := pairCount61 G S R K free stable cap priv out wt near
  have := mantelCount61 K E sym tri
  omega

/-- An independent set of eight mates among ten anchors leaves only two
anchors outside, and all the cover edges must meet one of these two. -/
lemma mantelIndependent61 (G : SimpleGraph (Fin n)) (S R K : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (cap : ∀ T, Free G T → T.card ≤ S.card)
    (_sub : K ⊆ S) (priv : ∀ a ∈ K, ∃ u, Private G S a u) (out : ∀ x ∈ R, x ∉ S)
    (wt : ∀ x ∈ R, weight G S x = 4) (near : ∀ x ∈ R, ∀ a ∈ S, G.Adj x a → a ∈ K)
    (I : Finset (Fin n)) (inc : I ⊆ K) (ten : K.card = 10) (eight : I.card = 8)
    (ind : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ∀ u w, Private G S a u → Private G S b w → ¬ G.Adj u w) :
    R.card + (R.filter (fun x => ∃ a ∈ S, Active G x a)).card ≤ 16 := by
  obtain ⟨E,sym,tri,edge,cost⟩ := pairCount61 G S R K free stable cap priv out wt near
  have no : ∀ a ∈ I, ∀ b ∈ I, ¬ E a b := by
    intro a ha b hb ab
    obtain ⟨u,pu⟩ := priv a (inc ha)
    obtain ⟨w,pw⟩ := priv b (inc hb)
    obtain ⟨ne,adj⟩ := edge a b ab
    exact ind a ha b hb ne u w pu pw (adj u w pu pw)
  have := twoCount61 K I E sym tri inc ten eight no
  omega

end Weighted151.P65

/- A large independent set of private mates improves the count of covers. -/
namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ}

private lemma mantelCut61 (K I : Finset (Fin n)) (E : Fin n → Fin n → Prop)
    (sym : ∀ a b, E a b → E b a)
    (tri : ∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K, E a b → E a c → E b c → False)
    (inc : I ⊆ K) (half : K.card ≤ 2*I.card)
    (ind : ∀ a ∈ I, ∀ b ∈ I, ¬ E a b) :
    ((K ×ˢ K).filter fun p => E p.1 p.2).card ≤ 2 * ((K.card - I.card) * I.card) := by
  rcases K.eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨x,hx,mx⟩ := K.exists_max_image (fun a => (K.filter (E a)).card) h
  let N := K.filter (E x)
  have sub : N ⊆ K := filter_subset _ _
  have bd (A : Finset (Fin n)) (ha : A ⊆ K) (no : ∀ a ∈ A, ∀ b ∈ A, ¬ E a b)
      (large : N.card ≤ A.card) :
      ((K ×ˢ K).filter fun p => E p.1 p.2).card ≤ 2 * ((K.card - A.card) * A.card) := by
    apply (crossCount61 K A E sym ha no).trans
    apply Nat.mul_le_mul_left
    rw [← card_sdiff_of_subset ha]
    simpa only [sum_const,smul_eq_mul] using
      sum_le_sum (s := K \ A) (g := fun _ => A.card)
        (fun a ha => (mx a (mem_sdiff.mp ha).1).trans large)
  rcases le_total N.card I.card with le|le
  · exact bd I inc ind le
  have no : ∀ a ∈ N, ∀ b ∈ N, ¬ E a b := fun a ha b hb =>
    tri x hx a (sub ha) b (sub hb) (mem_filter.mp ha).2 (mem_filter.mp hb).2
  apply (bd N sub no le_rfl).trans
  apply Nat.mul_le_mul_left
  have low := card_le_card sub
  have eq : K.card - I.card = (K.card - N.card) + (N.card - I.card) := by omega
  have eq' : N.card = (N.card - I.card) + I.card := by omega
  have good := Nat.mul_le_mul_right (N.card - I.card) (show K.card - N.card ≤ I.card by omega)
  rw [eq]
  nth_rw 2 [eq']
  nlinarith

lemma mantelGen61 (G : SimpleGraph (Fin n)) (S R K : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (cap : ∀ T, Free G T → T.card ≤ S.card)
    (priv : ∀ a ∈ K, ∃ u, Private G S a u) (out : ∀ x ∈ R, x ∉ S)
    (wt : ∀ x ∈ R, weight G S x = 4) (near : ∀ x ∈ R, ∀ a ∈ S, G.Adj x a → a ∈ K)
    (I : Finset (Fin n)) (inc : I ⊆ K) (half : K.card ≤ 2*I.card)
    (ind : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ∀ u w, Private G S a u → Private G S b w → ¬ G.Adj u w) :
    R.card + (R.filter (fun x => ∃ a ∈ S, Active G x a)).card ≤ (K.card - I.card) * I.card := by
  obtain ⟨E,sym,tri,edge,cost⟩ := pairCount61 G S R K free stable cap priv out wt near
  have no : ∀ a ∈ I, ∀ b ∈ I, ¬ E a b := by
    intro a ha b hb ab
    obtain ⟨u,pu⟩ := priv a (inc ha)
    obtain ⟨w,pw⟩ := priv b (inc hb)
    obtain ⟨ne,adj⟩ := edge a b ab
    exact ind a ha b hb ne u w pu pw (adj u w pu pw)
  have := mantelCut61 K I E sym tri inc half no
  omega

end Weighted151.P65

/- The neighbourhood of a full pure anchor forces lone links to all active anchors. -/
namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical

lemma fullLink61 {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (S : Finset (Fin n))
    (free : Free G S) (cap : ∀ T, Free G T → T.card ≤ 12)
    (s a : Fin n) (hs : s ∈ S) (pure : Pure G s) (vs : G.Adj v s)
    (deg : (univ.filter (G.Adj s)).card = 12) (ha : a ∈ S) (va : Active G v a) :
    ∃ x ∈ Sᶜ.erase v, G.Adj s x ∧ G.Adj x a ∧ ¬ Active G x a ∧
      (Partner62 G v S s a ∨ 6 ≤ weight G S x) := by
  let N := univ.filter (G.Adj s)
  have apart (z : Fin n) (hz : z ∈ S) : ¬ G.Adj s z :=
    fun edge => pure z (internal_active G S free hs hz edge)
  have away : a ∉ N := fun h => apart a ha (mem_filter.mp h).2
  have bad := (stableCap65 cap deg).1 a away
  obtain ⟨C,cl,inc,ac⟩ := blocked (starCap65 G s) (Subset.refl _) bad
  obtain ⟨x,xc,xa⟩ := exists_mem_ne cl.2 a
  have edge := cl.1.1 xc ac xa
  have sx := (mem_filter.mp ((mem_insert.mp (inc xc)).resolve_left xa)).2
  have out : x ∉ S := fun h => apart x h sx
  have lone : ¬ Active G x a := by
    rintro ⟨_,z,xz,az⟩
    obtain ⟨y,yc,zy⟩ := misses cl z
    have ya : y ≠ a := fun h => zy (h.symm ▸ az.symm)
    have yx : y ≠ x := fun h => zy (h.symm ▸ xz.symm)
    have sy := (mem_filter.mp ((mem_insert.mp (inc yc)).resolve_left ya)).2
    exact pure y ⟨sy,x,sx,cl.1.1 yc xc yx⟩
  have xv : x ≠ v := fun e => lone (e.symm ▸ va)
  have sa : s ≠ a := by
    intro e
    obtain ⟨_,z,vz,az⟩ := va
    exact pure v ⟨vs.symm,z,e.symm ▸ az,vz⟩
  refine ⟨x,mem_erase.mpr ⟨xv,mem_compl.mpr out⟩,sx,edge,lone,?_⟩
  by_cases high : 6 ≤ weight G S x
  · exact .inr high
  have cannot : x ∉ Q G S s := by
    intro h
    exact lone (internal_active G _ (mem_filter.mp h).2 (mem_insert_self _ _)
      (mem_insert_of_mem (mem_erase.mpr ⟨sa.symm,ha⟩)) edge)
  have ls : ¬ Active G x s := by
    rintro ⟨_,y,xy,sy⟩
    exact pure x ⟨sx,y,sy,xy⟩
  have ms : s ∈ S.filter (G.Adj x) := mem_filter.mpr ⟨hs,sx.symm⟩
  have ma : a ∈ S.filter (G.Adj x) := mem_filter.mpr ⟨ha,edge⟩
  exact .inl ⟨ha,sa,x,xv,out,cannot,sx.symm,edge,.inl
    ⟨lone,residual62 ms ma sa ls lone (by omega)⟩⟩

end Weighted151.P65

/- Equality in the contact deficit leaves more private pairs than a triangle-free
graph on twelve vertices can hold. -/

namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ}

private lemma activeAway61 (G : SimpleGraph (Fin n)) (v : Fin n) (S P : Finset (Fin n))
    (hn : n = 61) (deg : ∀ a, (univ.filter (G.Adj a)).card ≤ 12)
    (size : S.card = 12) (free : Free G S) (stable : Stable G S) (sub : P ⊆ S)
    (q : 9 ≤ P.card) (big : ∀ a ∈ P, 8 ≤ (univ.filter (Active G a)).card) :
    ∃ x ∈ Sᶜ.erase v, ∃ a ∈ S, Active G x a := by
  by_contra! none
  have inside (a) (ha : a ∈ P) : 7 ≤ (S.filter (G.Adj a)).card := by
    have inc : univ.filter (Active G a) ⊆ insert v (S.filter (G.Adj a)) := by
      intro x hx
      obtain ⟨ax,z,az,xz⟩ := (mem_filter.mp hx).2
      by_cases xv : x = v
      · exact mem_insert.mpr (.inl xv)
      have xs : x ∈ S := by
        by_contra out
        exact none x (mem_erase.mpr ⟨xv,mem_compl.mpr out⟩) a (sub ha) ⟨ax.symm,z,xz,az⟩
      exact mem_insert_of_mem (mem_filter.mpr ⟨xs,ax⟩)
    have bound := (big a ha).trans ((card_le_card inc).trans (card_insert_le _ _))
    omega
  have one := (sum_le_sum big).trans (sum_le_sum_of_subset sub)
  have two := (sum_le_sum inside).trans (sum_le_sum_of_subset sub)
  have upper := sum_le_sum (s := S) (fun a _ => deg a)
  rw [sum_const,smul_eq_mul] at one two upper
  have defic := save G S ∅ free stable (empty_subset _)
  rw [card_empty,sum_empty] at defic
  have eq := weighted_exact65 G S free
  omega

lemma pureLimit61 (G : SimpleGraph (Fin n)) (v : Fin n) (S P : Finset (Fin n))
    (hn : n = 61) (cap : ∀ T, Free G T → T.card ≤ 12)
    (deg : ∀ a, (univ.filter (G.Adj a)).card ≤ 12) (size : S.card = 12)
    (free : Free G S) (out : v ∉ S) (sub : P ⊆ S)
    (q : 9 ≤ P.card) (big : ∀ a ∈ P, 8 ≤ (univ.filter (Active G a)).card)
    (defi : 24 ≤ ∑ y ∈ Sᶜ, (4 - weight G S y))
    (excess : (∑ y ∈ Sᶜ.erase v, (weight G S y - 4)) = 0)
    : False := by
  have stable := stableCap65 cap size
  have priv (a : Fin n) (ha : a ∈ S) : ∃ u, Private G S a u :=
    exact_mate G S free stable (by omega) a ha
  have : Nonempty (Fin n) := ⟨v⟩
  choose! f hf using priv
  let R := (Sᶜ.erase v) \ S.image f
  have outs (x : Fin n) (hx : x ∈ R) : x ∉ S :=
    mem_compl.mp (mem_of_mem_erase (mem_sdiff.mp hx).1)
  have wt (x : Fin n) (hx : x ∈ R) : weight G S x = 4 := by
    obtain ⟨h,missing⟩ := mem_sdiff.mp hx
    have upper := single_le_sum (s := Sᶜ.erase v) (f := fun y => weight G S y - 4)
      (fun _ _ => Nat.zero_le _) h
    by_contra ne
    obtain ⟨a,ha,ok⟩ := replace free (stable.1 x (outs x hx)) (by omega)
    have notEq : x ≠ f a := fun e => missing (mem_image.mpr ⟨a,ha,e.symm⟩)
    apply notPrivatePivot61 G S free stable a x (f a) ha (hf a ha) notEq
    exact mem_filter.mpr ⟨mem_of_mem_erase h,ok⟩
  obtain ⟨x,hx,a,ha,hxa⟩ := activeAway61 G v S P hn deg size free stable sub q big
  have remain : x ∈ R := by
    apply mem_sdiff.mpr
    refine ⟨hx,?_⟩
    intro h
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    have eq := (hf b hb).2.2.2 a ha hxa.1
    exact (hf b hb).2.2.1 (eq ▸ hxa)
  have nonzero : 0 < (R.filter fun y => ∃ b ∈ S, Active G y b).card :=
    card_pos.mpr ⟨x,mem_filter.mpr ⟨remain,a,ha,hxa⟩⟩
  have many : 36 ≤ R.card := by
    have subR : Sᶜ.erase v ⊆ R ∪ S.image f := by
      intro y hy
      by_cases m : y ∈ S.image f
      · exact mem_union_right _ m
      exact mem_union_left _ (mem_sdiff.mpr ⟨hy,m⟩)
    have lower := (card_le_card subR).trans (card_union_le _ _)
    rw [card_erase_of_mem (mem_compl.mpr out),card_compl,Fintype.card_fin] at lower
    have : (S.image f).card ≤ S.card := card_image_le
    omega
  have bound := mantel61 G S R S free stable (fun T h => (cap T h).trans_eq size.symm)
    (Subset.refl _) (fun a ha => ⟨f a,hf a ha⟩) outs wt (fun _ _ _ ha _ => ha)
  rw [size] at bound
  omega

end Weighted151.P65

/- Eliminate a non-pure anchor by covering all light rows with few pivots. -/
namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical

private lemma fewRows61 {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (S P : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (cap : ∀ T, Free G T → T.card ≤ S.card)
    (sub : P ⊆ S) (size : S.card = 12) (q : P.card = 9)
    (hn : n = 61) (deg : ∀ a, (univ.filter (G.Adj a)).card ≤ 12) (out : v ∉ S)
    (s u : Fin n) (hs : s ∈ S) (pure : Pure G s) (priv : Private G S s u)
    (part : ∀ a ∈ P, Partner62 G v S s a)
    (support : ∀ a ∈ P, (Q G S a).Nonempty)
    (safe : ∀ a ∈ P, ∀ x, Q G S a = {x} →
      (¬ Active G x a ∨ ∀ b ∈ S, b ≠ a → G.Adj x b → G.Adj a b))
    (excess : (∑ y ∈ Sᶜ.erase v, (weight G S y - 4)) ≤ 1) : False := by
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
    (fun a ha => safe a ha _ (unique a ha))
    (fun a ha b hb => sep a ha b hb _ _ (hm a ha) (hm b hb))
  let D := Sᶜ.erase v
  let B := D.filter fun x => 4 < weight G S x
  have low : B.card ≤ 1 := calc
    _ = ∑ _ ∈ B, (1 : ℕ) := by simp
    _ ≤ ∑ x ∈ B, (weight G S x - 4) := by
      apply sum_le_sum
      intro x hx
      have lt : 4 < weight G S x := (mem_filter.mp hx).2
      omega
    _ ≤ ∑ x ∈ D, (weight G S x - 4) := sum_le_sum_of_subset (filter_subset _ _)
    _ ≤ 1 := excess
  let N := fun a => univ.filter (G.Adj a)
  let L := S \ P
  have lsz : L.card = 3 := by
    rw [show L = S \ P from rfl,card_sdiff_of_subset sub,size,q]
  have small : (L.biUnion N).card ≤ 36 := calc
    _ ≤ ∑ a ∈ L, (N a).card := card_biUnion_le
    _ ≤ ∑ _ ∈ L, (12 : ℕ) := sum_le_sum fun a _ => deg a
    _ = 36 := by rw [sum_const,smul_eq_mul,lsz]
  have inc : D ⊆ B ∪ (L.biUnion N ∪ P.image m) := by
    intro x hx
    by_cases big : 4 < weight G S x
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,big⟩)
    apply mem_union_right
    by_cases near : ∃ a ∈ L, G.Adj x a
    · obtain ⟨a,ha,e⟩ := near
      exact mem_union_left _ (mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨mem_univ _,e.symm⟩⟩)
    have inside (a : Fin n) (ha : a ∈ S) (xa : G.Adj x a) : a ∈ P := by
      by_contra hp
      exact near ⟨a,mem_sdiff.mpr ⟨ha,hp⟩,xa⟩
    obtain ⟨a,ha,e⟩ := all x (mem_compl.mp (mem_of_mem_erase hx)) (le_of_not_gt big) inside
    exact mem_union_right _ (mem_image.mpr ⟨a,ha,e.symm⟩)
  have bound := (card_le_card inc).trans (card_union_le _ _)
  have ub := card_union_le (L.biUnion N) (P.image m)
  have db : D.card = 48 := by
    unfold D
    rw [card_erase_of_mem (mem_compl.mpr out),card_compl,Fintype.card_fin,size,hn]
  have : (P.image m).card ≤ P.card := card_image_le
  omega

lemma nonpure61 {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (S P : Finset (Fin n))
    (hn : n = 61) (cap : ∀ T, Free G T → T.card ≤ 12)
    (deg : ∀ a, (univ.filter (G.Adj a)).card ≤ 12)
    (pos : ∀ x, (univ.filter (Active G x)).card = 0 ∨ 5 ≤ (univ.filter (Active G x)).card)
    (size : S.card = 12) (free : Free G S) (out : v ∉ S)
    (sub : P ⊆ S) (nine : P ⊆ univ.filter (Active G v)) (q : 9 ≤ P.card)
    (small : P.card ≤ 10) (big : ∀ a ∈ P, 8 ≤ (univ.filter (Active G a)).card)
    (links : ∀ s ∈ S \ P, (univ.filter (Active G s)).card = 0 → G.Adj v s)
    (bad : P.card + 24 + (∑ y ∈ Sᶜ.erase v, (weight G S y - 4)) +
       (∑ x ∈ S \ P, (min 4 (univ.filter (Active G x)).card +
         2*(12-(univ.filter (G.Adj x)).card))) <
       15 + (∑ y ∈ Sᶜ, (4 - weight G S y))) :
    ∀ s ∈ S \ P, Pure G s := by
  intro z hz w zw
  let L := S \ P
  let p := fun x => (univ.filter (Active G x)).card
  let f := fun x => min 4 (p x) + 2*(12-(univ.filter (G.Adj x)).card)
  let C := ∑ x ∈ L, f x
  let D := ∑ y ∈ Sᶜ, (4 - weight G S y)
  let E := ∑ y ∈ Sᶜ.erase v, (weight G S y - 4)
  change P.card + 24 + E + C < 15 + D at bad
  have stable := stableCap65 cap size
  have ub := save G S ∅ free stable (empty_subset _)
  rw [sum_empty,card_empty] at ub
  have dh : D ≤ 24 := by unfold D; omega
  have zp : 0 < p z := card_pos.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,zw⟩⟩
  have many : 5 ≤ p z := (pos z).resolve_left (Nat.ne_of_gt zp)
  have fz : 4 ≤ f z := by unfold f; omega
  have cost : 4 ≤ C := fz.trans
    (single_le_sum (s := L) (f := f) (fun _ _ => Nat.zero_le _) hz)
  have forbid (dense : 24 ≤ D) (no : E = 0) : False :=
    pureLimit61 G v S P hn cap deg size free out sub q big dense no
  have qeq : P.card = 9 := by
    rcases small.eq_or_lt with eq|lt
    · exact (forbid (by omega) (by omega)).elim
    · omega
  have deficit : 23 ≤ D := by omega
  have excess : E ≤ 1 := by omega
  have maxcost : C ≤ 5 := by omega
  let I := L.erase z
  have inc : I ⊆ S := (erase_subset _ _).trans sdiff_subset
  have card : I.card = 2 := by
    unfold I L
    rw [card_erase_of_mem hz,card_sdiff_of_subset sub,size,qeq]
  have pick : ∃ s ∈ I, ∃ u, Private G S s u := by
    have lim := save G S I free stable inc
    have miss := charged61 G S I
    have enough : (missed61 G S I).card ≤ 1 := by unfold D at deficit; omega
    by_contra! no
    have all : I ⊆ missed61 G S I := fun a ha =>
      mem_filter.mpr ⟨ha,fun ⟨u,hu⟩ => no a ha u hu⟩
    have := card_le_card all
    omega
  obtain ⟨s,si,u,priv⟩ := pick
  obtain ⟨sz,sl⟩ := mem_erase.mp si
  have st : f s ≤ 1 := by
    have ub' := single_le_sum (s := I) (f := f) (fun _ _ => Nat.zero_le _) si
    have ct : (∑ a ∈ I, f a) + f z = C := sum_erase_add L f hz
    omega
  have full : (univ.filter (G.Adj s)).card = 12 := by
    have := deg s
    unfold f at st
    omega
  have ps : p s = 0 := by
    have dich : p s = 0 ∨ 5 ≤ p s := pos s
    unfold f at st
    omega
  have pure : Pure G s := by
    intro x act
    have gt : 0 < p s := card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,act⟩⟩
    omega
  have part (a) (ha : a ∈ P) : Partner62 G v S s a := by
    obtain ⟨x,hx,_,_,_,choice⟩ := fullLink61 G v S free cap s a (inc si)
      pure (links s sl ps) full (sub ha) (mem_filter.mp (nine ha)).2
    have low : weight G S x - 4 ≤ E := single_le_sum (s := Sᶜ.erase v)
      (f := fun y => weight G S y - 4) (fun _ _ => Nat.zero_le _) hx
    exact choice.resolve_right (by omega)
  have cs : ∀ T, Free G T → T.card ≤ S.card := by rw [size]; exact cap
  have stop := fewRows61 G v S P free stable cs sub size qeq hn deg out
    s u (inc si) pure priv part
  by_cases all : ∀ a ∈ P, ∃ y, Private G S a y
  · refine stop ?_ ?_ excess
    · intro a ha
      obtain ⟨y,hy⟩ := all a ha
      exact ⟨y,priv_Q G S free a y hy⟩
    · intro a ha x eq
      obtain ⟨y,hy⟩ := all a ha
      have mem := priv_Q G S free a y hy
      rw [eq,mem_singleton] at mem
      subst x
      exact .inl hy.2.2.1
  push Not at all
  obtain ⟨a,ha,none⟩ := all
  have miss := charged61 G S P
  have posm : 0 < (missed61 G S P).card :=
    card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,fun ⟨y,hy⟩ => none y hy⟩⟩
  obtain ⟨saved,tight⟩ := save62 G S P free stable sub
  unfold D at deficit
  refine stop ?_ (fun b hb x eq => (tight (by omega) b hb x eq).2) excess
  intro b hb
  by_contra no
  have m : 0 < (P.filter fun a => Q G S a = ∅).card :=
    card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,not_nonempty_iff_eq_empty.mp no⟩⟩
  omega

end Weighted151.P65

/- Count lone contacts at a full set of pure anchors. -/
namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

private noncomputable def loneP61 (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) (x : Fin n) :=
  P.filter fun a => G.Adj x a ∧ ¬ Active G x a

private lemma loneBound61 (G : SimpleGraph (Fin n)) (S P : Finset (Fin n))
    (sub : P ⊆ S) (x : Fin n) : 2 * (loneP61 G P x).card ≤ weight G S x := by
  have inc : loneP61 G P x ∪ S.filter (Active G x) ⊆ S.filter (G.Adj x) := by
    intro a ha
    rcases mem_union.mp ha with h|h
    · exact mem_filter.mpr ⟨sub (mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
    exact mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
  have dis : Disjoint (loneP61 G P x) (S.filter (Active G x)) := disjoint_left.mpr fun _ h h' =>
    (mem_filter.mp h).2.2 (mem_filter.mp h').2
  have bd := card_le_card inc
  rw [card_union_of_disjoint dis] at bd
  unfold weight
  omega

private lemma loneTotal61 (G : SimpleGraph (Fin n)) (Y P : Finset (Fin n))
    (deg : ∀ a, (univ.filter (G.Adj a)).card ≤ 12)
    (big : ∀ a ∈ P, 8 ≤ (univ.filter (Active G a)).card) :
    (∑ x ∈ Y, (loneP61 G P x).card) ≤ 4 * P.card := by
  have bd (a) (ha : a ∈ P) : (Y.filter fun x => G.Adj x a ∧ ¬ Active G x a).card ≤ 4 := by
    let T := Y.filter fun x => G.Adj x a ∧ ¬ Active G x a
    have rev (x) (h : Active G a x) : Active G x a := by
      obtain ⟨ax,z,az,xz⟩ := h
      exact ⟨ax.symm,z,xz,az⟩
    have inc : T ∪ univ.filter (Active G a) ⊆ univ.filter (G.Adj a) := by
      intro x hx
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases mem_union.mp hx with h|h
      · exact (mem_filter.mp h).2.1.symm
      exact (mem_filter.mp h).2.1
    have dis : Disjoint T (univ.filter (Active G a)) := disjoint_left.mpr fun x hx h =>
      (mem_filter.mp hx).2.2 (rev x (mem_filter.mp h).2)
    have le := (card_le_card inc).trans (deg a)
    rw [card_union_of_disjoint dis] at le
    have := big a ha
    change T.card ≤ 4
    omega
  have ub := sum_le_sum bd
  rw [sum_const,smul_eq_mul,mul_comm] at ub
  simp only [loneP61,card_filter] at ub ⊢
  rw [sum_comm]
  exact ub

private lemma pureTotal61 (G : SimpleGraph (Fin n)) (v : Fin n) (S L : Finset (Fin n))
    (vs : ∀ s ∈ L, G.Adj v s) (deg : ∀ a, (univ.filter (G.Adj a)).card ≤ 12) :
    (∑ x ∈ Sᶜ.erase v, (L.filter (G.Adj x)).card) ≤ 11 * L.card := by
  have bd (s) (hs : s ∈ L) : ((Sᶜ.erase v).filter fun x => G.Adj x s).card ≤ 11 := by
    have inc : (Sᶜ.erase v).filter (fun x => G.Adj x s) ⊆ (univ.filter (G.Adj s)).erase v := by
      intro x hx
      obtain ⟨h,e⟩ := mem_filter.mp hx
      exact mem_erase.mpr ⟨(mem_erase.mp h).1,mem_filter.mpr ⟨mem_univ _,e.symm⟩⟩
    have le := card_le_card inc
    rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ _,(vs s hs).symm⟩)] at le
    have := deg s
    omega
  have ub := sum_le_sum bd
  rw [sum_const,smul_eq_mul,mul_comm] at ub
  simp only [card_filter] at ub ⊢
  rw [sum_comm]
  exact ub

private lemma linkTotal61 (G : SimpleGraph (Fin n)) (v : Fin n) (S P L : Finset (Fin n))
    (cap : ∀ T, Free G T → T.card ≤ 12) (free : Free G S) (sub : P ⊆ S) (inc : L ⊆ S)
    (va : P ⊆ univ.filter (Active G v)) (pure : ∀ s ∈ L, Pure G s)
    (vs : ∀ s ∈ L, G.Adj v s) (full : ∀ s ∈ L, (univ.filter (G.Adj s)).card = 12) :
    L.card * P.card ≤ ∑ x ∈ Sᶜ.erase v, (L.filter (G.Adj x)).card * (loneP61 G P x).card := by
  let Y := Sᶜ.erase v
  have bd (s) (hs : s ∈ L) :
      P.card ≤ ∑ x ∈ Y, if G.Adj x s then (loneP61 G P x).card else 0 := by
    have all : P ⊆ (Y.filter fun x => G.Adj x s).biUnion (loneP61 G P) := by
      intro a ha
      obtain ⟨x,hx,sx,xa,no,_⟩ := fullLink61 G v S free cap s a (inc hs) (pure s hs)
        (vs s hs) (full s hs) (sub ha) (mem_filter.mp (va ha)).2
      exact mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨hx,sx.symm⟩,mem_filter.mpr ⟨ha,xa,no⟩⟩
    rw [← sum_filter]
    exact (card_le_card all).trans card_biUnion_le
  have le := sum_le_sum bd
  rw [sum_const,smul_eq_mul,sum_comm] at le
  apply le.trans
  exact sum_le_sum fun x _ => by
    rw [card_filter,sum_mul]
    simp only [ite_mul,one_mul,zero_mul,le_refl]

/-- Charge a row with k pure contacts and j lone P contacts by kj+4.
When k is positive the column sums pay the charge. Otherwise its mate
or its one or two covers account for the remainder. -/
private lemma coverDemand61 (Y B R A : Finset (Fin n)) (k j : Fin n → ℕ) (l q : ℕ)
    (size : Y.card = 48) (ub : ∀ x ∈ Y, j x ≤ 4)
    (links : l*q ≤ ∑ x ∈ Y, k x * j x) (pureSum : ∑ x ∈ Y, k x ≤ 11*l)
    (loneSum : ∑ x ∈ Y, j x ≤ 4*q) (few : B.card ≤ q)
    (mate : ∀ x ∈ B, 1 ≤ j x)
    (rest : ∀ x ∈ Y, k x = 0 → x ∉ B → x ∈ R)
    (two : ∀ x ∈ R, x ∉ A → 2 ≤ j x) :
    l*q + 192 ≤ 7*q + 44*l + 2*(R.card + A.card) := by
  have row (x) (hx : x ∈ Y) :
      k x * j x + 4 ≤ j x + 4*k x + (if x ∈ B then 3 else 0) +
        (if x ∈ R then 2 else 0) + (if x ∈ A then 2 else 0) := by
    by_cases h : k x = 0
    · rw [h,zero_mul]
      by_cases b : x ∈ B
      · rw [if_pos b]
        have := mate x b
        omega
      have m := rest x hx h b
      rw [if_pos m]
      by_cases a : x ∈ A
      · rw [if_pos a]
        omega
      have := two x m a
      omega
    have le := Nat.mul_le_mul_left (k x - 1) (ub x hx)
    have eq : k x = (k x - 1) + 1 := by omega
    have small : k x * j x ≤ j x + 4*k x - 4 := by
      nth_rw 1 [eq]
      rw [Nat.add_mul,one_mul]
      omega
    omega
  have pay (C : Finset (Fin n)) (c : ℕ) : (∑ x ∈ Y, if x ∈ C then c else 0) ≤ C.card * c := by
    rw [← sum_filter,sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_le_card fun _ h => (mem_filter.mp h).2)
  have total := sum_le_sum row
  rw [sum_add_distrib,sum_const,smul_eq_mul,size] at total
  simp only [sum_add_distrib,← mul_sum] at total
  have := pay B 3
  have := pay R 2
  have := pay A 2
  omega

set_option maxHeartbeats 1000000 in
lemma countPure61 (G : SimpleGraph (Fin n)) (v : Fin n) (S P : Finset (Fin n))
    (hn : n = 61) (cap : ∀ T, Free G T → T.card ≤ 12)
    (deg : ∀ a, (univ.filter (G.Adj a)).card ≤ 12)
    (size : S.card = 12) (free : Free G S) (out : v ∉ S) (sub : P ⊆ S)
    (va : P ⊆ univ.filter (Active G v)) (big : ∀ a ∈ P, 8 ≤ (univ.filter (Active G a)).card)
    (pure : ∀ s ∈ S \ P, Pure G s) (vs : ∀ s ∈ S \ P, G.Adj v s)
    (full : ∀ s ∈ S \ P, (univ.filter (G.Adj s)).card = 12)
    (priv : ∀ a ∈ P, ∃ u, Private G S a u)
    (spent : ∀ x ∈ Sᶜ.erase v, 5 ≤ weight G S x → ∃ s ∈ S \ P, G.Adj x s)
    (cases : (P.card = 10 ∧ excess61 G v S ≤ 4) ∨
      (P.card = 9 ∧ excess61 G v S ≤ 3 ∧ ∃ I ⊆ P, I.card = 8 ∧
        ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ∀ u w, Private G S a u → Private G S b w → ¬ G.Adj u w)) :
    False := by
  have stable := stableCap65 cap size
  have limit (T) (h : Free G T) : T.card ≤ S.card := (cap T h).trans_eq size.symm
  have : Nonempty (Fin n) := ⟨v⟩
  choose! f hf using priv
  have priv (a) (ha : a ∈ P) : ∃ u, Private G S a u := ⟨f a,hf a ha⟩
  let L := S \ P
  let Y := Sᶜ.erase v
  let B := P.image f
  let k := fun x => (L.filter (G.Adj x)).card
  let j := fun x => (loneP61 G P x).card
  let R := Y.filter fun x => k x = 0 ∧ x ∉ B
  let A := R.filter fun x => ∃ a ∈ S, Active G x a
  have outside (x) (h : x ∈ R) : x ∉ S :=
    mem_compl.mp (mem_of_mem_erase (mem_filter.mp h).1)
  have no (x) (h : x ∈ R) (s) (hs : s ∈ L) (e : G.Adj x s) : False := by
    have pos : 0 < k x := card_pos.mpr ⟨s,mem_filter.mpr ⟨hs,e⟩⟩
    exact (Nat.ne_of_gt pos) (mem_filter.mp h).2.1
  have near (x) (h : x ∈ R) (a) (ha : a ∈ S) (e : G.Adj x a) : a ∈ P := by
    by_contra ap
    exact no x h a (mem_sdiff.mpr ⟨ha,ap⟩) e
  have wt (x) (h : x ∈ R) : weight G S x = 4 := by
    have small : weight G S x < 5 := by
      by_contra! high
      obtain ⟨s,hs,e⟩ := spent x (mem_filter.mp h).1 high
      exact no x h s hs e
    by_contra ne
    obtain ⟨a,ha,ok⟩ := replace free (stable.1 x (outside x h)) (by omega)
    have pivot : x ∈ Q G S a := mem_filter.mpr ⟨mem_compl.mpr (outside x h),ok⟩
    have pa := near x h a ha (mem_filter.mp (old_block free stable ha pivot).1).2
    have neq : x ≠ f a := fun e => (mem_filter.mp h).2.2 (mem_image.mpr ⟨a,pa,e.symm⟩)
    exact notPrivatePivot61 G S free stable a x (f a) ha (hf a pa) neq pivot
  have two (x) (h : x ∈ R) (na : x ∉ A) : 2 ≤ j x := by
    have inc : S.filter (G.Adj x) ⊆ loneP61 G P x := by
      intro a ha
      obtain ⟨sa,xa⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨near x h a sa xa,xa,fun act => na (mem_filter.mpr ⟨h,a,sa,act⟩)⟩
    have eq := wt x h
    unfold weight at eq
    apply le_trans _ (card_le_card inc)
    omega
  have mate (x) (h : x ∈ B) : 1 ≤ j x := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,(hf a ha).2.1,(hf a ha).2.2.1⟩⟩
  have ub (x) (h : x ∈ Y) : j x ≤ 4 := by
    have ex : excess61 G v S ≤ 4 := cases.elim And.right (fun h => h.2.1.trans (by decide))
    have small : weight G S x - 4 ≤ excess61 G v S :=
      single_le_sum (f := fun y => weight G S y - 4) (fun _ _ => Nat.zero_le _) h
    have := loneBound61 G S P sub x
    unfold j
    omega
  have ys : Y.card = 48 := by
    unfold Y
    rw [card_erase_of_mem (mem_compl.mpr out),card_compl,Fintype.card_fin,size,hn]
  have demand := coverDemand61 Y B R A k j L.card P.card ys ub
    (linkTotal61 G v S P L cap free sub sdiff_subset va pure vs full)
    (pureTotal61 G v S L vs deg) (loneTotal61 G Y P deg big)
    card_image_le mate (fun _ h z u => mem_filter.mpr ⟨h,z,u⟩) two
  have ls : L.card = 12 - P.card := by rw [show L = S \ P from rfl,card_sdiff_of_subset sub,size]
  rw [ls] at demand
  rcases cases with ⟨ten,_⟩|⟨nine,_,I,inc,eight,ind⟩
  · have bd : 4*(R.card + A.card) ≤ P.card * P.card :=
      mantel61 G S R P free stable limit sub priv outside wt near
    rw [ten] at demand bd
    omega
  have bd : R.card + A.card ≤ (P.card - I.card) * I.card :=
    mantelGen61 G S R P free stable limit priv outside wt near I inc (by omega) ind
  rw [nine] at demand bd
  rw [eight] at bd
  omega

end Weighted151.P65

/- All active pivots partner one good pure anchor. -/
namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

/-- Privacy at the partner also suffices to force a lone edge. -/
lemma forcePartnerPrivate61 (G : SimpleGraph (Fin n)) (v : Fin n) (S : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (cap : ∀ T, Free G T → T.card ≤ S.card)
    (s u r z : Fin n) (hs : s ∈ S) (pure : Pure G s) (um : u ∈ Q G S s)
    (hr : Partner62 G v S s r) (priv : Private G S r z) :
    G.Adj u z ∧ ¬ Active G u z := by
  have zm := priv_Q G S free r z priv
  obtain ⟨uz,T,cl,ut,zt,sub⟩ := force62 G v S free stable cap s u r z hs pure um hr zm
  refine ⟨uz,?_⟩
  rintro ⟨_,w,uw,zw⟩
  obtain ⟨b,bt,wb⟩ := misses cl w
  have bu : b ≠ u := fun e => wb (e.symm ▸ uw.symm)
  have bz : b ≠ z := fun e => wb (e.symm ▸ zw.symm)
  have rem := (mem_insert.mp ((mem_insert.mp (sub bt)).resolve_left bu)).resolve_left bz
  obtain ⟨br,bs⟩ := mem_erase.mp (mem_of_mem_erase rem)
  exact br (priv.2.2.2 b bs (cl.1.1 zt bt bz.symm))

/-- If at least nine anchors have harmless mates all joined to one outside
vertex by lone edges, then at least three units of excess are needed. -/
private lemma soloBound61 (G : SimpleGraph (Fin n)) (v : Fin n) (S R : Finset (Fin n))
    (hn : n = 61) (deg : ∀ x, (univ.filter (G.Adj x)).card ≤ 12)
    (size : S.card = 12) (free : Free G S) (stable : Stable G S)
    (cap : ∀ T, Free G T → T.card ≤ S.card) (out : v ∉ S) (sub : R ⊆ S)
    (big : 9 ≤ R.card) (low : excess61 G v S ≤ 2) (u : Fin n)
    (support : ∀ a ∈ R, (Q G S a).Nonempty)
    (lone : ∀ a ∈ R, ∀ x ∈ Q G S a, G.Adj u x ∧ ¬ Active G u x)
    (safe : ∀ a ∈ R, ∀ x, Q G S a = {x} →
      ¬ Active G x a ∨ ∀ b ∈ S, b ≠ a → G.Adj x b → G.Adj a b) : False := by
  have sep (a) (ha : a ∈ R) (b) (hb : b ∈ R)
      (x y : Fin n) (hx : x ∈ Q G S a) (hy : y ∈ Q G S b) : ¬ G.Adj x y := by
    obtain ⟨ux,no⟩ := lone a ha x hx
    exact fun xy => no ⟨ux,y,(lone b hb y hy).1,xy⟩
  have pick (a : Fin n) (ha : a ∈ R) : ∃ x, x ∈ Q G S a := support a ha
  have : Nonempty (Fin n) := ⟨v⟩
  choose! m hm using pick
  have unique (a : Fin n) (ha : a ∈ R) : Q G S a = {m a} := by
    ext x
    rw [mem_singleton]
    refine ⟨?_,fun e => e.symm ▸ hm a ha⟩
    intro hx
    by_contra ne
    exact sep a ha a ha x (m a) hx (hm a ha) (joined stable (sub ha) hx (hm a ha) ne).1
  have all := cover62 G S R free stable cap sub m unique
    (fun a ha => safe a ha _ (unique a ha))
    (fun a ha b hb => sep a ha b hb _ _ (hm a ha) (hm b hb))
  let X := Sᶜ.erase v
  let H := X.filter fun x => 5 ≤ weight G S x
  let N := fun a => univ.filter (G.Adj a)
  let Y := (S \ R).biUnion N
  have count : X.card = 48 := by
    have eq := card_erase_add_one (mem_compl.mpr out)
    rw [card_compl,Fintype.card_fin] at eq
    unfold X
    omega
  have heavy : H.card ≤ excess61 G v S := by
    unfold H excess61
    rw [card_filter]
    apply sum_le_sum
    intro x _
    split <;> omega
  have bound : Y.card ≤ (S \ R).card * 12 := by
    calc
      _ ≤ ∑ a ∈ S \ R, (N a).card := card_biUnion_le
      _ ≤ ∑ _a ∈ S \ R, 12 := sum_le_sum fun a _ => deg a
      _ = _ := by rw [sum_const,smul_eq_mul]
  have incl : X ⊆ (Y ∪ H) ∪ R.image m := by
    intro x hx
    by_cases mem : x ∈ Y
    · exact mem_union_left _ (mem_union_left _ mem)
    by_cases large : 5 ≤ weight G S x
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,large⟩))
    have localize (a : Fin n) (ha : a ∈ S) (xa : G.Adj x a) : a ∈ R := by
      by_contra no
      exact mem (mem_biUnion.mpr ⟨a,mem_sdiff.mpr ⟨ha,no⟩,
        mem_filter.mpr ⟨mem_univ _,xa.symm⟩⟩)
    obtain ⟨a,ha,eq⟩ := all x (mem_compl.mp (mem_of_mem_erase hx)) (by omega) localize
    exact mem_union_right _ (mem_image.mpr ⟨a,ha,eq.symm⟩)
  have cost := (card_le_card incl).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add bound heavy)) card_image_le))
  have := card_sdiff_add_card_eq_card sub
  omega


/-- One good pure anchor cannot partner all nine or ten pivots. If there
are fewer than nine private pivots, the budget is tight, so every pivot
is supported, every singleton mate is harmless, and the good mate is private. -/
lemma solo61 (G : SimpleGraph (Fin n)) (v : Fin n) (S P : Finset (Fin n))
    (hn : n = 61) (deg : ∀ x, (univ.filter (G.Adj x)).card ≤ 12)
    (lo : 9 ≤ P.card) (hi : P.card ≤ 10) (size : S.card = 12)
    (free : Free G S) (stable : Stable G S)
    (cap : ∀ T, Free G T → T.card ≤ S.card) (out : v ∉ S) (sub : P ⊆ S)
    (pure : ∀ s ∈ S \ P, Pure G s) (_adj : ∀ s ∈ S \ P, G.Adj v s)
    (short :
      P.card + 24 + excess61 G v S +
        (∑ x ∈ S \ P, (min 4 (univ.filter (Active G x)).card + 2*deficit61 G x)) <
        15 + ∑ y ∈ Sᶜ, (4 - weight G S y))
    (s : Fin n) (one : (S \ P).filter (Good G S) = {s})
    (part : ∀ a ∈ P, Partner62 G v S s a) : False := by
  have sm : s ∈ (S \ P).filter (Good G S) := by rw [one]; exact mem_singleton_self _
  obtain ⟨sl,good⟩ := mem_filter.mp sm
  have hs := (mem_sdiff.mp sl).1
  have ps := pure s sl
  have ctx := count61 G v S P size free stable sub short
  dsimp only at ctx
  rw [one,card_singleton] at ctx
  obtain ⟨budget,tight⟩ := ctx
  have diff := card_sdiff_add_card_eq_card sub
  have low : excess61 G v S ≤ 2 := by omega
  by_cases many : (missed61 G S P).card + 9 ≤ P.card
  · let R := P \ missed61 G S P
    have inc : R ⊆ P := sdiff_subset
    have big : 9 ≤ R.card := by
      have eq := card_sdiff_add_card_eq_card (show missed61 G S P ⊆ P from filter_subset _ _)
      unfold R
      omega
    have priv (a : Fin n) (ha : a ∈ R) : ∃ x, Private G S a x := by
      by_contra no
      exact (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨inc ha,no⟩)
    have all (a : Fin n) (ha : a ∈ R) (x : Fin n) (hx : x ∈ Q G S a) : Private G S a x := by
      obtain ⟨w,pw⟩ := priv a ha
      by_cases e : x = w
      · exact e.symm ▸ pw
      exact (notPrivatePivot61 G S free stable a x w (sub (inc ha)) pw e hx).elim
    obtain ⟨u,um,_⟩ := good
    apply soloBound61 G v S R hn deg size free stable cap out (inc.trans sub) big low u
    · intro a ha
      obtain ⟨x,px⟩ := priv a ha
      exact ⟨x,priv_Q G S free a x px⟩
    · intro a ha x hx
      exact forcePartnerPrivate61 G v S free stable cap s u a x hs ps um
        (part a (inc ha)) (all a ha x hx)
    intro a ha x eq
    exact Or.inl (all a ha x (by rw [eq]; exact mem_singleton_self _)).2.2.1
  have kc : (P.filter fun a => Q G S a = ∅).card = 0 := by omega
  have hc : ((S \ P).filter fun a => Good G S a ∧ ¬ ∃ u, Private G S a u).card = 0 := by
    omega
  have pr : ∃ u, Private G S s u := by
    by_contra no
    have h : s ∈ (S \ P).filter (fun a => Good G S a ∧ ¬ ∃ u, Private G S a u) :=
      mem_filter.mpr ⟨sl,good,no⟩
    rw [card_eq_zero.mp hc] at h
    exact notMem_empty _ h
  obtain ⟨u,pu⟩ := pr
  have safe := tight (by omega)
  apply soloBound61 G v S P hn deg size free stable cap out sub lo low u
  · intro a ha
    apply nonempty_iff_ne_empty.mpr
    intro no
    have hit : a ∈ P.filter (fun b => Q G S b = ∅) := mem_filter.mpr ⟨ha,no⟩
    rw [card_eq_zero.mp kc] at hit
    exact notMem_empty _ hit
  · intro a ha x hx
    exact force_lone62 G v S free stable cap s u a x hs ps pu (part a ha) hx
  exact fun a ha x eq => (safe a ha x eq).2

end Weighted151.P65

/- With just one good pure anchor it has every active anchor as a partner.
A missing partner costs at least two units of excess at a full anchor.
With a degree deficit instead, at least seventeen distinct pairs must
fit among ten private mates, eight of them mutually nonadjacent. -/

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

private lemma deficitCase61 (G : SimpleGraph (Fin n)) (v : Fin n) (S P : Finset (Fin n))
    (hn : n = 61) (cap : ∀ T, Free G T → T.card ≤ 12)
    (deg : ∀ a, (univ.filter (G.Adj a)).card ≤ 12)
    (size : S.card = 12) (free : Free G S) (out : v ∉ S) (sub : P ⊆ S)
    (va : P ⊆ univ.filter (Active G v)) (vs : ∀ s ∈ S \ P, G.Adj v s)
    (ten : P.card = 10) (priv : ∀ a ∈ P, ∃ u, Private G S a u)
    (s u : Fin n) (sl : s ∈ S \ P) (pure : Pure G s) (mate : Private G S s u)
    (delta : (∑ x ∈ S \ P, deficit61 G x) = 1) (ex : excess61 G v S = 0) : False := by
  have stable := stableCap65 cap size
  have limit (T) (h : Free G T) : T.card ≤ S.card := (cap T h).trans_eq size.symm
  let L := S \ P
  have hs := (mem_sdiff.mp sl).1
  have ls : L.card = 2 := by unfold L; rw [card_sdiff_of_subset sub,size,ten]
  have star : S = univ.filter (G.Adj v) := by
    apply eq_of_subset_of_card_le _ ((deg v).trans_eq size.symm)
    intro a ha
    by_cases ap : a ∈ P
    · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (va ap)).2.1⟩
    exact mem_filter.mpr ⟨mem_univ _,vs a (mem_sdiff.mpr ⟨ha,ap⟩)⟩
  have light (x) (hx : x ∈ Sᶜ.erase v) : weight G S x ≤ 4 := by
    have h : weight G S x - 4 ≤ excess61 G v S :=
      single_le_sum (f := fun y => weight G S y - 4) (fun _ _ => Nat.zero_le _) hx
    omega
  let D := partners62 G v S s
  have many : 9 ≤ D.card := by
    have skip : skipped62 G v S s = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨_,xo,xv,wt,_⟩ := (mem_filter.mp hx).2
      exact (light x (mem_erase.mpr ⟨xv,mem_compl.mpr xo⟩)).not_gt wt
    have ds : deficit61 G s ≤ 1 := (single_le_sum (f := deficit61 G)
      (fun _ _ => Nat.zero_le _) sl).trans_eq delta
    have h := partner_count62 G v S star free stable limit s u hs pure (priv_Q G S free s u mate)
    rw [skip,card_empty] at h
    unfold deficit61 at ds
    unfold D
    omega
  have eight : 8 ≤ (D ∩ P).card := by
    have inc : D \ P ⊆ L.erase s := by
      intro a ha
      obtain ⟨ad,ap⟩ := mem_sdiff.mp ha
      obtain ⟨as',pa⟩ := mem_filter.mp ad
      exact mem_erase.mpr ⟨pa.2.1.symm,mem_sdiff.mpr ⟨as',ap⟩⟩
    have bd := card_le_card inc
    rw [card_erase_of_mem sl,ls] at bd
    have := card_sdiff_add_card_inter D P
    omega
  obtain ⟨I,inc,ic⟩ := exists_subset_card_eq eight
  have ip : I ⊆ P := inc.trans inter_subset_right
  have forced (a) (ha : a ∈ I) (z) (hz : Private G S a z) :
      G.Adj u z ∧ ¬ Active G u z :=
    force_lone62 G v S free stable limit s u a z hs pure mate
      (mem_filter.mp (mem_inter.mp (inc ha)).1).2 (priv_Q G S free a z hz)
  have ind (a) (ha : a ∈ I) (b) (hb : b ∈ I) (_ : a ≠ b) (y z)
      (hy : Private G S a y) (hz : Private G S b z) : ¬ G.Adj y z := by
    obtain ⟨uy,lone⟩ := forced a ha y hy
    exact fun yz => lone ⟨uy,z,(forced b hb z hz).1,yz⟩
  let N := fun a => (univ.filter (G.Adj a)).erase v
  have demand : (L.biUnion N).card ≤ 21 := by
    have eq (a) (ha : a ∈ L) : (N a).card + deficit61 G a = 11 := by
      have le := deg a
      unfold N deficit61
      rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ _,(vs a ha).symm⟩)]
      have : 0 < (univ.filter (G.Adj a)).card :=
        card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,(vs a ha).symm⟩⟩
      omega
    have count := sum_congr (s₂ := L) rfl eq
    rw [sum_add_distrib,sum_const,smul_eq_mul,ls] at count
    change (∑ x ∈ L, deficit61 G x) = 1 at delta
    have upper : (L.biUnion N).card ≤ ∑ a ∈ L, (N a).card := card_biUnion_le
    omega
  have : Nonempty (Fin n) := ⟨v⟩
  choose! f hf using priv
  let Y := Sᶜ.erase v
  let B := P.image f
  let R := Y \ (L.biUnion N ∪ B)
  have outside (x) (h : x ∈ R) : x ∉ S :=
    mem_compl.mp (mem_of_mem_erase (mem_sdiff.mp h).1)
  have near (x) (h : x ∈ R) (a) (ha : a ∈ S) (e : G.Adj x a) : a ∈ P := by
    by_contra ap
    have xv := (mem_erase.mp (mem_sdiff.mp h).1).1
    exact (mem_sdiff.mp h).2 (mem_union_left _ (mem_biUnion.mpr ⟨a,
      mem_sdiff.mpr ⟨ha,ap⟩,mem_erase.mpr ⟨xv,mem_filter.mpr ⟨mem_univ _,e.symm⟩⟩⟩))
  have wt (x) (h : x ∈ R) : weight G S x = 4 := by
    have small := light x (mem_sdiff.mp h).1
    by_contra ne
    obtain ⟨a,ha,ok⟩ := replace free (stable.1 x (outside x h)) (by omega)
    have pivot : x ∈ Q G S a := mem_filter.mpr ⟨mem_compl.mpr (outside x h),ok⟩
    have pa := near x h a ha (mem_filter.mp (old_block free stable ha pivot).1).2
    have neq : x ≠ f a := fun e =>
      (mem_sdiff.mp h).2 (mem_union_right _ (mem_image.mpr ⟨a,pa,e.symm⟩))
    exact notPrivatePivot61 G S free stable a x (f a) ha (hf a pa) neq pivot
  have bd := mantelIndependent61 G S R P free stable limit sub (fun a ha => ⟨f a,hf a ha⟩)
    outside wt near I ip ten ic ind
  have ys : Y.card = 48 := by
    unfold Y
    rw [card_erase_of_mem (mem_compl.mpr out),card_compl,Fintype.card_fin,size,hn]
  have bs : B.card ≤ P.card := card_image_le
  have ub := card_union_le (L.biUnion N) B
  have lb : Y.card - (L.biUnion N ∪ B).card ≤ R.card := le_card_sdiff _ _
  omega

lemma missing61 (G : SimpleGraph (Fin n)) (v : Fin n) (S P : Finset (Fin n))
    (hn : n = 61) (cap : ∀ T, Free G T → T.card ≤ 12)
    (deg : ∀ a, (univ.filter (G.Adj a)).card ≤ 12)
    (size : S.card = 12) (free : Free G S) (out : v ∉ S) (sub : P ⊆ S)
    (va : P ⊆ univ.filter (Active G v)) (big : ∀ a ∈ P, 8 ≤ (univ.filter (Active G a)).card)
    (pure : ∀ s ∈ S \ P, Pure G s) (vs : ∀ s ∈ S \ P, G.Adj v s)
    (q : 9 ≤ P.card) (small : P.card ≤ 10)
    (bad : P.card + 24 + (∑ y ∈ Sᶜ.erase v, (weight G S y - 4)) +
       (∑ x ∈ S \ P, (min 4 (univ.filter (Active G x)).card +
         2*(12-(univ.filter (G.Adj x)).card))) <
       15 + (∑ y ∈ Sᶜ, (4 - weight G S y)))
    (s : Fin n) (only : ((S \ P).filter (Good G S)) = {s}) :
    ∀ a ∈ P, Partner62 G v S s a := by
  obtain ⟨sl,gs⟩ : s ∈ S \ P ∧ Good G S s :=
    mem_filter.mp (show s ∈ (S \ P).filter (Good G S) by rw [only]; exact mem_singleton_self _)
  obtain ⟨saving,_⟩ := count61 G v S P size free (stableCap65 cap size) sub bad
  rw [only,card_singleton,card_sdiff_of_subset sub,size] at saving
  have priv (miss : (missed61 G S P).card = 0) (a) (ha : a ∈ P) :
      ∃ u, Private G S a u := by
    by_contra no
    have hi : 0 < (missed61 G S P).card := card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,no⟩⟩
    omega
  by_cases delta : (∑ x ∈ S \ P, deficit61 G x) = 0
  · have full (x) (hx : x ∈ S \ P) : (univ.filter (G.Adj x)).card = 12 := by
      have le := deg x
      have ds : deficit61 G x ≤ 0 :=
        (single_le_sum (f := deficit61 G) (fun _ _ => Nat.zero_le _) hx).trans_eq delta
      unfold deficit61 at ds
      omega
    intro a ha
    obtain ⟨x,hx,sx,_,_,p|hi⟩ := fullLink61 G v S free cap s a (mem_sdiff.mp sl).1
      (pure s sl) (vs s sl) (full s sl) (sub ha) (mem_filter.mp (va ha)).2
    · exact p
    have ex : weight G S x - 4 ≤ excess61 G v S :=
      single_le_sum (f := fun y => weight G S y - 4) (fun _ _ => Nat.zero_le _) hx
    have spent (y) (hy : y ∈ Sᶜ.erase v) (high : 5 ≤ weight G S y) :
        ∃ t ∈ S \ P, G.Adj y t := by
      by_cases e : x = y
      · exact ⟨s,sl,e ▸ sx.symm⟩
      have ye : y ∈ (Sᶜ.erase v).erase x := mem_erase.mpr ⟨Ne.symm e,hy⟩
      have bd : weight G S y - 4 ≤ ∑ z ∈ (Sᶜ.erase v).erase x, (weight G S z - 4) :=
        single_le_sum (f := fun z => weight G S z - 4) (fun _ _ => Nat.zero_le _) ye
      have eq : (∑ z ∈ (Sᶜ.erase v).erase x, (weight G S z - 4)) +
          (weight G S x - 4) = excess61 G v S :=
        sum_erase_add _ (fun z => weight G S z - 4) hx
      omega
    exact (countPure61 G v S P hn cap deg size free out sub va big pure vs full
      (priv (by omega)) spent (.inl ⟨by omega,by omega⟩)).elim
  have ps : ∃ u, Private G S s u := by
    by_contra no
    have hi : 0 < ((S \ P).filter fun a => Good G S a ∧ ¬ ∃ u, Private G S a u).card :=
      card_pos.mpr ⟨s,mem_filter.mpr ⟨sl,gs,no⟩⟩
    omega
  obtain ⟨u,pu⟩ := ps
  exact (deficitCase61 G v S P hn cap deg size free out sub va vs (by omega)
    (priv (by omega)) s u sl (pure s sl) pu (by omega) (by omega)).elim

end Weighted151.P65

/- Four-for-three exchange across pure anchors. -/
namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

/-- Choose one partner per relevant row, with no reuse of rows or partners. -/
lemma select61 (G : SimpleGraph (Fin n)) (v : Fin n) (S : Finset (Fin n))
    (free : Free G S) (stable : Stable G S)
    (cap : ∀ T, Free G T → T.card ≤ S.card)
    (s u : Fin n) (hs : s ∈ S) (pure : Pure G s) (mate : u ∈ Q G S s) :
    ∃ D : Finset (Fin n), D ⊆ partners62 G v S s ∧
      (univ.filter (G.Adj s)).card ≤ D.card + (skipped62 G v S s).card + 2 ∧
      ∃ g : Fin n → Fin n, Set.InjOn g D ∧ ∀ a ∈ D, Row62 G v S s a (g a) := by
  let N := univ.filter (G.Adj s)
  let X := (N \ {v,u}) \ skipped62 G v S s
  have us := (mem_filter.mp (old_block free stable hs mate).1).2
  have hits (x : Fin n) (hx : x ∈ X) :
      ∃ t ∈ partners62 G v S s, Row62 G v S s t x := by
    obtain ⟨h,keep⟩ := mem_sdiff.mp hx
    obtain ⟨xn,hx⟩ := mem_sdiff.mp h
    rw [mem_insert, mem_singleton, not_or] at hx
    have xs := (mem_filter.mp xn).2.symm
    have out : x ∉ S := by
      exact fun h => pure x (internal_active G S free hs h xs.symm)
    exact find_partner62 free stable hs pure mate hx.1 out xs hx.2 keep
  have : Nonempty (Fin n) := ⟨v⟩
  choose! f hf using hits
  let D := X.image f
  have inject : X.card ≤ D.card := by
    apply card_le_card_of_injOn f
    · exact fun x hx => mem_image_of_mem f hx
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
  have lift (a) (ha : a ∈ D) : ∃ x ∈ X, f x = a := mem_image.mp ha
  choose! g hg using lift
  refine ⟨D,?_,(card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_right inject _)) small)),g,?_,?_⟩
  · intro a ha
    rw [← (hg a ha).2]
    exact (hf _ (hg a ha).1).1
  · intro a ha b hb h
    exact (hg a ha).2.symm.trans ((congrArg f h).trans (hg b hb).2)
  intro a ha
  have r := (hf _ (hg a ha).1).2
  rw [(hg a ha).2] at r
  exact r

section
variable {G : SimpleGraph (Fin n)} {S B : Finset (Fin n)}
    {s t v x y a u w : Fin n}

private lemma noMateEdge61 (hs : s ∈ S) (ps : Pure G s) (st : s ≠ t)
    (wm : w ∈ Q G S t) : ¬ G.Adj w s := by
  intro ws
  exact ps w (internal_active G _ (mem_filter.mp wm).2 (mem_insert_of_mem
    (mem_erase.mpr ⟨st,hs⟩)) (mem_insert_self _ _) ws.symm)

private lemma noRowEdge61 (hs : s ∈ S) (ps : Pure G s) (st : s ≠ t)
    (sa : s ≠ a) (row : Row62 G v S t a y) : ¬ G.Adj y s := by
  intro ys
  obtain ⟨_,_,_,_,ya,prop⟩ := row
  apply ps y
  rcases prop with ⟨_,_,_,more⟩ | more
  · obtain ⟨_,z,yz,sz⟩ := (more s hs st sa ys).2
    exact ⟨ys.symm,z,sz,yz⟩
  exact ⟨ys.symm,a,(more s hs st sa ys).symm,ya⟩

private lemma safeAdd61 (um : u ∈ Q G S s) (ok : Free G B)
    (contact : ∀ z ∈ B, G.Adj u z → z ∈ S.erase s) :
    Free G (insert u B) := by
  by_contra bad
  obtain ⟨C,cl,incl,uc⟩ := blocked ok (Subset.refl _) bad
  apply (mem_filter.mp um).2 C cl
  intro z zc
  by_cases zu : z = u
  · exact mem_insert.mpr (.inl zu)
  exact mem_insert_of_mem (contact z ((mem_insert.mp (incl zc)).resolve_left zu)
    (cl.1.1 uc zc (Ne.symm zu)))


private lemma bothRowsFree61 (free : Free G S) (ps : Pure G s) (pt : Pure G t)
    (rx : Row62 G v S s a x) (ry : Row62 G v S t a y)
    (xy : x ≠ y) (rs : B ⊆ (S.erase s).erase a) (rt : B ⊆ (S.erase t).erase a) :
    Free G (insert y (insert x B)) := by
  have ok : Free G B := fun T cl sub => free T cl (sub.trans (rs.trans
    ((erase_subset _ _).trans (erase_subset _ _))))
  have fx := insert_partner62 ps rx ok (fun _ h => Or.inr (rs h))
  have fy := insert_partner62 pt ry ok (fun _ h => Or.inr (rt h))
  by_contra bad
  obtain ⟨C,cl,inside,yc⟩ := blocked fx (Subset.refl _) bad
  have xc : x ∈ C := by
    by_contra nx
    apply fy C cl
    intro d dc
    rcases mem_insert.mp (inside dc) with h|h
    · exact mem_insert.mpr (.inl h)
    exact mem_insert_of_mem ((mem_insert.mp h).resolve_left (fun e => nx (e ▸ dc)))
  have xa := rx.2.2.2.2.1
  have ya := ry.2.2.2.2.1
  rcases rx.2.2.2.2.2 with left|more
  · exact left.1 ⟨xa,y,cl.1.1 xc yc xy,ya.symm⟩
  obtain ⟨d,dc,ad⟩ := misses cl a
  have dx : d ≠ x := fun e => ad (e.symm ▸ xa.symm)
  have dy : d ≠ y := fun e => ad (e.symm ▸ ya.symm)
  have rem := (mem_insert.mp ((mem_insert.mp (inside dc)).resolve_left dy)).resolve_left dx
  obtain ⟨da,rest⟩ := mem_erase.mp (rs rem)
  obtain ⟨ds,mem⟩ := mem_erase.mp rest
  exact ad (more d mem ds da (cl.1.1 xc dc dx.symm))

end

/-- Four-for-three exchange. Removing both pure anchors and their common
partner makes room for both rows and both mates unless a cross edge exists. -/
lemma crossEdge61 (G : SimpleGraph (Fin n)) (v : Fin n) (S : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (cap : ∀ T, Free G T → T.card ≤ S.card)
    (s u t w a x y : Fin n) (hs : s ∈ S) (ps : Pure G s) (um : u ∈ Q G S s)
    (ht : t ∈ S) (pt : Pure G t) (wm : w ∈ Q G S t) (st : s ≠ t)
    (nonadj : ¬ G.Adj u w) (ha : a ∈ S) (sa : s ≠ a) (ta : t ≠ a)
    (rx : Row62 G v S s a x) (ry : Row62 G v S t a y) :
    G.Adj u y ∨ G.Adj w x := by
  by_contra! no
  have us := (mem_filter.mp (old_block free stable hs um).1).2
  have wt := (mem_filter.mp (old_block free stable ht wm).1).2
  have xs := rx.2.2.2.1
  have yt := ry.2.2.2.1
  have ux : u ≠ x := fun e => rx.2.2.1 (e ▸ um)
  have wy : w ≠ y := fun e => ry.2.2.1 (e ▸ wm)
  have uw : u ≠ w := fun e => noMateEdge61 hs ps st wm (e ▸ us)
  have uy : u ≠ y := fun e => noMateEdge61 ht pt st.symm um (e.symm ▸ yt)
  have wx : w ≠ x := fun e => noMateEdge61 hs ps st wm (e.symm ▸ xs)
  have xy : x ≠ y := fun e => noRowEdge61 hs ps st sa ry (e ▸ xs)
  let R := ((S.erase s).erase t).erase a
  have sub : R ⊆ S := (erase_subset _ _).trans
    ((erase_subset _ _).trans (erase_subset _ _))
  have rs : R ⊆ (S.erase s).erase a := by
    intro z hz
    obtain ⟨za,hz⟩ := mem_erase.mp hz
    exact mem_erase.mpr ⟨za,mem_of_mem_erase hz⟩
  have rt : R ⊆ (S.erase t).erase a := by
    intro z hz
    obtain ⟨za,zh⟩ := mem_erase.mp hz
    exact mem_erase.mpr ⟨za,mem_erase.mpr ⟨(mem_erase.mp zh).1,sub hz⟩⟩
  have fy := bothRowsFree61 free ps pt rx ry xy rs rt
  have fu : Free G (insert u (insert y (insert x R))) := by
    apply safeAdd61 um fy
    intro z hz uz
    rcases mem_insert.mp hz with rfl|h
    · exact (no.1 uz).elim
    rcases mem_insert.mp h with rfl|h
    · exact (separates62 ps us xs uz).elim
    exact mem_of_mem_erase (rs h)
  have fw : Free G (insert w (insert u (insert y (insert x R)))) := by
    apply safeAdd61 wm fu
    intro z hz wz
    rcases mem_insert.mp hz with rfl|h
    · exact (nonadj wz.symm).elim
    rcases mem_insert.mp h with rfl|h
    · exact (separates62 pt wt yt wz).elim
    rcases mem_insert.mp h with rfl|h
    · exact (no.2 wz).elim
    exact mem_of_mem_erase (rt h)
  have xo : x ∉ R := fun h => rx.2.1 (sub h)
  have yo : y ∉ insert x R := fun h => ry.2.1 (sub ((mem_insert.mp h).resolve_left xy.symm))
  have uo : u ∉ insert y (insert x R) := fun h => mem_compl.mp (mem_filter.mp um).1
    (sub ((mem_insert.mp ((mem_insert.mp h).resolve_left uy)).resolve_left ux))
  have wo : w ∉ insert u (insert y (insert x R)) := fun h => mem_compl.mp (mem_filter.mp wm).1
    (sub ((mem_insert.mp ((mem_insert.mp ((mem_insert.mp h).resolve_left
      uw.symm)).resolve_left wy)).resolve_left wx))
  have count : R.card + 1 = ((S.erase s).erase t).card := card_erase_add_one
    (mem_erase.mpr ⟨ta.symm,mem_erase.mpr ⟨sa.symm,ha⟩⟩)
  have one := card_erase_add_one hs
  have two := card_erase_add_one (mem_erase.mpr ⟨st.symm,ht⟩)
  have bound := cap _ fw
  rw [card_insert_of_notMem wo,card_insert_of_notMem uo,card_insert_of_notMem yo,
    card_insert_of_notMem xo] at bound
  omega

section
variable {G : SimpleGraph (Fin n)} {S P D E F : Finset (Fin n)}
    {s t r u w v : Fin n} {f g j : Fin n → Fin n}

/-- Each common partner contributes a distinct element of one of the two
neighbour lists. -/
private lemma crossRows61 (free : Free G S) (stable : Stable G S)
    (cap : ∀ T, Free G T → T.card ≤ S.card)
    (hs : s ∈ S) (ps : Pure G s) (um : u ∈ Q G S s)
    (ht : t ∈ S) (pt : Pure G t) (wm : w ∈ Q G S t) (st : s ≠ t)
    (nonadj : ¬ G.Adj u w) (ds : D ⊆ partners62 G v S s)
    (dt : E ⊆ partners62 G v S t)
    (fi : Set.InjOn f D) (fr : ∀ a ∈ D, Row62 G v S s a (f a))
    (gi : Set.InjOn g E) (gr : ∀ a ∈ E, Row62 G v S t a (g a)) :
    (D ∩ E).card ≤ ((E.image g).filter (G.Adj u)).card +
      ((D.image f).filter (G.Adj w)).card := by
  let A := E.filter (fun a => G.Adj u (g a))
  let B := D.filter (fun a => G.Adj w (f a))
  have sub : D ∩ E ⊆ A ∪ B := by
    intro a ha
    obtain ⟨ad,ae⟩ := mem_inter.mp ha
    obtain ⟨as',sa,_⟩ : Partner62 G v S s a := (mem_filter.mp (ds ad)).2
    have ta := (mem_filter.mp (dt ae)).2.2.1
    rcases crossEdge61 G v S free stable cap s u t w a (f a) (g a) hs ps um ht pt wm st
      nonadj as' sa ta (fr a ad) (gr a ae) with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨ae,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨ad,h⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
  · apply card_le_card_of_injOn g
    · intro a ha
      obtain ⟨ae,h⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_image_of_mem _ ae,h⟩
    intro a ha b hb h
    exact gi (mem_filter.mp ha).1 (mem_filter.mp hb).1 h
  apply card_le_card_of_injOn f
  · intro a ha
    obtain ⟨ad,h⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_image_of_mem _ ad,h⟩
  intro a ha b hb h
  exact fi (mem_filter.mp ha).1 (mem_filter.mp hb).1 h

private lemma crossCapacity61 (free : Free G S) (stable : Stable G S)
    (cap : ∀ T, Free G T → T.card ≤ S.card)
    (deg : ∀ x, (univ.filter (G.Adj x)).card ≤ 12)
    (hs : s ∈ S) (ps : Pure G s) (um : u ∈ Q G S s)
    (ds : D ⊆ partners62 G v S s) (B : Finset (Fin n))
    (ok : ∀ x ∈ B, G.Adj u x ∧ x ∉ S ∧ x ∉ (P ∩ D).biUnion (Q G S)) :
    1 + ((P ∩ D).biUnion (Q G S)).card + B.card ≤ 12 := by
  let A := (P ∩ D).biUnion (Q G S)
  have ns : s ∉ A := by
    intro h
    obtain ⟨a,_,m⟩ := mem_biUnion.mp h
    exact mem_compl.mp (mem_filter.mp m).1 hs
  have dis : Disjoint (insert s A) B := by
    apply Finset.disjoint_left.mpr
    intro x h b
    rcases mem_insert.mp h with rfl|h
    · exact (ok _ b).2.1 hs
    exact (ok _ b).2.2 h
  have sub : insert s A ∪ B ⊆ univ.filter (G.Adj u) := by
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp hx with h|h
    · rcases mem_insert.mp h with rfl|h
      · exact (mem_filter.mp (old_block free stable hs um).1).2
      obtain ⟨a,ha,m⟩ := mem_biUnion.mp h
      have pa := (mem_filter.mp (ds (mem_inter.mp ha).2)).2
      exact (force62 G v S free stable cap s u a x hs ps um pa m).1
    exact (ok x h).1
  have bound := (card_le_card sub).trans (deg u)
  rw [card_union_of_disjoint dis,card_insert_of_notMem ns,add_comm A.card 1] at bound
  exact bound

private lemma crossFresh61 (ht : t ∈ S) (pt : Pure G t) (td : t ∉ D)
    (gr : ∀ a ∈ E, Row62 G v S t a (g a))
    {x : Fin n} (h : x ∈ (E.image g).filter (G.Adj u)) :
    G.Adj u x ∧ x ∉ S ∧ x ∉ (P ∩ D).biUnion (Q G S) := by
  obtain ⟨im,ux⟩ := mem_filter.mp h
  obtain ⟨a,ae,rfl⟩ := mem_image.mp im
  have row := gr a ae
  refine ⟨ux,row.2.1,?_⟩
  intro m
  obtain ⟨b,bp,mb⟩ := mem_biUnion.mp m
  exact noMateEdge61 ht pt (fun e => td (e.symm ▸ (mem_inter.mp bp).2)) mb row.2.2.2.1

end

/-- Two good anchors. Each mate must pay for the anchor itself, for all
distinct mates at its partners in P, and for its share of the cross edges. -/
lemma crossTwo61 (G : SimpleGraph (Fin n)) (v : Fin n) (S P : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (cap : ∀ T, Free G T → T.card ≤ S.card)
    (deg : ∀ x, (univ.filter (G.Adj x)).card ≤ 12)
    (s u t w : Fin n) (hs : s ∈ S) (ps : Pure G s) (um : u ∈ Q G S s)
    (ht : t ∈ S) (pt : Pure G t) (wm : w ∈ Q G S t) (st : s ≠ t)
    (nonadj : ¬ G.Adj u w) (D E : Finset (Fin n))
    (ds : D ⊆ partners62 G v S s) (dt : E ⊆ partners62 G v S t)
    (td : t ∉ D) (se : s ∉ E)
    (fs : ∃ f : Fin n → Fin n, Set.InjOn f D ∧ ∀ a ∈ D, Row62 G v S s a (f a))
    (ft : ∃ g : Fin n → Fin n, Set.InjOn g E ∧ ∀ a ∈ E, Row62 G v S t a (g a)) :
    2 + ((P ∩ D).biUnion (Q G S)).card + ((P ∩ E).biUnion (Q G S)).card +
      (D ∩ E).card ≤ 24 := by
  obtain ⟨f,fi,fr⟩ := fs
  obtain ⟨g,gi,gr⟩ := ft
  have both := crossRows61 free stable cap hs ps um ht pt wm st nonadj ds dt fi fr gi gr
  have first := crossCapacity61 (P := P) free stable cap deg hs ps um ds
    ((E.image g).filter (G.Adj u)) (fun _ h => crossFresh61 ht pt td gr h)
  have second := crossCapacity61 (P := P) free stable cap deg ht pt wm dt
    ((D.image f).filter (G.Adj w)) (fun _ h => crossFresh61 hs ps se fr h)
  omega

private lemma crossDouble61 {G : SimpleGraph (Fin n)} {S P D E F : Finset (Fin n)}
    {s t r u v : Fin n} {g j : Fin n → Fin n}
    (free : Free G S) (stable : Stable G S) (cap : ∀ T, Free G T → T.card ≤ S.card)
    (deg : ∀ x, (univ.filter (G.Adj x)).card ≤ 12)
    (hs : s ∈ S) (ps : Pure G s) (um : u ∈ Q G S s) (ds : D ⊆ partners62 G v S s)
    (ht : t ∈ S) (pt : Pure G t) (td : t ∉ D) (gr : ∀ a ∈ E, Row62 G v S t a (g a))
    (hr : r ∈ S) (pr : Pure G r) (rd : r ∉ D) (jr : ∀ a ∈ F, Row62 G v S r a (j a))
    (tr : t ≠ r) (tf : t ∉ F) :
    1 + ((P ∩ D).biUnion (Q G S)).card + ((E.image g).filter (G.Adj u)).card +
      ((F.image j).filter (G.Adj u)).card ≤ 12 := by
  let X := (E.image g).filter (G.Adj u)
  let Y := (F.image j).filter (G.Adj u)
  have dis : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,ae,ax⟩ := mem_image.mp (mem_filter.mp hx).1
    obtain ⟨b,bf,bx⟩ := mem_image.mp (mem_filter.mp hy).1
    have ta : t ≠ b := fun e => tf (e.symm ▸ bf)
    have nt := noRowEdge61 ht pt tr ta (jr b bf)
    rw [bx,← ax] at nt
    exact nt (gr a ae).2.2.2.1
  rw [add_assoc _ X.card Y.card,← card_union_of_disjoint dis]
  apply crossCapacity61 free stable cap deg hs ps um ds
  intro x hx
  rcases mem_union.mp hx with h|h
  · exact crossFresh61 ht pt td gr h
  exact crossFresh61 hr pr rd jr h

/-- With three good anchors, cross edges from two other lists are distinct
at every mate. This pays for all three pairwise intersections at once. -/
lemma crossThree61 (G : SimpleGraph (Fin n)) (v : Fin n) (S P : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (cap : ∀ T, Free G T → T.card ≤ S.card)
    (deg : ∀ x, (univ.filter (G.Adj x)).card ≤ 12)
    (s u t w r z : Fin n) (hs : s ∈ S) (ps : Pure G s) (um : u ∈ Q G S s)
    (ht : t ∈ S) (pt : Pure G t) (wm : w ∈ Q G S t)
    (hr : r ∈ S) (pr : Pure G r) (zm : z ∈ Q G S r)
    (st : s ≠ t) (sr : s ≠ r) (tr : t ≠ r)
    (uw : ¬ G.Adj u w) (uz : ¬ G.Adj u z) (wz : ¬ G.Adj w z)
    (D E F : Finset (Fin n)) (ds : D ⊆ partners62 G v S s)
    (dt : E ⊆ partners62 G v S t) (dr : F ⊆ partners62 G v S r)
    (td : t ∉ D) (rd : r ∉ D) (se : s ∉ E) (re : r ∉ E) (sf : s ∉ F) (tf : t ∉ F)
    (fs : ∃ f : Fin n → Fin n, Set.InjOn f D ∧ ∀ a ∈ D, Row62 G v S s a (f a))
    (ft : ∃ g : Fin n → Fin n, Set.InjOn g E ∧ ∀ a ∈ E, Row62 G v S t a (g a))
    (fr : ∃ j : Fin n → Fin n, Set.InjOn j F ∧ ∀ a ∈ F, Row62 G v S r a (j a)) :
    3 + ((P ∩ D).biUnion (Q G S)).card + ((P ∩ E).biUnion (Q G S)).card +
      ((P ∩ F).biUnion (Q G S)).card + (D ∩ E).card + (D ∩ F).card + (E ∩ F).card ≤ 36 := by
  obtain ⟨f,fi,fx⟩ := fs
  obtain ⟨g,gi,gx⟩ := ft
  obtain ⟨j,ji,jx⟩ := fr
  have de := crossRows61 free stable cap hs ps um ht pt wm st uw ds dt fi fx gi gx
  have df := crossRows61 free stable cap hs ps um hr pr zm sr uz ds dr fi fx ji jx
  have ef := crossRows61 free stable cap ht pt wm hr pr zm tr wz dt dr gi gx ji jx
  have first := crossDouble61 (P := P) free stable cap deg hs ps um ds
    ht pt td gx hr pr rd jx tr tf
  have second := crossDouble61 (P := P) free stable cap deg ht pt wm dt
    hs ps se fx hr pr re jx sr sf
  have third := crossDouble61 (P := P) free stable cap deg hr pr zm dr
    hs ps sf fx ht pt tf gx st se
  omega

end Weighted151.P65

/- Lists of partners of distinct good pure anchors must intersect
at a pivot with a private mate. This separates the first mates. -/
namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

lemma backLone61 (G : SimpleGraph (Fin n)) (v : Fin n) (S : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (cap : ∀ T, Free G T → T.card ≤ S.card)
    (s u r z : Fin n) (hs : s ∈ S) (pure : Pure G s) (um : u ∈ Q G S s)
    (hr : Partner62 G v S s r) (priv : Private G S r z) : G.Adj u z ∧ ¬ Active G u z := by
  have zm := priv_Q G S free r z priv
  obtain ⟨uz,T,cl,ut,zt,sub⟩ := force62 G v S free stable cap s u r z hs pure um hr zm
  refine ⟨uz,?_⟩
  rintro ⟨_,w,uw,zw⟩
  have sub' : T ⊆ insert z (insert u ((S.erase s).erase r)) := by
    rw [insert_comm,erase_right_comm]
    exact sub
  obtain ⟨b,bm,br,_⟩ := trace62 cl zt ut sub' zw uw
  exact br (priv.2.2.2 b (mem_filter.mp bm).1 (mem_filter.mp bm).2)

lemma skipTwo61 (G : SimpleGraph (Fin n)) (v : Fin n) (S : Finset (Fin n))
    (s t : Fin n) (hs : s ∈ S) (ps : Pure G s) (ht : t ∈ S) (pt : Pure G t) (st : s ≠ t) :
    (skipped62 G v S s).card + (skipped62 G v S t).card ≤ excess61 G v S := by
  have sub : ({s,t} : Finset (Fin n)) ⊆ S := insert_subset hs (singleton_subset_iff.mpr ht)
  have pure : ∀ a ∈ ({s,t} : Finset (Fin n)), Pure G a := by simp [ps,pt]
  have m := (skip62 G v S {s,t} sub pure).1 (by simp [st])
  simpa [st,excess61] using m

lemma defSum61 (G : SimpleGraph (Fin n)) (L : Finset (Fin n))
    (s t : Fin n) (hs : s ∈ L) (ht : t ∈ L) (st : s ≠ t) :
    deficit61 G s + deficit61 G t ≤ ∑ x ∈ L, deficit61 G x := by
  have sub : ({s,t} : Finset (Fin n)) ⊆ L := insert_subset hs (singleton_subset_iff.mpr ht)
  simpa [st] using sum_le_sum_of_subset (f := deficit61 G) sub

lemma apart61 (G : SimpleGraph (Fin n)) (v : Fin n) (S P : Finset (Fin n))
    (size : S.card = 12) (free : Free G S) (stable : Stable G S)
    (cap : ∀ T, Free G T → T.card ≤ S.card)
    (small : (S \ P).card ≤ 3)
    (cost : (missed61 G S P).card + excess61 G v S +
        (∑ x ∈ S \ P, deficit61 G x) ≤ 5)
    (s u t w : Fin n) (hs : s ∈ S \ P) (ps : Pure G s) (um : u ∈ Q G S s)
    (light : weight G S u ≤ 3)
    (ht : t ∈ S \ P) (pt : Pure G t) (wm : w ∈ Q G S t) (st : s ≠ t) :
    ¬ Partner62 G v S s t ∧ ¬ G.Adj u w := by
  have sm := (mem_sdiff.mp hs).1
  have tm := (mem_sdiff.mp ht).1
  obtain ⟨D,ds,bd,_⟩ := select61 G v S free stable cap s u sm ps um
  obtain ⟨E,et,be,_⟩ := select61 G v S free stable cap t w tm pt wm
  have sk := skipTwo61 G v S s t sm ps tm pt st
  have df := defSum61 G (S \ P) s t hs ht st
  have cmb := card_union_add_card_inter D E
  have ub := card_le_card (union_subset (ds.trans (filter_subset _ _))
    (et.trans (filter_subset _ _)))
  have somePivot : ∃ r ∈ D ∩ E, ∃ z, Private G S r z := by
    by_contra! none
    have subset : D ∩ E ⊆ (S \ P).erase s ∪ missed61 G S P := by
      intro r h
      have sr := (mem_filter.mp (ds (mem_inter.mp h).1)).2
      by_cases rp : r ∈ P
      · exact mem_union_right _ (mem_filter.mpr ⟨rp,fun ⟨z,hz⟩ => none r h z hz⟩)
      exact mem_union_left _ (mem_erase.mpr ⟨sr.2.1.symm,mem_sdiff.mpr ⟨sr.1,rp⟩⟩)
    have low := (card_le_card subset).trans (card_union_le _ _)
    have er := card_erase_of_mem hs
    unfold deficit61 at df cost
    omega
  obtain ⟨r,h,z,priv⟩ := somePivot
  have sr := (mem_filter.mp (ds (mem_inter.mp h).1)).2
  have tr := (mem_filter.mp (et (mem_inter.mp h).2)).2
  obtain ⟨uz,lone⟩ := backLone61 G v S free stable cap s u r z sm ps um sr priv
  have wz := (backLone61 G v S free stable cap t w r z tm pt wm tr priv).1
  exact ⟨exclude62_pair G v S free stable cap s u t w r z sm ps um light tm pt wm
    sr tr (priv_Q G S free r z priv),fun uw => lone ⟨uz,w,uw,wz.symm⟩⟩


lemma listCount61 (G : SimpleGraph (Fin n)) (S P D : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (sub : P ⊆ S) :
    let I := (P ∩ D).biUnion (Q G S)
    let C := missed61 G S P
    let K := P.filter fun a => Q G S a = ∅
    (P ∩ D).card ≤ I.card + C.card ∧
      ((P ∩ D).card = I.card + C.card → K.card = 0 → C.card = 0) := by
  intro I C K
  let R := (P ∩ D) \ C
  have get (a : Fin n) (ha : a ∈ R) : ∃ u, Private G S a u := by
    obtain ⟨h,hn⟩ := mem_sdiff.mp ha
    exact by_contradiction fun no => hn (mem_filter.mpr ⟨(mem_inter.mp h).1,no⟩)
  choose! f hf using get
  have pivot {a : Fin n} (h : a ∈ R) : a ∈ P ∩ D := (mem_sdiff.mp h).1
  have inj : Set.InjOn f R := by
    intro a ha b hb eq
    exact (hf b hb).2.2.2 a (sub (mem_inter.mp (pivot ha)).1) (eq ▸ (hf a ha).2.1)
  have into : R.image f ⊆ I := by
    intro u hu
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    exact mem_biUnion.mpr ⟨a,pivot ha,priv_Q G S free a _ (hf a ha)⟩
  have ce := card_image_of_injOn inj
  have ci := card_le_card into
  have lit := card_le_card (inter_subset_right (s₁ := P ∩ D) (s₂ := C))
  have dec : R.card + ((P ∩ D) ∩ C).card = (P ∩ D).card := card_sdiff_add_card_inter _ _
  refine ⟨by omega,?_⟩
  intro eq k
  have allC : (P ∩ D) ∩ C = C := eq_of_subset_of_card_le inter_subset_right (by omega)
  have allI : R.image f = I := eq_of_subset_of_card_le into (by omega)
  by_contra pos
  obtain ⟨c,hc⟩ := card_pos.mp (Nat.pos_of_ne_zero pos)
  have cm := (mem_inter.mp (show c ∈ (P ∩ D) ∩ C from allC.symm ▸ hc)).1
  have cp := (mem_inter.mp cm).1
  have ne : (Q G S c).Nonempty := by
    by_contra! zero
    have mk : c ∈ K := mem_filter.mpr ⟨cp,zero⟩
    have posk := card_pos.mpr ⟨c,mk⟩
    omega
  obtain ⟨x,xm⟩ := ne
  have xi : x ∈ I := mem_biUnion.mpr ⟨c,cm,xm⟩
  rw [← allI] at xi
  obtain ⟨a,ha,rfl⟩ := mem_image.mp xi
  have ca := (hf a ha).2.2.2 c (sub cp) (mem_filter.mp (old_block free stable (sub cp) xm).1).2
  exact (mem_sdiff.mp ha).2 (ca ▸ hc)


lemma chooseLists61 (G : SimpleGraph (Fin n)) (v : Fin n) (S P T : Finset (Fin n))
    (size : S.card = 12) (free : Free G S) (stable : Stable G S)
    (cap : ∀ R, Free G R → R.card ≤ S.card)
    (small : (S \ P).card ≤ 3)
    (cost : (missed61 G S P).card + excess61 G v S +
        (∑ x ∈ S \ P, deficit61 G x) ≤ 5)
    (inc : T ⊆ S \ P) (pure : ∀ s ∈ T, Pure G s) (good : ∀ s ∈ T, Good G S s)
    (s : Fin n) (hs : s ∈ T) :
    ∃ u ∈ Q G S s, weight G S u ≤ 3 ∧ ∃ D : Finset (Fin n),
      D ⊆ partners62 G v S s ∧
      (univ.filter (G.Adj s)).card ≤ D.card + (skipped62 G v S s).card + 2 ∧
      D ⊆ S \ T ∧ D.card + T.card ≤ (P ∩ D).card + (S \ P).card ∧
      ∃ f : Fin n → Fin n, Set.InjOn f D ∧ ∀ a ∈ D, Row62 G v S s a (f a) := by
  obtain ⟨u,um,light⟩ := good s hs
  have sm := (mem_sdiff.mp (inc hs)).1
  obtain ⟨D,ds,bd,f⟩ := select61 G v S free stable cap s u sm (pure s hs) um
  have sub : D ⊆ S \ T := by
    intro t ht
    have rel := (mem_filter.mp (ds ht)).2
    refine mem_sdiff.mpr ⟨rel.1,?_⟩
    intro tm
    obtain ⟨w,wm,_⟩ := good t tm
    exact (apart61 G v S P size free stable cap small cost s u t w (inc hs)
      (pure s hs) um light (inc tm) (pure t tm) wm rel.2.1).1 rel
  refine ⟨u,um,light,D,ds,bd,sub,?_,f⟩
  have missing : D \ P ⊆ (S \ P) \ T := by
    intro a h
    obtain ⟨ad,ap⟩ := mem_sdiff.mp h
    obtain ⟨aS,aT⟩ := mem_sdiff.mp (sub ad)
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨aS,ap⟩,aT⟩
  have bound := card_le_card missing
  have part := card_sdiff_add_card_inter D P
  rw [inter_comm] at part
  rw [card_sdiff_of_subset inc] at bound
  have := card_le_card inc
  omega

lemma joint61 (S T D E : Finset (Fin n)) (size : S.card = 12) (sub : T ⊆ S)
    (a : D ⊆ S \ T) (b : E ⊆ S \ T) :
    D.card + E.card + T.card ≤ 12 + (D ∩ E).card := by
  have bd := card_le_card (union_subset a b)
  rw [card_sdiff_of_subset sub] at bd
  have := card_le_card sub
  have := card_union_add_card_inter D E
  omega

end Weighted151.P65

/- Two consequences of equality in the missed-partner bound. -/
namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

/-- If omissions at these two pure anchors exhaust the excess, every
positive-excess row sees at least one anchor outside P. -/
lemma spent61 (G : SimpleGraph (Fin n)) (v : Fin n) (S P : Finset (Fin n))
    (s t : Fin n) (hs : s ∈ S \ P) (ht : t ∈ S \ P) (ne : s ≠ t)
    (ps : Pure G s) (pt : Pure G t)
    (eq : (skipped62 G v S s).card + (skipped62 G v S t).card = excess61 G v S) :
    ∀ x ∈ Sᶜ.erase v, 5 ≤ weight G S x → ∃ a ∈ S \ P, G.Adj x a := by
  let T : Finset (Fin n) := {s,t}
  have sub : T ⊆ S \ P := insert_subset hs (singleton_subset_iff.mpr ht)
  have pure (a) (ha : a ∈ T) : Pure G a := by
    simp only [T,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact ps
    exact pt
  let k := fun x => (T.filter fun a => x ∈ skipped62 G v S a).card
  have inc (a) (_ : a ∈ T) : skipped62 G v S a ⊆ Sᶜ.erase v := by
    intro x hx
    obtain ⟨_,xs,xv,_⟩ := (mem_filter.mp hx).2
    exact mem_erase.mpr ⟨xv,mem_compl.mpr xs⟩
  have paid : (∑ x ∈ Sᶜ.erase v, k x) = excess61 G v S := by
    unfold k
    rw [Block151.flip_mem (skipped62 G v S) inc]
    unfold T
    rw [sum_pair ne,eq]
  have bd (x) (_ : x ∈ Sᶜ.erase v) : k x ≤ weight G S x - 4 :=
    (skip_row62 G v S T (sub.trans sdiff_subset) pure x).1 (card_pair ne).le
  intro x hx high
  have pos : 0 < k x := by
    by_contra! no
    have small := sum_lt_sum bd ⟨x,hx,by omega⟩
    exact paid.not_lt small
  obtain ⟨a,ha⟩ := card_pos.mp pos
  obtain ⟨at',skipped⟩ := mem_filter.mp ha
  exact ⟨a,sub at',(mem_filter.mp skipped).2.1.symm⟩

/-- A good pure anchor forces private mates at its partners to be independent. -/
lemma eight61 (G : SimpleGraph (Fin n)) (v : Fin n) (S P : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (cap : ∀ T, Free G T → T.card ≤ S.card)
    (s : Fin n) (hs : s ∈ S) (ps : Pure G s) (good : Good G S s)
    (D : Finset (Fin n)) (inc : D ⊆ partners62 G v S s) (many : 8 ≤ (P ∩ D).card) :
    ∃ I ⊆ P, I.card = 8 ∧
      ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ∀ u w, Private G S a u → Private G S b w → ¬ G.Adj u w := by
  obtain ⟨I,sub,size⟩ := exists_subset_card_eq many
  obtain ⟨y,ym,_⟩ := good
  have edge (a) (ha : a ∈ I) (u) (pa : Private G S a u) :=
    force62 G v S free stable cap s y a u hs ps ym
      (mem_filter.mp (inc (mem_inter.mp (sub ha)).2)).2 (priv_Q G S free a u pa)
  refine ⟨I,sub.trans inter_subset_left,size,?_⟩
  intro a ha b hb _ u w pu pw uw
  obtain ⟨_,T,cl,yt,ut,within⟩ := edge a ha u pu
  have yw := (edge b hb w pw).1
  obtain ⟨c,ct,wc⟩ := misses cl w
  have cy : c ≠ y := fun e => wc (e.symm ▸ yw.symm)
  have cu : c ≠ u := fun e => wc (e.symm ▸ uw.symm)
  have mem := mem_of_mem_erase ((mem_insert.mp
    ((mem_insert.mp (within ct)).resolve_left cy)).resolve_left cu)
  exact (mem_erase.mp mem).1 (pu.2.2.2 c (mem_of_mem_erase mem) (cl.1.1 ut ct cu.symm))

end Weighted151.P65

/- With several good anchors, the lists of selected partners and the lists
of mates at those partners both have to fit the same degree budget. -/
namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

set_option maxHeartbeats 800000 in
lemma threeGood61 (G : SimpleGraph (Fin n)) (v : Fin n) (S P T : Finset (Fin n))
    (size : S.card = 12) (free : Free G S) (stable : Stable G S)
    (cap : ∀ R, Free G R → R.card ≤ S.card) (deg : ∀ x, (univ.filter (G.Adj x)).card ≤ 12)
    (sub : P ⊆ S) (q : 9 ≤ P.card) (small : P.card ≤ 10)
    (inc : T ⊆ S \ P) (pure : ∀ s ∈ T, Pure G s) (good : ∀ s ∈ T, Good G S s)
    (bound : P.card + 2*((S \ P).card - T.card) + (missed61 G S P).card +
        (P.filter fun a => Q G S a = ∅).card + excess61 G v S +
        2*(∑ x ∈ S \ P, deficit61 G x) ≤ 14)
    (three : T.card = 3) : False := by
  have len := card_sdiff_of_subset sub
  have mx : (S \ P).card ≤ 3 := by omega
  have cost : (missed61 G S P).card + excess61 G v S + (∑ x ∈ S \ P, deficit61 G x) ≤ 5 :=
    by omega
  have build := chooseLists61 G v S P T size free stable cap mx cost inc pure good
  have ts : T ⊆ S := inc.trans sdiff_subset
  have apart := apart61 G v S P size free stable cap mx cost
  have join := joint61 S T (size := size) (sub := ts)
  have count (D) := listCount61 G S P D free stable sub
  have omit' (D : Finset (Fin n)) (a) (h : D ⊆ S \ T) (ha : a ∈ T) : a ∉ D :=
    fun ha' => (mem_sdiff.mp (h ha')).2 ha
  obtain ⟨s,t,r,st,sr,tr,eq⟩ := card_eq_three.mp three
  have hs : s ∈ T := by simp [eq]
  have ht : t ∈ T := by simp [eq]
  obtain ⟨u,um,lu,D,ds,bd,dsub,db,f⟩ := build s hs
  obtain ⟨w,wm,lw,E,et,be,esub,eb,g⟩ := build t ht
  have uw := (apart s u t w (inc hs) (pure s hs) um lu (inc ht) (pure t ht) wm st).2
  have ce := (count E).1
  have de := join D E dsub esub
  have hr : r ∈ T := by simp [eq]
  obtain ⟨z,zm,_,F,fr,bf,fsub,fb,j⟩ := build r hr
  have uz := (apart s u r z (inc hs) (pure s hs) um lu (inc hr) (pure r hr) zm sr).2
  have wz := (apart t w r z (inc ht) (pure t ht) wm lw (inc hr) (pure r hr) zm tr).2
  have cd := (count D).1
  have cf := (count F).1
  have df := join D F dsub fsub
  have ef := join E F esub fsub
  have cross := crossThree61 G v S P free stable cap deg s u t w r z
    (ts hs) (pure s hs) um (ts ht) (pure t ht) wm (ts hr) (pure r hr) zm st sr tr uw uz wz
    D E F ds et fr (omit' D t dsub ht) (omit' D r dsub hr)
    (omit' E s esub hs) (omit' E r esub hr) (omit' F s fsub hs) (omit' F t fsub ht) f g j
  have sk := (skip62 G v S T ts pure).2.1
  have tot := sum_le_sum_of_subset (f := deficit61 G) inc
  change 2 * (∑ x ∈ T, (skipped62 G v S x).card) ≤ 3 * excess61 G v S at sk
  simp only [eq,sum_insert (show s ∉ ({t,r} : Finset (Fin n)) by simp [st,sr]),
    sum_insert (show t ∉ ({r} : Finset (Fin n)) by simp [tr]),sum_singleton] at sk tot
  have ds1 : 10 ≤ D.card + (skipped62 G v S s).card + deficit61 G s := by
    unfold deficit61
    clear * - bd
    omega
  have et1 : 10 ≤ E.card + (skipped62 G v S t).card + deficit61 G t := by
    unfold deficit61
    clear * - be
    omega
  have fr1 : 10 ≤ F.card + (skipped62 G v S r).card + deficit61 G r := by
    unfold deficit61
    clear * - bf
    omega
  have lower : 45 + 3*(missed61 G S P).card ≤ 2*(D.card + E.card + F.card) := by
    clear * - ds1 et1 fr1 sk tot cost
    omega
  have cap' : 3*(D.card + E.card + F.card) ≤ 60 + 3*(missed61 G S P).card := by
    clear * - cross de df ef db eb fb mx three cd ce cf
    linarith only [cross,de,df,ef,db,eb,fb,mx,three,cd,ce,cf]
  clear * - lower cap'
  omega

lemma fullPaid61 (G : SimpleGraph (Fin n)) (S P : Finset (Fin n))
    (deg : ∀ x, (univ.filter (G.Adj x)).card ≤ 12)
    (d : (∑ x ∈ S \ P, deficit61 G x) = 0) (c : (missed61 G S P).card = 0) :
    (∀ s ∈ S \ P, (univ.filter (G.Adj s)).card = 12) ∧ (∀ a ∈ P, ∃ u, Private G S a u) := by
  constructor
  · intro s hs
    have m := single_le_sum (f := deficit61 G) (fun a _ => Nat.zero_le _) hs
    rw [d] at m
    unfold deficit61 at m
    have := deg s
    omega
  intro a ha
  by_contra fail
  have m : a ∈ missed61 G S P := mem_filter.mpr ⟨ha,fail⟩
  exact (card_pos.mpr ⟨a,m⟩).ne' c

set_option maxHeartbeats 800000 in
lemma twoGood61 (G : SimpleGraph (Fin n)) (v : Fin n) (S P T : Finset (Fin n))
    (size : S.card = 12) (free : Free G S) (stable : Stable G S)
    (cap : ∀ R, Free G R → R.card ≤ S.card) (deg : ∀ x, (univ.filter (G.Adj x)).card ≤ 12)
    (sub : P ⊆ S) (q : 9 ≤ P.card) (small : P.card ≤ 10)
    (inc : T ⊆ S \ P) (pure : ∀ s ∈ T, Pure G s) (good : ∀ s ∈ T, Good G S s)
    (bound : P.card + 2*((S \ P).card - T.card) + (missed61 G S P).card +
        (P.filter fun a => Q G S a = ∅).card + excess61 G v S +
        2*(∑ x ∈ S \ P, deficit61 G x) ≤ 14)
    (hn : n = 61) (out : v ∉ S) (va : P ⊆ univ.filter (Active G v))
    (big : ∀ a ∈ P, 8 ≤ (univ.filter (Active G a)).card)
    (pu : ∀ s ∈ S \ P, Pure G s) (vs : ∀ s ∈ S \ P, G.Adj v s)
    (two : T.card = 2) : False := by
  have len := card_sdiff_of_subset sub
  have mx : (S \ P).card ≤ 3 := by omega
  have cost : (missed61 G S P).card + excess61 G v S + (∑ x ∈ S \ P, deficit61 G x) ≤ 5 :=
    by omega
  have build := chooseLists61 G v S P T size free stable cap mx cost inc pure good
  have ts : T ⊆ S := inc.trans sdiff_subset
  have apart := apart61 G v S P size free stable cap mx cost
  have join := joint61 S T (size := size) (sub := ts)
  have count (D) := listCount61 G S P D free stable sub
  have omit' (D : Finset (Fin n)) (a) (h : D ⊆ S \ T) (ha : a ∈ T) : a ∉ D :=
    fun ha' => (mem_sdiff.mp (h ha')).2 ha
  obtain ⟨s,t,st,eq⟩ := card_eq_two.mp two
  have hs : s ∈ T := by simp [eq]
  have ht : t ∈ T := by simp [eq]
  obtain ⟨u,um,lu,D,ds,bd,dsub,db,f⟩ := build s hs
  obtain ⟨w,wm,lw,E,et,be,esub,eb,g⟩ := build t ht
  have uw := (apart s u t w (inc hs) (pure s hs) um lu (inc ht) (pure t ht) wm st).2
  have ce := (count E).1
  have de := join D E dsub esub
  obtain ⟨cd,tight⟩ := count D
  have cross := crossTwo61 G v S P free stable cap deg s u t w (ts hs) (pure s hs) um
    (ts ht) (pure t ht) wm st uw D E ds et (omit' D t dsub ht) (omit' E s esub hs) f g
  have sk := skipTwo61 G v S s t (ts hs) (pure s hs) (ts ht) (pure t ht) st
  have df := defSum61 G (S \ P) s t (inc hs) (inc ht) st
  have total : 20 ≤ D.card + E.card + (skipped62 G v S s).card + (skipped62 G v S t).card +
      (∑ x ∈ S \ P, deficit61 G x) := by
    have sum : 20 ≤ D.card + E.card + (skipped62 G v S s).card + (skipped62 G v S t).card +
        (deficit61 G s + deficit61 G t) := by
      clear * - bd be
      unfold deficit61
      omega
    exact sum.trans (Nat.add_le_add_left df _)
  have lower : (S \ P).card + P.card = 12 ∧ 2 ≤ (S \ P).card := by omega
  have lim : D.card + E.card + P.card ≤ 26 + (missed61 G S P).card := by
    linarith only [cross,de,db,eb,cd,ce,two,lower.1]

  have tight' : D.card + E.card + P.card = 26 + (missed61 G S P).card ∧
      (P.filter fun a => Q G S a = ∅).card = 0 ∧
      (∑ x ∈ S \ P, deficit61 G x) = 0 ∧
      (skipped62 G v S s).card + (skipped62 G v S t).card = excess61 G v S := by
    clear * - total lim sk bound two lower
    omega
  obtain ⟨a,k,d,spent⟩ := tight'
  have c := tight (by linarith only [cross,de,db,eb,cd,ce,two,lower.1,a]) k
  obtain ⟨full,priv⟩ := fullPaid61 G S P deg d c
  have paid := spent61 G v S P s t (inc hs) (inc ht) st (pure s hs) (pure t ht) spent
  have cap' : ∀ T, Free G T → T.card ≤ 12 := size ▸ cap
  apply countPure61 G v S P hn cap' deg size free out sub va big pu vs full priv paid
  by_cases ten : P.card = 10
  · exact Or.inl ⟨ten,by omega⟩
  refine Or.inr ⟨by omega,by omega,?_⟩
  have enough : 8 ≤ (P ∩ D).card ∨ 8 ≤ (P ∩ E).card := by
    clear * - q small ten db eb two lower a c
    omega
  rcases enough with many|many
  · exact eight61 G v S P free stable cap s (ts hs) (pure s hs) (good s hs) D ds many
  exact eight61 G v S P free stable cap t (ts ht) (pure t ht) (good t ht) E et many

end Weighted151.P65

open Finset Weighted151 Weighted151.P65
open scoped Classical

set_option maxHeartbeats 500000 in
theorem OMA.solution : OMA.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro n G v S P _V _N _A _p _free _w hn cap deg pos q small star
  have eq (T : Finset (Fin n)) (x : Fin n) :
      T.filter (_A x) = T.filter (Active G x) := by
    ext y
    simp only [mem_filter]
    rfl
  obtain ⟨size,free,out,sub,va,big,links⟩ := star
  simp only [_w,_p,_N,eq] at pos va big links ⊢
  by_contra! bad
  have stable := stableCap65 (G := G) cap size
  have limit (T) (h : Free G T) : T.card ≤ S.card := (cap T h).trans_eq size.symm
  have pure := nonpure61 G v S P hn cap deg pos size free out sub va q small big links bad
  have vs (a) (h : a ∈ S \ P) : G.Adj v a := by
    apply links a h
    exact card_eq_zero.mpr (eq_empty_of_forall_notMem fun _ m => pure a h _ (mem_filter.mp m).2)
  let T := (S \ P).filter (Good G S)
  have inc : T ⊆ S \ P := filter_subset _ _
  have pu (s) (hs : s ∈ T) := pure s (inc hs)
  have good (s) (hs : s ∈ T) : Good G S s := (mem_filter.mp hs).2
  have b := (count61 G v S P size free stable sub bad).1
  have bound : P.card + 2*((S \ P).card - T.card) + (missed61 G S P).card +
      (P.filter fun a => Q G S a = ∅).card + excess61 G v S +
      2*(∑ x ∈ S \ P, deficit61 G x) ≤ 14 := by
    unfold T
    clear * - b
    omega
  have len := card_sdiff_of_subset sub
  have cnt := card_le_card inc
  have cases : T.card = 3 ∨ T.card = 2 ∨ T.card = 1 ∨ T.card = 0 := by omega
  rcases cases with three|two|one|zero
  · exact threeGood61 G v S P T size free stable limit deg sub q small inc pu good bound three
  · exact twoGood61 G v S P T size free stable limit deg sub q small inc pu good bound
      hn out va big pure vs two
  · obtain ⟨s,only⟩ := card_eq_one.mp one
    have part := missing61 G v S P hn cap deg size free out sub va big pure vs q small bad s only
    exact solo61 G v S P hn deg q small size free stable limit out sub pure vs bad s only part
  have ten : P.card = 10 := by omega
  have spent : excess61 G v S = 0 := by omega
  obtain ⟨full,priv⟩ := fullPaid61 G S P deg (by omega) (by omega)
  apply countPure61 G v S P hn cap deg size free out sub va big pure vs full priv _
    (Or.inl ⟨ten,by omega⟩)
  intro x hx hx'
  have m := single_le_sum (f := fun x => weight G S x - 4) (fun _ _ => Nat.zero_le _) hx
  unfold excess61 at spent
  omega

