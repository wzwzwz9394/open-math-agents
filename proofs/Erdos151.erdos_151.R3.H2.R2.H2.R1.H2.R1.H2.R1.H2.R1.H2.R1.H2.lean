import OMAReductions.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
-- Credit: @ThatServerGuy

/-!
# Contact count at a vertex of high link score

Extend the neighbourhood to a maximal free set. Diameter two forces
each extra vertex to have an internal contact. This contact is active,
so the vertex contributes at least five active incidences in total.
Separating the excess above nine gives the full set even with the
unrestricted slack bound. At full size use the sharp pivot bound.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383252
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383764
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

namespace Weighted151
open Finset SimpleGraph P65
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
/-- Deficiency in the number of incident edges to a stable free set, giving
weight two to edges in no triangle, has total at most twice the set size. -/
theorem pivot (free : Free G S) (stable : Stable G S) :
    ∑ x ∈ Sᶜ, (4 - weight G S x) ≤ 2 * S.card := by
  let f := fun (x a : Fin n) =>
    if Free G (insert x (S.erase a)) then 4 - weight G S x else 0
  calc
    ∑ x ∈ Sᶜ, (4 - weight G S x) ≤ ∑ x ∈ Sᶜ, ∑ a ∈ S, f x a := by
      apply sum_le_sum
      intro x hx
      by_cases low : weight G S x < 4
      · obtain ⟨a,ha,rep⟩ := replace free (stable.1 x (mem_compl.mp hx)) low
        have le := single_le_sum (f := f x) (fun _ _ => Nat.zero_le _) ha
        simpa [f, rep] using le
      · exact (Nat.sub_eq_zero_of_le (le_of_not_gt low)).le.trans (Nat.zero_le _)
    _ = ∑ a ∈ S, ∑ x ∈ Sᶜ, f x a := sum_comm
    _ ≤ ∑ _a ∈ S, 2 := by
      apply sum_le_sum
      intro a ha
      simpa only [Q, sum_filter, f] using pivot_cost free stable ha
    _ = 2 * S.card := by simp [mul_comm]

end Weighted151
/- Sum weighted pivot deficits over a locally optimal free set. -/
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

/- Free sets inside a designated subset. -/

namespace Block151

open SimpleGraph Finset
open scoped Classical

variable {n : ℕ}

def Free (G : SimpleGraph (Fin n)) (L S : Finset (Fin n)) : Prop :=
  S ⊆ L ∧ ∀ T ⊆ S, G.IsClique (T : Set (Fin n)) → 2 ≤ T.card →
    ∃ x ∈ L, ∀ y ∈ T, G.Adj x y

def Small (G : SimpleGraph (Fin n)) : Prop :=
  ∀ L : Finset (Fin n), ∃ S, Free G L S ∧ (1 ≤ L.card → 1 ≤ S.card) ∧
    (3 ≤ L.card → 2 ≤ S.card) ∧ (6 ≤ L.card → 3 ≤ S.card) ∧ (9 ≤ L.card → 4 ≤ S.card)

end Block151

/- Protecting a prescribed neighbourhood subset. -/

namespace Block151

open SimpleGraph Finset
open scoped Classical

variable {n : ℕ} {G J : SimpleGraph (Fin n)} {P E L : Finset (Fin n)}
  {A B : Fin n → Finset (Fin n)} {v : Fin n}

lemma join_free (sub : J ≤ G) (hv : ∀ x ∈ P, J.Adj v x)
    (act : ∀ x y, J.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (ha : ∀ x ∈ P, ∀ y ∈ A x, J.Adj x y ∧ ∀ z ∈ P, G.Adj z y → z = x)
    (hb : ∀ x ∈ P, Free G (A x) (B x))
    (hl : ∀ y ∈ L, ∀ x ∈ P, G.Adj x y → y ∈ B x)
    (S : Finset (Fin n)) (hs : Free G L S) :
    Free G univ (P ∪ S) := by
  refine ⟨subset_univ _,?_⟩
  intro T ht clique sz
  by_cases inP : T ⊆ P
  · exact ⟨v,mem_univ _,fun y hy => sub (hv _ (inP hy))⟩
  obtain ⟨y,hy,np⟩ := not_subset.mp inP
  have ys : y ∈ S := (mem_union.mp (ht hy)).resolve_left np
  by_cases inS : T ⊆ S
  · obtain ⟨z,_,hz⟩ := hs.2 T inS clique sz
    exact ⟨z,mem_univ _,hz⟩
  obtain ⟨x,hx,ns⟩ := not_subset.mp inS
  have xp : x ∈ P := (mem_union.mp (ht hx)).resolve_right ns
  have yx : y ≠ x := fun e => np (e.symm ▸ xp)
  have xy : G.Adj x y := clique hx hy yx.symm
  have yb := hl y (hs.1 ys) x xp xy
  have ya := ha x xp y ((hb x xp).1 yb)
  have keep : T.erase x ⊆ B x := by
    intro z hz
    obtain ⟨zx,zt⟩ := mem_erase.mp hz
    have zp : z ∉ P := by
      intro zp
      have zy : z ≠ y := fun e => np (e ▸ zp)
      exact zx (ya.2 z zp (clique zt hy zy))
    have zs := (mem_union.mp (ht zt)).resolve_left zp
    exact hl z (hs.1 zs) x xp (clique hx zt zx.symm)
  by_cases sz' : 2 ≤ (T.erase x).card
  · have ic : G.IsClique ((T.erase x : Finset (Fin n)) : Set (Fin n)) :=
      fun _ ha _ hb ne => clique (mem_erase.mp ha).2 (mem_erase.mp hb).2 ne
    obtain ⟨z,za,za'⟩ := (hb x xp).2 _ keep ic sz'
    refine ⟨z,mem_univ _,?_⟩
    intro t h
    by_cases tx : t = x
    · subst t
      exact (sub (ha _ xp z za).1).symm
    exact za' t (mem_erase.mpr ⟨tx,h⟩)
  have eq : ({x,y} : Finset (Fin n)) = T :=
    eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩)
      (by rw [card_pair yx.symm]; rw [card_erase_of_mem hx] at sz'; omega)
  obtain ⟨z,xz,yz⟩ := act x y ya.1
  refine ⟨z,mem_univ _,?_⟩
  rw [← eq]
  intro t ht
  rcases mem_insert.mp ht with rfl|hh
  · exact xz.symm
  rw [mem_singleton.mp hh]
  exact yz.symm

end Block151

namespace Block151

open SimpleGraph Finset
open scoped Classical

variable {n : ℕ} {G J : SimpleGraph (Fin n)} {P E L : Finset (Fin n)}
  {A B : Fin n → Finset (Fin n)} {v : Fin n}

lemma column_cost (sub : J ≤ G)
    (ha : ∀ x ∈ P, ∀ y, y ∈ A x ↔ y ∈ E ∧ J.Adj x y ∧ ∀ z ∈ P, G.Adj z y → z = x)
    (hb : ∀ x ∈ P, B x ⊆ A x)
    (hl : ∀ y ∈ E, y ∈ L ↔ ∀ x ∈ P, G.Adj x y → y ∈ B x)
    (y : Fin n) (hy : y ∈ E) :
    2 * (if y ∈ L then 0 else 1) + (P.filter fun x => J.Adj x y).card +
      2 * (P.filter fun x => y ∈ B x).card ≤
    2 * (P.filter fun x => G.Adj x y).card + (P.filter fun x => y ∈ A x).card := by
  have jg : P.filter (fun x => J.Adj x y) ⊆ P.filter (fun x => G.Adj x y) :=
    fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,sub (mem_filter.mp h).2⟩
  have aj : P.filter (fun x => y ∈ A x) ⊆ P.filter (fun x => J.Adj x y) := by
    intro x hx
    obtain ⟨xp,ya⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨xp,((ha x xp y).mp ya).2.1⟩
  have ba : P.filter (fun x => y ∈ B x) ⊆ P.filter (fun x => y ∈ A x) :=
    fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,hb _ (mem_filter.mp h).1 (mem_filter.mp h).2⟩
  have := card_le_card jg
  have := card_le_card aj
  have := card_le_card ba
  by_cases yl : y ∈ L
  · rw [if_pos yl]
    omega
  rw [if_neg yl]
  have eq : (P.filter fun x => y ∈ B x) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro x h
    obtain ⟨xp,yb⟩ := mem_filter.mp h
    have uniq := ((ha x xp y).mp (hb x xp yb)).2.2
    exact yl ((hl y hy).mpr fun z zp zy => (uniq z zp zy).symm ▸ yb)
  rw [eq,card_empty]
  by_cases two : 1 < (P.filter fun x => G.Adj x y).card
  · omega
  have ja : P.filter (fun x => J.Adj x y) ⊆ P.filter (fun x => y ∈ A x) := by
    intro x hx
    obtain ⟨xp,xy⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨xp,(ha x xp y).mpr ⟨hy,xy,?_⟩⟩
    intro z zp zy
    by_contra ne
    exact two (one_lt_card.mpr ⟨z,mem_filter.mpr ⟨zp,zy⟩,x,jg hx,ne⟩)
  have := card_le_card ja
  have full : 0 < (P.filter fun x => G.Adj x y).card := by
    by_contra! no
    exact yl ((hl y hy).mpr fun x xp xy =>
      (no.not_gt (card_pos.mpr ⟨x,mem_filter.mpr ⟨xp,xy⟩⟩)).elim)
  omega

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

lemma guard_sum (sub : J ≤ G)
    (ha : ∀ x ∈ P, ∀ y, y ∈ A x ↔ y ∈ E ∧ J.Adj x y ∧ ∀ z ∈ P, G.Adj z y → z = x)
    (hb : ∀ x ∈ P, B x ⊆ A x)
    (hl : ∀ y ∈ E, y ∈ L ↔ ∀ x ∈ P, G.Adj x y → y ∈ B x) :
    2 * (E \ L).card + (∑ x ∈ P, (E.filter (J.Adj x)).card) +
    2 * (∑ x ∈ P, (B x).card) ≤
    2 * (∑ x ∈ P, (E.filter (G.Adj x)).card) + ∑ x ∈ P, (A x).card := by
  have ae : ∀ x ∈ P, A x ⊆ E := fun x xp _ ya => ((ha x xp _).mp ya).1
  have be : ∀ x ∈ P, B x ⊆ E := fun x xp => (hb x xp).trans (ae x xp)
  have cnt := sum_le_sum (column_cost sub ha hb hl)
  have ef : (∑ y ∈ E, if y ∈ L then 0 else 1) = (E \ L).card := by
    rw [show E \ L = E.filter fun y => y ∉ L by ext; simp,card_filter]
    simp only [ite_not]
  simp only [sum_add_distrib,← mul_sum,ef,flip_mem B be,flip_mem A ae,
    flip_count E P J.Adj,flip_count E P G.Adj] at cnt
  exact cnt

end Block151

/- A capped weight for free-set bounds up to eleven. -/

namespace Block151

open SimpleGraph Finset
open scoped Classical

variable {n : ℕ} {G J : SimpleGraph (Fin n)} {P E : Finset (Fin n)}
  {A B : Fin n → Finset (Fin n)} {v : Fin n}

lemma outside_card (vn : v ∉ P) (ex : E = univ \ insert v P)
    {x : Fin n} (adj : G.Adj x v) :
    (univ.filter (G.Adj x)).card =
      (E.filter (G.Adj x)).card + (P.filter (G.Adj x)).card + 1 := by
  have dis : Disjoint E (insert v P) := ex.symm ▸ sdiff_disjoint
  have all : insert v P ∪ E = univ := by rw [ex,union_sdiff_of_subset (subset_univ _)]
  have vn' : v ∉ P.filter (G.Adj x) := fun h => vn (mem_filter.mp h).1
  rw [← all,filter_union,card_union_of_disjoint (disjoint_filter_filter dis.symm),
    filter_insert,if_pos adj,card_insert_of_notMem vn']
  omega

end Block151
/- A neighbour bound and three vertex deletions at small orders. -/
namespace Block151
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
lemma local_even (C : Finset (Fin n)) (k : ℕ)
    (eq : ∀ v ∈ C, (C.filter (G.Adj v)).card = k) : Even (C.card * k) := by
  let H := G.induce (C : Set (Fin n))
  have he (v : C) : H.degree v = k := by
    rw [← H.card_neighborFinset_eq_degree]
    rw [← eq v v.property]
    refine card_bij (fun y _ => y.val) ?_ ?_ ?_
    · exact fun y hy => mem_filter.mpr ⟨y.property, (H.mem_neighborFinset _ _).mp hy⟩
    · exact fun _ _ _ _ h => Subtype.ext h
    · exact fun y hy => ⟨⟨y, (mem_filter.mp hy).1⟩,
        (H.mem_neighborFinset _ _).mpr (mem_filter.mp hy).2, rfl⟩
  have hs : Fintype.card (C : Set (Fin n)) = C.card :=
    (Fintype.card_congr (show (C : Set (Fin n)) ≃ C from Equiv.refl _)).trans
      (Fintype.card_coe C)
  have h := H.sum_degrees_eq_twice_card_edges
  simp only [he, sum_const, card_univ, hs, smul_eq_mul] at h
  exact ⟨H.edgeFinset.card, h.trans (two_mul _ )⟩


variable {L : Finset (Fin n)}

private lemma addOutside (v : Fin n) (hv : v ∈ L)
    {S : Finset (Fin n)} (hs : Free G ((L.erase v).filter fun u => ¬ G.Adj v u) S) :
    Free G L (insert v S) := by
  have sub : ((L.erase v).filter fun u => ¬ G.Adj v u) ⊆ L :=
    (filter_subset _ _).trans (erase_subset _ _)
  refine ⟨insert_subset_iff.mpr ⟨hv,hs.1.trans sub⟩,?_⟩
  intro T ht cl sz
  have nv : v ∉ T := by
    intro vt
    obtain ⟨u,hu,ne⟩ := exists_mem_ne (show 1 < T.card by omega) v
    exact (mem_filter.mp (hs.1 ((mem_insert.mp (ht hu)).resolve_left ne))).2 (cl vt hu ne.symm)
  obtain ⟨x,hx,H⟩ := hs.2 T (fun u hu =>
    (mem_insert.mp (ht hu)).resolve_left fun e => nv (e ▸ hu)) cl sz
  exact ⟨x, sub hx, H⟩

private lemma attain (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (s k : ℕ)
    (ih : ∀ T, s ≤ T.card → ∃ S, Free G T S ∧ k ≤ S.card)
    (hl : s + k + 1 ≤ L.card ∨ s + k = L.card ∧ ¬ Even (L.card * k)) :
    ∃ S, Free G L S ∧ k + 1 ≤ S.card := by
  by_cases wide : ∃ v ∈ L, k + 1 ≤ (L.filter (G.Adj v)).card
  · obtain ⟨v,hv,e⟩ := wide
    exact ⟨_,⟨filter_subset _ _,fun T h _ _ => ⟨v,hv,fun y hy => (mem_filter.mp (h hy)).2⟩⟩,e⟩
  push Not at wide
  have find : ∃ v ∈ L, s + (L.filter (G.Adj v)).card + 1 ≤ L.card := by
    rcases hl with big | ⟨eq,odd⟩
    · obtain ⟨v,hv⟩ := card_pos.mp (show 0 < L.card by omega)
      have := wide v hv
      exact ⟨v,hv,by omega⟩
    by_contra! none
    apply odd
    exact local_even (G := G) L k (fun v hv => by have := none v hv; have := wide v hv; omega)
  obtain ⟨v,hv,small⟩ := find
  have eq : (L.erase v).filter (G.Adj v) = L.filter (G.Adj v) := by
    ext u
    simp only [mem_filter,mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.ne.symm,h.1⟩,h.2⟩⟩
  have big := card_filter_add_card_filter_not (s := L.erase v) (G.Adj v)
  rw [eq,card_erase_of_mem hv] at big
  obtain ⟨S,hS,hsize⟩ := ih ((L.erase v).filter fun u => ¬ G.Adj v u) (by omega)
  have nv : v ∉ S := fun h => notMem_erase v L (mem_filter.mp (hS.1 h)).1
  exact ⟨_,addOutside v hv hS,by rw [card_insert_of_notMem nv];omega⟩

theorem small (G : SimpleGraph (Fin n)) : Small G := by
  classical
  have a0 : ∀ T : Finset (Fin n), 0 ≤ T.card → ∃ S, Free G T S ∧ 0 ≤ S.card := by
    intro T _
    refine ⟨∅,⟨empty_subset _,?_⟩,by simp⟩
    intro S sub _ sz
    have := card_le_card sub
    simp at this
    simp [this] at sz
  have a1 : ∀ T : Finset (Fin n), 1 ≤ T.card → ∃ S, Free G T S ∧ 1 ≤ S.card :=
    fun _ h => attain G 0 0 a0 (.inl h)
  have a2 : ∀ T : Finset (Fin n), 3 ≤ T.card → ∃ S, Free G T S ∧ 2 ≤ S.card :=
    fun _ h => attain G 1 1 a1 (.inl h)
  have a3 : ∀ T : Finset (Fin n), 6 ≤ T.card → ∃ S, Free G T S ∧ 3 ≤ S.card :=
    fun _ h => attain G 3 2 a2 (.inl h)
  intro L
  by_cases h : 9 ≤ L.card
  · obtain ⟨S,hS,hs⟩ := attain (L := L) G 6 3 a3 (by
      by_cases e : L.card = 9
      · rw [e]; decide
      exact .inl (by omega))
    exact ⟨S,hS,by omega,by omega,by omega,by omega⟩
  by_cases j : 6 ≤ L.card
  · obtain ⟨S,hS,hs⟩ := a3 _ j
    exact ⟨S,hS,by omega,by omega,by omega,by omega⟩
  by_cases k : 3 ≤ L.card
  · obtain ⟨S,hS,hs⟩ := a2 _ k
    exact ⟨S,hS,by omega,by omega,by omega,by omega⟩
  by_cases o : 1 ≤ L.card
  · obtain ⟨S,hS,hs⟩ := a1 _ o
    exact ⟨S,hS,by omega,by omega,by omega,by omega⟩
  obtain ⟨S,hS,_⟩ := a0 L (by omega)
  exact ⟨S,hS,by omega,by omega,by omega,by omega⟩
end Block151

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

/- A free set which cannot grow by one vertex, under a global bound one larger. -/

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {x y z a c : Fin n}

/-- Adjacent replacements with a common remaining contact missing the pivot. -/
def together (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (a : Fin n) :
    SimpleGraph (Fin n) where
  Adj x y := G.Adj x y ∧ ∃ c ∈ S.erase a, ¬ G.Adj a c ∧ G.Adj x c ∧ G.Adj y c
  symm := ⟨fun _ _ ⟨h,c,hc,ac,xc,yc⟩ => ⟨h.symm,c,hc,ac,yc,xc⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

/-- A contact missing the pivot forces a third neighbour whenever two
replacements meet. It is then the only possible common remaining contact. -/
lemma contact (free : Free G S) (maxi : ∀ x ∉ S, ¬ Free G (insert x S)) (ha : a ∈ S)
    (hx : x ∈ Q G S a) (hy : y ∈ Q G S a) (xy : G.Adj x y)
    (low : weight G S x ≤ 3) (hc : c ∈ S.erase a) (ac : ¬ G.Adj a c) (xc : G.Adj x c) :
    3 ≤ weight G S x ∧
      ∀ d ∈ S.erase a, G.Adj x d → (¬ G.Adj a d ∨ G.Adj y d) → d = c := by
  obtain ⟨ma,old⟩ := old_block_add free maxi ha hx
  have ya := (mem_filter.mp (old_block_add free maxi ha hy).1).2
  obtain ⟨b,mb,ba,ab,yb⟩ := old y xy ya.symm
  obtain ⟨ca,cs⟩ := mem_erase.mp hc
  have bc : b ≠ c := fun e => ac (e ▸ ab)
  have mc : c ∈ S.filter (G.Adj x) := mem_filter.mpr ⟨cs,xc⟩
  obtain ⟨size,cover⟩ := triple ma mb mc ba.symm ca.symm bc
  have lower := weight_lower G S x
  refine ⟨size.trans lower, ?_⟩
  intro d hd xd alt
  obtain ⟨da,ds⟩ := mem_erase.mp hd
  have db : d ≠ b := by
    rintro rfl
    exact alt.elim (fun h => h ab) yb
  exact ((cover (lower.trans low) d (mem_filter.mpr ⟨ds,xd⟩)).resolve_left da).resolve_left db

/-- A free choice in the auxiliary graph may be combined with every
lighter replacement. -/
lemma combine (free : Free G S) (maxi : ∀ x ∉ S, ¬ Free G (insert x S)) (ha : a ∈ S)
    {W T R : Finset (Fin n)} (good : Block151.Free (together G S a) W T)
    (useR : ∀ x ∈ R, x ∈ Q G S a ∧ weight G S x ≤ 3 ∧ (3 ≤ weight G S x → x ∈ T)) :
    Free G (S.erase a ∪ R) := by
  intro t ht sub
  have out (u : Fin n) (h : u ∈ R) : u ∉ S :=
    mem_compl.mp (mem_filter.mp (useR u h).1).1
  obtain ⟨x,xt,xr⟩ : ∃ x ∈ t, x ∈ R := by
    by_contra! none
    exact free t ht (fun u hu => mem_of_mem_erase ((mem_union.mp (sub hu)).resolve_right (none u hu)))
  obtain ⟨y,yt,yr,xy⟩ : ∃ y ∈ t, y ∈ R ∧ x ≠ y := by
    by_contra! none
    apply (mem_filter.mp (useR x xr).1).2 t ht
    intro y hy
    rcases mem_union.mp (sub hy) with h|h
    · exact mem_insert_of_mem h
    exact mem_insert.mpr (.inl (none y hy h).symm)
  obtain ⟨c,ct,ac⟩ := misses ht a
  have hc : c ∈ S.erase a := by
    apply (mem_union.mp (sub ct)).resolve_right
    intro cr
    exact ac (mem_filter.mp (old_block_add free maxi ha (useR c cr).1).1).2.symm
  let U := t ∩ R
  have xu : x ∈ U := mem_inter.mpr ⟨xt,xr⟩
  have yu : y ∈ U := mem_inter.mpr ⟨yt,yr⟩
  have sz : 1 < U.card := one_lt_card.mpr ⟨x,xu,y,yu,xy⟩
  have near (u : Fin n) (hu : u ∈ U) : G.Adj u c :=
    ht.1.1 (mem_inter.mp hu).1 ct (fun e => out _ (mem_inter.mp hu).2 (e.symm ▸ mem_of_mem_erase hc))
  have adj (u : Fin n) (hu : u ∈ U) (v : Fin n) (hv : v ∈ U) (ne : u ≠ v) : G.Adj u v :=
    ht.1.1 (mem_inter.mp hu).1 (mem_inter.mp hv).1 ne
  have inside : U ⊆ T := by
    intro u hu
    obtain ⟨v,hv,vu⟩ := exists_mem_ne sz u
    obtain ⟨hq,low,take⟩ := useR u (mem_inter.mp hu).2
    exact take (contact free maxi ha hq (useR v (mem_inter.mp hv).2).1
      (adj u hu v hv vu.symm) low hc ac (near u hu)).1
  have clique : (together G S a).IsClique (U : Set (Fin n)) :=
    fun u hu v hv ne => ⟨adj u hu v hv ne,c,hc,ac,near u hu,near v hv⟩
  obtain ⟨z,_,hits⟩ := good.2 U inside clique sz
  have uniq := (contact free maxi ha (useR x xr).1 (useR y yr).1
    (adj x xu y yu xy) (useR x xr).2.1 hc ac (near x xu)).2
  obtain ⟨_,d,hd,ad,zd,xd⟩ := hits x xu
  have zc : G.Adj z c := (uniq d hd xd (.inl ad)) ▸ zd
  obtain ⟨w,wt,zw⟩ := misses ht z
  apply zw
  rcases mem_union.mp (sub wt) with hw|hw
  · have ne (u : Fin n) (hu : u ∈ R) : u ≠ w :=
      fun e => out u hu (e.symm ▸ mem_of_mem_erase hw)
    rw [uniq w hw (ht.1.1 xt wt (ne x xr)) (.inr (ht.1.1 yt wt (ne y yr)))]
    exact zc
  exact (hits w (mem_inter.mpr ⟨wt,hw⟩)).1

/-- A pivot can cover at most five units of deficiency. -/
lemma slack_cost (free : Free G S) (maxi : ∀ x ∉ S, ¬ Free G (insert x S))
    (cap : ∀ T, Free G T → T.card ≤ S.card + 1) (ha : a ∈ S) :
    ∑ x ∈ Q G S a, (4 - weight G S x) ≤ 5 := by
  let C := (Q G S a).filter fun x => weight G S x = 2
  let W := (Q G S a).filter fun x => weight G S x = 3
  obtain ⟨T,good,pos,two,three,_⟩ := Block151.small (together G S a) W
  have useR (x : Fin n) (hx : x ∈ C ∪ T) :
      x ∈ Q G S a ∧ weight G S x ≤ 3 ∧ (3 ≤ weight G S x → x ∈ T) := by
    rcases mem_union.mp hx with h | h
    · obtain ⟨hq,e⟩ := mem_filter.mp h
      exact ⟨hq,by omega,fun t => by omega⟩
    obtain ⟨hq,e⟩ := mem_filter.mp (good.1 h)
    exact ⟨hq,by omega,fun _ => h⟩
  have sep : Disjoint (S.erase a) (C ∪ T) := by
    refine disjoint_left.mpr ?_
    intro x xs hx
    exact mem_compl.mp (mem_filter.mp (useR x hx).1).1 (mem_of_mem_erase xs)
  have apart : Disjoint C T := by
    refine disjoint_left.mpr ?_
    intro x xc xt
    have := (mem_filter.mp xc).2
    have := (mem_filter.mp (good.1 xt)).2
    omega
  have size := cap _ (combine free maxi ha good useR)
  rw [card_union_of_disjoint sep,card_union_of_disjoint apart,card_erase_of_mem ha] at size
  have enough : C.card * 2 + W.card ≤ 5 := by omega
  calc
    ∑ x ∈ Q G S a, (4 - weight G S x)
        = ∑ x ∈ Q G S a, ((if weight G S x = 2 then 2 else 0) +
            if weight G S x = 3 then 1 else 0) := by
          refine sum_congr rfl ?_
          intro x hx
          have := two_weight_add free maxi ha hx
          split_ifs <;> omega
    _ = C.card * 2 + W.card := by
      rw [sum_add_distrib,← sum_filter,← sum_filter]
      simp only [sum_const,smul_eq_mul,mul_one,C,W]
    _ ≤ 5 := enough

/-- Total deficiency for an inclusion-maximal free set at most one short of
the largest free set. -/
lemma slack (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (free : Free G S) (maxi : ∀ x ∉ S, ¬ Free G (insert x S))
    (cap : ∀ T, Free G T → T.card ≤ S.card + 1) :
    ∑ x ∈ Sᶜ, (4 - weight G S x) ≤ 5 * S.card := by
  let f := fun (x a : Fin n) =>
    if Free G (insert x (S.erase a)) then 4 - weight G S x else 0
  calc
    ∑ x ∈ Sᶜ, (4 - weight G S x) ≤ ∑ x ∈ Sᶜ, ∑ a ∈ S, f x a := by
      apply sum_le_sum
      intro x hx
      by_cases low : weight G S x < 4
      · obtain ⟨a,ha,rep⟩ := replace free (maxi x (mem_compl.mp hx)) low
        have le := single_le_sum (f := f x) (fun _ _ => Nat.zero_le _) ha
        simpa [f, rep] using le
      · exact (Nat.sub_eq_zero_of_le (le_of_not_gt low)).le.trans (Nat.zero_le _)
    _ = ∑ a ∈ S, ∑ x ∈ Sᶜ, f x a := sum_comm
    _ ≤ ∑ _a ∈ S, 5 := by
      apply sum_le_sum
      intro a ha
      simpa only [Q, sum_filter, f] using slack_cost free maxi cap ha
    _ = 5 * S.card := by simp [mul_comm]

end Weighted151.P65


/- Divide the deficit of a replacement between its possible pivots. -/
namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {a x y : Fin n}

/-- A light replacement incident to an auxiliary edge has weight three
and an alternative pivot. -/
lemma second_pivot (free : Free G S) (maxi : ∀ x ∉ S, ¬ Free G (insert x S))
    (ha : a ∈ S) (hx : x ∈ Q G S a) (low : weight G S x ≤ 3) (hy : y ∈ Q G S a)
    (adj : (together G S a).Adj x y) :
    weight G S x = 3 ∧ ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b := by
  obtain ⟨xy,c,hc,ac,xc,_⟩ := adj
  obtain ⟨ma,old⟩ := old_block_add free maxi ha hx
  have ya := (mem_filter.mp (old_block_add free maxi ha hy).1).2
  obtain ⟨b,mb,ba,ab,_⟩ := old y xy ya.symm
  obtain ⟨ca,cs⟩ := mem_erase.mp hc
  have mc : c ∈ S.filter (G.Adj x) := mem_filter.mpr ⟨cs,xc⟩
  have bc : b ≠ c := fun e => ac (e ▸ ab)
  obtain ⟨lo, cover⟩ := triple ma mb mc ba.symm ca.symm bc
  have all := cover ((weight_lower G S x).trans (by omega))
  refine ⟨Nat.le_antisymm low (lo.trans (weight_lower G S x)), b, (mem_filter.mp mb).1, ba.symm,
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


/-- The extra vertices in C are isolated among the selected vertices. -/
lemma add_isolated {H : SimpleGraph (Fin n)} {C W T : Finset (Fin n)}
    (good : Block151.Free H W T)
    (no : ∀ x ∈ C, ∀ y ∈ C ∪ T, ¬ H.Adj x y) :
    Block151.Free H (C ∪ W) (C ∪ T) := by
  refine ⟨union_subset_union (Subset.refl _) good.1, ?_⟩
  intro U sub cl sz
  have inside : U ⊆ T := by
    intro x xu
    apply (mem_union.mp (sub xu)).resolve_left
    intro xc
    obtain ⟨y,yu,yx⟩ := exists_mem_ne sz x
    exact no x xc y (sub yu) (cl xu yu yx.symm)
  obtain ⟨z,zw,hits⟩ := good.2 U inside cl sz
  exact ⟨z,mem_union_right _ zw,hits⟩

/-- With slack at most two, the deficit per pivot is bounded by twice
the size of a largest allowed collection of simultaneous replacements. -/
lemma split_slack {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (h : ℕ) (small : h ≤ 2)
    (free : Free G S) (maxi : ∀ x ∉ S, ¬ Free G (insert x S))
    (cap : ∀ T, Free G T → T.card ≤ S.card + h) :
    ∑ x ∈ Sᶜ, (4 - weight G S x) ≤ (2*(h+1)) * S.card := by
  let cost := fun (x a : Fin n) =>
    if ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b then 4 - weight G S x else 2 * (4 - weight G S x)
  let f := fun (x a : Fin n) =>
    if Free G (insert x (S.erase a)) then cost x a else 0
  have row (x : Fin n) (hx : x ∈ Sᶜ) :
      2 * (4 - weight G S x) ≤ ∑ a ∈ S, f x a := by
    by_cases low : weight G S x < 4
    · obtain ⟨a,ha,rep⟩ := replace free (maxi x (mem_compl.mp hx)) low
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

  have col (a : Fin n) (ha : a ∈ S) : (∑ x ∈ Q G S a, cost x a) ≤ 4 * (h+1) := by
    let both := fun x => weight G S x = 3 ∧ ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b
    let C := (Q G S a).filter fun x => weight G S x ≤ 3 ∧ ¬ both x
    let W := (Q G S a).filter both
    obtain ⟨T,good,pos,two,three,four⟩ := Block151.small (together G S a) W
    have usable (x : Fin n) (hx : x ∈ C ∪ T) : x ∈ Q G S a ∧ weight G S x ≤ 3 := by
      rcases mem_union.mp hx with h | h
      · obtain ⟨hq,lo,_⟩ := mem_filter.mp h
        exact ⟨hq,lo⟩
      obtain ⟨hq,eq,_⟩ := mem_filter.mp (good.1 h)
      exact ⟨hq,eq.le⟩
    have no (x : Fin n) (hx : x ∈ C) (y : Fin n) (hy : y ∈ C ∪ T) :
        ¬ (together G S a).Adj x y := by
      obtain ⟨hq,lo,none⟩ := mem_filter.mp hx
      exact fun adj => none (second_pivot free maxi ha hq lo (usable y hy).1 adj)
    have useR (x : Fin n) (hx : x ∈ C ∪ T) :
        x ∈ Q G S a ∧ weight G S x ≤ 3 ∧ (3 ≤ weight G S x → x ∈ C ∪ T) :=
      ⟨(usable x hx).1,(usable x hx).2,fun _ => hx⟩
    have sep : Disjoint (S.erase a) (C ∪ T) := by
      refine disjoint_left.mpr ?_
      intro x xs hx
      exact mem_compl.mp (mem_filter.mp (usable x hx).1).1 (mem_of_mem_erase xs)
    have apart : Disjoint C T := by
      refine disjoint_left.mpr ?_
      intro x xc xt
      exact (mem_filter.mp xc).2.2 (mem_filter.mp (good.1 xt)).2
    have size := cap _ (combine free maxi ha (add_isolated good no) useR)
    rw [card_union_of_disjoint sep,card_union_of_disjoint apart,card_erase_of_mem ha] at size
    have enough : C.card * 4 + W.card ≤ 4 * (h+1) := by omega
    calc
      (∑ x ∈ Q G S a, cost x a) ≤ ∑ x ∈ Q G S a,
          ((if weight G S x ≤ 3 ∧ ¬ both x then 4 else 0) +
            if both x then 1 else 0) := by
        apply sum_le_sum
        intro x hx
        have lower := two_weight_add free maxi ha hx
        by_cases m : both x
        · have e := m.1
          simp only [cost,if_pos m.2,if_pos m]
          omega
        by_cases light : weight G S x ≤ 3
        · rw [if_pos (And.intro light m)]
          unfold cost
          split <;> omega
        · have e : 4 - weight G S x = 0 := by omega
          simp [cost,e]
      _ = C.card * 4 + W.card := by
        rw [sum_add_distrib,← sum_filter,← sum_filter]
        simp only [sum_const,smul_eq_mul,mul_one,C,W]
      _ ≤ 4 * (h+1) := enough
  have total : 2 * (∑ x ∈ Sᶜ, (4 - weight G S x)) ≤ 2 * ((2*(h+1)) * S.card) := by
    calc
      _ ≤ ∑ x ∈ Sᶜ, ∑ a ∈ S, f x a := by rw [mul_sum]; exact sum_le_sum row
      _ = ∑ a ∈ S, ∑ x ∈ Sᶜ, f x a := sum_comm
      _ ≤ ∑ _a ∈ S, 4 * (h+1) := by
        apply sum_le_sum
        intro a ha
        simpa only [Q, sum_filter, f] using col a ha
      _ = _ := by rw [sum_const,smul_eq_mul]; ring
  omega

end Weighted151.P65


/- Weighted pivot counting with unrestricted slack. -/

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical

/-- Simultaneous replacements for arbitrary slack.
A replacement with two distinct pivots uses an active edge at each. -/
lemma universal_slack {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (h : ℕ)
    (free : Free G S) (maxi : ∀ x ∉ S, ¬ Free G (insert x S))
    (cap : ∀ T, Free G T → T.card ≤ S.card + h) :
    ∑ x ∈ Sᶜ, (4 - weight G S x) ≤ (2*(h+1)) * S.card +
      ∑ a ∈ S, ((univ.filter (Active G a)).card - 9) := by
  let cost := fun (x a : Fin n) =>
    if ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b then 4 - weight G S x else 2 * (4 - weight G S x)
  let f := fun (x a : Fin n) =>
    if Free G (insert x (S.erase a)) then cost x a else 0
  have row (x : Fin n) (hx : x ∈ Sᶜ) :
      2 * (4 - weight G S x) ≤ ∑ a ∈ S, f x a := by
    by_cases low : weight G S x < 4
    · obtain ⟨a,ha,rep⟩ := replace free (maxi x (mem_compl.mp hx)) low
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

  have col (a : Fin n) (ha : a ∈ S) : (∑ x ∈ Q G S a, cost x a) ≤
      4 * (h+1) + 2 * ((univ.filter (Active G a)).card - 9) := by
    let both := fun x => weight G S x = 3 ∧ ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b
    let C := (Q G S a).filter fun x => weight G S x ≤ 3 ∧ ¬ both x
    let W := (Q G S a).filter both
    obtain ⟨T,good,pos,two,three,four⟩ := Block151.small (together G S a) W
    have usable (x : Fin n) (hx : x ∈ C ∪ T) : x ∈ Q G S a ∧ weight G S x ≤ 3 := by
      rcases mem_union.mp hx with h | h
      · obtain ⟨hq,lo,_⟩ := mem_filter.mp h
        exact ⟨hq,lo⟩
      obtain ⟨hq,eq,_⟩ := mem_filter.mp (good.1 h)
      exact ⟨hq,eq.le⟩
    have no (x : Fin n) (hx : x ∈ C) (y : Fin n) (hy : y ∈ C ∪ T) :
        ¬ (together G S a).Adj x y := by
      obtain ⟨hq,lo,none⟩ := mem_filter.mp hx
      exact fun adj => none (second_pivot free maxi ha hq lo (usable y hy).1 adj)
    have useR (x : Fin n) (hx : x ∈ C ∪ T) :
        x ∈ Q G S a ∧ weight G S x ≤ 3 ∧ (3 ≤ weight G S x → x ∈ C ∪ T) :=
      ⟨(usable x hx).1,(usable x hx).2,fun _ => hx⟩
    have sep : Disjoint (S.erase a) (C ∪ T) := by
      refine disjoint_left.mpr ?_
      intro x xs hx
      exact mem_compl.mp (mem_filter.mp (usable x hx).1).1 (mem_of_mem_erase xs)
    have apart : Disjoint C T := by
      refine disjoint_left.mpr ?_
      intro x xc xt
      exact (mem_filter.mp xc).2.2 (mem_filter.mp (good.1 xt)).2
    have size := cap _ (combine free maxi ha (add_isolated good no) useR)
    rw [card_union_of_disjoint sep,card_union_of_disjoint apart,card_erase_of_mem ha] at size
    have bound : W.card ≤ (univ.filter (Active G a)).card := by
      apply card_le_card
      intro x hx
      obtain ⟨hq,_,b,_,ab,xb⟩ := mem_filter.mp hx
      have xa := (mem_filter.mp (old_block_add free maxi ha hq).1).2
      exact mem_filter.mpr ⟨mem_univ _, internal_active G _ (mem_filter.mp xb).2
        (mem_insert_of_mem (mem_erase.mpr ⟨ab,ha⟩)) (mem_insert_self _ _) xa.symm⟩
    have enough : C.card * 4 + W.card ≤
      4 * (h+1) + 2 * ((univ.filter (Active G a)).card - 9) := by omega
    calc
      (∑ x ∈ Q G S a, cost x a) ≤ ∑ x ∈ Q G S a,
          ((if weight G S x ≤ 3 ∧ ¬ both x then 4 else 0) +
            if both x then 1 else 0) := by
        apply sum_le_sum
        intro x hx
        have lower := two_weight_add free maxi ha hx
        by_cases m : both x
        · have e := m.1
          simp only [cost,if_pos m.2,if_pos m]
          omega
        by_cases light : weight G S x ≤ 3
        · rw [if_pos (And.intro light m)]
          unfold cost
          split <;> omega
        · have e : 4 - weight G S x = 0 := by omega
          simp [cost,e]
      _ = C.card * 4 + W.card := by
        rw [sum_add_distrib,← sum_filter,← sum_filter]
        simp only [sum_const,smul_eq_mul,mul_one,C,W]
      _ ≤ 4 * (h+1) + 2 * ((univ.filter (Active G a)).card - 9) := enough
  have total : 2 * (∑ x ∈ Sᶜ, (4 - weight G S x)) ≤
      2 * ((2*(h+1)) * S.card + ∑ a ∈ S, ((univ.filter (Active G a)).card - 9)) := by
    calc
      _ ≤ ∑ x ∈ Sᶜ, ∑ a ∈ S, f x a := by rw [mul_sum]; exact sum_le_sum row
      _ = ∑ a ∈ S, ∑ x ∈ Sᶜ, f x a := sum_comm
      _ ≤ ∑ a ∈ S, (4 * (h+1) + 2 * ((univ.filter (Active G a)).card - 9)) := by
        apply sum_le_sum
        intro a ha
        simpa only [Q, sum_filter, f] using col a ha
      _ = _ := by rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum]; ring
  omega

end Weighted151.P65


/- Recover the full neighbourhood bound at a high-score vertex. -/
namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical

private lemma without_centre61 {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (S : Finset (Fin n)) (free : Free G S)
    (NS : univ.filter (G.Adj v) ⊆ S) (pos : (univ.filter (G.Adj v)).Nonempty) :
    v ∉ S := by
  intro vs
  obtain ⟨x,hx⟩ := pos
  have vx := (mem_filter.mp hx).2
  have start : G.IsClique (({v,x} : Finset (Fin n)) : Set (Fin n)) := by
    rw [coe_insert,coe_singleton,isClique_pair]
    exact fun _ => vx
  obtain ⟨T,ext,mx⟩ := Finite.exists_le_maximal
    (p := fun t : Finset (Fin n) => G.IsClique (t : Set (Fin n))) start
  apply free T ⟨mx,(card_pair vx.ne).ge.trans (card_le_card ext)⟩
  intro y hy
  by_cases vy : v = y
  · exact vy ▸ vs
  exact NS (mem_filter.mpr ⟨mem_univ _,mx.1 (ext (mem_insert_self _ _)) hy vy⟩)

private lemma squeeze_cost61 {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (cap : ∀ T, Free G T → T.card ≤ 12) (fr : Free G S)
    (maxi : ∀ x ∉ S, ¬ Free G (insert x S)) (lo : 9 ≤ S.card)
    (p : Fin n → ℕ) (pdef : ∀ x, p x = (univ.filter (Active G x)).card)
    (pressure : 240 + 91 ≤ (∑ y ∈ Sᶜ, (4 - weight G S y)) + 26*S.card -
        (∑ x ∈ S, (p x - 9))) :
    S.card = 12 ∧ (∑ y ∈ Sᶜ, (4 - weight G S y)) ≤ 24 := by
  let h := 12 - S.card
  have hi := cap S fr
  have cost := universal_slack G S h fr maxi (fun T f => by
    have := cap T f
    unfold h
    omega)
  simp only [← pdef] at cost
  have size : S.card = 12 := by
    unfold h at cost
    interval_cases S.card <;> omega
  have w := split_slack G S 0 (by decide) fr maxi (fun T f => by
    have := cap T f
    omega)
  exact ⟨size,by omega⟩

end Weighted151.P65

open Weighted151 Weighted151.P65 Finset SimpleGraph
open scoped Classical
set_option maxHeartbeats 1400000 in
theorem OMA.solution : OMA.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro n G J v V N A p free w P M h hn cap deg pos dia sub two low q score
  have act (x y : Fin n) (xy : J.Adj x y) : Active G x y := by
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < _ from lt_of_lt_of_le (by decide : 0 < 2) (two x y xy))
    obtain ⟨h1,h2⟩ := mem_filter.mp hz
    exact ⟨sub xy,z,sub (mem_filter.mp h1).2,sub h2⟩
  let U := univ.filter (Active G v)
  have PA : P ⊆ U := fun x hx =>
    mem_filter.mpr ⟨mem_univ _,act v x (mem_filter.mp hx).2⟩
  have UN : U ⊆ N v := fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.1⟩
  have PN := PA.trans UN
  have large (x : Fin n) (hx : x ∈ P) :
      8 ≤ (univ.filter (J.Adj x)).card ∧ (univ.filter (J.Adj x)).card ≤ p x := by
    have vx : J.Adj v x := (mem_filter.mp hx).2
    refine ⟨low x ⟨v,mem_filter.mpr ⟨mem_univ _,vx.symm⟩⟩,card_le_card ?_⟩
    intro a ha
    exact mem_filter.mpr ⟨mem_univ _,act _ _ (mem_filter.mp ha).2⟩
  have freeN : Free G (N v) := starCap65 G v
  let pool := univ.filter (fun T : Finset (Fin n) => N v ⊆ T ∧ Free G T)
  have init : N v ∈ pool := mem_filter.mpr ⟨mem_univ _,Subset.refl _,freeN⟩
  obtain ⟨S,hS,big⟩ := exists_max_image pool Finset.card ⟨N v,init⟩
  obtain ⟨NS,fr⟩ := (mem_filter.mp hS).2
  have PS := PN.trans NS
  have maxi : ∀ x ∉ S, ¬ Free G (insert x S) := by
    intro x hx f
    have inpool : insert x S ∈ pool :=
      mem_filter.mpr ⟨mem_univ _,NS.trans (subset_insert x S),f⟩
    have bound := big _ inpool
    rw [card_insert_of_notMem hx] at bound
    omega
  have out := without_centre61 G v S fr NS
    (card_pos.mp (lt_of_lt_of_le (by omega : 0 < P.card) (card_le_card PN)))
  let i := fun x => (S.filter (G.Adj x)).card
  have extra (x) (hx : x ∈ S) (no : ¬G.Adj v x) : 5 ≤ p x ∧ 1 ≤ i x := by
    have ne : v ≠ x := fun e => out (e.symm ▸ hx)
    obtain ⟨y,vy,xy⟩ := dia v x ne no
    have inside := NS (mem_filter.mpr ⟨mem_univ _,vy⟩)
    have pl : 0 < p x := card_pos.mpr ⟨y,mem_filter.mpr
      ⟨mem_univ _,internal_active G S fr hx inside xy⟩⟩
    exact ⟨(pos x).resolve_left pl.ne',card_pos.mpr ⟨y,mem_filter.mpr ⟨inside,xy⟩⟩⟩
  let f := fun x => min 9 (p x) + i x
  have lower : 8*P.card+h+M ≤ ∑ x ∈ P, f x := by
    have hsplit : h = ∑ x ∈ P, if 9 ≤ (univ.filter (J.Adj x)).card then 1 else 0 := by
      unfold h
      exact card_filter _ _
    rw [hsplit,mul_comm]
    unfold M
    simp only [f,sum_add_distrib]
    have aux : P.card * 8 = ∑ _x ∈ P, 8 := by simp
    rw [aux,← sum_add_distrib]
    apply Nat.add_le_add
    · apply sum_le_sum
      intro x hx
      obtain ⟨a,b⟩ := large x hx
      split <;> omega
    · refine sum_le_sum fun x _ => card_le_card ?_
      intro y hy
      exact mem_filter.mpr ⟨PS (mem_filter.mp hy).1,sub (mem_filter.mp hy).2⟩
  let subcost := fun x => min 4 (p x) + 2*(12 - (N x).card)
  let B := S \ P
  have rebate : (∑ x ∈ B, subcost x) + (U \ P).card + 2*(S \ N v).card ≤
      (∑ x ∈ B, f x) + 2*(∑ x ∈ B, (12 - (N x).card)) := by
    have eq₁ : B.filter (Active G v) = U \ P := by
      ext x
      simp only [B,U,mem_sdiff,mem_filter,mem_univ,true_and]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h =>
        ⟨⟨NS (mem_filter.mpr ⟨mem_univ _,h.1.1⟩),h.2⟩,h.1⟩⟩
    have eq₂ : B.filter (fun x => ¬G.Adj v x) = S \ N v := by
      ext x
      simp only [B,N,mem_sdiff,mem_filter,mem_univ,true_and]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
        ⟨⟨h.1,fun xp => h.2 (mem_filter.mp (PN xp)).2⟩,h.2⟩⟩
    rw [← eq₁,← eq₂,card_filter,card_filter,mul_sum,mul_sum,
        ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    unfold subcost f
    by_cases vx : G.Adj v x
    · rw [if_neg (not_not.mpr vx)]
      by_cases actv : Active G v x
      · obtain ⟨_,z,vz,xz⟩ := id actv
        have xact : 0 < p x := card_pos.mpr ⟨v,mem_filter.mpr
          ⟨mem_univ _,vx.symm,z,xz,vz⟩⟩
        rw [if_pos actv]
        have := (pos x).resolve_left xact.ne'
        omega
      · rw [if_neg actv]
        omega
    · have pair := extra x (mem_sdiff.mp hx).1 vx
      rw [if_neg (show ¬Active G v x from fun ax => vx ax.1),if_pos vx]
      omega
  have saving : 2*(∑ x ∈ S, (N x).card) + 2*(∑ x ∈ B, (12 - (N x).card))
      ≤ 24*S.card := by
    have add : (∑ x ∈ S, (N x).card) + (∑ x ∈ S, (12 - (N x).card)) = S.card * 12 := by
      rw [← sum_add_distrib]
      calc
        _ = ∑ _x ∈ S, 12 := sum_congr rfl (fun x _ => Nat.add_sub_of_le (deg x))
        _ = _ := by simp
    have le : (∑ x ∈ B, (12 - (N x).card)) ≤ (∑ x ∈ S, (12 - (N x).card)) :=
      sum_le_sum_of_subset sdiff_subset
    omega
  have vweight : weight G S v = 2*(N v).card - U.card := by
    have ea : S.filter (Active G v) = U := by
      ext x
      exact ⟨fun h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,
        fun h => mem_filter.mpr ⟨NS (UN h),(mem_filter.mp h).2⟩⟩
    have en : S.filter (G.Adj v) = N v := by
      ext x
      exact ⟨fun h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,
        fun h => mem_filter.mpr ⟨NS h,(mem_filter.mp h).2⟩⟩
    unfold weight
    rw [ea,en]
  have vpart := sum_erase_add (s := Sᶜ) (fun y => weight G S y - 4) (mem_compl.mpr out)
  have ae (T : Finset (Fin n)) (x : Fin n) : T.filter (A x) = T.filter (Active G x) := by
    ext y
    simp only [mem_filter]
    rfl
  have pe (x) : p x = (univ.filter (Active G x)).card := congrArg Finset.card (ae _ _)
  have we (T : Finset V) (y) : w T y = weight G T y := by
    unfold w weight
    rw [ae]
  have exactw := weighted_exact65 G S fr
  simp only [← pe] at exactw
  change 4*n + (∑ x ∈ S,p x) + (∑ x ∈ S,i x) + (∑ y ∈ Sᶜ, (weight G S y - 4)) =
    (∑ y ∈ Sᶜ, (4 - weight G S y)) + 4*S.card + 2*(∑ x ∈ S, (N x).card) at exactw
  have sumcap : (∑ x ∈ S, (p x - 9)) + (∑ x ∈ S, f x) =
      (∑ x ∈ S, p x) + (∑ x ∈ S, i x) := by
    rw [← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun x _ => by unfold f; omega
  have fpart : (∑ x ∈ B, f x) + (∑ x ∈ P, f x) = ∑ x ∈ S, f x := sum_sdiff PS
  have cA := card_sdiff_add_card_eq_card PA
  have cN := card_sdiff_add_card_eq_card NS
  have close : 240 + (M + 7*P.card+h) + (∑ y ∈ Sᶜ.erase v, (weight G S y - 4)) +
      (∑ x ∈ B, subcost x) + (∑ x ∈ S, (p x - 9)) ≤
      (∑ y ∈ Sᶜ, (4 - weight G S y)) + 26*S.card := by omega
  obtain ⟨size,cost⟩ := squeeze_cost61 G S cap fr maxi (q.trans (card_le_card PS)) p
    pe (by omega)
  simp only [ae,we]
  refine ⟨S,size,fr,out,PS,PA,fun x hx => (large x hx).1.trans (large x hx).2,?_,cost,?_⟩
  · intro x hx px
    by_contra no
    have := extra x (mem_sdiff.mp hx).1 no
    omega
  · change M + 7*P.card + h + (∑ y ∈ Sᶜ.erase v, (weight G S y - 4)) +
        (∑ x ∈ B, subcost x) ≤ 72 + (∑ y ∈ Sᶜ, (4 - weight G S y))
    omega

