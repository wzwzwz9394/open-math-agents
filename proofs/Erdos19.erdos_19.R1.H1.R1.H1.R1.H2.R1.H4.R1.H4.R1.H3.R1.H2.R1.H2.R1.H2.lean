import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1

/-!
Fifteen triples on twelve points. Use the paired eight-colouring directly.
The assignment machinery is adapted to eight colours from the cited neighbouring proof.
-/
namespace Match15
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/539e27ca8f59c813ca9bc9482c17519639a0f0f1/proofs/Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.lean#L626-L980 (via LTS Wiki)

open Finset
open scoped Classical

private abbrev V := Fin 12
private abbrev B := Finset V
private abbrev S := Finset B
private abbrev I := Fin 8
private abbrev Entry := B × I
private abbrev Assign := Finset Entry
private abbrev Pairs (M : S) := M.filter fun e => e.card = 2
private abbrev Triples (M : S) := M.filter fun e => 3 ≤ e.card
private abbrev PairDegree (E : S) (x : V) := (E.filter fun e => x ∈ e).card
private abbrev Paint (M : S) (k : ℕ) := ↑(Triples M) → Fin k
private abbrev Proper {M : S} {k : ℕ} (c : Paint M k) :=
  ∀ a b, a ≠ b → (a.1 ∩ b.1).Nonempty → c a ≠ c b
private abbrev Linear (E : S) := ∀ a ∈ E, ∀ b ∈ E, a ≠ b → (a ∩ b).card ≤ 1

open private Core Core.size Core.linear Core.cover Core.maxSize Core.subset Core.triples Core.paired Core.full Core.degreeNine MatchCertificate Load HardEdges Tight ForestOn
  Compatible Compatible.mk Absorbed Seed Seed.mk
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1

private abbrev pd (M : S) := PairDegree (Pairs M)
private abbrev td (M : S) := PairDegree (Triples M)

private def Valid {M : S} (c : Paint M 8) (A : Assign) : Prop :=
  (∀ p ∈ A, p.1 ∈ Pairs M ∧ ∀ T, c T = p.2 → Disjoint T.1 p.1) ∧
  ∀ p ∈ A, ∀ q ∈ A, p ≠ q → p.1 ≠ q.1 ∧ (p.2 = q.2 → Disjoint p.1 q.1)

private def ti {M : S} (x : V) := (Triples M).attach.filter fun T => x ∈ T.1
private def ai (A : Assign) (x : V) := A.filter fun p => x ∈ p.1
private def ac (A : Assign) (x : V) := (ai A x).card
private def tc {M : S} (c : Paint M 8) (x : V) := (ti (M := M) x).image c
private def pc (A : Assign) (x : V) := (ai A x).image Prod.snd
private def used {M : S} (c : Paint M 8) (A : Assign) (x : V) := tc c x ∪ pc A x

private lemma mem_tc {M : S} {c : Paint M 8} {x : V} {i : I} :
    i ∈ tc c x ↔ ∃ T, x ∈ T.1 ∧ c T = i := by
  simp [tc, ti]

private lemma mem_pc {A : Assign} {x : V} {i : I} :
    i ∈ pc A x ↔ ∃ p ∈ A, x ∈ p.1 ∧ p.2 = i := by
  simp [pc, ai, and_assoc]

private lemma ti_card {M : S} (x : V) : (ti (M := M) x).card = td M x := by
  refine card_bij (fun T _ => T.1) ?_ ?_ ?_
  · intro T hT
    exact mem_filter.mpr ⟨T.2, (mem_filter.mp hT).2⟩
  · intro a _ b _ h
    exact Subtype.ext h
  · intro b hb
    exact ⟨⟨b, (mem_filter.mp hb).1⟩, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hb).2⟩, rfl⟩

private lemma used_card {M : S} {c : Paint M 8} {A : Assign} (hc : Proper c)
    (hA : Valid c A) (x : V) : (used c A x).card = td M x + ac A x := by
  have ht : (tc c x).card = td M x := by
    rw [tc, card_image_of_injOn, ti_card]
    intro a ha b hb he
    by_contra hn
    exact hc a b hn ⟨x, mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩⟩ he
  have hp : (pc A x).card = ac A x := by
    unfold pc
    exact (card_image_of_injOn (by
      intro a ha b hb he
      by_contra hn
      exact disjoint_left.mp ((hA.2 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hn).2 he)
        (mem_filter.mp ha).2 (mem_filter.mp hb).2)).trans rfl
  rw [used, card_union_of_disjoint, ht, hp]
  rw [disjoint_left]
  intro i hi hj
  obtain ⟨T, hxT, hTi⟩ := mem_tc.mp hi
  obtain ⟨p, hp, hxp, hpi⟩ := mem_pc.mp hj
  exact disjoint_left.mp ((hA.1 p hp).2 T (hTi.trans hpi.symm)) hxT hxp

private lemma valid_sub {M : S} {c : Paint M 8} {A D : Assign}
    (hA : Valid c A) (h : D ⊆ A) : Valid c D :=
  ⟨fun p hp => hA.1 p (h hp), fun p hp q hq => hA.2 p (h hp) q (h hq)⟩

private lemma valid_ins {M : S} {c : Paint M 8} {A : Assign} (hA : Valid c A)
    {e : B} {i : I} (he : e ∈ Pairs M) (hn : e ∉ A.image Prod.fst)
    (hf : ∀ x ∈ e, i ∉ used c A x) : Valid c (insert (e,i) A) := by
  constructor
  · intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · refine ⟨he, fun T hT => disjoint_left.mpr ?_⟩
      intro x hx hxe
      exact hf x hxe (mem_union_left _ (mem_tc.mpr ⟨T, hx, hT⟩))
    · exact hA.1 p hp
  · intro p hp q hq hpq
    have hnew (p : Entry) (hp : p ∈ A) : e ≠ p.1 ∧ (i = p.2 → Disjoint e p.1) := by
      refine ⟨fun eq => hn (mem_image.mpr ⟨p, hp, eq.symm⟩), fun eq => disjoint_left.mpr ?_⟩
      intro x hx hxp
      exact hf x hx (mem_union_right _ (mem_pc.mpr ⟨p, hp, hxp, eq.symm⟩))
    rcases mem_insert.mp hp with rfl | hp <;> rcases mem_insert.mp hq with rfl | hq
    · exact (hpq rfl).elim
    · exact hnew q hq
    · exact ⟨(hnew p hp).1.symm, fun eq => ((hnew p hp).2 eq.symm).symm⟩
    · exact hA.2 p hp q hq hpq

private lemma used_sub {M : S} {c : Paint M 8} {A D : Assign} (h : D ⊆ A) (x : V) :
    used c D x ⊆ used c A x :=
  union_subset_union (Subset.refl _) (image_subset_image (filter_subset_filter _ h))

private lemma erase_free {M : S} {c : Paint M 8} {A : Assign} (hA : Valid c A)
    {p : Entry} (hp : p ∈ A) {x : V} (hx : x ∈ p.1) :
    p.2 ∉ used c (A.erase p) x := by
  intro hi
  rcases mem_union.mp hi with ht | ha
  · obtain ⟨T, hTx, hT⟩ := mem_tc.mp ht
    exact disjoint_left.mp ((hA.1 p hp).2 T hT) hTx hx
  · obtain ⟨q, hq, hqx, hqi⟩ := mem_pc.mp ha
    obtain ⟨hn, hq⟩ := mem_erase.mp hq
    exact disjoint_left.mp ((hA.2 q hq p hp hn).2 hqi) hqx hx

private lemma erase_card_inc {A : Assign} {p : Entry} (hp : p ∈ A) (x : V) :
    ac (A.erase p) x + (if x ∈ p.1 then 1 else 0) = ac A x := by
  change ((A.erase p).filter _).card + _ = _
  rw [filter_erase]
  split_ifs with hx
  · have h := card_erase_add_one (mem_filter.mpr ⟨hp, hx⟩ : p ∈ ai A x)
    exact h
  · change ((ai A x).erase p).card + 0 = (ai A x).card
    rw [erase_eq_of_notMem (show p ∉ ai A x by simp [ai, hx]), add_zero]

private lemma insert_card_inc {A : Assign} {p : Entry} (hp : p ∉ A) (x : V) :
    ac (insert p A) x = ac A x + (if x ∈ p.1 then 1 else 0) := by
  unfold ac ai
  rw [filter_insert]
  split_ifs with hx
  · rw [card_insert_of_notMem (fun h => hp (mem_filter.mp h).1)]
  · rw [add_zero]

private lemma ends {e : B} (he : e.card = 2) {x : V} (hx : x ∈ e) :
    ∃ y ≠ x, e = {x,y} := by
  obtain ⟨u,v,huv,rfl⟩ := card_eq_two.mp he
  rcases (show x = u ∨ x = v by simpa using hx) with rfl | rfl
  · exact ⟨v, huv.symm, rfl⟩
  · exact ⟨u, huv, by ext z; simp [or_comm]⟩

private lemma pair_comm (x y : V) : ({x,y} : B) = {y,x} := by
  ext z; simp [or_comm]

private def nb (E : S) (x : V) : B := univ.filter fun y => ({x,y} : B) ∈ E

private lemma mem_nb {E : S} {x y : V} : y ∈ nb E x ↔ ({x,y} : B) ∈ E := by
  simp [nb]

private lemma nb_card {E : S} (h2 : ∀ e ∈ E, e.card = 2) (x : V) :
    (nb E x).card = PairDegree E x := by
  refine card_bij (fun y _ => ({x,y} : B)) ?_ ?_ ?_
  · intro y hy
    exact mem_filter.mpr ⟨mem_nb.mp hy, by simp⟩
  · intro y hy z _ heq
    have hyn : y ≠ x := by
      intro h; subst y
      simpa using h2 _ (mem_nb.mp hy)
    have hyz : y ∈ ({x,z} : B) := heq ▸ (by simp : y ∈ ({x,y} : B))
    exact (show y = x ∨ y = z by simpa using hyz).resolve_left hyn
  · intro e he
    obtain ⟨y, _, hy⟩ := ends (h2 e (mem_filter.mp he).1) (mem_filter.mp he).2
    exact ⟨y, mem_nb.mpr (hy ▸ (mem_filter.mp he).1), hy.symm⟩

private lemma not_self_nb {M : S} (x : V) : x ∉ nb (Pairs M) x := by
  intro h
  have := (mem_filter.mp (mem_nb.mp h)).2
  simp at this

private lemma mem_pair_ne {M : S} {x y : V} (h : ({x,y} : B) ∈ Pairs M) : x ≠ y := by
  intro he
  subst y
  exact not_self_nb x (mem_nb.mpr h)

private lemma pair2 {M : S} {e : B} (h : e ∈ Pairs M) : e.card = 2 :=
  (mem_filter.mp h).2

private lemma Ldegree {L M : S} (hC : Core L M) (x : V) : pd L x + 2 * td M x = 11 := by
  have h := E19H4Analytic.deg_L2_add_sum_L3_12 L (Core.size hC) (Core.linear hC) (Core.cover hC) x
  have ht : ∑ a ∈ L.filter (fun b => 3 ≤ b.card ∧ x ∈ b), (a.card - 1) =
      2 * td M x := by
    change _ = 2 * ((Triples M).filter fun b => x ∈ b).card
    have hTm : Triples M = Triples L := Core.triples hC
    rw [hTm, show (Triples L).filter (fun b => x ∈ b) =
      L.filter (fun b => 3 ≤ b.card ∧ x ∈ b) by ext b; simp [Triples, and_assoc]]
    rw [← mul_comm, ← Nat.nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun a ha => ?_
    have := (mem_filter.mp ha).2.1
    have := (Core.maxSize hC) a (mem_filter.mp ha).1
    omega
  rw [ht] at h
  change ((Pairs L).filter fun b => x ∈ b).card + 2 * td M x = 11
  simpa only [Pairs, filter_filter, and_assoc] using h

private lemma d_bound {L M : S} (hC : Core L M) (x : V) : pd M x + 2 * td M x ≤ 11 := by
  have hh := Ldegree hC x
  have hd : pd M x ≤ pd L x := card_le_card
    (filter_subset_filter _ (filter_subset_filter _ (Core.subset hC)))
  omega

private lemma swap_counts {A : Assign} {x y z : V} {i : I}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hp : (({y,z} : B),i) ∈ A) (hf : ({x,y} : B) ∉ A.image Prod.fst) :
    let D := insert (({x,y} : B),i) (A.erase (({y,z} : B),i))
    D.card = A.card ∧ ac D x = ac A x + 1 ∧ ac D z + 1 = ac A z ∧
      ∀ w, w ≠ x → w ≠ z → ac D w = ac A w := by
  let p : Entry := ({y,z},i)
  let q : Entry := ({x,y},i)
  have hq : q ∉ A.erase p := fun h => hf (mem_image.mpr ⟨q, mem_of_mem_erase h, rfl⟩)
  change (insert q (A.erase p)).card = _ ∧ _ ∧ _ ∧ _
  refine ⟨by rw [card_insert_of_notMem hq, card_erase_add_one hp], ?_, ?_, ?_⟩
  · have h := erase_card_inc hp x
    rw [insert_card_inc hq]
    simp [hxy, hxz] at h
    simpa [q, hxy, h]
  · have h := erase_card_inc hp z
    rw [insert_card_inc hq]
    simpa [p, q, hxz.symm, hyz.symm] using h
  · intro w hwx hwz
    rw [insert_card_inc hq]
    simpa [p, q, hwx, hwz] using erase_card_inc hp w

private lemma swap_valid {M : S} {c : Paint M 8} {A : Assign} (hA : Valid c A)
    {x y z : V} {i : I} (hp : (({y,z} : B),i) ∈ A) (hn : i ∉ used c A x)
    (he : ({x,y} : B) ∈ Pairs M) (hf : ({x,y} : B) ∉ A.image Prod.fst) :
    Valid c (insert (({x,y} : B),i) (A.erase (({y,z} : B),i))) := by
  refine valid_ins (valid_sub hA (erase_subset _ _)) he
    (fun h => hf (image_subset_image (erase_subset _ _) h)) ?_
  intro w hw
  rcases (show w = x ∨ w = y by simpa using hw) with hwx | hwy
  · subst w
    exact fun h => hn (used_sub (erase_subset (({y,z} : B),i) A) x h)
  · subst w
    exact erase_free hA hp (by simp)


private def remaining (M : S) (A : Assign) := Pairs M \ A.image Prod.fst

private lemma residual_split {M : S} {c : Paint M 8} {A : Assign} (hA : Valid c A) (x : V) :
    PairDegree (remaining M A) x + ac A x = pd M x := by
  let F := (Pairs M).filter fun e => x ∈ e
  have he : F ∩ A.image Prod.fst = (ai A x).image Prod.fst := by
    ext e
    constructor
    · rintro h
      obtain ⟨hF,himg⟩ := mem_inter.mp h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp himg
      exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,(mem_filter.mp hF).2⟩,rfl⟩
    · rintro h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      have ⟨ha,hxp⟩ := mem_filter.mp hp
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨(hA.1 p ha).1,hxp⟩,mem_image.mpr ⟨p,ha,rfl⟩⟩
  have hc : (F ∩ A.image Prod.fst).card = ac A x := by
    rw [he]
    exact (card_image_of_injOn (by
      intro p hp q hq heq
      by_contra hne
      exact (hA.2 p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 hne).1 heq)).trans rfl
  have hres : F \ A.image Prod.fst = (remaining M A).filter (fun e => x ∈ e) := by
    ext e
    simp only [F, remaining, mem_sdiff, mem_filter]
    tauto
  have h := card_sdiff_add_card_inter F (A.image Prod.fst)
  rw [hc, hres] at h
  exact h


private abbrev rd (M : S) (A : Assign) (x : V) := PairDegree (remaining M A) x

private def weight (M : S) (A : Assign) (x : V) := 49 - rd M A x ^ 2
private def score (M : S) (A : Assign) := ∑ x : V, weight M A x

private lemma best {M : S} (c : Paint M 8) :
    ∃ A, Valid c A ∧ (∀ D, Valid c D → score M D ≤ score M A) ∧
      (∀ D, Valid c D → score M D = score M A → D.card ≤ A.card) := by
  classical
  let cand := ((Pairs M).product (univ : Finset I)).powerset.filter (Valid c)
  have hm (A : Assign) : A ∈ cand ↔ Valid c A := by
    refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_powerset.mpr ?_, h⟩⟩
    exact fun p hp => mem_product.mpr ⟨(h.1 p hp).1, mem_univ _⟩
  obtain ⟨D, hD, hmax⟩ := exists_max_image cand (score M) ⟨∅, (hm _).mpr (by simp [Valid])⟩
  let wins := cand.filter fun A => score M A = score M D
  obtain ⟨A, hA, hcard⟩ := exists_max_image wins card ⟨D, mem_filter.mpr ⟨hD,rfl⟩⟩
  have ha := (mem_filter.mp hA).2
  exact ⟨A, (hm _).mp (mem_filter.mp hA).1,
    fun E hE => ha ▸ hmax E ((hm _).mpr hE),
    fun E hE hs => hcard E (mem_filter.mpr ⟨(hm _).mpr hE, hs.trans ha⟩)⟩

private lemma no_add {M : S} {c : Paint M 8} {A : Assign} (hA : Valid c A)
    (hmax : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card)
    {x y : V} (he : ({x,y} : B) ∈ Pairs M) (hf : ({x,y} : B) ∉ A.image Prod.fst) :
    (used c A x ∪ used c A y) = univ := by
  apply eq_univ_of_forall
  intro i
  by_contra hi
  let p : Entry := ({x,y},i)
  have hp : p ∉ A := fun h => hf (mem_image.mpr ⟨p, h, rfl⟩)
  have hv : Valid c (insert p A) := valid_ins hA he hf (by
    intro z hz hj
    rcases (show z = x ∨ z = y by simpa using hz) with rfl | rfl
    · exact hi (mem_union_left _ hj)
    · exact hi (mem_union_right _ hj))
  have hle : score M A ≤ score M (insert p A) := by
    apply sum_le_sum
    intro z _
    have h₁ := residual_split hA z
    have h₂ := residual_split hv z
    have h₃ := insert_card_inc hp z
    have hle : rd M (insert p A) z ≤ rd M A z := by
      change rd M A z + ac A z = pd M z at h₁
      change rd M (insert p A) z + ac (insert p A) z = pd M z at h₂
      omega
    exact Nat.sub_le_sub_left (Nat.pow_le_pow_left hle 2) _
  have hn := hcard _ hv (le_antisymm (hmax _ hv) hle)
  rw [card_insert_of_notMem hp] at hn
  omega

private lemma no_add_gt {M : S} {c : Paint M 8} {A : Assign}
    (hfull : ∀ x y : V, ({x,y} : B) ∈ Pairs M → ({x,y} : B) ∉ A.image Prod.fst →
      used c A x ∪ used c A y = univ)
    {x y : V} (he : ({x,y} : B) ∈ Pairs M) (hf : ({x,y} : B) ∉ A.image Prod.fst) :
    8 ≤ (used c A x).card + (used c A y).card := by
  have := card_union_le (used c A x) (used c A y)
  rw [hfull x y he hf, card_univ, Fintype.card_fin] at this
  exact this


private lemma score_swap {M : S} {A D : Assign} {x z : V} (hxz : x ≠ z)
    (hs : ∀ w, w ≠ x → w ≠ z → rd M D w = rd M A w) :
    score M D + weight M A x + weight M A z =
      score M A + weight M D x + weight M D z := by
  let R := ((univ : B).erase x).erase z
  have hz : z ∈ (univ : B).erase x := mem_erase.mpr ⟨hxz.symm, mem_univ _⟩
  have split (C : Assign) : (∑ v ∈ R, weight M C v) + weight M C z + weight M C x = score M C := by
    unfold score
    rw [show (∑ v ∈ R, weight M C v) + weight M C z = ∑ v ∈ (univ : B).erase x, weight M C v
      from sum_erase_add _ _ hz, sum_erase_add _ _ (mem_univ x)]
  have he : ∑ v ∈ R, weight M D v = ∑ v ∈ R, weight M A v := by
    apply sum_congr rfl
    intro w hw
    simp [weight, hs w (mem_erase.mp (mem_erase.mp hw).2).1 (mem_erase.mp hw).1]
  have h₁ := split A
  have h₂ := split D
  omega

private lemma sum_group_colors {α : Type*} (K : Finset α) (F : Finset I)
    (g : α → I) (w : α → ℕ) :
    ∑ i ∈ F, ∑ a ∈ K.filter (fun a => g a = i), w a =
      ∑ a ∈ K.filter (fun a => g a ∈ F), w a := by
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp only [eq_comm (a := g a)]
  rw [sum_ite_eq']


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/539e27ca8f59c813ca9bc9482c17519639a0f0f1/proofs/Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.lean#L1040-L1058 (via LTS Wiki)
private lemma sum_inter_incidences {α : Type*} (P : Finset α) (Y : B) (f : α → B) :
    ∑ p ∈ P, (f p ∩ Y).card = ∑ y ∈ Y, (P.filter fun p => y ∈ f p).card := by
  simp only [card_filter]
  have heq (p : α) : (f p ∩ Y).card = ∑ y ∈ Y, if y ∈ f p then 1 else 0 := by
    rw [← card_filter]
    congr 1
    ext y; simp [and_comm]
  simp only [heq, sum_comm (s := P) (t := Y)]

private lemma cross_count {E : S} (Y Z : B) :
    ∑ z ∈ Z, ((nb E z) ∩ Y).card =
      ∑ y ∈ Y, ((nb E y) ∩ Z).card := by
  rw [sum_inter_incidences]
  apply sum_congr rfl
  intro y _
  congr 1
  ext z
  simp [mem_nb, pair_comm y z, and_comm]


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/539e27ca8f59c813ca9bc9482c17519639a0f0f1/proofs/Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.lean#L1060-L1082 (via LTS Wiki)
private def classes (A : Assign) (i : I) : S := (A.filter fun p => p.2 = i).image Prod.fst

private lemma class_mem {A : Assign} {i : I} {e : B} : e ∈ classes A i ↔ (e,i) ∈ A := by
  constructor
  · intro he
    obtain ⟨⟨a,j⟩,hp,hpe⟩ := mem_image.mp he
    have hpi := (mem_filter.mp hp).2
    cases hpe
    cases hpi
    exact (mem_filter.mp hp).1
  · intro h
    exact mem_image.mpr ⟨(e,i),mem_filter.mpr ⟨h,rfl⟩,rfl⟩

private lemma absorbed_eq (A : Assign) : (univ : Finset I).biUnion (classes A) = A.image Prod.fst := by
  ext e
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact mem_image.mpr ⟨(e,i),class_mem.mp hi,rfl⟩
  · intro h
    obtain ⟨⟨a,i⟩,ha,rfl⟩ := mem_image.mp h
    exact mem_biUnion.mpr ⟨i,mem_univ _,class_mem.mpr ha⟩


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/539e27ca8f59c813ca9bc9482c17519639a0f0f1/proofs/Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.lean#L1103-L1139 (via LTS Wiki)
private lemma swap_residual {M : S} {c : Paint M 8} {A D : Assign}
    (hA : Valid c A) (hD : Valid c D) {x z : V}
    (hx : ac D x = ac A x + 1) (hz : ac D z + 1 = ac A z)
    (hr : ∀ w, w ≠ x → w ≠ z → ac D w = ac A w) :
    rd M D x + 1 = rd M A x ∧ rd M D z = rd M A z + 1 ∧
      ∀ w, w ≠ x → w ≠ z → rd M D w = rd M A w := by
  have hs (w : V) (hw : Valid c D) : rd M D w + ac D w = rd M A w + ac A w :=
    (residual_split hw w).trans (residual_split hA w).symm
  refine ⟨?_,?_,?_⟩
  · have := hs x hD
    omega
  · have := hs z hD
    omega
  · intro w hwx hwz
    have := hr w hwx hwz
    have := hs w hD
    omega

private lemma score_transfer {M : S} {c : Paint M 8} {A D : Assign}
    (h7 : ∀ w, pd M w ≤ 7) (hA : Valid c A) (hD : Valid c D) {x z : V}
    (hxz : x ≠ z) (hx : rd M D x + 1 = rd M A x)
    (hz : rd M D z = rd M A z + 1)
    (hr : ∀ w, w ≠ x → w ≠ z → rd M D w = rd M A w) :
    (score M D ≤ score M A → rd M A x ≤ rd M A z + 1) ∧
      (rd M A x = rd M A z + 1 → score M D = score M A) := by
  have hcap (G : Assign) (hG : Valid c G) (w : V) : rd M G w ^ 2 ≤ 49 := by
    have h : rd M G w + ac G w = pd M w := residual_split hG w
    exact Nat.pow_le_pow_left (show rd M G w ≤ 7 by have := h7 w; omega) _
  have h := score_swap (M := M) hxz hr
  simp only [weight] at h
  have h₁ := hcap A hA x
  have h₂ := hcap A hA z
  have h₃ := hcap D hD x
  have h₄ := hcap D hD z
  have ha : rd M A x ^ 2 = rd M D x ^ 2 + 2 * rd M D x + 1 := by rw [← hx]; ring
  have hb : rd M D z ^ 2 = rd M A z ^ 2 + 2 * rd M A z + 1 := by rw [hz]; ring
  exact ⟨by omega, by omega⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/539e27ca8f59c813ca9bc9482c17519639a0f0f1/proofs/Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.lean#L1768-L1827 (via LTS Wiki)
private lemma color_count_sharp {L M : S} {A : Assign} {c : Paint M 8} (hC : Core L M)
    (hpaired : ∀ i, ((Triples M).attach.filter fun a => c a = i).card ≤ 2)
    (Y : B) (F : Finset I)
    (hcover : ∀ y ∈ Y, ∀ i ∈ F, i ∈ used c A y) :
    2 * (Y.card * F.card) ≤ 6 * F.card + Y.card.choose 2 +
      2 * ∑ p ∈ A.filter (fun p => p.2 ∈ F), (p.1 ∩ Y).card := by
  let T := (Triples M).attach
  let f (a : ↑(Triples M)) := (a.1 ∩ Y).card.choose 2
  let w (p : Entry) := (p.1 ∩ Y).card
  have hc (i : I) (hi : i ∈ F) : 2 * Y.card ≤
      6 + (∑ a ∈ T.filter (fun a => c a = i), f a) +
        2 * ∑ p ∈ A.filter (fun p => p.2 = i), w p := by
    have hy : Y ⊆ ((T.filter fun a => c a = i).biUnion fun a => a.1 ∩ Y) ∪
        ((A.filter fun p => p.2 = i).biUnion fun p => p.1 ∩ Y) := by
      intro y hy
      rcases mem_union.mp (hcover y hy i hi) with h | h
      · obtain ⟨a, ha, hci⟩ := mem_tc.mp h
        exact mem_union_left _ (mem_biUnion.mpr
          ⟨a, mem_filter.mpr ⟨mem_attach _ _, hci⟩, mem_inter.mpr ⟨ha, hy⟩⟩)
      · obtain ⟨p, hp, hyp, hci⟩ := mem_pc.mp h
        exact mem_union_right _ (mem_biUnion.mpr
          ⟨p, mem_filter.mpr ⟨hp, hci⟩, mem_inter.mpr ⟨hyp, hy⟩⟩)
    have hbound :=
      (card_le_card hy).trans ((card_union_le _ _).trans
        (Nat.add_le_add (card_biUnion_le) (card_biUnion_le)))
    have ht : 2 * (∑ a ∈ T.filter (fun a => c a = i), (a.1 ∩ Y).card) ≤
        6 + ∑ a ∈ T.filter (fun a => c a = i), f a := by
      rw [mul_sum]
      calc
        _ ≤ ∑ a ∈ T.filter (fun a => c a = i), (3 + f a) := by
          apply sum_le_sum
          intro a _
          have ha := Core.maxSize hC a.1 (Core.subset hC (mem_filter.mp a.2).1)
          have h := (card_le_card (inter_subset_left : a.1 ∩ Y ⊆ a.1)).trans ha
          unfold f
          interval_cases (a.1 ∩ Y).card <;> decide
        _ ≤ _ := by
          rw [sum_add_distrib, sum_const, smul_eq_mul]
          have hb := hpaired i
          change (T.filter fun a => c a = i).card ≤ 2 at hb
          omega
    change Y.card ≤ (∑ a ∈ T.filter (fun a => c a = i), (a.1 ∩ Y).card) +
      ∑ p ∈ A.filter (fun p => p.2 = i), w p at hbound
    omega
  have sum := sum_le_sum hc
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_const, sum_const,
    smul_eq_mul, smul_eq_mul, ← mul_sum, sum_group_colors, sum_group_colors] at sum
  have hlin : Linear (Triples M) := fun a ha b hb hn =>
    (Core.linear hC) a ((Core.subset hC) (mem_filter.mp ha).1) b ((Core.subset hC) (mem_filter.mp hb).1) hn
  have hmass := E19H4R1Analytic.sum_choose_two_inter_le hlin Y
  have hmass' : ∑ a ∈ T.filter (fun a => c a ∈ F), f a ≤ Y.card.choose 2 := by
    have hsub := sum_le_sum_of_subset_of_nonneg
      (filter_subset (fun a => c a ∈ F) T) (fun a _ _ => Nat.zero_le (f a))
    have heq : ∑ a ∈ T, f a = ∑ a ∈ Triples M, (a ∩ Y).card.choose 2 := by
      unfold T f
      exact sum_attach (Triples M) (fun a : B => (a ∩ Y).card.choose 2)
    exact hsub.trans (heq.symm ▸ hmass)
  change 2 * (F.card * Y.card) ≤ F.card * 6 + _ + _ at sum
  rw [Nat.mul_comm F.card Y.card, Nat.mul_comm F.card 6] at sum
  exact sum.trans (by dsimp [w]; omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/539e27ca8f59c813ca9bc9482c17519639a0f0f1/proofs/Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.lean#L4798-L4830 (via LTS Wiki)
private lemma rd_add_ac {M : S} {c : Paint M 8} {A : Assign} (hA : Valid c A) (x : V) :
    rd M A x + ac A x = pd M x := residual_split hA x

private lemma td_v9_eq1 {L M : S} (hC : Core L M) : ∃ v9 : V, td M v9 = 1 := by
  obtain ⟨v9, hv9L⟩ := Core.degreeNine hC
  have hLd := Ldegree hC v9
  have hpL : pd L v9 = 9 := by
    change ((L.filter fun e => e.card = 2).filter fun e => v9 ∈ e).card = 9
    have heq : (L.filter fun e => e.card = 2).filter (fun e => v9 ∈ e) =
        L.filter fun e => e.card = 2 ∧ v9 ∈ e := by
      ext e; simp only [mem_filter]; tauto
    rw [heq, hv9L]
  exact ⟨v9, by omega⟩

private lemma td_pos_of_full {L M : S} (hC : Core L M) (v : V) : 1 ≤ td M v := by
  have hfull : (Triples M).biUnion id = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    have htr : Triples M = Triples L := Core.triples hC
    rw [htr, Core.full hC, card_univ, Fintype.card_fin]
  have hv : v ∈ (Triples M).biUnion id := hfull.symm ▸ mem_univ v
  obtain ⟨t, ht, hvt⟩ := mem_biUnion.mp hv
  exact card_pos.mpr ⟨t, mem_filter.mpr ⟨ht, hvt⟩⟩

private lemma td_le_5 {L M : S} (hC : Core L M) (v : V) : td M v ≤ 5 := by
  have := d_bound hC v; omega

private lemma h3_triples {L M : S} (hC : Core L M) : ∀ a ∈ Triples M, a.card = 3 := fun a ha => by
  have hge := (mem_filter.mp ha).2
  have hle := Core.maxSize hC a (Core.subset hC (mem_filter.mp ha).1)
  omega

private lemma hlin_triples {L M : S} (hC : Core L M) : Linear (Triples M) := fun a ha b hb =>
  Core.linear hC a (Core.subset hC (mem_filter.mp ha).1) b (Core.subset hC (mem_filter.mp hb).1)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/539e27ca8f59c813ca9bc9482c17519639a0f0f1/proofs/Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.lean#L4836-L4960 (via LTS Wiki)
private lemma sum_td_all {L M : S} (hC : Core L M) : ∑ v : V, td M v = 3 * (Triples M).card := by
  have h1 : ∑ v : V, td M v = ∑ a ∈ Triples M, (univ.filter fun v : V => v ∈ a).card := by
    simp only [td, card_filter]; rw [Finset.sum_comm]
  rw [h1]
  calc ∑ a ∈ Triples M, (univ.filter fun v : V => v ∈ a).card
      = ∑ _a ∈ Triples M, 3 := sum_congr rfl fun a ha => by
          have : univ.filter (fun v : V => v ∈ a) = a := by ext v; simp
          rw [this, h3_triples hC a ha]
    _ = 3 * (Triples M).card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- Swap optimality for k = 8. -/
private lemma swap_rd_le {M : S} (h7 : ∀ v, pd M v ≤ 7) {c : Paint M 8} {A : Assign}
    (hA : Valid c A) (hm : ∀ D, Valid c D → score M D ≤ score M A)
    {x y z : V} {i : I} (he : ({x, y} : B) ∈ remaining M A)
    (hp : (({y, z} : B), i) ∈ A) (hix : i ∉ used c A x) :
    rd M A x ≤ rd M A z + 1 := by
  obtain ⟨heP, heN⟩ := mem_sdiff.mp he
  have hxy : x ≠ y := mem_pair_ne heP
  have hyz : y ≠ z := mem_pair_ne (hA.1 _ hp).1
  have hxz : x ≠ z := fun h => hix (mem_union_right _ (mem_pc.mpr ⟨_, hp, by simp [h], rfl⟩))
  let D := insert (({x, y} : B), i) (A.erase (({y, z} : B), i))
  have hD : Valid c D := swap_valid hA hp hix heP heN
  obtain ⟨_, hDx, hDz, hrest⟩ := swap_counts hxy hxz hyz hp heN
  obtain ⟨hxD, hzD, hrD⟩ := swap_residual hA hD hDx hDz hrest
  exact (score_transfer h7 hA hD hxz hxD hzD hrD).1 (hm D hD)

/-- Recolor-and-Add lemma for k = 8. -/
private lemma recolor_no_common_free {M : S} (h7 : ∀ v, pd M v ≤ 7) {c : Paint M 8} {A : Assign}
    (hA : Valid c A) (hm : ∀ D, Valid c D → score M D ≤ score M A)
    {x y z : V} {i : I} (he : ({x, y} : B) ∈ remaining M A)
    (hp : (({y, z} : B), i) ∈ A) (hix : i ∉ used c A x) :
    used c A y ∪ used c A z = univ := by
  by_contra hne
  obtain ⟨j, _, hj⟩ := exists_mem_notMem_of_card_lt_card
    (s := used c A y ∪ used c A z) (t := (univ : Finset I))
    (lt_of_le_of_ne (card_le_univ _) (fun h => hne (eq_of_subset_of_card_le (subset_univ _) (by omega))))
  have hjy : j ∉ used c A y := fun h => hj (mem_union_left _ h)
  have hjz : j ∉ used c A z := fun h => hj (mem_union_right _ h)
  have hji : j ≠ i := fun h => hjy (h ▸ mem_union_right _ (mem_pc.mpr ⟨({y, z}, i), hp, by simp, rfl⟩))
  obtain ⟨heP, heN⟩ := mem_sdiff.mp he
  let A1 := A.erase ({y, z}, i)
  have hA1 : Valid c A1 := valid_sub hA (erase_subset _ _)
  have hnot_yz : ({y, z} : B) ∉ A1.image Prod.fst := fun h => by
    obtain ⟨q, hq, hq1⟩ := mem_image.mp h
    obtain ⟨hqne, hqA⟩ := mem_erase.mp hq
    exact (hA.2 q hqA ({y, z}, i) hp hqne).1 hq1
  let A2 := insert (({y, z} : B), j) A1
  have hA2 : Valid c A2 :=
    valid_ins hA1 (hA.1 _ hp).1 hnot_yz fun w hw => by
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact fun h => hjy (used_sub (erase_subset _ _) w h)
      · exact fun h => hjz (used_sub (erase_subset _ _) w h)
  have hnot_xy : ({x, y} : B) ∉ A2.image Prod.fst := by
    intro h; rw [image_insert] at h
    rcases mem_insert.mp h with heq | h1
    · exact heN (mem_image.mpr ⟨({y, z}, i), hp, heq.symm⟩)
    · obtain ⟨q, hq, hq1⟩ := mem_image.mp h1
      exact heN (mem_image.mpr ⟨q, (mem_erase.mp hq).2, hq1⟩)
  have hi_not_A2 (w : V) (hw1 : i ∉ used c A1 w) : i ∉ used c A2 w := by
    intro hu
    rcases mem_union.mp hu with ht | hq
    · exact hw1 (mem_union_left _ ht)
    · obtain ⟨q, hq, hqw, hqi⟩ := mem_pc.mp hq
      rcases mem_insert.mp hq with rfl | hq1
      · exact hji hqi
      · exact hw1 (mem_union_right _ (mem_pc.mpr ⟨q, hq1, hqw, hqi⟩))
  let A3 := insert (({x, y} : B), i) A2
  have hA3 : Valid c A3 :=
    valid_ins hA2 heP hnot_xy fun w hw => by
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hi_not_A2 w fun h => hix (used_sub (erase_subset _ _) w h)
      · exact hi_not_A2 w (erase_free hA hp (by simp))
  have himg : A3.image Prod.fst = insert {x, y} (A.image Prod.fst) := by
    ext e; simp only [A3, A2, A1, image_insert, mem_insert, mem_image, mem_erase]
    constructor
    · rintro (rfl | rfl | ⟨q, ⟨_, hqA⟩, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨({y, z}, i), hp, rfl⟩
      · exact Or.inr ⟨q, hqA, rfl⟩
    · rintro (rfl | ⟨q, hqA, rfl⟩)
      · exact Or.inl rfl
      · by_cases hqp : q = ({y, z}, i)
        · subst hqp; exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨q, ⟨hqp, hqA⟩, rfl⟩)
  have hrem : remaining M A3 = (remaining M A).erase {x, y} := by
    ext e; simp only [remaining, himg, mem_sdiff, mem_insert, mem_erase]; tauto
  have hrd (w : V) : rd M A3 w = if w = x ∨ w = y then rd M A w - 1 else rd M A w := by
    change PairDegree (remaining M A3) w = _
    rw [hrem]
    by_cases hw : w = x ∨ w = y
    · rw [if_pos hw]
      have hmem : ({x, y} : B) ∈ (remaining M A).filter (w ∈ ·) :=
        mem_filter.mpr ⟨he, by rcases hw with rfl | rfl <;> simp⟩
      have heq : ((remaining M A).erase {x, y}).filter (w ∈ ·) =
          ((remaining M A).filter (w ∈ ·)).erase {x, y} := by
        ext e; simp only [mem_filter, mem_erase]; tauto
      change (((remaining M A).erase {x, y}).filter (w ∈ ·)).card = ((remaining M A).filter (w ∈ ·)).card - 1
      rw [heq, card_erase_of_mem hmem]
    · rw [if_neg hw]
      have hnot : w ∉ ({x, y} : B) := by simp [hw]
      have heq : ((remaining M A).erase {x, y}).filter (w ∈ ·) =
          (remaining M A).filter (w ∈ ·) := by
        ext e; simp only [mem_filter, mem_erase]
        exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨fun h => hnot (h ▸ h2), h1⟩, h2⟩⟩
      change (((remaining M A).erase {x, y}).filter (w ∈ ·)).card = ((remaining M A).filter (w ∈ ·)).card
      rw [heq]
  have hrx : 1 ≤ rd M A x := card_pos.mpr ⟨{x, y}, mem_filter.mpr ⟨he, by simp⟩⟩
  have hrd_le7 (w : V) : rd M A w ≤ 7 := by have := rd_add_ac hA w; have := h7 w; omega
  have hsc : score M A < score M A3 := by
    unfold score weight
    refine sum_lt_sum (fun w _ => ?_) ⟨x, mem_univ x, ?_⟩
    · rw [hrd w]; split_ifs with h
      · have hsq : (rd M A w - 1) ^ 2 ≤ rd M A w ^ 2 := Nat.pow_le_pow_left (Nat.sub_le _ _) 2
        omega
      · exact le_rfl
    · rw [hrd x, if_pos (Or.inl rfl)]
      have h7x := hrd_le7 x
      have hsq : (rd M A x - 1) ^ 2 < rd M A x ^ 2 :=
        Nat.pow_lt_pow_left (by omega : rd M A x - 1 < rd M A x) (by decide)
      have h49 : rd M A x ^ 2 ≤ 49 := by nlinarith
      omega
  have := hm A3 hA3
  omega


end Match15

namespace Match15
open Finset
open scoped Classical
open private Core Core.size Core.linear Core.cover Core.maxSize Core.subset Core.triples Core.paired Core.full Core.degreeNine MatchCertificate Load HardEdges Tight ForestOn
  Compatible Compatible.mk Absorbed Seed Seed.mk
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1


structure Hyp (L M : S) : Prop where
  core : Core L M
  cap : ∀ v, pd M v ≤ 7
  size : (Triples M).card = 15

variable {L M : S}
abbrev highAt (M : S) (x : V) := pd M x + td M x = 9
abbrev lowAt (M : S) (x : V) := pd M x + td M x ≤ 8
abbrev inside (E : S) (W : B) := E.filter fun e => e ⊆ W

lemma Hyp.cap9 (h : Hyp L M) (x : V) : pd M x + td M x ≤ 9 := by
  have := h.cap x
  have := d_bound h.core x
  omega

lemma Hyp.high (h : Hyp L M) {x : V} (hx : highAt M x) :
    pd M x = 7 ∧ td M x = 2 := by
  have := h.cap x
  have := d_bound h.core x
  unfold highAt at hx
  omega

lemma Hyp.sub (h : Hyp L M) : Pairs M ⊆ Pairs L := by
  intro e he
  exact mem_filter.mpr ⟨Core.subset h.core (mem_filter.mp he).1, pair2 he⟩

lemma Hyp.full (h : Hyp L M) {x : V} (hx : pd M x + 2 * td M x = 11)
    {e : B} (he : e ∈ Pairs L) (hxe : x ∈ e) : e ∈ Pairs M := by
  have H : (Pairs M).filter (fun a => x ∈ a) = (Pairs L).filter (fun a => x ∈ a) := by
    apply eq_of_subset_of_card_le (filter_subset_filter _ h.sub)
    change pd L x ≤ pd M x
    have := Ldegree h.core x
    omega
  have hg : e ∈ (Pairs M).filter (fun a => x ∈ a) := by rw [H]; exact mem_filter.mpr ⟨he,hxe⟩
  exact (mem_filter.mp hg).1

lemma incidences (E : S) (W : B) :
    ∑ v ∈ W, PairDegree E v = ∑ e ∈ E, (e ∩ W).card :=
  (sum_inter_incidences E W id).symm

lemma pair_total (E : S) (hp : ∀ e ∈ E, e.card = 2) :
    ∑ v : V, PairDegree E v = E.card * 2 := by
  rw [incidences]
  simp only [inter_univ]
  rw [sum_congr rfl (fun e he => hp e he),sum_const,smul_eq_mul]

lemma Hyp.totalL (h : Hyp L M) : (Pairs L).card = 21 := by
  have hs := sum_congr (s₁ := (univ : B)) rfl (fun v _ => Ldegree h.core v)
  rw [sum_add_distrib, ← mul_sum, sum_td_all h.core, h.size, sum_const, smul_eq_mul,
    card_univ, Fintype.card_fin] at hs
  have hp : ∑ v : V, pd L v = (Pairs L).card * 2 := pair_total _ (fun _ he => pair2 he)
  omega

lemma Hyp.totalM (h : Hyp L M) : (Pairs M).card ≤ 19 := by
  obtain ⟨x,hx⟩ := td_v9_eq1 h.core
  let D := Pairs L \ Pairs M
  have hsub : (Pairs L).filter (fun a => x ∈ a) ⊆ (Pairs M).filter (fun a => x ∈ a) ∪ D := by
    intro a ha
    by_cases ham : a ∈ Pairs M
    · exact mem_union_left _ (mem_filter.mpr ⟨ham,(mem_filter.mp ha).2⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_filter.mp ha).1,ham⟩)
  have hd : pd L x ≤ pd M x + D.card := (card_le_card hsub).trans (card_union_le _ _)
  have hc : D.card = 21 - (Pairs M).card := by
    unfold D
    rw [card_sdiff_of_subset h.sub, h.totalL]
  have := h.cap x
  have := Ldegree h.core x
  omega


lemma charge {E : S} (hp : ∀ e ∈ E, e.card = 2) (W : B) :
    ∑ v ∈ W, PairDegree E v ≤ E.card + (inside E W).card := by
  rw [incidences]
  have hb (e : B) (he : e ∈ E) : (e ∩ W).card ≤ 1 + if e ⊆ W then 1 else 0 := by
    have hle : (e ∩ W).card ≤ e.card := card_le_card inter_subset_left
    have := hp e he
    split_ifs with h
    · omega
    · have hn : (e ∩ W).card ≠ e.card := by
        intro H
        apply h
        have ha := eq_of_subset_of_card_le (show e ∩ W ⊆ e from inter_subset_left) H.ge
        exact ha ▸ (inter_subset_right : e ∩ W ⊆ W)
      omega
  have hh := sum_le_sum hb
  rw [sum_add_distrib, sum_const, smul_eq_mul, Nat.mul_one, ← card_filter] at hh
  exact hh

lemma inside_sub {E : S} (hp : ∀ e ∈ E, e.card = 2) (W : B) :
    inside E W ⊆ W.powersetCard 2 := by
  intro e he
  exact mem_powersetCard.mpr ⟨(mem_filter.mp he).2,hp e (mem_filter.mp he).1⟩

lemma Hyp.count (h : Hyp L M) (W : B) :
    ∑ v ∈ W, pd L v ≤ 21 + (inside (Pairs L) W).card := by
  have hh := charge (E := Pairs L) (fun _ he => pair2 he) W
  rw [h.totalL] at hh
  exact hh

lemma Hyp.bound (h : Hyp L M) (W : B) :
    ∑ v ∈ W, pd L v ≤ 21 + W.card.choose 2 := by
  apply (h.count W).trans
  apply Nat.add_le_add_left
  rw [← card_powersetCard]
  exact card_le_card (inside_sub (fun _ he => pair2 he) W)

lemma Hyp.rare (h : Hyp L M) (W : B) (hW : ∀ v ∈ W, td M v ≤ 2) :
    W.card ≤ 3 := by
  by_contra! hn
  obtain ⟨v,hv⟩ := td_v9_eq1 h.core
  obtain ⟨U,hU,h3⟩ := exists_subset_card_eq (s := W.erase v) (n := 3)
    (by by_cases hv' : v ∈ W
        · rw [card_erase_of_mem hv']; omega
        · rw [erase_eq_of_notMem hv']; omega)
  have hs : 3 * 7 ≤ ∑ x ∈ U, pd L x := by
    have hh (x) (hx : x ∈ U) : 7 ≤ pd L x := by
      have := hW x (mem_erase.mp (hU hx)).2
      have := Ldegree h.core x
      omega
    simpa [h3] using sum_le_sum hh
  have hnot : v ∉ U := fun hv' => notMem_erase v W (hU hv')
  have hh := h.bound (insert v U)
  rw [sum_insert hnot,card_insert_of_notMem hnot,h3,show Nat.choose (3+1) 2 = 6 by decide] at hh
  have := Ldegree h.core v
  omega


lemma Hyp.twoLow (h : Hyp L M) {a b v : V}
    (ha : td M a = 2) (hb : td M b = 2) (hv : td M v = 1) (hab : a ≠ b)
    {c : V} (hc : td M c ≤ 3) :
    c ∈ ({a,b,v} : B) := by
  by_contra hnot
  have hav : a ≠ v := by intro e;rw [e] at ha;omega
  have hbv : b ≠ v := by intro e;rw [e] at hb;omega
  have hbb := h.bound (insert c {a,b,v})
  rw [sum_insert hnot, card_insert_of_notMem hnot] at hbb
  simp [sum_insert, card_insert_of_notMem, hab,hav,hbv] at hbb
  have := Ldegree h.core a
  have := Ldegree h.core b
  have := Ldegree h.core v
  have := Ldegree h.core c
  have hx : Nat.choose 4 2 = 6 := by decide
  omega

lemma Hyp.uniqueHigh (h : Hyp L M) {W : B} (hW : ∀ v ∈ W, td M v ≤ 3)
    (h4 : 4 ≤ W.card) {a b : V} (ha : highAt M a) (hb : highAt M b) : a = b := by
  by_contra hn
  obtain ⟨v,hv⟩ := td_v9_eq1 h.core
  have hs : W ⊆ ({a,b,v} : B) :=
    fun _ hc => h.twoLow (h.high ha).2 (h.high hb).2 hv hn (hW _ hc)
  have := (card_le_card hs).trans (card_insert_le _ _)
  have := card_insert_le b ({v} : B)
  rw [card_singleton] at this
  omega

end Match15

namespace Match15
open Finset
open scoped Classical
open private Core Core.size Core.linear Core.cover Core.maxSize Core.subset Core.triples Core.paired Core.full Core.degreeNine MatchCertificate Load HardEdges Tight ForestOn
  Compatible Compatible.mk Absorbed Seed Seed.mk
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1


structure Opt {M : S} (c : Paint M 8) (A : Assign) : Prop where
  val : Valid c A
  max : ∀ D, Valid c D → score M D ≤ score M A
  ties : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card

abbrev Small {M : S} (c : Paint M 8) :=
  ∀ i, ((Triples M).attach.filter fun a => c a = i).card ≤ 2

abbrev free {M : S} (c : Paint M 8) (A : Assign) (x : V) : Finset I := univ \ used c A x
abbrev ys (M : S) (A : Assign) (x : V) := nb (remaining M A) x
abbrev active {M : S} (c : Paint M 8) (A : Assign) (x : V) :=
  A.filter fun p => p.2 ∈ free c A x
abbrev threats {M : S} (c : Paint M 8) (A : Assign) (x : V) :=
  (active c A x).filter fun p => (p.1 ∩ ys M A x).Nonempty
abbrev mass {M : S} (c : Paint M 8) (A : Assign) (x : V) :=
  ∑ p ∈ active c A x, (p.1 ∩ ys M A x).card
def zs {M : S} (c : Paint M 8) (A : Assign) (x : V) : B :=
  univ.filter fun z => ∃ y ∈ ys M A x, ∃ i ∈ free c A x, (({y,z} : B),i) ∈ A


variable {L M : S} {c : Paint M 8} {A : Assign} {x y z : V} {i : I}

lemma revpair {E : S} (he : ({x,y} : B) ∈ E) : ({y,x} : B) ∈ E := by
  rw [pair_comm]; exact he

lemma rtwo {e : B} (he : e ∈ remaining M A) : e.card = 2 :=
  pair2 (mem_sdiff.mp he).1

lemma ysize : (ys M A x).card = rd M A x := nb_card (fun _ he => rtwo he) x

lemma memZ : z ∈ zs c A x ↔ ∃ y ∈ ys M A x, ∃ i ∈ free c A x, (({y,z} : B),i) ∈ A :=
  mem_filter.trans (and_iff_right (mem_univ z))

lemma Opt.cover (o : Opt c A) (he : ({x,y} : B) ∈ remaining M A) :
    used c A x ∪ used c A y = univ :=
  no_add o.val o.max o.ties (mem_sdiff.mp he).1 (mem_sdiff.mp he).2

lemma Opt.weight (o : Opt c A) (hc : Proper c) (x : V) :
    (used c A x).card + rd M A x = pd M x + td M x := by
  rw [used_card hc o.val]
  have := rd_add_ac o.val x
  omega

lemma Opt.freeSize (o : Opt c A) (hc : Proper c) (x : V) :
    (free c A x).card + (pd M x + td M x) = 8 + rd M A x := by
  have := o.weight hc x
  have hu : (used c A x).card ≤ 8 := by simpa using card_le_univ (used c A x)
  rw [free,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  omega

lemma Opt.edge (o : Opt c A) (hc : Proper c) (he : ({x,y} : B) ∈ remaining M A) :
    8 + rd M A x + rd M A y ≤ (pd M x + td M x) + (pd M y + td M y) := by
  have := o.weight hc x
  have := o.weight hc y
  have := no_add_gt (fun _ _ => no_add o.val o.max o.ties) (mem_sdiff.mp he).1 (mem_sdiff.mp he).2
  omega

lemma Opt.freeUsed (o : Opt c A) (hy : y ∈ ys M A x) (hi : i ∈ free c A x) :
    i ∈ used c A y := by
  have hi' : i ∈ used c A x ∪ used c A y := by rw [o.cover (mem_nb.mp hy)]; simp
  exact (mem_union.mp hi').resolve_left (mem_sdiff.mp hi).2

lemma Opt.colors (o : Opt c A) (h : Hyp L M) (hs : Small c) (x : V) :
    2 * (rd M A x * (free c A x).card) ≤
    6 * (free c A x).card + (rd M A x).choose 2 + 2 * mass c A x := by
  have H := color_count_sharp h.core hs (ys M A x) (free c A x)
    (A := A) (fun _ hy _ hi => o.freeUsed hy hi)
  rw [ysize] at H
  exact H


lemma Opt.block (o : Opt c A) (h : Hyp L M) (hz : z ∈ zs c A x) :
    x ≠ z ∧ 1 ≤ ac A z ∧ rd M A x ≤ rd M A z + 1 := by
  obtain ⟨y,hy,i,hi,hp⟩ := memZ.mp hz
  have hix := (mem_sdiff.mp hi).2
  have hxz : x ≠ z := fun e => hix (mem_union_right _
    (mem_pc.mpr ⟨_,hp,by simp [e],rfl⟩))
  refine ⟨hxz,?_,swap_rd_le h.cap o.val o.max (mem_nb.mp hy) hp hix⟩
  exact card_pos.mpr ⟨_,mem_filter.mpr ⟨hp,by simp⟩⟩

lemma Opt.move (o : Opt c A) (h : Hyp L M) (hz : z ∈ zs c A x)
    (he : rd M A x = rd M A z + 1) :
    ∃ D, Opt c D ∧ rd M D z = rd M A x ∧
      (∀ w, w ≠ x → w ≠ z → rd M D w = rd M A w) ∧
      (∀ u w, u ≠ x → w ≠ x → ({u,w} : B) ∈ remaining M A → ({u,w} : B) ∈ remaining M D) := by
  have hxz := (o.block h hz).1
  obtain ⟨y,hy,i,hi,hp⟩ := memZ.mp hz
  obtain ⟨heP,heN⟩ := mem_sdiff.mp (mem_nb.mp hy)
  have hxy := mem_pair_ne heP
  have hyz := mem_pair_ne (o.val.1 _ hp).1
  let D := insert (({x,y} : B),i) (A.erase (({y,z} : B),i))
  have hD : Valid c D := swap_valid o.val hp (mem_sdiff.mp hi).2 heP heN
  obtain ⟨hcard, hDx, hDz, hrest⟩ := swap_counts hxy hxz hyz hp heN
  obtain ⟨hxD,hzD,hrD⟩ := swap_residual o.val hD hDx hDz hrest
  have heq := (score_transfer h.cap o.val hD hxz hxD hzD hrD).2 he
  refine ⟨D,⟨hD,fun E hE => (o.max E hE).trans heq.ge,fun E hE hs =>
      (o.ties E hE (hs.trans heq)).trans hcard.ge⟩,hzD.trans he.symm,hrD,?_⟩
  intro u w hu hw huw
  obtain ⟨huw1,huw2⟩ := mem_sdiff.mp huw
  refine mem_sdiff.mpr ⟨huw1,fun hh => ?_⟩
  obtain ⟨p,hpD,hpe⟩ := mem_image.mp hh
  rcases mem_insert.mp hpD with rfl | hh
  · have hxin : x ∈ ({u,w} : B) := hpe ▸ (by simp)
    simp [hu.symm,hw.symm] at hxin
  · exact huw2 (mem_image.mpr ⟨p,(mem_erase.mp hh).2,hpe⟩)

end Match15

namespace Match15
open Finset
open scoped Classical
open private Core Core.size Core.linear Core.cover Core.maxSize Core.subset Core.triples Core.paired Core.full Core.degreeNine MatchCertificate Load HardEdges Tight ForestOn
  Compatible Compatible.mk Absorbed Seed Seed.mk
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1


variable {L M : S} {c : Paint M 8} {A : Assign} {x y z : V} {i : I}

lemma Opt.mates (o : Opt c A) (hy : y ∈ ys M A x) {p : Entry}
    (hp : p ∈ active c A x) (hyp : y ∈ p.1) :
    ∃ z ∈ zs c A x, z ≠ y ∧ p.1 = {y,z} := by
  obtain ⟨ha,hi⟩ := mem_filter.mp hp
  obtain ⟨z,hz,he⟩ := ends (pair2 (o.val.1 p ha).1) hyp
  refine ⟨z,memZ.mpr ⟨y,hy,p.2,hi,?_⟩,hz,he⟩
  rw [← he]
  exact ha

lemma Opt.boundMass (o : Opt c A) (x : V) :
    mass c A x ≤ ∑ z ∈ zs c A x, ac A z := by
  have h (p : Entry) (hp : p ∈ active c A x) :
      (p.1 ∩ ys M A x).card ≤ (p.1 ∩ zs c A x).card := by
    by_cases he : (p.1 ∩ ys M A x).Nonempty
    · obtain ⟨y,hy⟩ := he
      obtain ⟨hye,hyY⟩ := mem_inter.mp hy
      obtain ⟨z,hz,hzy,hp1⟩ := o.mates hyY hp hye
      by_cases hzY : z ∈ ys M A x
      · obtain ⟨v,hv,hvz,hv1⟩ := o.mates hzY hp (by simp [hp1])
        have hvy : v = y := by
          have hvp : v ∈ p.1 := by simp [hv1]
          simpa [hp1,hvz] using hvp
        subst v
        apply card_le_card
        intro a ha
        obtain ⟨ha1,_⟩ := mem_inter.mp ha
        refine mem_inter.mpr ⟨ha1,?_⟩
        rw [hp1] at ha1
        exact (insert_subset_iff.mpr ⟨hv,singleton_subset_iff.mpr hz⟩) ha1
      · have hle : p.1 ∩ ys M A x ⊆ {y} := by
          intro a ha
          obtain ⟨ha1,haY⟩ := mem_inter.mp ha
          rw [hp1] at ha1
          rcases mem_insert.mp ha1 with rfl | e
          · simp
          · exact (hzY ((mem_singleton.mp e) ▸ haY)).elim
        have hge : 0 < (p.1 ∩ zs c A x).card :=
          card_pos.mpr ⟨z,mem_inter.mpr ⟨by simp [hp1],hz⟩⟩
        exact (card_le_card hle).trans (by rw [card_singleton];omega)
    · rw [not_nonempty_iff_eq_empty.mp he, card_empty];omega
  apply (sum_le_sum h).trans
  rw [sum_inter_incidences (active c A x) (zs c A x) Prod.fst]
  exact sum_le_sum fun _ _ => card_le_card (filter_subset_filter _ (filter_subset _ _))

lemma Opt.neigh (o : Opt c A) (hy : y ∈ ys M A x) :
    (free c A x).card ≤ td M y + ((zs c A x).erase y).card := by
  let D := (active c A x).filter fun p => y ∈ p.1
  have hm (p : Entry) (hp : p ∈ D) :
      ∃ z ∈ (zs c A x).erase y, p.1 = {y,z} := by
    obtain ⟨ha,he⟩ := mem_filter.mp hp
    obtain ⟨z,hz,hzy,hp1⟩ := o.mates hy ha he
    exact ⟨z,mem_erase.mpr ⟨hzy,hz⟩,hp1⟩
  have hd : D.card ≤ ((zs c A x).erase y).card := by
    have hsub : D.image Prod.fst ⊆ ((zs c A x).erase y).image (fun z => ({y,z} : B)) := by
      intro e he
      obtain ⟨p,hp,rfl⟩ := mem_image.mp he
      obtain ⟨z,hz,hp1⟩ := hm p hp
      exact mem_image.mpr ⟨z,hz,hp1.symm⟩
    have hda : D ⊆ A := (filter_subset _ _).trans (filter_subset _ _)
    have hinj : Set.InjOn Prod.fst (D : Set Entry) := fun p hp q hq eq =>
      Classical.byContradiction fun ne => (o.val.2 _ (hda hp) _ (hda hq) ne).1 eq
    rw [← card_image_of_injOn hinj]
    exact (card_le_card hsub).trans card_image_le
  have hu : free c A x ⊆ tc c y ∪ D.image Prod.snd := by
    intro i hi
    rcases mem_union.mp (o.freeUsed hy hi) with ht|ha
    · exact mem_union_left _ ht
    · obtain ⟨p,hp,he,hi'⟩ := mem_pc.mp ha
      exact mem_union_right _ (mem_image.mpr ⟨p,
        mem_filter.mpr ⟨mem_filter.mpr ⟨hp,hi'.symm ▸ hi⟩,he⟩,hi'⟩)
  apply (card_le_card hu).trans
  apply (card_union_le _ _).trans
  refine Nat.add_le_add ?_ (card_image_le.trans hd)
  unfold tc
  exact card_image_le.trans (ti_card _).le


lemma Opt.r5 (o : Opt c A) (h : Hyp L M) (hc : Proper c) (hs : Small c) (x : V) :
    rd M A x ≤ 5 := by
  by_contra! hn
  have hx := rd_add_ac o.val x
  have hx7 := h.cap x
  have hz (z : V) (hz : z ∈ zs c A x) : td M z ≤ 2 ∧ ac A z ≤ 2 := by
    obtain ⟨_,hg,hr⟩ := o.block h hz
    have := rd_add_ac o.val z
    have := d_bound h.core z
    have := h.cap z
    omega
  have hout : x ∉ zs c A x := fun h0 => (o.block h h0).1 rfl
  have hrare := h.rare (insert x (zs c A x)) (by
    intro z hz'
    rcases mem_insert.mp hz' with rfl|ht
    · have := d_bound h.core z;omega
    · exact (hz _ ht).1)
  rw [card_insert_of_notMem hout] at hrare
  have hm := (o.boundMass x).trans (sum_le_sum (fun z h1 => (hz z h1).2))
  rw [sum_const,smul_eq_mul] at hm
  have hsize := o.freeSize hc x
  have := h.cap9 x
  have col := o.colors h hs x
  rcases (show rd M A x = 6 ∨ rd M A x = 7 by omega) with he|he
  · rw [he,show (6:ℕ).choose 2 = 15 by decide] at col
    omega
  · rw [he,show (7:ℕ).choose 2 = 21 by decide] at col
    omega

lemma Opt.charge5 (o : Opt c A) (h : Hyp L M) (hc : Proper c) (hs : Small c)
    (hx : rd M A x = 5) :
    3 ≤ mass c A x ∧ 2 * (free c A x).card ≤ mass c A x + 5 ∧
    mass c A x ≤ (zs c A x).card * 3 := by
  have hsize := o.freeSize hc x
  have := h.cap9 x
  have col := o.colors h hs x
  rw [hx,show (5:ℕ).choose 2 = 10 by decide] at col
  refine ⟨by omega,by omega,?_⟩
  have ha (z : V) (hz : z ∈ zs c A x) : ac A z ≤ 3 := by
    have := (o.block h hz).2.2
    have := rd_add_ac o.val z
    have := h.cap z
    omega
  simpa using (o.boundMass x).trans (sum_le_sum ha)

lemma Opt.total (o : Opt c A) (h : Hyp L M) :
    (remaining M A).card + A.card ≤ 19 := by
  have hinj : Set.InjOn Prod.fst (A : Set Entry) := fun p hp q hq eq =>
    Classical.byContradiction fun ne => (o.val.2 _ hp _ hq ne).1 eq
  have hsub : A.image Prod.fst ⊆ Pairs M := by
    intro e he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    exact (o.val.1 p hp).1
  have hsize := card_sdiff_add_card_eq_card hsub
  rw [card_image_of_injOn hinj] at hsize
  exact hsize.le.trans h.totalM

end Match15

namespace Match15
open Finset
open scoped Classical
open private Core Core.size Core.linear Core.cover Core.maxSize Core.subset Core.triples Core.paired Core.full Core.degreeNine MatchCertificate Load HardEdges Tight ForestOn
  Compatible Compatible.mk Absorbed Seed Seed.mk
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1


variable {L M : S} {c : Paint M 8} {A : Assign} {x y z : V} {i : I}

lemma Opt.sparse (o : Opt c A) (h : Hyp L M) (hx : rd M A x = 5) :
    ∀ z ∈ insert x (zs c A x), td M z ≤ 3 := by
  intro z hz
  rcases mem_insert.mp hz with rfl|hz
  · have := rd_add_ac o.val z
    have := d_bound h.core z
    omega
  · obtain ⟨_,ha,hr⟩ := o.block h hz
    have := rd_add_ac o.val z
    have := d_bound h.core z
    omega

lemma Opt.chargeLow (o : Opt c A) (h : Hyp L M) (hc : Proper c)
    (hx : rd M A x = 5) (hl : lowAt M x) (hz : z ∈ zs c A x) (hy : z ∈ ys M A x) :
    highAt M z ∧ 4 ≤ (zs c A x).card := by
  have hr := (o.block h hz).2.2
  have he := o.edge hc (mem_nb.mp hy)
  have hu := h.cap9 z
  unfold lowAt at hl
  have hz9 : highAt M z := by unfold highAt;omega
  have := (h.high hz9).2
  have := o.freeSize hc x
  have hh := o.neigh hy
  rw [card_erase_of_mem hz] at hh
  exact ⟨hz9,by omega⟩

lemma Opt.threatBound (o : Opt c A) (h : Hyp L M) (hc : Proper c)
    (hx : rd M A x = 5) (hl : lowAt M x) :
    mass c A x + ac A x ≤ A.card := by
  have hu (p : Entry) (hp : p ∈ active c A x) : (p.1 ∩ ys M A x).card ≤ 1 := by
    by_contra! hn
    have hh : p.1.card = 2 := pair2 (o.val.1 _ (mem_filter.mp hp).1).1
    have hh' : p.1 ∩ ys M A x = p.1 :=
      eq_of_subset_of_card_le inter_subset_left (by omega)
    have hsub : p.1 ⊆ ys M A x := hh' ▸ (inter_subset_right : p.1 ∩ ys M A x ⊆ ys M A x)
    obtain ⟨v,w,hvw,he⟩ := card_eq_two.mp hh
    have hv : v ∈ p.1 := by simp [he]
    have hw : w ∈ p.1 := by simp [he]
    have hzw : w ∈ zs c A x := memZ.mpr ⟨v,hsub hv,p.2,(mem_filter.mp hp).2,
      by rw [← he];exact (mem_filter.mp hp).1⟩
    have hzv : v ∈ zs c A x := memZ.mpr ⟨w,hsub hw,p.2,(mem_filter.mp hp).2,
      by rw [pair_comm,← he];exact (mem_filter.mp hp).1⟩
    obtain ⟨hv9,h4⟩ := o.chargeLow h hc hx hl hzv (hsub hv)
    have hw9 := (o.chargeLow h hc hx hl hzw (hsub hw)).1
    exact hvw (h.uniqueHigh (o.sparse h hx) (h4.trans (card_le_card (subset_insert _ _))) hv9 hw9)
  have hm : mass c A x ≤ (active c A x).card := by simpa using sum_le_sum hu
  have hd : active c A x ⊆ A \ ai A x := by
    intro p hp
    obtain ⟨ha,hi⟩ := mem_filter.mp hp
    exact mem_sdiff.mpr ⟨ha,fun hax => (mem_sdiff.mp hi).2
      (mem_union_right _ (mem_pc.mpr ⟨p,ha,(mem_filter.mp hax).2,rfl⟩))⟩
  exact (Nat.add_le_add_right (hm.trans (card_le_card hd)) _).trans
    (card_sdiff_add_card_eq_card (show ai A x ⊆ A from filter_subset _ _)).le


lemma Opt.noLow (o : Opt c A) (h : Hyp L M) (hc : Proper c)
    (hx : rd M A x = 5) (hy : y ∈ zs c A x) (hz : z ∈ zs c A x)
    (hyl : lowAt M y) (hzl : lowAt M z) : ({y,z} : B) ∉ remaining M A := by
  intro he
  obtain ⟨hxy,_,hry⟩ := o.block h hy
  obtain ⟨hxz,_,hrz⟩ := o.block h hz
  have hyz := mem_pair_ne (mem_sdiff.mp he).1
  have hb := o.edge hc he
  unfold lowAt at hyl hzl
  obtain ⟨D,od,h5,hr,hrest⟩ := o.move h hy (by omega)
  have hkeep := hr z hxz.symm hyz.symm
  have := od.edge hc (hrest y z hxy.symm hxz.symm he)
  omega

lemma star_count {E : S} {Z : B}
    (hp : ∀ e ∈ E, e.card = 2) (hpZ : ∀ e ∈ E, e ⊆ Z)
    (hh : ∀ e ∈ E, ∃ v ∈ e, highAt M v)
    (hu : ∀ {a b}, highAt M a → highAt M b → a = b) : E.card ≤ Z.card - 1 := by
  by_cases hem : E.Nonempty
  · obtain ⟨e,he⟩ := hem
    obtain ⟨v,hv,hv9⟩ := hh e he
    have hsub : E ⊆ (Z.erase v).image (fun z => ({v,z} : B)) := by
      intro b hb
      obtain ⟨w,hw,hw9⟩ := hh b hb
      have h := hu hv9 hw9
      subst w
      obtain ⟨u,huv,hbu⟩ := ends (hp b hb) hw
      exact mem_image.mpr ⟨u,mem_erase.mpr ⟨huv,hpZ b hb (by simp [hbu])⟩,hbu.symm⟩
    exact ((card_le_card hsub).trans card_image_le).trans (card_erase_of_mem (hpZ e he hv)).le
  · rw [not_nonempty_iff_eq_empty.mp hem,card_empty];omega

lemma Opt.sum4 (o : Opt c A) (h : Hyp L M) (hx : rd M A x = 5) :
    5 + (zs c A x).card * 4 ≤
      (remaining M A).card + (inside (remaining M A) (insert x (zs c A x))).card := by
  have hout : x ∉ zs c A x := fun h0 => (o.block h h0).1 rfl
  have hle (z) (hz : z ∈ zs c A x) : 4 ≤ rd M A z := by
    have := (o.block h hz).2.2
    omega
  have hh := sum_le_sum hle
  rw [sum_const,smul_eq_mul] at hh
  apply le_trans _ (charge (fun _ he => rtwo he) _)
  rw [sum_insert hout]
  exact Nat.add_le_add hx.ge hh


lemma Opt.twoBlock (o : Opt c A) (h : Hyp L M) (hc : Proper c) (hs : Small c)
    (hx : rd M A x = 5) (hl : lowAt M x) :
    (zs c A x).card = 2 ∧ pd M x + td M x = 8 ∧ 5 ≤ mass c A x := by
  obtain ⟨_,hf,hm⟩ := o.charge5 h hc hs hx
  have := o.freeSize hc x
  have hmass : 5 ≤ mass c A x := by unfold lowAt at hl;omega
  have hmin : 2 ≤ (zs c A x).card := by omega
  suffices hs3 : (zs c A x).card ≤ 2 by unfold lowAt at hl;exact ⟨by omega,by omega,hmass⟩
  by_contra! h3
  let W := insert x (zs c A x)
  let E := inside (remaining M A) W
  have hout : x ∉ zs c A x := fun h0 => (o.block h h0).1 rfl
  have hW : W.card = (zs c A x).card + 1 := card_insert_of_notMem hout
  have hu : ∀ {a b}, highAt M a → highAt M b → a = b :=
    fun h1 h2 => h.uniqueHigh (o.sparse h hx) (by change 4 ≤ W.card;omega) h1 h2
  have hpe (e) (he : e ∈ E) := rtwo (mem_filter.mp he).1
  have hsub (e) (he : e ∈ E) : e ⊆ W := (mem_filter.mp he).2
  have hh (e) (he : e ∈ E) : ∃ v ∈ e, highAt M v := by
    by_contra! hn
    obtain ⟨a,b,hab,heq⟩ := card_eq_two.mp (hpe e he)
    subst e
    have hab' : ({a,b} : B) ∈ remaining M A := (mem_filter.mp he).1
    have hal : lowAt M a := by
      have := hn a (by simp)
      have := h.cap9 a
      unfold highAt at *
      unfold lowAt;omega
    have hbl : lowAt M b := by
      have := hn b (by simp)
      have := h.cap9 b
      unfold highAt at *
      unfold lowAt;omega
    have ha := mem_insert.mp (hsub _ he (show a ∈ ({a,b} : B) by simp))
    have hb := mem_insert.mp (hsub _ he (show b ∈ ({a,b} : B) by simp))
    rcases ha with rfl|ha
    · have := o.edge hc hab'
      have := (o.block h (hb.resolve_left hab.symm)).2.2
      unfold lowAt at *
      omega
    rcases hb with rfl|hb
    · have := o.edge hc hab'
      have := (o.block h ha).2.2
      unfold lowAt at *
      omega
    exact o.noLow h hc hx ha hb hal hbl hab'
  have he : E.card ≤ (zs c A x).card - 1 ∨ (4 ≤ (zs c A x).card ∧ E.card ≤ (zs c A x).card) := by
    by_cases h4 : 4 ≤ (zs c A x).card
    · have := star_count hpe hsub hh hu
      right;exact ⟨h4,by omega⟩
    left
    refine star_count hpe ?_ hh hu
    intro e hE v hv
    rcases mem_insert.mp (hsub e hE hv) with rfl|hz
    · obtain ⟨b,hb,hbe⟩ := ends (hpe e hE) hv
      subst e
      have hb' := (mem_insert.mp (hsub _ hE (show b ∈ ({v,b} : B) by simp))).resolve_left hb
      have hbY : b ∈ ys M A v := mem_nb.mpr (mem_filter.mp hE).1
      exact (h4 (o.chargeLow h hc hx hl hb' hbY).2).elim
    · exact hz
  have hsum : 5 + (zs c A x).card * 4 ≤ (remaining M A).card + E.card := o.sum4 h hx
  have := o.threatBound h hc hx hl
  have := o.total h
  omega

end Match15

namespace Match15
open Finset
open scoped Classical
open private Core Core.size Core.linear Core.cover Core.maxSize Core.subset Core.triples Core.paired Core.full Core.degreeNine MatchCertificate Load HardEdges Tight ForestOn
  Compatible Compatible.mk Absorbed Seed Seed.mk
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1


variable {L M : S} {c : Paint M 8} {A : Assign} {x y z : V} {i : I}

lemma Opt.freePairs (_o : Opt c A) (x : V) : active c A x ⊆ A \ ai A x := by
  intro p hp
  obtain ⟨ha,hi⟩ := mem_filter.mp hp
  exact mem_sdiff.mpr ⟨ha,fun hax => (mem_sdiff.mp hi).2
    (mem_union_right _ (mem_pc.mpr ⟨p,ha,(mem_filter.mp hax).2,rfl⟩))⟩

lemma Opt.single (o : Opt c A) (hd : Disjoint (ys M A x) (zs c A x))
    {p : Entry} (hp : p ∈ active c A x) : (p.1 ∩ ys M A x).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro u hu v hv
  obtain ⟨he,hy⟩ := mem_inter.mp hu
  obtain ⟨z,hz,_,hzp⟩ := o.mates hy hp he
  obtain ⟨he',hy'⟩ := mem_inter.mp hv
  rw [hzp] at he'
  exact ((show v = u ∨ v = z by simpa using he').resolve_right
    (fun e => disjoint_left.mp hd (e ▸ hy') hz)).symm

lemma Opt.sep (o : Opt c A) (h : Hyp L M) (hc : Proper c) (hs : Small c)
    (hx : rd M A x = 5) (hl : lowAt M x) : Disjoint (ys M A x) (zs c A x) := by
  rw [disjoint_left]
  intro z hy hz
  have := (o.chargeLow h hc hx hl hz hy).2
  have := (o.twoBlock h hc hs hx hl).1
  omega

lemma Opt.noX (o : Opt c A) (hy : y ∈ ys M A x) {p : Entry} (ha : p ∈ A)
    (he : y ∈ p.1) : x ∉ p.1 := by
  intro hx
  have hxy := mem_pair_ne (mem_sdiff.mp (mem_nb.mp hy)).1
  obtain ⟨z,hzx,hz⟩ := ends (pair2 (o.val.1 _ ha).1) hx
  rw [hz] at he
  have : y = z := (show y = x ∨ y = z by simpa using he).resolve_left hxy.symm
  subst z
  exact (mem_sdiff.mp (mem_nb.mp hy)).2 (mem_image.mpr ⟨_,ha,hz⟩)

lemma Opt.singletons (o : Opt c A) (h : Hyp L M) (hc : Proper c) (hs : Small c)
    (hx : rd M A x = 5) (ht : td M x = 1) :
    (active c A x).card = 5 ∧ active c A x = A \ ai A x ∧
    ∀ p ∈ active c A x, (p.1 ∩ ys M A x).card = 1 := by
  have hl : lowAt M x := by have := h.cap x;unfold lowAt;omega
  obtain ⟨hz,hw,hm⟩ := o.twoBlock h hc hs hx hl
  have hd := o.sep h hc hs hx hl
  have hin : inside (remaining M A) (insert x (zs c A x)) ⊆ (zs c A x).powersetCard 2 := by
    intro e he
    obtain ⟨he',hs'⟩ := mem_filter.mp he
    refine mem_powersetCard.mpr ⟨?_,rtwo he'⟩
    intro u hu
    refine (mem_insert.mp (hs' hu)).resolve_left ?_
    rintro rfl
    obtain ⟨w,hwu,hwe⟩ := ends (rtwo he') hu
    subst e
    exact disjoint_left.mp hd (mem_nb.mpr he')
      ((mem_insert.mp (hs' (show w ∈ ({u,w} : B) by simp))).resolve_left hwu)
  have hi := card_le_card hin
  rw [card_powersetCard,hz,show (2:ℕ).choose 2 = 1 by decide] at hi
  have := o.total h
  have := o.sum4 h hx
  have := rd_add_ac o.val x
  have hc' : (A \ ai A x).card ≤ 5 := by
    rw [card_sdiff_of_subset (show ai A x ⊆ A from filter_subset _ _)]
    change A.card - ac A x ≤ 5
    omega
  have han := card_le_card (o.freePairs x)
  have hle : mass c A x ≤ (active c A x).card := by simpa using sum_le_sum (fun _ hp => o.single hd hp)
  refine ⟨by omega,eq_of_subset_of_card_le (o.freePairs x) (by omega),?_⟩
  intro p hp
  by_contra hn
  have hlt := sum_lt_sum (s := active c A x) (fun _ ha => o.single hd ha)
    ⟨p,hp,lt_of_le_of_ne (o.single hd hp) hn⟩
  rw [sum_const,smul_eq_mul,Nat.mul_one] at hlt
  change mass c A x < _ at hlt
  omega

lemma Opt.activeMass (o : Opt c A) (x : V) :
    mass c A x ≤ ∑ z ∈ zs c A x, ac (active c A x) z := by
  have h (p : Entry) (hp : p ∈ active c A x) :
      (p.1 ∩ ys M A x).card ≤ (p.1 ∩ zs c A x).card := by
    by_cases he : (p.1 ∩ ys M A x).Nonempty
    · obtain ⟨y,hy⟩ := he
      obtain ⟨hye,hyY⟩ := mem_inter.mp hy
      obtain ⟨z,hz,hzy,hp1⟩ := o.mates hyY hp hye
      by_cases hzY : z ∈ ys M A x
      · obtain ⟨v,hv,hvz,hv1⟩ := o.mates hzY hp (by simp [hp1])
        have hvy : v = y := by
          have hvp : v ∈ p.1 := by simp [hv1]
          simpa [hp1,hvz] using hvp
        subst v
        apply card_le_card
        intro a ha
        obtain ⟨ha1,_⟩ := mem_inter.mp ha
        refine mem_inter.mpr ⟨ha1,?_⟩
        rw [hp1] at ha1
        exact (insert_subset_iff.mpr ⟨hv,singleton_subset_iff.mpr hz⟩) ha1
      · have hle : p.1 ∩ ys M A x ⊆ {y} := by
          intro a ha
          obtain ⟨ha1,haY⟩ := mem_inter.mp ha
          rw [hp1] at ha1
          rcases mem_insert.mp ha1 with rfl | e
          · simp
          · exact (hzY ((mem_singleton.mp e) ▸ haY)).elim
        have hge : 0 < (p.1 ∩ zs c A x).card :=
          card_pos.mpr ⟨z,mem_inter.mpr ⟨by simp [hp1],hz⟩⟩
        exact (card_le_card hle).trans (by rw [card_singleton];omega)
    · rw [not_nonempty_iff_eq_empty.mp he, card_empty];omega
  apply (sum_le_sum h).trans
  rw [sum_inter_incidences (active c A x) (zs c A x) Prod.fst]
  exact le_rfl


lemma Opt.double (o : Opt c A) (h : Hyp L M) (hc : Proper c)
    (hx : rd M A x = 5) (hz : 3 ≤ ac (active c A x) z)
    (hy : y ∈ ys M A x) (hA : active c A x = A \ ai A x)
    (hi : i ∈ free c A x) (hp : (({y,z} : B),i) ∈ A) :
    2 ≤ ac (active c A x) y := by
  have hzm : z ∈ zs c A x := memZ.mpr ⟨y,hy,i,hi,hp⟩
  have hr := (o.block h hzm).2.2
  have hw := o.weight hc z
  have hw' := h.cap9 z
  have hu := recolor_no_common_free h.cap o.val o.max (mem_nb.mp hy) hp (mem_sdiff.mp hi).2
  have hs : pc (active c A x) z ⊆ used c A y ∩ used c A z := by
    intro j hj
    obtain ⟨p,hp',hzp,rfl⟩ := mem_pc.mp hj
    obtain ⟨ha,hf⟩ := mem_filter.mp hp'
    exact mem_inter.mpr ⟨o.freeUsed hy hf,mem_union_right _ (mem_pc.mpr ⟨_,ha,hzp,rfl⟩)⟩
  have hpc : (pc (active c A x) z).card = ac (active c A x) z := by
    unfold pc
    apply card_image_of_injOn
    intro p ha q hb he
    by_contra hn
    exact disjoint_left.mp ((o.val.2 p (mem_filter.mp (mem_filter.mp ha).1).1
      q (mem_filter.mp (mem_filter.mp hb).1).1 hn).2 he) (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have hcap := card_le_card hs
  rw [hpc] at hcap
  have hcnt := card_union_add_card_inter (used c A y) (used c A z)
  rw [hu,card_univ,Fintype.card_fin,used_card hc o.val y] at hcnt
  have h1 : 1 ≤ rd M A y :=
    card_pos.mpr ⟨_,mem_filter.mpr ⟨mem_nb.mp hy,by simp⟩⟩
  have he : ac A y ≤ ac (active c A x) y := by
    apply card_le_card
    intro p hpy
    obtain ⟨ha,hey⟩ := mem_filter.mp hpy
    rw [hA]
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨ha,fun hi' =>
      o.noX hy ha hey (mem_filter.mp hi').2⟩,hey⟩
  have := rd_add_ac o.val y
  have := d_bound h.core y
  omega

end Match15

namespace Match15
open Finset
open scoped Classical
open private Core Core.size Core.linear Core.cover Core.maxSize Core.subset Core.triples Core.paired Core.full Core.degreeNine MatchCertificate Load HardEdges Tight ForestOn
  Compatible Compatible.mk Absorbed Seed Seed.mk
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1


variable {L M : S} {c : Paint M 8} {A : Assign} {x y z : V} {i : I}

lemma Opt.notOne (o : Opt c A) (h : Hyp L M) (hc : Proper c) (hs : Small c)
    (hx : rd M A x = 5) (ht : td M x = 1) : False := by
  have hl : lowAt M x := by have := h.cap x;unfold lowAt;omega
  obtain ⟨hz,_,hm⟩ := o.twoBlock h hc hs hx hl
  have hd := o.sep h hc hs hx hl
  obtain ⟨hfive,he,hc1⟩ := o.singletons h hc hs hx ht
  have hex : ∃ z ∈ zs c A x, 3 ≤ ac (active c A x) z := by
    by_contra! hn
    have hu (z) (hz : z ∈ zs c A x) : ac (active c A x) z ≤ 2 := by
      have := hn z hz;omega
    have ht' := (o.activeMass x).trans (sum_le_sum hu)
    rw [sum_const,smul_eq_mul] at ht';omega
  obtain ⟨z,hz',h3⟩ := hex
  let T := active c A x
  have hclaim (y : V) (hy : y ∈ ys M A x) :
      2 * ((ai T z).filter (fun p => y ∈ p.1)).card ≤ (T.filter (fun p => y ∈ p.1)).card := by
    let D := (ai T z).filter (fun p => y ∈ p.1)
    by_cases he' : D.Nonempty
    · have metaD (p : Entry) (hp : p ∈ D) : p ∈ A ∧ p.2 ∈ free c A x ∧ p.1 = {y,z} := by
        obtain ⟨hpz,hpy⟩ := mem_filter.mp hp
        obtain ⟨hpt,hpe⟩ := mem_filter.mp hpz
        obtain ⟨w,hw1,hw2⟩ := ends (pair2 (o.val.1 _ (mem_filter.mp hpt).1).1) hpy
        have hzy : z ≠ y := by intro e; exact disjoint_left.mp hd (e ▸ hy) hz'
        have hzw : z = w := by simpa [hw2,hzy] using hpe
        exact ⟨(mem_filter.mp hpt).1,(mem_filter.mp hpt).2,hzw.symm ▸ hw2⟩

      have hd1 : D.card ≤ 1 := by
        refine card_le_one.mpr ?_
        intro p hp q hq
        by_contra hn
        exact (o.val.2 p (metaD p hp).1 q (metaD q hq).1 hn).1
          ((metaD p hp).2.2.trans (metaD q hq).2.2.symm)
      obtain ⟨p,hp⟩ := he'
      obtain ⟨ha,hf,heq⟩ := metaD p hp
      have hp' : (({y,z} : B),p.2) ∈ A := by rw [← heq];exact ha
      have hh := o.double h hc hx h3 hy he hf hp'
      change 2 * D.card ≤ ac (active c A x) y
      omega
    · change 2 * D.card ≤ _
      rw [not_nonempty_iff_eq_empty.mp he',card_empty];omega
  have hh := sum_le_sum hclaim
  rw [← mul_sum,← sum_inter_incidences (ai T z) (ys M A x) Prod.fst,
    ← sum_inter_incidences T (ys M A x) Prod.fst] at hh
  rw [sum_congr (s₁ := ai T z) rfl (fun _ hp => hc1 _ (mem_filter.mp hp).1),
    sum_congr (s₁ := T) rfl hc1,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at hh
  change 2 * (ac (active c A x) z * 1) ≤ (active c A x).card * 1 at hh
  omega


lemma Opt.liftBad (o : Opt c A) (h : Hyp L M) (hc : Proper c) (hs : Small c)
    (hx : rd M A x = 5) (hz : z ∈ zs c A x) :
    ∃ D, Opt c D ∧ rd M D z = 5 ∧
      (∀ u w, u ≠ x → w ≠ x → ({u,w} : B) ∈ remaining M A → ({u,w} : B) ∈ remaining M D) := by
  by_cases he : rd M A z = 5
  · exact ⟨A,o,he,fun _ _ _ _ hu => hu⟩
  have := (o.block h hz).2.2
  have := o.r5 h hc hs z
  obtain ⟨D,od,hzD,_,hkeep⟩ := o.move h hz (by omega)
  exact ⟨D,od,hzD.trans hx,hkeep⟩

lemma Opt.high5 (o : Opt c A) (h : Hyp L M) (hc : Proper c) (hs : Small c)
    (hx : rd M A x = 5) : highAt M x := by
  by_contra hn
  have hl : lowAt M x := by have := h.cap9 x;unfold highAt at hn;unfold lowAt;omega
  obtain ⟨hz,_,hm⟩ := o.twoBlock h hc hs hx hl
  have h2 (z) (hz' : z ∈ zs c A x) : td M z = 2 := by
    obtain ⟨D,od,h5,_⟩ := o.liftBad h hc hs hx hz'
    have hne : td M z ≠ 1 := fun he => od.notOne h hc hs h5 he
    have ht := td_pos_of_full h.core z
    have hr := (o.block h hz').2.2
    have ha (w : V) (hw : w ∈ (zs c A x).erase z) : ac A w ≤ 3 := by
      have := (o.block h (mem_erase.mp hw).2).2.2
      have := rd_add_ac o.val w
      have := h.cap w
      omega
    have hh := sum_le_sum ha
    rw [sum_const,smul_eq_mul,card_erase_of_mem hz',hz] at hh
    have hu := o.boundMass x
    rw [← add_sum_erase _ _ hz'] at hu
    have := rd_add_ac o.val z
    have := d_bound h.core z
    omega
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp hz
  have ha : a ∈ zs c A x := by simp [he]
  have hb : b ∈ zs c A x := by simp [he]
  obtain ⟨v,hv⟩ := td_v9_eq1 h.core
  have hs3 := o.sparse h hx x (mem_insert_self _ _)
  have hin := h.twoLow (h2 a ha) (h2 b hb) hv hab hs3
  have hxa := (o.block h ha).1
  have hxb := (o.block h hb).1
  have heq : x = v := by simpa [hxa,hxb] using hin
  exact o.notOne h hc hs hx (by rw [heq,hv])

end Match15

namespace Match15
open Finset
open scoped Classical
open private Core Core.size Core.linear Core.cover Core.maxSize Core.subset Core.triples Core.paired Core.full Core.degreeNine MatchCertificate Load HardEdges Tight ForestOn
  Compatible Compatible.mk Absorbed Seed Seed.mk
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1


variable {L M : S} {c : Paint M 8} {A : Assign} {x y z : V} {i : I}

lemma Opt.only (o : Opt c A) (h : Hyp L M) (hc : Proper c) (hs : Small c)
    (hx : rd M A x = 5) :
    ∃ z : V, zs c A x = {z} ∧ highAt M z ∧ x ≠ z := by
  have hx9 := o.high5 h hc hs hx
  have hg (u) (hu : u ∈ zs c A x) : highAt M u := by
    obtain ⟨D,od,h5,_⟩ := o.liftBad h hc hs hx hu
    exact od.high5 h hc hs h5
  have h1 : (zs c A x).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro a ha b hb
    obtain ⟨v,hv⟩ := td_v9_eq1 h.core
    have hxa := (o.block h ha).1
    have hxb := (o.block h hb).1
    have hbt := (h.high (hg b hb)).2
    have hbv : b ≠ v := by intro eq; rw [eq] at hbt;omega
    have hin := h.twoLow (h.high hx9).2 (h.high (hg a ha)).2 hv hxa (c := b) (by omega)
    symm;simpa [hxb.symm,hbv] using hin
  have h0 : (zs c A x).card = 1 := by
    obtain ⟨hb,_,hm⟩ := o.charge5 h hc hs hx
    omega
  obtain ⟨z,hz⟩ := card_eq_one.mp h0
  have hi : z ∈ zs c A x := by simp [hz]
  exact ⟨z,hz,hg z hi,(o.block h hi).1⟩

lemma Opt.notNeighbor (o : Opt c A) (h : Hyp L M) (hc : Proper c) (hs : Small c)
    (hx : rd M A x = 5) (ht : td M y ≤ 2) : y ∉ ys M A x := by
  intro hy
  obtain ⟨z,hz,_,_⟩ := o.only h hc hs hx
  have hu := (o.neigh hy).trans (Nat.add_le_add_left (card_le_card (erase_subset _ _)) (td M y))
  rw [hz,card_singleton] at hu
  have := o.freeSize hc x
  have := h.cap9 x
  omega


lemma Opt.noThinMate (o : Opt c A) (h : Hyp L M) (hc : Proper c) (hs : Small c)
    (hx : rd M A x = 5) (hz : zs c A x = {z}) (ht : td M y ≤ 2) :
    ({z,y} : B) ∉ A.image Prod.fst := by
  have hzm : z ∈ zs c A x := by simp [hz]
  obtain ⟨D,od,h5,_⟩ := o.liftBad h hc hs hx hzm
  have hzt := (h.high (od.high5 h hc hs h5)).2
  have hzn : z ∉ ys M A x := o.notNeighbor h hc hs hx hzt.le
  have hyn := o.notNeighbor h hc hs hx ht
  have hd : Disjoint (ys M A x) (zs c A x) := by rw [hz];simpa using hzn
  have hsub : threats c A x ⊆ ai A z := by
    intro p hp
    obtain ⟨ha,u,hu⟩ := mem_filter.mp hp
    obtain ⟨hup,huY⟩ := mem_inter.mp hu
    obtain ⟨w,hw,_,hpw⟩ := o.mates huY ha hup
    have hwz : w = z := by simpa [hz] using hw
    exact mem_filter.mpr ⟨(mem_filter.mp ha).1,by simp [hpw,hwz]⟩
  have hm : mass c A x ≤ (threats c A x).card := by
    have hub (p : Entry) (hp : p ∈ active c A x) :
        (p.1 ∩ ys M A x).card ≤ if (p.1 ∩ ys M A x).Nonempty then 1 else 0 := by
      split_ifs with h1
      · exact o.single hd hp
      · rw [not_nonempty_iff_eq_empty.mp h1,card_empty]
    have hh := sum_le_sum hub
    rw [← card_filter] at hh
    exact hh
  have hEq : threats c A x = ai A z := by
    refine eq_of_subset_of_card_le hsub ?_
    have := (o.charge5 h hc hs hx).1
    have := (o.block h hzm).2.2
    have := rd_add_ac o.val z
    have := h.cap z
    change ac A z ≤ _
    omega
  intro ha
  obtain ⟨p,hp,hpz⟩ := mem_image.mp ha
  have ht' : p ∈ threats c A x := by rw [hEq];exact mem_filter.mpr ⟨hp,by simp [hpz]⟩
  obtain ⟨u,hu⟩ := (mem_filter.mp ht').2
  obtain ⟨hu1,hu2⟩ := mem_inter.mp hu
  rw [hpz] at hu1
  rcases (show u = z ∨ u = y by simpa using hu1) with rfl|rfl
  · exact hzn hu2
  · exact hyn hu2


lemma Opt.r4 (o : Opt c A) (h : Hyp L M) (hc : Proper c) (hs : Small c) (x : V) :
    rd M A x ≤ 4 := by
  by_contra! hbig
  have hx : rd M A x = 5 := by have := o.r5 h hc hs x; omega
  obtain ⟨z,hz,hz9,hxz⟩ := o.only h hc hs hx
  obtain ⟨v,hv⟩ := td_v9_eq1 h.core
  obtain ⟨hpz,htz⟩ := h.high hz9
  have htx := (h.high (o.high5 h hc hs hx)).2
  have hvx : v ≠ x := by intro e;rw [e] at hv;omega
  have hvz : v ≠ z := by intro e;rw [e] at hv;omega
  have toR (w : V) (ht : td M w ≤ 2) (he : ({z,w} : B) ∈ Pairs L) :
      ({z,w} : B) ∈ remaining M A :=
    mem_sdiff.mpr ⟨h.full (x := z) (by omega) he (by simp),o.noThinMate h hc hs hx hz ht⟩
  have hzx : ({z,x} : B) ∉ Pairs L := fun he =>
    o.notNeighbor h hc hs hx htz.le (mem_nb.mpr (revpair (toR x htx.le he)))
  have hzv : ({z,v} : B) ∉ Pairs L := by
    intro he
    have hr := toR v (by omega) he
    obtain ⟨D,od,hz5,keep⟩ := o.liftBad h hc hs hx (show z ∈ zs c A x by simp [hz])
    exact od.notNeighbor h hc hs hz5 (y := v) (by omega) (mem_nb.mpr (keep z v hxz.symm hvx hr))
  let W : B := {x,z,v}
  have hsub : inside (Pairs L) W ⊆ ({({x,v} : B)} : S) := by
    intro e he
    obtain ⟨hL,hW⟩ := mem_filter.mp he
    have hzn : z ∉ e := by
      intro hze
      obtain ⟨w,hwz,hew⟩ := ends (pair2 hL) hze
      have hin : w ∈ W := hW (by simp [hew])
      rcases (show w = x ∨ w = v by simpa [W,hwz] using hin) with rfl|rfl
      · exact hzx (hew ▸ hL)
      · exact hzv (hew ▸ hL)
    apply mem_singleton.mpr
    apply eq_of_subset_of_card_le
    · intro u hu
      have hne : u ≠ z := fun e => hzn (e ▸ hu)
      simpa [W,hne] using hW hu
    · rw [pair2 hL,card_pair hvx.symm]
  have hi := card_le_card hsub
  rw [card_singleton] at hi
  have hb := h.count W
  have he : ∑ u ∈ W, pd L u = pd L x + (pd L z + pd L v) := by
    simp [W,hxz,hvx.symm,hvz.symm]
  rw [he] at hb
  have := Ldegree h.core x
  have := Ldegree h.core z
  have := Ldegree h.core v
  omega

end Match15

/-
The forest argument uses the complementary palettes and assigned mates of the
neighbouring proof. For this degree range it suffices to find a path of three
low points. We force all six available small points, then force a chord.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/539e27ca8f59c813ca9bc9482c17519639a0f0f1/proofs/Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1.H4.R1.H3.R1.H1.lean#L904-L1060 (via LTS Wiki)

namespace Match15
open Finset
open scoped Classical
open private Core Core.size Core.linear Core.cover Core.maxSize Core.subset Core.triples Core.paired Core.full Core.degreeNine MatchCertificate Load HardEdges Tight ForestOn
  Compatible Compatible.mk Absorbed Seed Seed.mk
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1

variable {L M : S} {c : Paint M 8} {A : Assign} {W : B} {x y z w : V} {i : I}

private def thinSet (M : S) : B := univ.filter fun x => td M x ≤ 3

private lemma thin_mem : x ∈ thinSet M ↔ td M x ≤ 3 :=
  mem_filter.trans (and_iff_right (mem_univ _))

private lemma Hyp.thin_bound (h : Hyp L M) : (thinSet M).card ≤ 6 := by
  let U := thinSet M
  obtain ⟨v,hv⟩ := td_v9_eq1 h.core
  have hvU : v ∈ U := thin_mem.mpr (by omega)
  have hlo (x) (hx : x ∈ U.erase v) : td M x ≤ 3 :=
    thin_mem.mp (mem_erase.mp hx).2
  have hhi (x) (_ : x ∈ univ \ U) : td M x ≤ 5 := td_le_5 h.core x
  have hu := sum_le_sum hlo
  have hs := sum_le_sum hhi
  have htot : ∑ x : V, td M x = 45 := by rw [sum_td_all h.core,h.size]
  rw [← sum_sdiff (subset_univ U),← add_sum_erase U (td M) hvU] at htot
  rw [sum_const, smul_eq_mul, card_erase_of_mem hvU] at hu
  rw [sum_const, smul_eq_mul, card_sdiff_of_subset (subset_univ U),
    card_univ,Fintype.card_fin] at hs
  have hle : U.card ≤ 12 := by simpa using card_le_univ U
  change U.card ≤ 6
  omega

/-- With six small points and a high point, every pair of small points is
in L. Every point except the high point and the degree-nine point has triple
degree three. Thus a pair of distinct small points of weight eight is in M. -/
private lemma Hyp.thin_pair (h : Hyp L M) (h6 : 6 ≤ (thinSet M).card)
    (hhi : ∃ v, highAt M v) (hx : x ∈ thinSet M) (hz : z ∈ thinSet M)
    (hx8 : pd M x + td M x = 8) (hz8 : pd M z + td M z = 8) (hxz : x ≠ z) :
    ({x,z} : B) ∈ Pairs M := by
  let U := thinSet M
  obtain ⟨v,hv⟩ := td_v9_eq1 h.core
  obtain ⟨q,hq⟩ := hhi
  have hqt := (h.high hq).2
  have hqv : q ≠ v := by intro e; rw [e] at hqt; omega
  have hvU : v ∈ U := thin_mem.mpr (by omega)
  have hqU : q ∈ U.erase v := mem_erase.mpr ⟨hqv,thin_mem.mpr (by omega)⟩
  have hU : U.card = 6 := h.thin_bound.antisymm h6
  let R := (U.erase v).erase q
  have hR : R.card = 4 := by
    unfold R
    rw [card_erase_of_mem hqU,card_erase_of_mem hvU,hU]
  have hlow (a) (ha : a ∈ R) : 5 ≤ pd L a := by
    have := thin_mem.mp (mem_erase.mp (mem_erase.mp ha).2).2
    have := Ldegree h.core a
    omega
  have hsum := sum_le_sum hlow
  rw [sum_const,smul_eq_mul,hR] at hsum
  have hcount := h.count U
  rw [← add_sum_erase U (pd L) hvU,← add_sum_erase (U.erase v) (pd L) hqU] at hcount
  change pd L v + (pd L q + ∑ a ∈ R, pd L a) ≤ _ at hcount
  have hsub := inside_sub (E := Pairs L) (fun _ he => pair2 he) U
  have hpow : (U.powersetCard 2).card = 15 := by
    rw [card_powersetCard,hU]
    decide
  have hcard := card_le_card hsub
  have := Ldegree h.core v
  have := Ldegree h.core q
  have hin : inside (Pairs L) U = U.powersetCard 2 :=
    eq_of_subset_of_card_le hsub (by omega)
  have hp : ({x,z} : B) ∈ Pairs L := by
    have he : ({x,z} : B) ∈ inside (Pairs L) U := by
      rw [hin]
      exact mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hz⟩,
        by simp [hxz]⟩
    exact (mem_filter.mp he).1
  have hfull (a) (ha : a ∈ U) (ha8 : pd M a + td M a = 8) (hav : a ≠ v) :
      pd M a + 2 * td M a = 11 := by
    have haq : a ≠ q := by intro e;rw [e] at ha8;unfold highAt at hq;omega
    have har : a ∈ R := mem_erase.mpr ⟨haq,mem_erase.mpr ⟨hav,ha⟩⟩
    have heq : (∑ a ∈ R, 5) = ∑ a ∈ R, pd L a := by
      rw [sum_const,smul_eq_mul,hR]
      omega
    have he := (sum_eq_sum_iff_of_le hlow).mp heq a har
    have := Ldegree h.core a
    omega
  by_cases hxv : x = v
  · exact h.full (hfull z hz hz8 (fun he => hxz (hxv.trans he.symm))) hp (by simp)
  · exact h.full (hfull x hx hx8 hxv) hp (by simp)

private lemma Opt.tight_thin (o : Opt c A) (h : Hyp L M) (hr : rd M A x = 4) :
    x ∈ thinSet M := by
  have := rd_add_ac o.val x
  have := d_bound h.core x
  exact thin_mem.mpr (by omega)

private lemma Opt.no_tri (o : Opt c A) (h : Hyp L M) (hc : Proper c)
    (hx : rd M A x = 4) (hy : rd M A y = 4) (hz : rd M A z = 4)
    (hxy : ({x,y} : B) ∈ remaining M A) (hyz : ({y,z} : B) ∈ remaining M A)
    (hxz : ({x,z} : B) ∈ remaining M A) : False := by
  have hf : free c A z ⊆ used c A x ∩ used c A y := by
    intro i hi
    exact mem_inter.mpr ⟨o.freeUsed (mem_nb.mpr (revpair hxz)) hi,
      o.freeUsed (mem_nb.mpr (revpair hyz)) hi⟩
  have hu := card_union_add_card_inter (used c A x) (used c A y)
  rw [o.cover hxy,card_univ,Fintype.card_fin] at hu
  have := card_le_card hf
  have := o.weight hc x
  have := o.weight hc y
  have := o.freeSize hc z
  have := h.cap9 x
  have := h.cap9 y
  have := h.cap9 z
  omega

private abbrev NbTwice (M : S) (A : Assign) (W : B) :=
  ∀ x ∈ W, ∀ y, ∃ z ∈ W, z ≠ y ∧ ({x,z} : B) ∈ remaining M A

private lemma Opt.path4 (o : Opt c A) (h : Hyp L M) (hc : Proper c)
    (ht : ∀ x ∈ W, rd M A x = 4) (hne : W.Nonempty) (hn : NbTwice M A W) :
    4 ≤ W.card := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨y,hy,hyx,hxy⟩ := hn x hx x
  obtain ⟨u,hu,huy,hxu⟩ := hn x hx y
  obtain ⟨v,hv,hvx,hyv⟩ := hn y hy x
  have hxu' := mem_pair_ne (mem_sdiff.mp hxu).1
  have hyv' := mem_pair_ne (mem_sdiff.mp hyv).1
  have huv : u ≠ v := by
    rintro rfl
    exact o.no_tri h hc (ht x hx) (ht y hy) (ht u hu) hxy hyv hxu
  have hcard : ({x,y,u,v} : B).card = 4 := by
    simp [card_insert_of_notMem,hyx.symm,hxu',hvx.symm,huy.symm,hyv',huv]
  have hsub : ({x,y,u,v} : B) ⊆ W := by
    simp [insert_subset_iff,hx,hy,hu,hv]
  exact hcard ▸ card_le_card hsub

private lemma Opt.low_path (o : Opt c A) (h : Hyp L M) (hc : Proper c)
    (ht : ∀ x ∈ W, rd M A x = 4) (hne : W.Nonempty) (hn : NbTwice M A W)
    (hu : ∀ {u v}, highAt M u → highAt M v → u = v) :
    ∃ x ∈ W, ∃ y ∈ W, ∃ z ∈ W, lowAt M x ∧ lowAt M y ∧ lowAt M z ∧ x ≠ z ∧
      ({x,y} : B) ∈ remaining M A ∧ ({y,z} : B) ∈ remaining M A := by
  obtain ⟨a,ha⟩ := hne
  obtain ⟨d,hd⟩ : ∃ d, ∀ v, v ≠ d → lowAt M v := by
    by_cases hex : ∃ x, highAt M x
    · obtain ⟨d,hd⟩ := hex
      refine ⟨d,fun v hv => ?_⟩
      have := h.cap9 v
      by_contra hvl
      exact hv (hu (by unfold lowAt at hvl;unfold highAt;omega) hd)
    · refine ⟨a,fun v _ => ?_⟩
      have := h.cap9 v
      by_contra hvl
      exact hex ⟨v,by unfold lowAt at hvl;unfold highAt;omega⟩
  obtain ⟨x,hx,hxd,_⟩ := hn a ha d
  obtain ⟨y,hy,hyd,hxy⟩ := hn x hx d
  obtain ⟨u,hu,huy,hxu⟩ := hn x hx y
  by_cases hud : u = d
  · obtain ⟨v,hv,hvx,hyv⟩ := hn y hy x
    have hvd : v ≠ d := by
      intro h'
      have hvu := h'.trans hud.symm
      rw [hvu] at hyv
      exact o.no_tri h hc (ht x hx) (ht y hy) (ht u hu) hxy hyv hxu
    exact ⟨x,hx,y,hy,v,hv,hd _ hxd,hd _ hyd,hd _ hvd,hvx.symm,hxy,hyv⟩
  · exact ⟨u,hu,x,hx,y,hy,hd _ hud,hd _ hxd,hd _ hyd,huy,revpair hxu,hxy⟩

/-- A tight low point next to another such point has a complementary palette. -/
private structure FPoint {M : S} (c : Paint M 8) (A : Assign) (x : V) : Prop where
  tight : rd M A x = 4
  wt : pd M x + td M x = 8
  size : (used c A x).card = 4
  other : ∃ y, ({y,x} : B) ∈ remaining M A ∧ rd M A y = 4 ∧ Disjoint (used c A x) (used c A y)

private lemma Opt.fpoint (o : Opt c A) (hc : Proper c)
    (hx : rd M A x = 4) (hy : rd M A y = 4) (hxl : lowAt M x) (hyl : lowAt M y)
    (hxy : ({x,y} : B) ∈ remaining M A) :
    FPoint c A x ∧ Disjoint (used c A x) (used c A y) := by
  have := o.edge hc hxy
  have := o.weight hc x
  have := o.weight hc y
  unfold lowAt at hxl hyl
  have hu := card_union_add_card_inter (used c A x) (used c A y)
  rw [o.cover hxy,card_univ,Fintype.card_fin] at hu
  have hd : Disjoint (used c A x) (used c A y) := disjoint_iff_inter_eq_empty.mpr
    (card_eq_zero.mp (by omega))
  exact ⟨⟨hx,by omega,by omega,y,revpair hxy,hy,hd⟩,hd⟩

private structure FMate {M : S} (c : Paint M 8) (A : Assign) (x p : V) : Prop where
  assigned : ∃ i : I, (({x,p} : B),i) ∈ A
  cover : used c A x ∪ used c A p = univ
  thin : p ∈ thinSet M
  many : 5 ≤ (used c A p).card
  bound : (used c A p).card ≤ 6
  big : 3 ≤ rd M A p

private lemma Opt.forceMate (o : Opt c A) (h : Hyp L M) (hc : Proper c)
    (hx : FPoint c A x) (hp : (({x,w} : B),i) ∈ A) : FMate c A x w := by
  obtain ⟨y,he,hy,hd⟩ := hx.other
  have hi : i ∈ used c A x := mem_union_right _ (mem_pc.mpr ⟨_,hp,by simp,rfl⟩)
  have hiy := disjoint_left.mp hd hi
  have hcvr := recolor_no_common_free h.cap o.val o.max he hp hiy
  have hrs := swap_rd_le h.cap o.val o.max he hp hiy
  have hu := card_union_add_card_inter (used c A x) (used c A w)
  rw [hcvr,card_univ,Fintype.card_fin,hx.size] at hu
  have hpos : 0 < (used c A x ∩ used c A w).card :=
    card_pos.mpr ⟨i,mem_inter.mpr ⟨hi,mem_union_right _ (mem_pc.mpr ⟨_,hp,by simp,rfl⟩)⟩⟩
  have := o.weight hc w
  have := h.cap9 w
  have := d_bound h.core w
  exact ⟨⟨i,hp⟩,hcvr,thin_mem.mpr (by omega),by omega,by omega,by omega⟩

private lemma Opt.findMate (o : Opt c A) (h : Hyp L M) (hc : Proper c)
    (hx : FPoint c A x) : ∃ p, FMate c A x p := by
  have ht := thin_mem.mp (o.tight_thin h hx.tight)
  have hs := hx.size
  rw [used_card hc o.val] at hs
  have hn : 0 < (ai A x).card := by change 0 < ac A x;omega
  obtain ⟨p,hp⟩ := card_pos.mp hn
  obtain ⟨ha,hxcl⟩ := mem_filter.mp hp
  obtain ⟨w,_,he⟩ := ends (pair2 (o.val.1 p ha).1) hxcl
  have hw : (({x,w} : B),p.2) ∈ A := by simpa [← he] using ha
  exact ⟨w,o.forceMate h hc hx hw⟩

private lemma Opt.mate_ne (o : Opt c A) (hx : FPoint c A x) (hy : FPoint c A y)
    (he : ({x,y} : B) ∈ remaining M A) {p q : V}
    (hp : FMate c A x p) (hq : FMate c A y q) : p ≠ q := by
  rintro rfl
  have hf : free c A x ⊆ used c A y ∩ used c A p := by
    intro j hj
    have hjp : j ∈ used c A x ∪ used c A p := by rw [hp.cover];simp
    exact mem_inter.mpr ⟨o.freeUsed (mem_nb.mpr he) hj,
      (mem_union.mp hjp).resolve_left (mem_sdiff.mp hj).2⟩
  have hsize := card_le_card hf
  rw [free,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hx.size] at hsize
  have hu := card_union_add_card_inter (used c A y) (used c A p)
  rw [hq.cover,card_univ,Fintype.card_fin,hy.size] at hu
  have := hp.bound
  omega

/-- Distinct endpoints with a common mate contribute two additional colours
to the four that the mate already has to cover. -/
private lemma Opt.shared_high (o : Opt c A) (h : Hyp L M) (hc : Proper c)
    (hx : FPoint c A x) (hxz : x ≠ z) (hd : Disjoint (used c A z) (used c A y))
    (hxy : ({x,y} : B) ∈ remaining M A) {p : V}
    (hp : FMate c A x p) (hq : FMate c A z p) :
    highAt M p ∧ rd M A p = 3 := by
  obtain ⟨i,hi⟩ := hp.assigned
  obtain ⟨j,hj⟩ := hq.assigned
  have hij : i ≠ j := by
    intro e
    have hne : (({x,p} : B),i) ≠ (({z,p} : B),j) := by
      intro eq
      have hpair : ({x,p} : B) = {z,p} := congrArg Prod.fst eq
      have hin : x ∈ ({z,p} : B) := hpair ▸ (by simp : x ∈ ({x,p} : B))
      exact (show x = z ∨ x = p by simpa using hin).elim hxz (mem_pair_ne (o.val.1 _ hi).1)
    exact disjoint_left.mp ((o.val.2 _ hi _ hj hne).2 e) (by simp : p ∈ ({x,p} : B)) (by simp)
  have hjz : j ∈ used c A z := mem_union_right _ (mem_pc.mpr ⟨_,hj,by simp,rfl⟩)
  have hjx := o.freeUsed (mem_nb.mpr (revpair hxy))
    (mem_sdiff.mpr ⟨mem_univ j,disjoint_left.mp hd hjz⟩)
  have hsub : ({i,j} : Finset I) ⊆ used c A x ∩ used c A p := by
    refine insert_subset_iff.mpr ⟨mem_inter.mpr ⟨?_,?_⟩,
      singleton_subset_iff.mpr (mem_inter.mpr ⟨hjx,?_⟩)⟩
    · exact mem_union_right _ (mem_pc.mpr ⟨_,hi,by simp,rfl⟩)
    · exact mem_union_right _ (mem_pc.mpr ⟨_,hi,by simp,rfl⟩)
    · exact mem_union_right _ (mem_pc.mpr ⟨_,hj,by simp,rfl⟩)
  have h2 := card_le_card hsub
  rw [card_insert_of_notMem (by simp [hij]),card_singleton] at h2
  have hu := card_union_add_card_inter (used c A x) (used c A p)
  rw [hp.cover,card_univ,Fintype.card_fin,hx.size] at hu
  have := hp.big
  have := o.weight hc p
  have := h.cap9 p
  unfold highAt
  omega

private lemma Opt.force_six (o : Opt c A) (h : Hyp L M) (hc : Proper c)
    (ht : ∀ x ∈ W, rd M A x = 4) (hW : 4 ≤ W.card)
    (fx : FPoint c A x) (fy : FPoint c A y) (fz : FPoint c A z)
    (hd : Disjoint (used c A z) (used c A y)) (hxz : x ≠ z)
    (hxy : ({x,y} : B) ∈ remaining M A) (hyz : ({y,z} : B) ∈ remaining M A) :
    6 ≤ (thinSet M).card ∧ ∃ v, highAt M v := by
  obtain ⟨p,hp⟩ := o.findMate h hc fx
  obtain ⟨q,hq⟩ := o.findMate h hc fy
  obtain ⟨r,hr⟩ := o.findMate h hc fz
  have hpq := o.mate_ne fx fy hxy hp hq
  have hqr := o.mate_ne fy fz hyz hq hr
  have hpr (he : p = r) : highAt M p ∧ rd M A p = 3 := by
    subst r
    exact o.shared_high h hc fx hxz hd hxy hp hr
  let Z : B := {p,q,r}
  have hsZ : Z ⊆ thinSet M := by
    simp [Z,insert_subset_iff,hp.thin,hq.thin,hr.thin]
  have hZ2 : 2 ≤ Z.card := by
    have hh : ({p,q} : B) ⊆ Z := by simp [Z,insert_subset_iff]
    simpa [hpq] using card_le_card hh
  have hZ3 (hn : p ≠ r) : Z.card = 3 := by
    simp [Z,card_insert_of_notMem,hpq,hn,hqr]
  have hsW : W ⊆ thinSet M := fun _ ha => o.tight_thin h (ht _ ha)
  have hs (U : B) (hU : U ⊆ thinSet M) (hl : ∀ a ∈ U, (used c A a).card ≤ 4) :
      U.card + Z.card ≤ (thinSet M).card := by
    have hdis : Disjoint U Z := by
      apply disjoint_left.mpr
      intro a ha hz
      have hh := hl a ha
      simp only [Z,mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact (not_le_of_gt hp.many) hh
      · exact (not_le_of_gt hq.many) hh
      · exact (not_le_of_gt hr.many) hh
    rw [← card_union_of_disjoint hdis]
    exact card_le_card (union_subset hU hsZ)
  by_cases hh : ∃ v ∈ W, highAt M v
  · obtain ⟨v,hv,hvh⟩ := hh
    have hne : p ≠ r := by
      intro he
      obtain ⟨hph,hp3⟩ := hpr he
      have heq := h.uniqueHigh (fun _ ha => thin_mem.mp (hsW ha)) hW hph hvh
      rw [heq,ht v hv] at hp3
      contradiction
    let U : B := {x,y,z}
    have hxy' := mem_pair_ne (mem_sdiff.mp hxy).1
    have hyz' := mem_pair_ne (mem_sdiff.mp hyz).1
    have hU : U.card = 3 := by simp [U,card_insert_of_notMem,hxy',hxz,hyz']
    have hsub : U ⊆ thinSet M := by
      simp [U,insert_subset_iff,o.tight_thin h fx.tight,o.tight_thin h fy.tight,o.tight_thin h fz.tight]
    have hlow (a) (ha : a ∈ U) : (used c A a).card ≤ 4 := by
      simp only [U,mem_insert,mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact fx.size.le
      · exact fy.size.le
      · exact fz.size.le
    have hull := hs U hsub hlow
    rw [hU,hZ3 hne] at hull
    exact ⟨hull,v,hvh⟩
  · have hlow (a) (ha : a ∈ W) : (used c A a).card ≤ 4 := by
      have hv : ¬ highAt M a := fun ha' => hh ⟨a,ha,ha'⟩
      have := h.cap9 a
      have := o.weight hc a
      have := ht a ha
      unfold highAt at hv
      omega
    have hull := hs W hsW hlow
    have hne : p = r := by
      by_contra he
      have := hZ3 he
      have := h.thin_bound
      omega
    exact ⟨by omega,p,(hpr hne).1⟩

/-- A nonempty collection of tight vertices has a vertex of induced hard
degree at most one. The argument works even for all remaining edges. -/
lemma Opt.forest (o : Opt c A) (h : Hyp L M) (hc : Proper c) :
    ForestOn (HardEdges M (remaining M A) 8) (Tight (remaining M A) 4) := by
  intro W hT hne
  by_contra! hbad
  have ht : ∀ x ∈ W, rd M A x = 4 := fun _ hx => (mem_filter.mp (hT hx)).2
  have hn : NbTwice M A W := by
    intro x hx y
    let Q := (HardEdges M (remaining M A) 8).filter fun e => x ∈ e ∧ e ⊆ W
    have hsub : ¬ Q ⊆ {({x,y} : B)} := by
      intro hsub
      have hle := card_le_card hsub
      rw [card_singleton] at hle
      exact (not_le_of_gt (hbad x hx)) hle
    obtain ⟨e,heQ,hn⟩ := not_subset.mp hsub
    obtain ⟨he,hxe,hW⟩ := mem_filter.mp heQ
    have hr := (mem_filter.mp he).1
    obtain ⟨z,_,rfl⟩ := ends (rtwo hr) hxe
    exact ⟨z,hW (by simp),fun eq => hn (by simp [eq]),hr⟩
  have h4 := o.path4 h hc ht hne hn
  have hu : ∀ {u v}, highAt M u → highAt M v → u = v :=
    fun h1 h2 => h.uniqueHigh (fun x hx => thin_mem.mp (o.tight_thin h (ht x hx))) h4 h1 h2
  obtain ⟨x,hx,y,hy,z,hz,hxl,hyl,hzl,hxz,hxy,hyz⟩ := o.low_path h hc ht hne hn hu
  have fx := (o.fpoint hc (ht x hx) (ht y hy) hxl hyl hxy).1
  have fy := (o.fpoint hc (ht y hy) (ht z hz) hyl hzl hyz).1
  obtain ⟨fz,hd⟩ := o.fpoint hc (ht z hz) (ht y hy) hzl hyl (revpair hyz)
  obtain ⟨h6,hhi⟩ := o.force_six h hc ht h4 fx fy fz hd hxz hxy hyz
  have he := h.thin_pair h6 hhi (o.tight_thin h fx.tight) (o.tight_thin h fz.tight)
    fx.wt fz.wt hxz
  apply o.no_tri h hc fx.tight fy.tight fz.tight hxy hyz
  refine mem_sdiff.mpr ⟨he,fun hin => ?_⟩
  obtain ⟨p,hp,hpp⟩ := mem_image.mp hin
  have ha : (({x,z} : B),p.2) ∈ A := by simpa [← hpp] using hp
  have h5 := (o.forceMate h hc fx ha).many
  rw [fz.size] at h5
  contradiction

end Match15

namespace Match15
open Finset
open scoped Classical
open private Core Core.size Core.linear Core.cover Core.maxSize Core.subset Core.triples Core.paired Core.full Core.degreeNine MatchCertificate Load HardEdges Tight ForestOn
  Compatible Compatible.mk Absorbed Seed Seed.mk
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/539e27ca8f59c813ca9bc9482c17519639a0f0f1/proofs/Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.lean#L5340-L5356 (via LTS Wiki)
private lemma cert_of_deg4_forest {M : S} {c : Paint M 8} (hc : Proper c)
    {A : Assign} (hA : Valid c A)
    (hdeg4 : ∀ x, rd M A x ≤ 4)
    (hforest : ForestOn (HardEdges M (remaining M A) 8) (Tight (remaining M A) 4)) :
    MatchCertificate M := by
  refine ⟨8, by decide, c, classes A, hc, Seed.mk (Compatible.mk ?_ ?_ ?_ ?_) ?_ ?_⟩
  · intro i e he; exact (hA.1 _ (class_mem.mp he)).1
  · intro i e he f hf hn; exact (hA.2 _ (class_mem.mp he) _ (class_mem.mp hf) (fun h => hn (congrArg Prod.fst h))).2 rfl
  · intro T e he; exact (hA.1 _ (class_mem.mp he)).2 T rfl
  · intro i j hn; apply disjoint_left.mpr; intro e hi hj
    exact (hA.2 _ (class_mem.mp hi) _ (class_mem.mp hj) (fun h => hn (congrArg Prod.snd h))).1 rfl
  · intro x
    change PairDegree (Pairs M \ (univ : Finset I).biUnion (classes A)) x ≤ 4
    rw [absorbed_eq]; exact hdeg4 x
  · change ForestOn (HardEdges M (Pairs M \ (univ : Finset I).biUnion (classes A)) 8)
      (Tight (Pairs M \ (univ : Finset I).biUnion (classes A)) 4)
    rw [absorbed_eq]; exact hforest



theorem finalMatch : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro L M hC _ h7 _ h15
  have h : Hyp L M := ⟨hC,h7,h15⟩
  obtain ⟨c,hc,hs⟩ := Core.paired hC
  obtain ⟨A,ha,hm,ht⟩ := best c
  have o : Opt c A := ⟨ha,hm,ht⟩
  exact cert_of_deg4_forest hc ha (o.r4 h hc hs) (o.forest h hc)

end Match15

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 :=
  Match15.finalMatch
