import OMAReductions.R_oeis_a322051_R1_H2_R1

-- Credit: @thematthewdunlop-cpu

/-!
At two powers of two T and 2T start a clock at each of the eight new cells.
The previous configurations enter only through their closed neighborhoods.

Before J = ceil(T/3), distinct growth regions are disjoint. At J a new
cell in the small configuration still has a unique parent, so we can send
it to the corresponding region of the big configuration. The reverse can
fail when regions meet. We exhibit one such collision, using only the
first three positions along the edge moving toward the diagonal.
-/

open Finset OMA.S_oeis_a322051 OMA.R_oeis_a322051_R1_H2_R1

namespace TipCollision

private abbrev Cell := ℤ × ℤ

private def recent (B s : ℕ) (p : Cell) : Prop :=
  p ∈ gen (B+s) ∧ p ∉ gen (B-1)

private def blocked (B : ℕ) (p : Cell) : Prop :=
  p ∈ gen (B-1) ∨ ∃ q ∈ nbrs p, q ∈ gen (B-1)

private def tips (B : ℕ) : Prop :=
  gen B \ gen (B-1) = knight.image (fun d => B • d)

private def cone (s : ℕ) (z : Cell) : Prop :=
  |z.1| ≤ 2*(s : ℤ) ∧ |z.2| ≤ 2*(s : ℤ) ∧ |z.1|+|z.2| ≤ 3*(s : ℤ)

private def matching (T J : ℕ) : Prop :=
  ∀ d ∈ knight, ∃ F : Cell → Prop, ∀ z, cone J z →
    (∃ a ∈ knight, z+a = 0 ∨ F (z+a)) →
    (F z ↔ ¬blocked T (T • d + z)) ∧ (F z ↔ ¬blocked (2*T) ((2*T) • d + z))

private lemma grow {s t : ℕ} (h : s ≤ t) : gen s ⊆ gen t := by
  induction t, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ t _ ih => exact Subset.trans ih (gen_step t)

private lemma move_iff (p : Cell) (P : Cell → Prop) :
    (∃! q, q ∈ nbrs p ∧ P q) ↔ (∃! d, d ∈ knight ∧ P (p+d)) := by
  constructor
  · rintro ⟨q, ⟨hq,hP⟩, hu⟩
    refine ⟨q-p, ⟨knight_diff.mp hq, by rwa [add_sub_cancel]⟩, ?_⟩
    rintro d ⟨hd,h⟩
    have he := hu (p+d) ⟨mem_image.mpr ⟨d,hd,rfl⟩,h⟩
    rw [← he, add_sub_cancel_left]
  · rintro ⟨d, ⟨hd,hP⟩, hu⟩
    refine ⟨p+d, ⟨mem_image.mpr ⟨d,hd,rfl⟩,hP⟩, ?_⟩
    rintro q ⟨hq,h⟩
    have he := hu (q-p) ⟨knight_diff.mp hq, by rwa [add_sub_cancel]⟩
    rw [← he, add_sub_cancel]

/-- A unique neighbor from before B would already have caused a birth by B. -/
private lemma arrival {B s : ℕ} (hB : 0 < B) (p : Cell) :
    p ∈ gen (B+s+1) \ gen (B+s) ↔
      ¬ recent B s p ∧ ¬ blocked B p ∧ ∃! h, h ∈ knight ∧ recent B s (p+h) := by
  rw [birth_iff, ← move_iff p (recent B s)]
  have sub : gen (B-1) ⊆ gen (B+s) := grow (by omega)
  constructor
  · rintro ⟨hn, q, ⟨hq,hqt⟩, hu⟩
    have noOld (r : Cell) (hr : r ∈ nbrs p) (ho : r ∈ gen (B-1)) : False := by
      have he := hu r ⟨hr,sub ho⟩
      have a : p ∈ gen (B-1+1) \ gen (B-1) := by
        apply birth_iff.mpr
        refine ⟨fun h => hn (sub h), r, ⟨hr,ho⟩, ?_⟩
        rintro y ⟨hy,hy'⟩
        exact (hu y ⟨hy,sub hy'⟩).trans he.symm
      exact hn (grow (by omega : B-1+1 ≤ B+s) (mem_sdiff.mp a).1)
    refine ⟨fun h => hn h.1, ?_, q, ⟨hq,hqt,noOld _ hq⟩, ?_⟩
    · rintro (h|⟨r,hr,ho⟩)
      · exact hn (sub h)
      · exact noOld r hr ho
    · rintro r ⟨hr,ht,_⟩
      exact hu r ⟨hr,ht⟩
  · rintro ⟨hn,ho,q,⟨hq,hqt,_⟩,hu⟩
    refine ⟨fun h => hn ⟨h,fun m => ho (Or.inl m)⟩, q, ⟨hq,hqt⟩, ?_⟩
    rintro r ⟨hr,ht⟩
    exact hu r ⟨hr,ht,fun h => ho (Or.inr ⟨r,hr,h⟩)⟩

private lemma evolve {B s : ℕ} (hB : 0 < B) (p : Cell) :
    recent B (s+1) p ↔ recent B s p ∨
      (¬ blocked B p ∧ ∃! h, h ∈ knight ∧ recent B s (p+h)) := by
  by_cases h : recent B s p
  · refine iff_of_true ?_ (Or.inl h)
    exact ⟨gen_step (B+s) h.1,h.2⟩
  rw [or_iff_right h]
  have ha := arrival (s := s) hB p
  rw [and_iff_right h, mem_sdiff] at ha
  rw [← ha]
  constructor
  · exact fun hp => ⟨hp.1,fun he => h ⟨he,hp.2⟩⟩
  · exact fun hp => ⟨hp.1,fun he => hp.2 (grow (by omega : B-1 ≤ B+s) he)⟩

private lemma initial {B : ℕ} (ht : tips B) (p : Cell) :
    recent B 0 p ↔ ∃ d ∈ knight, B • d = p := by
  change (p ∈ gen B ∧ p ∉ gen (B-1)) ↔ _
  rw [← mem_sdiff, show gen B \ gen (B-1) = _ from ht, mem_image]

private lemma cone_move : ∀ d ∈ knight, cone 1 d := by unfold cone; decide

private lemma cone_mono {s r : ℕ} (hs : s ≤ r) {z : Cell} (h : cone s z) :
    cone r z := by
  unfold cone at *
  omega

private lemma cone_add {s : ℕ} {z d : Cell} (h : cone s z) (hd : d ∈ knight) :
    cone (s+1) (z+d) := by
  have := cone_move d hd
  simp only [cone, Prod.fst_add, Prod.snd_add, Nat.cast_add, Nat.cast_one] at *
  have := abs_add_le z.1 d.1
  have := abs_add_le z.2 d.2
  omega

private lemma cone_sub {s : ℕ} {z d : Cell} (h : cone s z) (hd : d ∈ knight) :
    cone (s+1) (z-d) := by
  have neg : ∀ d ∈ knight, -d ∈ knight := by decide
  rw [sub_eq_add_neg]
  exact cone_add h (neg _ hd)

private lemma zero_cone (z : Cell) : cone 0 z ↔ z = 0 := by
  constructor
  · intro h
    simp only [cone, Nat.cast_zero, mul_zero, abs_le] at h
    apply Prod.ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> omega
  · rintro rfl
    simp [cone]

private lemma separate {B r s : ℕ} (hlt : 3*(r+s) < 2*B)
    {d e x y : Cell} (hd : d ∈ knight) (he : e ∈ knight)
    (hx : cone r x) (hy : cone s y) (h : B • d + x = B • e + y) : d = e := by
  by_contra hne
  have dist : ∀ a ∈ knight, ∀ b ∈ knight, a ≠ b →
      2 ≤ |a.1-b.1| + |a.2-b.2| := by decide
  have lower := mul_le_mul_of_nonneg_left (dist d hd e he hne) (Int.natCast_nonneg B)
  have h₁ : (B : ℤ)*(d.1-e.1) = y.1-x.1 := by
    have hh := congrArg Prod.fst h
    simp only [Prod.fst_add, Prod.smul_fst, Int.nsmul_eq_mul] at hh
    rw [mul_sub]
    omega
  have h₂ : (B : ℤ)*(d.2-e.2) = y.2-x.2 := by
    have hh := congrArg Prod.snd h
    simp only [Prod.snd_add, Prod.smul_snd, Int.nsmul_eq_mul] at hh
    rw [mul_sub]
    omega
  have hab : |(B : ℤ)| = B := abs_of_nonneg (Int.natCast_nonneg B)
  rw [mul_add, ← hab, ← abs_mul, ← abs_mul, h₁, h₂] at lower
  have h₃ := abs_sub y.1 x.1
  have h₄ := abs_sub y.2 x.2
  unfold cone at hx hy
  omega

private lemma reach {B s : ℕ} (hB : 0 < B) (ht : tips B)
    {p : Cell} (h : recent B s p) : ∃ d ∈ knight, cone s (p-B • d) := by
  induction s generalizing p with
  | zero =>
    obtain ⟨d,hd,rfl⟩ := (initial ht p).mp h
    exact ⟨d,hd,(zero_cone _).mpr (sub_self _)⟩
  | succ s ih =>
    rcases (evolve hB p).mp h with hp|⟨_,a,⟨ha,hp⟩,_⟩
    · obtain ⟨d,hd,hc⟩ := ih hp
      exact ⟨d,hd,cone_mono (Nat.le_succ s) hc⟩
    · obtain ⟨d,hd,hc⟩ := ih hp
      refine ⟨d,hd,?_⟩
      have h' := cone_sub hc ha
      rwa [show p+a-B • d-a = p-B • d by abel] at h'

private lemma localize {B s r : ℕ} (hB : 0 < B) (ht : tips B)
    (hsep : 3*(r+s) < 2*B) {d z : Cell} (hd : d ∈ knight) (hz : cone r z)
    (hp : recent B s (B • d + z)) : cone s z := by
  obtain ⟨e,he,hy⟩ := reach hB ht hp
  have de := separate hsep hd he hz hy (add_sub_cancel _ _).symm
  rwa [← de, add_sub_cancel_left] at hy

/-- A recent parent can be traced back to the seed along accessible sites. -/
private lemma accessible {T J : ℕ} (hT : 0 < T) (ht : tips T)
    {d : Cell} (hd : d ∈ knight) {F : Cell → Prop}
    (hF : ∀ z, cone J z → (∃ a ∈ knight, z+a = 0 ∨ F (z+a)) →
      (F z ↔ ¬blocked T (T • d + z))) {s r : ℕ} (hs : s ≤ J)
    (hsep : 3*(r+s) < 2*T) {z : Cell} (hz : cone r z)
    (hp : recent T s (T • d + z)) : z = 0 ∨ F z := by
  induction s generalizing r z with
  | zero => exact Or.inl ((zero_cone _).mp (localize hT ht hsep hd hz hp))
  | succ s ih =>
    have hh := cone_mono hs (localize hT ht hsep hd hz hp)
    rcases (evolve hT _).mp hp with h|⟨ho,a,⟨ha,hp'⟩,_⟩
    · exact ih (by omega) (by omega : 3*(r+s) < 2*T) hz h
    · rw [add_assoc] at hp'
      have hc := ih (by omega) (by omega : 3*(r+1+s) < 2*T) (cone_add hz ha) hp'
      exact Or.inr ((hF z hh ⟨a,ha,hc⟩).mpr ho)

private lemma compatible {T J : ℕ} (hT : 0 < T) (ht : tips T) (hm : matching T J)
    {d z a : Cell} (hd : d ∈ knight) (hz : cone J z) (ha : a ∈ knight)
    {r s : ℕ} (hr : cone r (z+a)) (hs : s ≤ J) (hsep : 3*(r+s) < 2*T)
    (hp : recent T s (T • d + (z+a))) :
    (¬blocked T (T • d + z) ↔ ¬blocked (2*T) ((2*T) • d + z)) := by
  obtain ⟨F,hF⟩ := hm d hd
  have hc := accessible hT ht hd (F := F) (fun w hw c => (hF w hw c).1) hs hsep hr hp
  have h := hF z hz ⟨a,ha,hc⟩
  exact h.1.symm.trans h.2

/-- Away from contact the translated recent sites agree. The test
radius r may exceed the elapsed time when querying a neighbor. -/
private lemma transfer {T J : ℕ} (hT : 0 < T) (ht : tips T)
    (hu : tips (2*T)) (hm : matching T J) {d : Cell} (hd : d ∈ knight)
    {s r : ℕ} (hs : s ≤ J) (hsep : 3*(r+s) < 2*T) {z : Cell} (hz : cone r z) :
    recent T s (T • d + z) ↔ recent (2*T) s ((2*T) • d + z) := by
  have hU : 0 < 2*T := by omega
  induction s generalizing r z with
  | zero =>
    constructor
    · intro h
      have h0 := localize hT ht hsep hd hz h
      rw [(zero_cone _).mp h0, add_zero, initial hu]
      exact ⟨d,hd,rfl⟩
    · intro h
      have h0 := localize hU hu (by omega : 3*(r+0) < 2*(2*T)) hd hz h
      rw [(zero_cone _).mp h0, add_zero, initial ht]
      exact ⟨d,hd,rfl⟩
  | succ s ih =>
    by_cases hh : cone (s+1) z
    · have e : recent T s (T • d + z) ↔ recent (2*T) s ((2*T) • d + z) :=
        ih (by omega) (by omega : 3*(r+s) < 2*T) hz
      have parents : (∃! a, a ∈ knight ∧ recent T s (T • d + z + a)) ↔
          ∃! a, a ∈ knight ∧ recent (2*T) s ((2*T) • d + z + a) := by
        refine existsUnique_congr fun a => and_congr_right fun ha => ?_
        rw [add_assoc,add_assoc]
        exact ih (by omega) (by omega) (cone_add hz ha)
      rw [evolve hT,evolve hU,e,← parents]
      refine or_congr Iff.rfl (and_congr_left fun par => ?_)
      obtain ⟨a,⟨ha,hp⟩,_⟩ := par
      rw [add_assoc] at hp
      exact compatible hT ht hm hd (cone_mono hs hh) ha (cone_add hz ha) (by omega)
        (by omega) hp
    · exact iff_of_false (fun h => hh (localize hT ht hsep hd hz h))
        (fun h => hh (localize hU hu (by omega) hd hz h))

/-- Associate a new small-board cell to its unique parent's tip. -/
private lemma transport_point {T s : ℕ} (hT : 0 < T) (hs : 3*s < T) (hj : 3*(s+1) < 2*T)
    (ht : tips T) (hu : tips (2*T)) (hm : matching T (s+1))
    (p : Cell) (hp : p ∈ gen (T+s+1) \ gen (T+s)) :
    ∃ d ∈ knight, cone (s+1) (p-T • d) ∧
      (2*T) • d + (p-T • d) ∈ gen (2*T+s+1) \ gen (2*T+s) := by
  obtain ⟨hn,ho,a,⟨ha,hp'⟩,hw⟩ := (arrival hT p).mp hp
  obtain ⟨d,hd,hc⟩ := reach hT ht hp'
  let z := p-T • d
  have ez : T • d + z = p := add_sub_cancel _ _
  have hza : cone s (z+a) := by
    rwa [show z+a = p+a-T • d by unfold z; abel]
  have hz : cone (s+1) z := by simpa using cone_sub hza ha
  refine ⟨d,hd,hz,(arrival (by omega : 0 < 2*T) _).mpr ⟨?_,?_,a,⟨ha,?_⟩,?_⟩⟩
  · change ¬ recent (2*T) s ((2*T) • d + z)
    intro h
    have hsmall := localize (by omega) hu (by omega) hd hz h
    have h' := (transfer hT ht hu hm hd (Nat.le_succ s) (by omega) hsmall).mpr h
    exact hn (ez ▸ h')
  · change ¬ blocked (2*T) ((2*T) • d + z)
    have hh : recent T s (T • d + (z+a)) := by rwa [← add_assoc,ez]
    rw [← compatible hT ht hm hd hz ha hza (by omega) (by omega) hh,ez]
    exact ho
  · change recent (2*T) s ((2*T) • d + z + a)
    rw [add_assoc, ← transfer hT ht hu hm hd (Nat.le_succ s) (by omega) hza,
      ← add_assoc, ez]
    exact hp'
  · rintro b ⟨hb,hb'⟩
    apply hw b
    change recent (2*T) s ((2*T) • d + z + b) at hb'
    rw [add_assoc] at hb'
    have hzb := localize (by omega) hu (by omega) hd (cone_add hz hb) hb'
    have h' := (transfer hT ht hu hm hd (Nat.le_succ s) (by omega) hzb).mpr hb'
    rw [← add_assoc, ez] at h'
    exact ⟨hb,h'⟩

/-- A single missing point is enough. The tip that lifts a cell need
not be unique, since disjointness on the larger board gives injectivity. -/
private lemma transport_strict {T s : ℕ} (hT : 0 < T) (hs : 3*s < T)
    (hj : 3*(s+1) < 2*T) (ht : tips T) (hu : tips (2*T)) (hm : matching T (s+1))
    {d z : Cell} (hd : d ∈ knight) (hz : cone (s+1) z)
    (miss : T • d + z ∉ gen (T+s+1) \ gen (T+s))
    (hit : (2*T) • d + z ∈ gen (2*T+s+1) \ gen (2*T+s)) :
    let S := gen (T+s+1) \ gen (T+s)
    let L := gen (2*T+s+1) \ gen (2*T+s)
    ∃ f : Cell → Cell, Set.InjOn f S ∧ S.image f ⊂ L := by
  let S := gen (T+s+1) \ gen (T+s)
  choose! D hD hC hL using transport_point hT hs hj ht hu hm
  let f (p : Cell) := (2*T) • D p + (p-T • D p)
  have hsep : 3*(s+1+(s+1)) < 2*(2*T) := by omega
  refine ⟨f,?_,?_,?_⟩
  · intro p hp q hq he
    change f p = f q at he
    have e := separate hsep (hD p hp) (hD q hq) (hC p hp) (hC q hq) he
    unfold f at he
    rw [e] at he
    exact sub_left_inj.mp (add_left_cancel he)
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact hL p hp
  · intro back
    obtain ⟨p,hp,he⟩ := mem_image.mp (back hit)
    have e := separate hsep (hD p hp) hd (hC p hp) hz he
    unfold f at he
    rw [e] at he
    have ex := add_left_cancel he
    apply miss
    rwa [← ex, add_sub_cancel]

private lemma sum_bound (t : ℕ) (p : Cell) (hp : p ∈ gen t) :
    p.1 + p.2 ≤ 3*(t : ℤ) := by
  induction t generalizing p with
  | zero =>
    rw [gen, mem_singleton] at hp
    subst p
    decide
  | succ t ih =>
    rw [gen, mem_union] at hp
    rcases hp with hp|hp
    · have := ih _ hp
      omega
    · obtain ⟨q,hq,h⟩ := mem_biUnion.mp (mem_filter.mp hp).1
      obtain ⟨d,hd,rfl⟩ := mem_image.mp h
      have := ih _ hq
      have bound : ∀ d ∈ knight, d.1+d.2 ≤ 3 := by decide
      have := bound d hd
      simp only [Prod.fst_add, Prod.snd_add]
      omega

private lemma free_above {B : ℕ} (hB : 0 < B) {p : Cell}
    (hp : 3*(B : ℤ) < p.1+p.2) : ¬ blocked B p := by
  rintro (h|⟨q,hq,h⟩)
  · have := sum_bound _ _ h
    omega
  · obtain ⟨d,hd,rfl⟩ := mem_image.mp hq
    have bound : ∀ d ∈ knight, -3 ≤ d.1+d.2 := by decide
    have := bound d hd
    have hs := sum_bound _ _ h
    simp only [Prod.fst_add, Prod.snd_add] at hs
    omega

private lemma exactly_two {α : Type*} (P : α → Prop) (a b : α) (hne : a ≠ b)
    (h : ∀ x, P x → x = a ∨ x = b) :
    (∃! x, P x) ↔ (P a ↔ ¬ P b) := by
  constructor
  · rintro ⟨x,hx,hu⟩
    refine ⟨fun ha hb => hne ((hu _ ha).trans (hu _ hb).symm), ?_⟩
    intro hb
    rcases h x hx with rfl|rfl
    · exact hx
    · exact (hb hx).elim
  · intro he
    by_cases ha : P a
    · refine ⟨a,ha,fun x hx => (h _ hx).resolve_right ?_⟩
      exact fun e => he.mp ha (e ▸ hx)
    · have hb : P b := by tauto
      refine ⟨b,hb,fun x hx => (h _ hx).resolve_left ?_⟩
      exact fun e => ha (e ▸ hx)

private def top (B : ℕ) (i : ℤ) : Cell := (2*(B : ℤ)-i, B+i)

private lemma x_bound (t : ℕ) (p : Cell) (hp : p ∈ gen t) : p.1 ≤ 2*(t : ℤ) := by
  induction t generalizing p with
  | zero =>
    rw [gen, mem_singleton] at hp
    subst p
    decide
  | succ t ih =>
    rw [gen, mem_union] at hp
    rcases hp with h|h
    · have := ih _ h
      omega
    · obtain ⟨q,hq,ha⟩ := mem_biUnion.mp (mem_filter.mp h).1
      obtain ⟨d,hd,rfl⟩ := mem_image.mp ha
      have := ih _ hq
      have h₂ := (cone_move d hd).1
      rw [abs_le] at h₂
      rw [Prod.fst_add]
      omega

private lemma top_step {B : ℕ} (hb : 0 < B) (i : ℤ) :
    top B i ∈ gen B \ gen (B-1) ↔
      (top (B-1) i ∈ gen (B-1) ↔ top (B-1) (i-1) ∉ gen (B-1)) := by
  have hd : top B i ∉ gen (B-1) := by
    intro h
    have := sum_bound _ _ h
    simp only [top] at this
    omega
  have step := birth_iff (t := B-1) (p := top B i)
  rw [Nat.sub_add_cancel hb, and_iff_right hd, move_iff] at step
  rw [step, exactly_two _ ((-2,-1) : Cell) (-1,-2) (by decide) ?_]
  · have e₁ : top B i + (-2,-1) = top (B-1) i := by
      apply Prod.ext <;> simp only [top, Prod.fst_add, Prod.snd_add] <;> omega
    have e₂ : top B i + (-1,-2) = top (B-1) (i-1) := by
      apply Prod.ext <;> simp only [top, Prod.fst_add, Prod.snd_add] <;> omega
    rw [e₁,e₂,and_iff_right (by decide : ((-2,-1) : Cell) ∈ knight),
      and_iff_right (by decide : ((-1,-2) : Cell) ∈ knight)]
  · rintro d ⟨hd,hp⟩
    have poss : ∀ d ∈ knight, d.1+d.2 ≤ -3 →
        d = (-2,-1) ∨ d = (-1,-2) := by decide
    apply poss _ hd
    have := sum_bound _ _ hp
    simp only [top, Prod.fst_add, Prod.snd_add] at this
    omega

/-- At B-1 the whole exposed line is occupied. Otherwise an adjacent
change on it would create a nonextremal birth at B. -/
private lemma old_face {B : ℕ} (hb : 0 < B) (ht : tips B)
    (i : ℕ) (hi : i < B) : top (B-1) i ∈ gen (B-1) := by
  induction i with
  | zero =>
    have h : top B 0 ∈ gen B \ gen (B-1) := by
      rw [show gen B \ gen (B-1) = _ from ht]
      apply mem_image.mpr
      refine ⟨(2,1),by decide,?_⟩
      apply Prod.ext <;> simp [top, mul_comm]
    rw [Nat.cast_zero]
    apply ((top_step hb 0).mp h).mpr
    intro hp
    have := x_bound _ _ hp
    simp only [top] at this
    omega
  | succ i ih =>
    have prev := ih (by omega)
    by_contra hn
    have h : top B ((i+1 : ℕ) : ℤ) ∈ gen B \ gen (B-1) := by
      apply (top_step hb _).mpr
      rw [Nat.cast_succ, add_sub_cancel_right]
      rw [Nat.cast_succ] at hn
      exact iff_of_false hn (not_not.mpr prev)
    rw [show gen B \ gen (B-1) = _ from ht] at h
    obtain ⟨d,_,he⟩ := mem_image.mp h
    have e := congrArg Prod.fst he
    simp only [top, Prod.smul_fst, Int.nsmul_eq_mul] at e
    rcases le_or_gt d.1 1 with h|h
    · have := mul_le_mul_of_nonneg_left h (Int.natCast_nonneg B)
      omega
    · have := mul_le_mul_of_nonneg_left (show 2 ≤ d.1 by omega) (Int.natCast_nonneg B)
      omega

private def u : Cell := (2,1)

private lemma hu : u ∈ knight := by decide

private def off (k : ℕ) (a : ℤ) : Cell := (-(k : ℤ)-a, 2*(k : ℤ)-a)

private def P (B k : ℕ) (a : ℤ) : Cell := B • u + off k a

private lemma xyz (B k : ℕ) (a : ℤ) :
    P B k a = (2*(B : ℤ)-k-a,(B : ℤ)+2*k-a) := by
  apply Prod.ext <;>
    simp only [P, u, off, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Int.nsmul_eq_mul] <;> omega

private lemma cone_off {k : ℕ} {a : ℤ} (ha : 0 ≤ a) (hak : a ≤ k) :
    cone k (off k a) := by
  simp only [cone, off, abs_of_nonpos (show -(k : ℤ)-a ≤ 0 by omega),
    abs_of_nonneg (show 0 ≤ 2*(k : ℤ)-a by omega)]
  omega

private lemma early {B k : ℕ} (ht : tips B) (h : 3*(k+1) < B)
    {a : ℤ} (ha : 0 ≤ a) (hak : a ≤ (k+1 : ℕ)) :
    ¬ recent B k (P B (k+1) a) := by
  intro hr
  have h' := localize (by omega) ht (by omega) hu (cone_off ha hak) hr
  simp only [cone, off] at h'
  have := neg_le_abs (-((k+1 : ℕ) : ℤ)-a)
  have := le_abs_self (2*((k+1 : ℕ) : ℤ)-a)
  omega

private lemma outside {B k : ℕ} (ht : tips B) (h : 3*(k+1) < B) :
    ¬ recent B k (P B k (-1)) := by
  intro hr
  have hc : cone (k+1) (off k (-1)) := by
    simp only [cone,off]
    have hh : 0 ≤ (k : ℤ) := Int.natCast_nonneg _
    rw [abs_of_nonneg (show 0 ≤ 2*(k : ℤ) - -1 by omega)]
    have := abs_le.mpr (show -(k+1 : ℤ) ≤ -(k : ℤ) - -1 ∧
      -(k : ℤ) - -1 ≤ k+1 by omega)
    omega
  have h' := (localize (by omega) ht (by omega) hu hc hr).2.1
  rw [abs_le] at h'
  simp only [off] at h'
  omega

/-- On the leading edge only two knight moves can point backward
into the old cone. Above the old support the recurrence is Pascal mod 2. -/
private lemma edge_step {B k : ℕ} (ht : tips B) (h : 3*(k+1) < B)
    {a : ℤ} (ha : 0 ≤ a) (hk : 2*a < (k+1 : ℕ)) :
    recent B (k+1) (P B (k+1) a) ↔
      (recent B k (P B k a) ↔ ¬ recent B k (P B k (a-1))) := by
  have hb : 0 < B := by omega
  have hak : a ≤ (k+1 : ℕ) := by omega
  have hf : ¬ blocked B (P B (k+1) a) := by
    apply free_above hb
    rw [xyz]
    dsimp only
    omega
  rw [evolve hb, or_iff_right (early ht h ha hak), and_iff_right hf,
    exactly_two _ ((1,-2) : Cell) (2,-1) (by decide) ?_]
  · have h₁ : P B (k+1) a + (1,-2) = P B k a := by
      rw [xyz, xyz]
      apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega
    have h₂ : P B (k+1) a + (2,-1) = P B k (a-1) := by
      rw [xyz, xyz]
      apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega
    rw [h₁,h₂,and_iff_right (by decide : ((1,-2) : Cell) ∈ knight),
      and_iff_right (by decide : ((2,-1) : Cell) ∈ knight)]
  · rintro d ⟨hd,hr⟩
    have poss : ∀ d ∈ knight, 3 ≤ d.1-d.2 →
        d = (1,-2) ∨ d = (2,-1) := by decide
    apply poss _ hd
    rw [P, add_assoc] at hr
    have hc := (localize hb ht (by omega) hu (cone_add (cone_off ha hak) hd) hr).2.2
    simp only [off, Prod.fst_add, Prod.snd_add] at hc
    have := neg_le_abs (-((k+1 : ℕ) : ℤ)-a+d.1)
    have := le_abs_self (2*((k+1 : ℕ) : ℤ)-a+d.2)
    omega

private lemma wall {B k a : ℕ} (ht : tips B) (h : 3*(k+1) < B)
    (he : k+1 = 2*a) : ¬ recent B (k+1) (P B (k+1) a) := by
  have hb : 0 < B := by omega
  have near := old_face hb ht (3*a) (by omega)
  have ho : blocked B (P B (k+1) a) := by
    refine Or.inr ⟨top (B-1) (3*a : ℕ),?_,near⟩
    apply mem_image.mpr
    refine ⟨(-2,-1),by decide,?_⟩
    rw [xyz]
    apply Prod.ext <;> simp only [top, Prod.fst_add, Prod.snd_add] <;> omega
  rw [evolve hb, or_iff_right (early ht h (by omega) (by omega))]
  exact fun h' => h'.1 ho

private lemma edge_zero {B k : ℕ} (ht : tips B) (h : 3*k < B) :
    recent B k (P B k 0) := by
  induction k with
  | zero =>
    rw [initial ht]
    exact ⟨u, hu, by simp [P,off]⟩
  | succ k ih =>
    rw [edge_step ht h (by omega) (by omega)]
    exact iff_of_true (ih (by omega)) (outside ht h)

private lemma edge_one {B k : ℕ} (ht : tips B) (h : 3*k < B) (hk : 2 ≤ k) :
    recent B k (P B k 1) ↔ k % 2 = 1 := by
  induction k, hk using Nat.le_induction with
  | base =>
    exact iff_of_false (wall (k := 1) (a := 1) ht h rfl) (by decide)
  | succ k hk ih =>
    rw [edge_step ht h (by omega) (by omega), sub_self, ih (by omega)]
    have h0 := edge_zero (k := k) ht (by omega)
    by_cases hm : k%2 = 1
    · have he : (k+1)%2 ≠ 1 := by omega
      tauto
    · have he : (k+1)%2 = 1 := by omega
      tauto

private lemma edge_two {B k : ℕ} (ht : tips B) (h : 3*k < B) (hk : 4 ≤ k) :
    recent B k (P B k 2) ↔ 2 ≤ k % 4 := by
  induction k, hk using Nat.le_induction with
  | base =>
    exact iff_of_false (wall (k := 3) (a := 2) ht h rfl) (by decide)
  | succ k hk ih =>
    rw [edge_step ht h (by omega) (by omega), show (2 : ℤ)-1 = 1 by rfl,
      ih (by omega), edge_one ht (by omega) (by omega)]
    omega

private lemma swap_live (t : ℕ) {p : Cell} (hp : p ∈ gen t) : p.swap ∈ gen t := by
  have h (p q : Cell) (hq : q ∈ nbrs p) : q.swap ∈ nbrs p.swap := by
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hq
    have swap : ∀ d ∈ knight, d.swap ∈ knight := by decide
    exact mem_image.mpr ⟨d.swap,swap _ hd,rfl⟩
  exact reflect_gen (σ := Prod.swap) (fun _ => rfl) rfl h _ _ hp

private lemma two_parents {t : ℕ} {p q r a b : Cell}
    (hq : q ∈ gen t) (hr : r ∈ gen t)
    (ha : a ∈ knight) (hb : b ∈ knight) (hne : a ≠ b)
    (ea : p+a = q) (eb : p+b = r) : p ∉ gen (t+1) \ gen t := by
  intro h
  obtain ⟨_,w,_,hu⟩ := birth_iff.mp h
  have hq' := hu q ⟨mem_image.mpr ⟨a,ha,ea⟩,hq⟩
  have hr' := hu r ⟨mem_image.mpr ⟨b,hb,eb⟩,hr⟩
  exact hne (add_left_cancel ((ea.trans hq').trans (eb.trans hr').symm))

private lemma just_born {B k : ℕ} (ht : tips B) (h : 3*(k+1) < B)
    {a : ℤ} (ha : 0 ≤ a) (hak : a ≤ (k+1 : ℕ))
    (hp : recent B (k+1) (P B (k+1) a)) :
    P B (k+1) a ∈ gen (B+k+1) \ gen (B+k) :=
  mem_sdiff.mpr ⟨hp.1,fun e => early ht h ha hak ⟨e,hp.2⟩⟩

/-- The two congruence classes give two pairs of colliding edges. -/
private lemma collision {T s : ℕ} (ht : tips T) (hv : tips (2*T))
    (hd : 4 ∣ T) (hs : 4 ≤ s) (h : T = 3*s+1 ∨ T = 3*s+2) :
    ∃ z, cone (s+1) z ∧
      T • u + z ∉ gen (T+s+1) \ gen (T+s) ∧
      (2*T) • u + z ∈ gen (2*T+s+1) \ gen (2*T+s) := by
  have he := (edge_zero (k := s) ht (by omega)).1
  rcases h with h|h
  · refine ⟨off (s+1) 0,cone_off (by omega) (by omega),?_,?_⟩
    · have hx := ((edge_one (k := s) ht (by omega) (by omega)).mpr (by omega)).1
      change P T (s+1) 0 ∉ _
      apply two_parents he (swap_live _ hx) (a := (1,-2)) (b := (-1,-2))
        (by decide) (by decide) (by decide)
      · rw [xyz,xyz]
        apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega
      · rw [xyz,xyz]
        apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.swap_prod_mk] <;> omega
    · exact just_born hv (by omega) (by omega) (by omega) (edge_zero hv (by omega))
  · refine ⟨off (s+1) 1,cone_off (by omega) (by omega),?_,?_⟩
    · have hx := ((edge_two (k := s) ht (by omega) hs).mpr (by omega)).1
      change P T (s+1) 1 ∉ _
      apply two_parents he (swap_live _ hx) (a := (2,-1)) (b := (-2,-1))
        (by decide) (by decide) (by decide)
      · rw [xyz,xyz]
        apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega
      · rw [xyz,xyz]
        apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.swap_prod_mk] <;> omega
    · exact just_born hv (by omega) (by omega) (by omega)
        ((edge_one hv (by omega) (by omega)).mpr (by omega))

/-- Before contact, separating the tips gives an injection from either
recent set into the other. -/
private lemma recent_le {A B j : ℕ} (ha : 0 < A) (ht : tips A)
    (sep : 3*j < B)
    (joint : ∀ d ∈ knight, ∀ z, cone j z →
      recent A j (A • d + z) → recent B j (B • d + z)) :
    (gen (A+j) \ gen (A-1)).card ≤ (gen (B+j) \ gen (B-1)).card := by
  have h : ∀ p ∈ gen (A+j) \ gen (A-1), ∃ d ∈ knight, cone j (p-A • d) :=
    fun p hp => reach ha ht (mem_sdiff.mp hp)
  choose! D hD hC using h
  let f (p : Cell) := B • D p + (p-A • D p)
  apply card_le_card_of_injOn f
  · intro p hp
    apply mem_sdiff.mpr
    apply joint _ (hD p hp) _ (hC p hp)
    rw [add_sub_cancel]
    exact mem_sdiff.mp hp
  · intro p hp q hq he
    change f p = f q at he
    have e := separate (by omega : 3*(j+j) < 2*B) (hD p hp) (hD q hq)
      (hC p hp) (hC q hq) he
    unfold f at he
    rw [e] at he
    exact sub_left_inj.mp (add_left_cancel he)

private lemma same_total {T J j : ℕ} (ht : tips T) (hu : tips (2*T))
    (hm : matching T J) (hj : j ≤ J) (h : 3*j < T) :
    (gen (T+j)).card - (gen (T-1)).card =
      (gen (2*T+j)).card - (gen (2*T-1)).card := by
  rw [← card_sdiff_of_subset (grow (by omega : T-1 ≤ T+j)),
    ← card_sdiff_of_subset (grow (by omega : 2*T-1 ≤ 2*T+j))]
  have eqv (d : Cell) (hd : d ∈ knight) (z : Cell) (hz : cone j z) :=
    transfer (by omega) ht hu hm hd hj (by omega) hz
  exact Nat.le_antisymm
    (recent_le (by omega) ht (by omega) (fun d hd z hz => (eqv d hd z hz).mp))
    (recent_le (by omega) hu h (fun d hd z hz => (eqv d hd z hz).mpr))

/-- The same geometric hypotheses give all earlier comparisons, the
large-row part of the companion prefix problem. -/
private lemma agree (n j : ℕ) (ht : tips (2^n)) (hu : tips (2*2^n))
    (hm : matching (2^n) ((2^n+2)/3)) (hj : j < (2^n + 2) / 3) :
    row n j = row (n+1) j := by
  let T : ℕ := 2^n
  let J := (T+2)/3
  change j < (T+2)/3 at hj
  have e (k : ℕ) (hk : k ≤ j) :=
    same_total (T := T) (J := J) ht hu hm (by unfold J; omega : k ≤ J) (by omega)
  have e₁ := e j le_rfl
  rw [row,row,pow_succ']
  change b (T+1+j) = b (2*T+1+j)
  rw [b,b, show T+1+j-1 = T+j by omega, show 2*T+1+j-1 = 2*T+j by omega]
  cases j with
  | zero =>
    rw [Nat.add_zero,Nat.add_zero,show T+1-2 = T-1 by omega,show 2*T+1-2 = 2*T-1 by omega]
    exact congrArg (· / 8) e₁
  | succ j =>
    have e₀ := e j (by omega)
    rw [show T+1+(j+1)-2=T+j by omega,show 2*T+1+(j+1)-2=2*T+j by omega]
    have ha := card_le_card (grow (by omega : T-1 ≤ T+j))
    have hb := card_le_card (grow (by omega : 2*T-1 ≤ 2*T+j))
    have hc := card_le_card (grow (by omega : T-1 ≤ T+(j+1)))
    have hd := card_le_card (grow (by omega : 2*T-1 ≤ 2*T+(j+1)))
    omega

end TipCollision

open TipCollision

theorem OMA.solution : OMA.R_oeis_a322051_R1_H2_R1.H3 := by
  intro n hn T J ht hv hm
  have low : 16 ≤ T := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  have hd : 4 ∣ T := pow_dvd_pow 2 (by omega : 2 ≤ n)
  have nd : T % 3 ≠ 0 := by
    change 2^n % 3 ≠ 0
    rw [OMA.R_oeis_a322051_R1.two_pow_mod_three]
    split <;> decide
  let s := J-1
  have hJ : J = s+1 := by unfold s J; omega
  have hs : 4 ≤ s := by unfold s J; omega
  have h : T = 3*s+1 ∨ T = 3*s+2 := by unfold s J; omega
  have hmatch : matching T (s+1) := by
    rw [← hJ]
    intro d he
    obtain ⟨F,hF⟩ := hm d he
    exact ⟨F,fun z hz => hF z hz.1 hz.2.1 hz.2.2⟩
  refine ⟨fun j hj => agree n j ht hv (by rw [← hJ] at hmatch; exact hmatch) hj,?_⟩
  obtain ⟨z,hz,miss,hit⟩ := collision ht hv hd hs h
  dsimp only
  rw [hJ, show T+(s+1)-1 = T+s by omega, show 2*T+(s+1)-1 = 2*T+s by omega]
  exact transport_strict (by omega) (by omega) (by omega) ht hv hmatch hu hz miss hit
