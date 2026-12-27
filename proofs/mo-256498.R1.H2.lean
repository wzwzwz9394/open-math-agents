import OMAReductions.R_mo_256498_R1

-- Step mo-256498.R1.H2: hypothesis H2 of reduction mo-256498.R1
-- Credit: @dchaplinsky
-- H2 := ∀ n : ℕ,   Nat.card (SelfComplementary (2 * n)) * (∏ k ∈ Finset.range n, (n + k).factorial) =     ∏ k ∈ Finset.range n, (3 * k + 1).factorial


/- George E. Andrews, Plane Partitions V, The TSSCPP conjecture (1994).
   The correspondence with paths and the two determinant identities are
   from the accepted files credited below. We apply the squared identity
   directly to Nat.card, including the empty determinant, and telescope
   the resulting recurrence over the natural numbers. -/
-- Source: https://doi.org/10.1016/0097-3165(94)90048-5

namespace CountTSSCPP

open OMA.S_mo_256498 Polynomial Finset Function
open scoped Classical

-- Credit: @MonMothma1ABY for the ordinary path correspondence via Magog triangles.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c021a7e2f294f07db6803ac12d9b16a80569f153/reductions/mo-256498.R2.lean#L903-L1618 (via LTS Wiki)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma ordinary (n : ℕ) : (Nat.card (SelfComplementary (2*n)) : ℤ) = (
  let Slice (m : ℕ) := Fin m → ℕ
  let channels (m B : ℕ) : Finset (Slice m) :=
    (Fintype.piFinset fun _ : Fin m => range (B+1)).filter StrictAnti
  let pathsBinom (r x d : ℕ) : ℤ :=
    if x ≤ d then (Nat.choose (min r x) (d-x) : ℤ) else 0
  let bminor {m : ℕ} (r : ℕ) (x d : Slice m) : ℤ :=
    (Matrix.of (fun i j => pathsBinom r (x i) (d j))).det
  let bsum {m : ℕ} (r : ℕ) (x : Slice m) : ℤ :=
    ∑ d ∈ channels m (2*m), bminor r x d
  let rootSlice (n : ℕ) : Slice n := fun i => n-1-i.val
  bsum n (rootSlice n)) := by
  let Tri (n : ℕ) := {a : Fin n × Fin n // a.1 ≤ a.2}

  let Magog (n : ℕ) :=
    {f : Tri n → ℕ //
      (∀ a, f a ≤ a.val.1.val) ∧
      ∀ a b, a.val.1 ≤ b.val.1 → a.val.2 ≤ b.val.2 → f a ≤ f b}

  let upperCell {n : ℕ} (a : Tri n) (r : Fin n) : Orbit (2*n) :=
    ⟨(⟨a.val.1.val, by omega⟩, ⟨a.val.2.val, by omega⟩,
       ⟨2*n-1-r.val, by omega⟩), by
      have := a.property
      simp only [Fin.le_def]
      constructor <;> omega⟩

  have flipTwice {m : ℕ} (p : Orbit m) :
      reflectedOrbit (reflectedOrbit p) = p := by
    apply Subtype.ext
    simp [reflectedOrbit]

  have forced {n : ℕ} (P : SelfComplementary (2*n)) (a : Tri n) :
      upperCell a a.val.1 ∈ P.val.val := by
    let p := upperCell a a.val.1
    apply (P.property p).mpr
    intro he
    have hp : p ∈ P.val.val := by
      apply P.val.property _ he
      all_goals simp only [p, upperCell, reflectedOrbit, Fin.le_def, Fin.val_rev]; omega
    exact (P.property p).mp hp he

  let magogMap {n : ℕ} (P : SelfComplementary (2*n)) (a : Tri n) : ℕ :=
    Nat.find (show ∃ r : ℕ, ∃ h : r < n, upperCell a ⟨r,h⟩ ∈ P.val.val from
      ⟨a.val.1.val, a.val.1.isLt, forced P a⟩)

  have reached {n : ℕ} (P : SelfComplementary (2*n)) (a : Tri n) :
      ∃ h : magogMap P a < n, upperCell a ⟨magogMap P a,h⟩ ∈ P.val.val := by
    unfold magogMap
    exact Nat.find_spec (show ∃ r : ℕ, ∃ h : r < n, upperCell a ⟨r,h⟩ ∈ P.val.val from
      ⟨a.val.1.val, a.val.1.isLt, forced P a⟩)

  have magogTest {n : ℕ} (P : SelfComplementary (2*n)) (a : Tri n) (r : Fin n) :
      magogMap P a ≤ r.val ↔ upperCell a r ∈ P.val.val := by
    constructor
    · intro h
      obtain ⟨_,hp⟩ := reached P a
      apply P.val.property _ hp
      all_goals simp only [upperCell, Fin.le_def]; omega
    · intro he
      unfold magogMap
      exact Nat.find_min' _ (m:=r.val) ⟨r.isLt, he⟩

  let toMagog {n : ℕ} (P : SelfComplementary (2*n)) : Magog n := by
    refine ⟨magogMap P, ?_, ?_⟩
    · exact fun a => (magogTest P a a.val.1).mpr (forced P a)
    · intro a b h1 h2
      obtain ⟨hb, hm⟩ := reached P b
      apply (magogTest P a ⟨magogMap P b,hb⟩).mpr
      exact P.val.property _ hm _ h1 h2 le_rfl

  let triOf {n : ℕ} (p : Orbit (2*n)) (hp : p.val.2.1.val < n) : Tri n :=
    ⟨(⟨p.val.1.val, lt_of_le_of_lt p.property.1 hp⟩, ⟨p.val.2.1.val,hp⟩), p.property.1⟩

  let low {n : ℕ} (F : Magog n) (p : Orbit (2*n)) : Prop :=
    ∃ hp : p.val.2.1.val < n, F.val (triOf p hp) + p.val.2.2.val < 2*n

  have lowDown {n : ℕ} {F : Magog n} {p q : Orbit (2*n)}
      (hp : low F p) (h1 : q.val.1 ≤ p.val.1)
      (h2 : q.val.2.1 ≤ p.val.2.1) (h3 : q.val.2.2 ≤ p.val.2.2) : low F q := by
    obtain ⟨h,e⟩ := hp
    have hq : q.val.2.1.val < n := lt_of_le_of_lt h2 h
    exact ⟨hq, lt_of_le_of_lt (Nat.add_le_add
      (F.property.2 (triOf q hq) (triOf p h) h1 h2) h3) e⟩

  have notLow {n : ℕ} {F : Magog n} {p : Orbit (2*n)}
      (h : n ≤ p.val.2.1.val) (e : ¬ low F (reflectedOrbit p)) :
      p.val.1.val + p.val.2.2.val < 2*n := by
    have hm : (reflectedOrbit p).val.2.1.val < n := by
      rw [reflectedOrbit]; simp only [Fin.val_rev]; omega
    have hi := F.property.1 (triOf (reflectedOrbit p) hm)
    have hn : ¬ F.val (triOf (reflectedOrbit p) hm) +
        (reflectedOrbit p).val.2.2.val < 2*n := fun hh => e ⟨hm,hh⟩
    change F.val (triOf (reflectedOrbit p) hm) ≤ p.val.2.2.rev.val at hi
    change ¬ F.val (triOf (reflectedOrbit p) hm) + p.val.1.rev.val < 2*n at hn
    rw [Fin.val_rev] at hi hn
    omega

  let fill {n : ℕ} (F : Magog n) (p : Orbit (2*n)) : Prop :=
    if p.val.2.1.val < n then low F p else ¬ low F (reflectedOrbit p)

  have fillDown {n : ℕ} {F : Magog n} {p q : Orbit (2*n)}
      (hp : fill F p) (h1 : q.val.1 ≤ p.val.1)
      (h2 : q.val.2.1 ≤ p.val.2.1) (h3 : q.val.2.2 ≤ p.val.2.2) : fill F q := by
    unfold fill at hp ⊢
    by_cases h : p.val.2.1.val < n
    · rw [if_pos h] at hp
      rw [if_pos (show q.val.2.1.val < n by omega)]
      exact lowDown hp h1 h2 h3
    rw [if_neg h] at hp
    split
    · rename_i hq
      have hh := notLow (le_of_not_gt h) hp
      have he : F.val (triOf q hq) ≤ q.val.1.val := F.property.1 _
      exact ⟨hq, by omega⟩
    · intro hc
      exact hp (lowDown hc (Fin.rev_le_rev.mpr h3)
        (Fin.rev_le_rev.mpr h2) (Fin.rev_le_rev.mpr h1))

  have fillDual {n : ℕ} (F : Magog n) (p : Orbit (2*n)) :
      fill F p ↔ ¬ fill F (reflectedOrbit p) := by
    have e : (reflectedOrbit p).val.2.1.val < n ↔ ¬p.val.2.1.val < n := by
      simp only [reflectedOrbit, Fin.val_rev]
      omega
    unfold fill
    rw [flipTwice]
    by_cases hp : p.val.2.1.val < n
    · rw [if_pos hp, if_neg (fun h => e.mp h hp), not_not]
    · rw [if_neg hp, if_pos (e.mpr hp)]

  let fromMagog {n : ℕ} (F : Magog n) : SelfComplementary (2*n) := by
    refine ⟨⟨univ.filter (fill F), ?_⟩, ?_⟩
    · intro p hp q h1 h2 h3
      exact mem_filter.mpr ⟨mem_univ _, fillDown (mem_filter.mp hp).2 h1 h2 h3⟩
    · intro p
      simpa only [mem_filter, mem_univ, true_and] using fillDual F p

  have fromMem {n : ℕ} (F : Magog n) (p : Orbit (2*n)) :
      p ∈ (fromMagog F).val.val ↔ fill F p := by
    simp [fromMagog]

  have lowMem {n : ℕ} (P : SelfComplementary (2*n)) (p : Orbit (2*n))
      (hp : p.val.2.1.val < n) :
      low (toMagog P) p ↔ p ∈ P.val.val := by
    let a := triOf p hp
    by_cases h : p.val.2.2.val < n
    · have hm : low (toMagog P) p := by
        have he : (toMagog P).val (triOf p hp) ≤ p.val.1.val := (toMagog P).property.1 _
        have h1 := p.property.1
        exact ⟨hp, by omega⟩
      have hc := forced P a
      have he : p ∈ P.val.val := by
        apply P.val.property _ hc
        · exact le_rfl
        · exact le_rfl
        · simp only [upperCell, Fin.le_def]
          omega
      exact iff_of_true hm he
    let r : Fin n := ⟨2*n-1-p.val.2.2.val,by omega⟩
    have he : upperCell a r = p := by
      apply Subtype.ext
      refine Prod.ext rfl (Prod.ext rfl ?_)
      apply Fin.ext
      simp only [upperCell,r]
      omega
    have ht := magogTest P a r
    rw [he] at ht
    rw [← ht]
    have hr : r.val = 2*n-1-p.val.2.2.val := rfl
    constructor
    · rintro ⟨_, hf⟩
      change magogMap P a + p.val.2.2.val < 2*n at hf
      omega
    · intro hf
      refine ⟨hp, ?_⟩
      change magogMap P a + p.val.2.2.val < 2*n
      omega

  let magogEquiv (n : ℕ) :
      SelfComplementary (2*n) ≃ Magog n := {
    toFun := toMagog
    invFun := fromMagog
    left_inv P := by
      apply Subtype.ext
      apply Subtype.ext
      apply Finset.ext
      intro p
      rw [fromMem]
      unfold fill
      split
      · exact lowMem _ _ (by assumption)
      · rename_i h
        have hr : (reflectedOrbit p).val.2.1.val < n := by
          simp only [reflectedOrbit, Fin.val_rev]; omega
        rw [lowMem _ _ hr]
        exact (P.property p).symm
    right_inv F := by
      apply Subtype.ext
      funext a
      change magogMap (fromMagog F) a = F.val a
      have he (r : Fin n) : magogMap (fromMagog F) a ≤ r.val ↔ F.val a ≤ r.val := by
        rw [magogTest, fromMem]; unfold fill; rw [if_pos (show (upperCell a r).val.2.1.val < n from a.val.2.isLt)]
        constructor
        · rintro ⟨_, h⟩
          change F.val a + (2*n-1-r.val) < 2*n at h
          omega
        · intro h
          refine ⟨a.val.2.isLt, ?_⟩
          change F.val a + (2*n-1-r.val) < 2*n
          omega
      exact le_antisymm
        ((he ⟨F.val a,lt_of_le_of_lt (F.property.1 a) a.val.1.isLt⟩).mpr le_rfl)
        ((he ⟨magogMap (fromMagog F) a,(reached (fromMagog F) a).choose⟩).mp le_rfl) }

  /- A positive track can move up one in absolute coordinates or stand
  still. Once the moving wall b catches it, it is frozen. -/
  let choices (b x : ℕ) : Finset ℕ := Icc x (if b < x then x+1 else x)

  have memChoices {b x y : ℕ} :
      y ∈ choices b x ↔ x ≤ y ∧ y ≤ x+1 ∧ (x ≤ b → y = x) := by
    unfold choices
    rw [mem_Icc]
    split <;> omega

  let Slice (m : ℕ) := Fin m → ℕ

  let advance {m : ℕ} (b : ℕ) (x : Slice m) : Finset (Slice m) :=
    (Fintype.piFinset (fun i => choices b (x i))).filter StrictAnti

  have memAdvance {m b : ℕ} {x y : Slice m} :
      y ∈ advance b x ↔ (∀ i, y i ∈ choices b (x i)) ∧ StrictAnti y := by
    unfold advance; rw [mem_filter, Fintype.mem_piFinset]

  let channels (m B : ℕ) : Finset (Slice m) :=
    (Fintype.piFinset fun _ : Fin m => range (B+1)).filter StrictAnti

  have memChannels {m B : ℕ} {x : Slice m} :
      x ∈ channels m B ↔ (∀ i, x i ≤ B) ∧ StrictAnti x := by
    unfold channels
    rw [mem_filter, Fintype.mem_piFinset]
    simp

  /- The wall now moves in the opposite direction. Path x has
  min r x free steps from time r down to time zero. -/
  let pathsBinom (r x d : ℕ) : ℤ :=
    if x ≤ d then (Nat.choose (min r x) (d-x) : ℤ) else 0

  have binomZero (x d : ℕ) :
      pathsBinom 0 x d = if x=d then 1 else 0 := by
    by_cases he : x=d
    · subst d; simp [pathsBinom]
    · by_cases ht : x ≤ d
      · have hz := Nat.choose_eq_zero_of_lt (show 0 < d-x by omega)
        simp [pathsBinom, he, ht, hz]
      · simp [pathsBinom, he, ht]

  have binomMove (r x d : ℕ) :
      pathsBinom (r+1) x d = ∑ y ∈ choices r x, pathsBinom r y d := by
    by_cases hx : x ≤ r
    · have e : choices r x = {x} := by ext a; rw [memChoices, mem_singleton]; omega
      rw [e, sum_singleton]
      simp [pathsBinom, min_eq_right hx, min_eq_right (show x ≤ r+1 by omega)]
    · have e : choices r x = {x,x+1} := by ext a; rw [memChoices, mem_insert, mem_singleton]; omega
      rw [e, sum_insert (by simp), sum_singleton]
      unfold pathsBinom
      rw [min_eq_left (show r+1 ≤ x by omega), min_eq_left (show r ≤ x by omega),
          min_eq_left (show r ≤ x+1 by omega)]
      rcases lt_trichotomy d x with hd|he|hd
      · simp [show ¬ x ≤ d by omega, show ¬ x+1 ≤ d by omega]
      · subst d; simp
      · rw [if_pos hd.le, if_pos hd.le, if_pos (show x+1 ≤ d by omega), show d-x=d-(x+1)+1 by omega,
            Nat.choose_succ_succ, Nat.cast_add, add_comm]

  let bminor {m : ℕ} (r : ℕ) (x d : Slice m) : ℤ :=
    (Matrix.of (fun i j => pathsBinom r (x i) (d j))).det

  have binomExpand {m : ℕ} (r : ℕ) (x d : Slice m) (hx : StrictAnti x) :
      bminor (r+1) x d = ∑ y ∈ advance r x, bminor r y d := by
    let F := (Matrix.detRowAlternating (n := Fin m) (R := ℤ)).toMultilinearMap
    let v := fun (_ : Fin m) (a : ℕ) (j : Fin m) => pathsBinom r a (d j)
    let u := fun i => choices r (x i)
    have he : bminor (r+1) x d = F (fun i => ∑ a ∈ u i, v i a) := by
      unfold bminor
      change Matrix.det _ = Matrix.det (Matrix.of _)
      congr 1
      ext i j : 1
      change pathsBinom (r+1) (x i) (d j) = (∑ a ∈ u i, v i a) j
      rw [binomMove, Finset.sum_apply]
    rw [he, F.map_sum_finset]
    unfold advance
    symm
    apply sum_subset (filter_subset _ _)
    intro y hy hn
    have hc := Fintype.mem_piFinset.mp hy
    have hne : ¬StrictAnti y := fun h => hn (mem_filter.mpr ⟨hy,h⟩)
    unfold StrictAnti at hne
    push Not at hne
    obtain ⟨i,j,hij,hij'⟩ := hne
    have heq : y i = y j := by
      have hi := memChoices.mp (hc i)
      have hj := memChoices.mp (hc j)
      have := hx hij
      omega
    unfold bminor
    apply Matrix.det_zero_of_row_eq hij.ne
    funext k
    simp [heq]

  have binomInitial {m : ℕ} (x d : Slice m)
      (hx : StrictAnti x) (hd : StrictAnti d) :
      bminor 0 x d = if x = d then 1 else 0 := by
    unfold bminor
    split
    · rename_i h
      subst d
      have he : Matrix.of (fun i j => pathsBinom 0 (x i) (x j)) = 1 := by
        ext i j : 1
        simp [binomZero, Matrix.one_apply, hx.injective.eq_iff]
      rw [he, Matrix.det_one]
    · rename_i hne
      rw [Matrix.det_apply']
      refine sum_eq_zero fun σ _ => ?_
      have hdiff : ∃ i, x (σ i) ≠ d i := by
        by_contra! h
        have hm : StrictMono σ := by
          intro i j hij
          apply hx.lt_iff_gt.mp
          rw [h,h]
          exact hd hij
        have hi : (⇑σ) = id := le_antisymm hm.le_id hm.id_le
        exact hne (funext fun i => by simpa only [hi, id_eq] using h i)
      obtain ⟨i,hi⟩ := hdiff
      rw [prod_eq_zero (mem_univ i) (by simp [binomZero,hi]), mul_zero]

  let bsum {m : ℕ} (r : ℕ) (x : Slice m) : ℤ :=
    ∑ d ∈ channels m (2*m), bminor r x d

  have bsumZero {m : ℕ} (x : Slice m) (hx : StrictAnti x) :
      bsum 0 x = if (∀ i, x i ≤ 2*m) then 1 else 0 := by
    unfold bsum
    trans ∑ d ∈ channels m (2*m), if x = d then (1 : ℤ) else 0
    · exact sum_congr rfl fun d hd => binomInitial x d hx (memChannels.mp hd).2
    · erw [sum_ite_eq]
      by_cases h : ∀ i, x i ≤ 2*m
      · have hm : x ∈ channels m (2*m) := memChannels.mpr ⟨h,hx⟩
        rw [if_pos hm, if_pos h]
      · have hm : x ∉ channels m (2*m) := fun e => h (memChannels.mp e).1
        rw [if_neg hm, if_neg h]

  have bsumStep {m : ℕ} (r : ℕ) (x : Slice m) (hx : StrictAnti x) :
      bsum (r+1) x = ∑ y ∈ advance r x, bsum r y := by
    unfold bsum
    simp_rw [binomExpand r x _ hx]
    rw [sum_comm]

  let Ribbon {m : ℕ} (r : ℕ) (x : Slice m) :=
    {z : ℕ → Slice m //
      (∀ t, r ≤ t → z t = x) ∧ (∀ t, StrictAnti (z t)) ∧
      (∀ t i, z t i ∈ choices t (z (t+1) i))}

  have ribbonRow {m r : ℕ} {x : Slice m} (z : Ribbon (r+1) x) :
      z.val r ∈ advance r x := by
    rw [memAdvance]
    refine ⟨fun i => ?_, z.property.2.1 r⟩
    have := z.property.2.2 r i
    rwa [z.property.1 _ le_rfl] at this

  let chopRibbon {m r : ℕ} {x : Slice m} (z : Ribbon (r+1) x) :
      Ribbon r (z.val r) := by
    refine ⟨fun t => z.val (min r t), ?_, fun t => z.property.2.1 _, ?_⟩
    · intro t ht; dsimp only; rw [min_eq_left ht]
    · intro t i
      dsimp only
      by_cases ht : r ≤ t
      · rw [min_eq_left ht, min_eq_left (show r ≤ t+1 by omega), memChoices]
        omega
      · rw [min_eq_right (by omega : t ≤ r), min_eq_right (by omega : t+1 ≤ r)]
        exact z.property.2.2 t i

  let extendRibbon {m r : ℕ} {x y : Slice m} (hx : StrictAnti x)
      (hy : y ∈ advance r x) (z : Ribbon r y) : Ribbon (r+1) x := by
    refine ⟨fun t => if t ≤ r then z.val t else x, ?_, ?_, ?_⟩
    · intro t ht; dsimp only; rw [if_neg (by omega)]
    · intro t; dsimp only; split; exact z.property.2.1 _; exact hx
    · intro t i
      dsimp only
      rcases lt_trichotomy t r with h|h|h
      · rw [if_pos h.le, if_pos (by omega)]
        exact z.property.2.2 t i
      · subst t
        rw [if_pos le_rfl, if_neg (by omega), z.property.1 _ le_rfl]
        exact (memAdvance.mp hy).1 i
      · rw [if_neg (by omega), if_neg (by omega), memChoices]; omega

  have ribHEq {m r : ℕ} {x y : Slice m} {a : Ribbon r x} {b : Ribbon r y}
      (h : x = y) (he : a.val = b.val) : HEq a b := by
    subst y
    exact heq_of_eq (Subtype.ext he)

  let ribbonEquiv {m r : ℕ} {x : Slice m} (hx : StrictAnti x) :
      Ribbon (r+1) x ≃ Σ y : ↥(advance r x), Ribbon r y.val := {
    toFun z := ⟨⟨z.val r, ribbonRow z⟩, chopRibbon z⟩
    invFun u := extendRibbon hx u.1.property u.2
    left_inv z := by
      apply Subtype.ext
      funext t
      change (if t ≤ r then z.val (min r t) else x) = z.val t
      split
      · rw [min_eq_right (by omega : t ≤ r)]
      · exact (z.property.1 _ (by omega)).symm
    right_inv := by
      rintro ⟨⟨y,hy⟩,z⟩
      apply Sigma.ext
      · apply Subtype.ext
        change (if r ≤ r then z.val r else x) = y
        rw [if_pos le_rfl, z.property.1 _ le_rfl]
      · apply ribHEq
        · change (if r ≤ r then z.val r else x) = y
          rw [if_pos le_rfl, z.property.1 _ le_rfl]
        funext t
        change (if min r t ≤ r then z.val (min r t) else x) = z.val t
        rw [if_pos (min_le_left _ _)]
        rcases le_total r t with h|h
        · rw [min_eq_left h, z.property.1 _ le_rfl, z.property.1 t h]
        · rw [min_eq_right h] }

  have singleRibbon {m : ℕ} {x : Slice m} (hx : StrictAnti x) :
      Subsingleton (Ribbon 0 x) ∧ Nonempty (Ribbon 0 x) := by
    constructor
    · constructor
      intro g h
      apply Subtype.ext
      funext t
      rw [g.property.1 t (Nat.zero_le _), h.property.1 t (Nat.zero_le _)]
    · refine ⟨⟨fun _ => x, fun _ _ => rfl, fun _ => hx, ?_⟩⟩
      intro t i; dsimp only; rw [memChoices]; omega

  have finiteRibbon {m : ℕ} (r : ℕ) (x : Slice m) (hx : StrictAnti x) :
      Finite (Ribbon r x) := by
    induction r generalizing x with
    | zero =>
      have hs := (singleRibbon hx).1
      infer_instance
    | succ r ih =>
      have hf (y : ↥(advance r x)) : Finite (Ribbon r y.val) :=
        ih _ (memAdvance.mp y.property).2
      exact Finite.of_injective (ribbonEquiv hx) (ribbonEquiv hx).injective

  have ribbonCount {m : ℕ} (r : ℕ) (x : Slice m)
      (hx : StrictAnti x) (hb : ∀ i, x i + r ≤ 2*m) :
      (Nat.card (Ribbon r x) : ℤ) = bsum r x := by
    induction r generalizing x with
    | zero =>
      rw [bsumZero x hx, if_pos (by simpa using hb),
        Nat.card_eq_one_iff_unique.mpr (singleRibbon hx), Nat.cast_one]
    | succ r ih =>
      have hf (y : ↥(advance r x)) : Finite (Ribbon r y.val) :=
        finiteRibbon r _ (memAdvance.mp y.property).2
      rw [bsumStep r x hx, Nat.card_congr (ribbonEquiv hx)]
      rw [Nat.card_sigma, Nat.cast_sum]
      rw [← Finset.sum_coe_sort (advance r x) (bsum r)]
      apply sum_congr rfl
      intro y _
      apply ih y.val (memAdvance.mp y.property).2
      intro i
      have := memChoices.mp ((memAdvance.mp y.property).1 i)
      have hi := hb i
      omega

  let rootSlice (n : ℕ) : Slice n := fun i => n-1-i.val
  let Nexus (n : ℕ) := Ribbon n (rootSlice n)

  let triangleCell (n u t : ℕ) (hu : u+t < n) : Tri n :=
    ⟨(⟨n-1-(u+t),by omega⟩,⟨n-1-u,by omega⟩), by simp only [Fin.le_def]; omega⟩

  let covers {n : ℕ} (f : Magog n) (i : Fin n) (t u : ℕ) : Prop :=
    ∃ hu : u+t < n, i.val < f.val (triangleCell n u t hu)

  have less {n : ℕ} {f : Magog n} {i j : Fin n} {t u s v : ℕ}
      (h : covers f i t u) (h1 : j ≤ i) (h2 : v ≤ u) (h3 : v+s ≤ u+t) :
      covers f j s v := by
    obtain ⟨hu,h⟩ := h
    have hv : v+s < n := by omega
    refine ⟨hv, lt_of_le_of_lt h1 (lt_of_lt_of_le h (f.property.2 _ _ ?_ ?_))⟩
    all_goals simp only [triangleCell, Fin.le_def]; omega

  have coverBound {n : ℕ} {f : Magog n} {i : Fin n} {t u : ℕ}
      (h : covers f i t u) : u+t < rootSlice n i := by
    obtain ⟨hu,h⟩ := h
    have he := f.property.1 (triangleCell n u t hu)
    simp only [triangleCell] at he h
    unfold rootSlice
    omega

  have firstMissing {n : ℕ} (f : Magog n) (i : Fin n) (t : ℕ) :
      ∃ u, ¬ covers f i t u := by
    refine ⟨n, ?_⟩
    rintro ⟨h,_⟩
    omega

  let cut {n : ℕ} (f : Magog n) (i : Fin n) (t : ℕ) :=
    Nat.find (firstMissing f i t)

  have cutTest {n : ℕ} {f : Magog n} {i : Fin n} {t u : ℕ} :
      u < cut f i t ↔ covers f i t u := by
    constructor
    · intro h
      exact of_not_not (Nat.find_min (firstMissing f i t) h)
    · intro h
      by_contra! hn
      apply Nat.find_spec (firstMissing f i t)
      exact less h le_rfl hn (Nat.add_le_add_right hn t)

  have cutoff {n : ℕ} (f : Magog n) (i : Fin n) (t : ℕ)
      (ht : rootSlice n i ≤ t) : cut f i t = 0 := by
    by_contra! hn
    have := coverBound (cutTest.mp (show 0 < cut f i t by omega))
    omega

  let tracks {n : ℕ} (f : Magog n) : Nexus n := by
    refine ⟨fun t i => rootSlice n i + cut f i t, ?_, ?_, ?_⟩
    · intro t ht
      funext i
      exact Nat.add_eq_left.mpr (cutoff f i t (by unfold rootSlice; omega))
    · intro t i j hij
      have hc : cut f j t ≤ cut f i t := by
        by_contra! hn
        exact (lt_irrefl _) (cutTest.mpr (less (cutTest.mp hn) hij.le le_rfl le_rfl))
      change rootSlice n j + cut f j t < rootSlice n i + cut f i t
      unfold rootSlice; omega
    · intro t i
      have h1 : cut f i (t+1) ≤ cut f i t := by
        by_contra! hn
        exact (lt_irrefl _) (cutTest.mpr (less (cutTest.mp hn) le_rfl le_rfl (by omega)))
      have h2 : cut f i t ≤ cut f i (t+1)+1 := by
        by_contra! hn
        have he : covers f i (t+1) (cut f i (t+1)) := less (cutTest.mp hn) le_rfl (by omega) (by omega)
        exact (lt_irrefl _) (cutTest.mpr he)
      dsimp only
      rw [memChoices]
      have h3 := cutoff f i t
      by_cases he : rootSlice n i ≤ t
      · specialize h3 he; omega
      · omega


  have rowBounds {n : ℕ} (z : Nexus n) (i : Fin n) (t : ℕ) :
      rootSlice n i ≤ z.val t i ∧ z.val t i ≤ rootSlice n i + (rootSlice n i - t) := by
    by_cases h : t ≤ n
    · induction h using Nat.decreasingInduction with
      | self => rw [z.property.1 n le_rfl]; omega
      | of_succ t ht ih =>
        have he := memChoices.mp (z.property.2.2 t i)
        omega
    · rw [z.property.1 t (by omega)]; omega

  let depth {n : ℕ} (z : Nexus n) (i : Fin n) (t : ℕ) :=
    z.val t i - rootSlice n i

  have columnWeak {n : ℕ} (z : Nexus n) {i j : Fin n} (t : ℕ) (hij : i ≤ j) :
      depth z j t ≤ depth z i t := by
    cases n with
    | zero => exact Fin.elim0 i
    | succ m => induction j using Fin.induction with
      | zero =>
        have he : i = 0 := le_antisymm hij (Fin.zero_le _)
        rw [he]
      | succ j ih =>
        rcases hij.eq_or_lt with he|hl
        · rw [he]
        have hs : j.succ.val = j.castSucc.val + 1 := rfl
        apply le_trans _ (ih (by omega))
        have he := z.property.2.1 t (show j.castSucc < j.succ from Fin.castSucc_lt_succ)
        unfold depth rootSlice
        omega

  have across {n : ℕ} (z : Nexus n) (i : Fin n) {s t : ℕ} (hst : s ≤ t) :
      depth z i t ≤ depth z i s ∧ depth z i s + s ≤ depth z i t + t := by
    unfold depth
    induction t, hst using Nat.le_induction with
    | base => exact ⟨le_rfl,le_rfl⟩
    | succ t _ ih =>
      have := memChoices.mp (z.property.2.2 t i)
      omega

  let rightGap {n : ℕ} (a : Tri n) := n-1-a.val.2.val
  let triangleGap {n : ℕ} (a : Tri n) := a.val.2.val - a.val.1.val
  let hit {n : ℕ} (z : Nexus n) (a : Tri n) (i : Fin n) : Prop :=
    rightGap a < depth z i (triangleGap a)

  have hitBound {n : ℕ} (z : Nexus n) (a : Tri n) (i : Fin n)
      (h : hit z a i) : i.val < a.val.1.val := by
    have hb := (rowBounds z i (triangleGap a)).2
    have ha := a.property
    unfold hit rightGap depth at h
    unfold rootSlice triangleGap at hb h
    omega

  have hitMono {n : ℕ} (z : Nexus n) (a b : Tri n) (i : Fin n)
      (h1 : a.val.1 ≤ b.val.1) (h2 : a.val.2 ≤ b.val.2) (h : hit z a i) :
      hit z b i := by
    have ha := a.property
    have hb := b.property
    unfold hit rightGap triangleGap at h ⊢
    rcases le_total (a.val.2.val-a.val.1.val) (b.val.2.val-b.val.1.val) with he|he
    · have := across z i he; omega
    · have := across z i he; omega

  have foundEmpty {n : ℕ} (z : Nexus n) (a : Tri n) :
      ∃ j : ℕ, ∃ hj : j < n, ¬hit z a ⟨j,hj⟩ :=
    ⟨a.val.1.val,a.val.1.isLt,fun h => lt_irrefl _ (hitBound z a _ h)⟩

  let rankAt {n : ℕ} (z : Nexus n) (a : Tri n) :=
    Nat.find (foundEmpty z a)

  have rankAbsent {n : ℕ} (z : Nexus n) (a : Tri n) :
      ∃ h : rankAt z a < n, ¬ hit z a ⟨rankAt z a,h⟩ := Nat.find_spec (foundEmpty z a)

  have rankTest {n : ℕ} (z : Nexus n) (a : Tri n) (i : Fin n) :
      i.val < rankAt z a ↔ hit z a i := by
    constructor
    · intro h
      exact of_not_not (fun he => Nat.find_min (foundEmpty z a) h ⟨i.isLt,he⟩)
    · intro h
      by_contra! hn
      obtain ⟨hr,hneg⟩ := rankAbsent z a
      exact hneg (lt_of_lt_of_le h (columnWeak z (triangleGap a)
        (show (⟨rankAt z a,hr⟩ : Fin n) ≤ i from hn)))

  let fromTracks {n : ℕ} (z : Nexus n) : Magog n := by
    refine ⟨rankAt z, ?_, ?_⟩
    · intro a
      by_contra! hn
      exact lt_irrefl _ (hitBound z a a.val.1 ((rankTest z a a.val.1).mp hn))
    · intro a b h1 h2
      by_contra! hn
      obtain ⟨hr,hneg⟩ := rankAbsent z b
      exact hneg (hitMono z a b _ h1 h2 ((rankTest z a ⟨_,hr⟩).mp hn))

  have sourceCoords {n : ℕ} (a : Tri n) :
      ∃ h : rightGap a + triangleGap a < n,
        triangleCell n (rightGap a) (triangleGap a) h = a := by
    have ha := a.property
    unfold rightGap triangleGap
    refine ⟨by omega, ?_⟩
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext <;> simp only [triangleCell] <;> omega

  have cellGaps {n u t : ℕ} (h : u+t < n) :
      rightGap (triangleCell n u t h) = u ∧ triangleGap (triangleCell n u t h) = t := by
    simp only [rightGap, triangleGap, triangleCell]
    omega

  have hitTracks {n : ℕ} (f : Magog n) (a : Tri n) (i : Fin n) :
      hit (tracks f) a i ↔ i.val < f.val a := by
    unfold hit
    change rightGap a < rootSlice n i + cut f i (triangleGap a) - rootSlice n i ↔ _
    rw [Nat.add_sub_cancel_left, cutTest]
    obtain ⟨h,e⟩ := sourceCoords a
    constructor
    · rintro ⟨_,he⟩
      rwa [e] at he
    · intro he
      exact ⟨h,e.symm ▸ he⟩

  have cutFrom {n : ℕ} (z : Nexus n) (i : Fin n) (t : ℕ) :
      cut (fromTracks z) i t = depth z i t := by
    have he (u : ℕ) : u < cut (fromTracks z) i t ↔ u < depth z i t := by
      rw [cutTest]
      constructor
      · rintro ⟨hu,h⟩
        have hh := (rankTest z (triangleCell n u t hu) i).mp h
        unfold hit at hh
        rwa [(cellGaps hu).1,(cellGaps hu).2] at hh
      · intro h
        have hb := rowBounds z i t
        unfold depth at h
        unfold rootSlice at hb h
        have hu : u+t < n := by omega
        refine ⟨hu, (rankTest z _ i).mpr ?_⟩
        unfold hit
        rw [(cellGaps hu).1,(cellGaps hu).2]
        exact h
    have ha := he (cut (fromTracks z) i t)
    have hb := he (depth z i t)
    omega

  let magogPaths (n : ℕ) : Magog n ≃ Nexus n := {
    toFun := tracks
    invFun := fromTracks
    left_inv f := by
      apply Subtype.ext
      funext a
      have he (i : Fin n) := (rankTest (tracks f) a i).trans (hitTracks f a i)
      change rankAt (tracks f) a = f.val a
      obtain ⟨hr,_⟩ := rankAbsent (tracks f) a
      have hf := lt_of_le_of_lt (f.property.1 a) a.val.1.isLt
      have hu : rankAt (tracks f) a < rankAt (tracks f) a ↔ rankAt (tracks f) a < f.val a :=
        he ⟨_,hr⟩
      have hv : f.val a < rankAt (tracks f) a ↔ f.val a < f.val a := he ⟨_,hf⟩
      omega
    right_inv z := by
      apply Subtype.ext
      funext t i
      change rootSlice n i + cut (fromTracks z) i t = z.val t i
      rw [cutFrom]; unfold depth; rw [Nat.add_sub_of_le (rowBounds z i t).1] }

  have magogDet (n : ℕ) : (Nat.card (Magog n) : ℤ) = bsum n (rootSlice n) := by
    rw [Nat.card_congr (magogPaths n)]
    apply ribbonCount
    · intro i j hij
      unfold rootSlice; omega
    · intro i; unfold rootSlice; omega
  rw [Nat.card_congr (magogEquiv n)]
  exact magogDet n


end CountTSSCPP

-- Credit: @tanaeem-moosa for the minor summation, Pfaffian and determinant identities.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/563a8d922f4c0a5bf076b0d7cce1a8a6662290bc/proofs/mo-256498.R2.H3.lean#L11-L4359 (via LTS Wiki)
open Finset BigOperators

namespace OMA.Proof_mo_256498_R2_H3

-- ============================================================
-- Local copies of the definitions inside OMA.R_mo_256498_R2.H3
-- ============================================================

private abbrev Slice (m : ℕ) := Fin m → ℕ

private def channels (m B : ℕ) : Finset (Slice m) :=
  (Fintype.piFinset fun _ : Fin m => range (B + 1)).filter StrictAnti

private def pathsBinom (r x d : ℕ) : ℤ :=
  if x ≤ d then (Nat.choose (min r x) (d - x) : ℤ) else 0

private def bminor {m : ℕ} (r : ℕ) (x d : Slice m) : ℤ :=
  (Matrix.of (fun i j => pathsBinom r (x i) (d j))).det

def bsum {m : ℕ} (r : ℕ) (x : Slice m) : ℤ :=
  ∑ d ∈ channels m (2 * m), bminor r x d

def rootSlice (n : ℕ) : Slice n := fun i => n - 1 - i.val

private lemma memChannels {m B : ℕ} {x : Slice m} :
    x ∈ channels m B ↔ (∀ i, x i ≤ B) ∧ StrictAnti x := by
  simp [channels, Fintype.mem_piFinset]

private lemma orderEmb_eq_of_range_eq {k : ℕ} (f g : Fin k ↪o ℕ) (h : Set.range f = Set.range g) :
    f = g := by
  cases k with
  | zero => ext i; exact Fin.elim0 i
  | succ m =>
    have hle : ∀ (a b : Fin (m + 1) ↪o ℕ), Set.range a = Set.range b → ∀ i : Fin (m + 1), a i ≤ b i := by
      intro a b hab i
      induction i using Fin.induction with
      | zero =>
        obtain ⟨j, hj⟩ : b 0 ∈ Set.range a := hab ▸ ⟨0, rfl⟩
        rw [← hj]; exact a.monotone (Fin.zero_le j)
      | succ i ih =>
        obtain ⟨j, hj⟩ : b i.succ ∈ Set.range a := hab ▸ ⟨i.succ, rfl⟩
        by_contra hlt; push Not at hlt
        have hji : i.castSucc < j := by
          by_contra hle; push Not at hle
          have h1 : a j ≤ a i.castSucc := a.monotone hle
          have h2 : a i.castSucc ≤ b i.castSucc := ih
          have h3 : b i.castSucc < b i.succ := b.strictMono Fin.castSucc_lt_succ
          omega
        have hle2 : a i.succ ≤ b i.succ := (a.monotone (Nat.succ_le_of_lt hji)).trans_eq hj
        exact not_lt_of_ge hle2 hlt
    ext i
    exact le_antisymm (hle f g h i) (hle g f h.symm i)

-- ============================================================
-- Part 2A: Pfaffians on Finset ℕ over any CommRing R
-- ============================================================

section PfOn
variable {R : Type*} [CommRing R]

private def sgnPair (s : Finset ℕ) (a b : ℕ) : R :=
  if a < b then (-1 : R) ^ ((s.filter fun x => a < x ∧ x < b).card)
  else -(-1 : R) ^ ((s.filter fun x => b < x ∧ x < a).card)

private lemma sgnPair_comm (s : Finset ℕ) {a b : ℕ} (hab : a ≠ b) :
    sgnPair (R := R) s b a = -sgnPair (R := R) s a b := by
  unfold sgnPair
  rcases lt_or_gt_of_ne hab with h | h
  · simp [h, not_lt.mpr h.le]
  · simp [h, not_lt.mpr h.le]

private lemma sgnPair_eq_pow_lt (s : Finset ℕ) {a b : ℕ} (ha : a ∈ s) (_hb : b ∈ s) (hab : a < b) :
    sgnPair (R := R) s a b =
      (-1 : R) ^ ((s.filter (· < a)).card + (s.filter (· < b)).card + 1) := by
  unfold sgnPair
  rw [if_pos hab]
  have hpart : (s.filter (· < b)) =
      insert a ((s.filter (· < a)) ∪ (s.filter fun x => a < x ∧ x < b)) := by
    ext x; simp only [mem_filter, mem_insert, mem_union]
    constructor
    · intro ⟨hx, hxb⟩
      rcases lt_trichotomy x a with h | h | h
      · exact Or.inr (Or.inl ⟨hx, h⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨hx, h, hxb⟩)
    · rintro (rfl | ⟨hx, hxa⟩ | ⟨hx, _, hxb⟩)
      · exact ⟨ha, hab⟩
      · exact ⟨hx, lt_trans hxa hab⟩
      · exact ⟨hx, hxb⟩
  have hdisj : Disjoint (s.filter (· < a)) (s.filter fun x => a < x ∧ x < b) := by
    rw [disjoint_left]; intro x hx1 hx2
    simp only [mem_filter] at hx1 hx2; omega
  have hna : a ∉ (s.filter (· < a)) ∪ (s.filter fun x => a < x ∧ x < b) := by
    simp [mem_union, mem_filter]
  have hcard : (s.filter (· < b)).card =
      (s.filter (· < a)).card + (s.filter fun x => a < x ∧ x < b).card + 1 := by
    rw [hpart, card_insert_of_notMem hna, card_union_of_disjoint hdisj]
  rw [hcard]
  have heq : (s.filter (· < a)).card +
      ((s.filter (· < a)).card + (s.filter fun x => a < x ∧ x < b).card + 1) + 1 =
      (s.filter fun x => a < x ∧ x < b).card + 2 * ((s.filter (· < a)).card + 1) := by ring
  rw [heq, pow_add, pow_mul, show (-1 : R) ^ 2 = 1 by ring, one_pow, mul_one]

private lemma card_filter_lt_erase (s : Finset ℕ) (a x : ℕ) (ha : a ∈ s) :
    ((s.erase a).filter (· < x)).card =
      (s.filter (· < x)).card - (if a < x then 1 else 0) := by
  by_cases hax : a < x
  · rw [if_pos hax]
    have : (s.erase a).filter (· < x) = (s.filter (· < x)).erase a := by
      ext y; simp [mem_filter, mem_erase, and_comm, and_left_comm]
    rw [this, card_erase_of_mem (mem_filter.mpr ⟨ha, hax⟩)]
  · rw [if_neg hax, Nat.sub_zero]
    congr 1; ext y; simp only [mem_filter, mem_erase]
    constructor
    · exact fun ⟨⟨_, hy⟩, hyx⟩ => ⟨hy, hyx⟩
    · exact fun ⟨hy, hyx⟩ => ⟨⟨fun e => hax (e ▸ hyx), hy⟩, hyx⟩

private lemma card_filter_lt_erase2 (s : Finset ℕ) {a b x : ℕ}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    (((s.erase a).erase b).filter (· < x)).card +
      (if a < x then 1 else 0) + (if b < x then 1 else 0) =
      (s.filter (· < x)).card + 0 := by
  have h1 := card_filter_lt_erase (s.erase a) b x (mem_erase.mpr ⟨hab.symm, hb⟩)
  have h2 := card_filter_lt_erase s a x ha
  have h1le : (if b < x then 1 else 0) ≤ ((s.erase a).filter (· < x)).card := by
    split_ifs with h
    · exact card_pos.mpr ⟨b, mem_filter.mpr ⟨mem_erase.mpr ⟨hab.symm, hb⟩, h⟩⟩
    · omega
  have h2le : (if a < x then 1 else 0) ≤ (s.filter (· < x)).card := by
    split_ifs with h
    · exact card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, h⟩⟩
    · omega
  omega

private lemma sgnPair_pow_mod2 {α : ℕ} {β : ℕ} (h : α % 2 = β % 2) :
    (-1 : R) ^ α = (-1 : R) ^ β := by
  have hdiv : ∀ n : ℕ, (-1 : R) ^ n = (-1 : R) ^ (n % 2) := fun n => by
    conv_lhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul, show (-1 : R) ^ 2 = 1 by ring,
                    one_pow, one_mul]
  rw [hdiv α, hdiv β, h]

private lemma sgnPair_comm_four (s : Finset ℕ) {a b c d : ℕ}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    sgnPair (R := R) s a b * sgnPair (R := R) ((s.erase a).erase b) c d =
      sgnPair (R := R) s c d * sgnPair (R := R) ((s.erase c).erase d) a b := by
  have hc' : c ∈ (s.erase a).erase b := mem_erase.mpr ⟨hbc.symm, mem_erase.mpr ⟨hac.symm, hc⟩⟩
  have hd' : d ∈ (s.erase a).erase b := mem_erase.mpr ⟨hbd.symm, mem_erase.mpr ⟨had.symm, hd⟩⟩
  have ha' : a ∈ (s.erase c).erase d := mem_erase.mpr ⟨had, mem_erase.mpr ⟨hac, ha⟩⟩
  have hb' : b ∈ (s.erase c).erase d := mem_erase.mpr ⟨hbd, mem_erase.mpr ⟨hbc, hb⟩⟩
  -- Reduce to a < b and c < d using antisymmetry
  suffices hmain : ∀ {a b c d : ℕ}, a ∈ s → b ∈ s → c ∈ s → d ∈ s →
      a ≠ c → a ≠ d → b ≠ c → b ≠ d → a < b → c < d →
      sgnPair (R := R) s a b * sgnPair (R := R) ((s.erase a).erase b) c d =
        sgnPair (R := R) s c d * sgnPair (R := R) ((s.erase c).erase d) a b by
    rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hcd with h2 | h2
    · exact hmain ha hb hc hd hac had hbc hbd h1 h2
    · rw [sgnPair_comm s hcd.symm, sgnPair_comm ((s.erase a).erase b) hcd.symm]
      have hswap : (s.erase c).erase d = (s.erase d).erase c := erase_right_comm
      rw [hswap]
      have := hmain ha hb hd hc had hac hbd hbc h1 h2
      linear_combination -this
    · rw [sgnPair_comm s hab.symm, sgnPair_comm ((s.erase c).erase d) hab.symm]
      have hswap : (s.erase a).erase b = (s.erase b).erase a := erase_right_comm
      rw [hswap]
      have := hmain hb ha hc hd hbc hbd hac had h1 h2
      linear_combination -this
    · rw [sgnPair_comm s hab.symm, sgnPair_comm s hcd.symm,
          sgnPair_comm ((s.erase a).erase b) hcd.symm, sgnPair_comm ((s.erase c).erase d) hab.symm]
      rw [erase_right_comm (s := s) (a := a) (b := b), erase_right_comm (s := s) (a := c) (b := d)]
      have := hmain hb ha hd hc hbd hbc had hac h1 h2
      linear_combination this
  clear ha hb hc hd hab hac had hbc hbd hcd hc' hd' ha' hb'
  intro a b c d ha hb hc hd hac had hbc hbd hab hcd
  have hc' : c ∈ (s.erase a).erase b := mem_erase.mpr ⟨hbc.symm, mem_erase.mpr ⟨hac.symm, hc⟩⟩
  have hd' : d ∈ (s.erase a).erase b := mem_erase.mpr ⟨hbd.symm, mem_erase.mpr ⟨had.symm, hd⟩⟩
  have ha' : a ∈ (s.erase c).erase d := mem_erase.mpr ⟨had, mem_erase.mpr ⟨hac, ha⟩⟩
  have hb' : b ∈ (s.erase c).erase d := mem_erase.mpr ⟨hbd, mem_erase.mpr ⟨hbc, hb⟩⟩
  rw [sgnPair_eq_pow_lt s ha hb hab, sgnPair_eq_pow_lt _ hc' hd' hcd,
      sgnPair_eq_pow_lt s hc hd hcd, sgnPair_eq_pow_lt _ ha' hb' hab,
      ← pow_add, ← pow_add]
  apply sgnPair_pow_mod2
  have h1 := card_filter_lt_erase2 s ha hb hab.ne (x := c)
  have h2 := card_filter_lt_erase2 s ha hb hab.ne (x := d)
  have h3 := card_filter_lt_erase2 s hc hd hcd.ne (x := a)
  have h4 := card_filter_lt_erase2 s hc hd hcd.ne (x := b)
  split_ifs at h1 h2 h3 h4 <;> omega

private lemma sgnPair_swap_ac_bd (s : Finset ℕ) {a b c d : ℕ}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    sgnPair (R := R) s a c * sgnPair (R := R) ((s.erase a).erase c) b d =
      -sgnPair (R := R) s a d * sgnPair (R := R) ((s.erase a).erase d) b c := by
  have hmod_pair : ∀ {t : Finset ℕ} {x y : ℕ}, x ∈ t → y ∈ t → x ≠ y →
      sgnPair (R := R) t x y =
        (if x < y then (1 : R) else -1) *
          (-1 : R) ^ ((t.filter (· < x)).card + (t.filter (· < y)).card + 1) := by
    intro t x y hx hy hxy
    rcases lt_or_gt_of_ne hxy with h | h
    · rw [if_pos h, one_mul, sgnPair_eq_pow_lt t hx hy h]
    · rw [if_neg (not_lt.mpr h.le), neg_one_mul, sgnPair_comm t h.ne,
          sgnPair_eq_pow_lt t hy hx h, add_comm ((t.filter (· < y)).card)]
  have hstep : ∀ {p q r t : ℕ}, p ∈ s → q ∈ s → r ∈ s → t ∈ s →
      p ≠ q → p ≠ r → p ≠ t → q ≠ r → q ≠ t → r ≠ t →
      sgnPair (R := R) s p q * sgnPair (R := R) ((s.erase p).erase q) r t =
        (if p < q then (1 : R) else -1) * (if r < t then (1 : R) else -1) *
        (-1 : R) ^ ((s.filter (· < p)).card + (s.filter (· < q)).card +
                    (s.filter (· < r)).card + (s.filter (· < t)).card +
                    (if p < r then 1 else 0) + (if q < r then 1 else 0) +
                    (if p < t then 1 else 0) + (if q < t then 1 else 0)) := by
    intro p q r t hp hq hr ht hpq hpr hpt hqr hqt hrt
    have hr' : r ∈ (s.erase p).erase q := mem_erase.mpr ⟨hqr.symm, mem_erase.mpr ⟨hpr.symm, hr⟩⟩
    have ht' : t ∈ (s.erase p).erase q := mem_erase.mpr ⟨hqt.symm, mem_erase.mpr ⟨hpt.symm, ht⟩⟩
    have h1 := card_filter_lt_erase2 s hp hq hpq (x := r)
    have h2 := card_filter_lt_erase2 s hp hq hpq (x := t)
    rw [hmod_pair hp hq hpq, hmod_pair hr' ht' hrt]
    have hre : (if p < q then (1 : R) else -1) * (-1 : R) ^ ((s.filter (· < p)).card + (s.filter (· < q)).card + 1) *
        ((if r < t then (1 : R) else -1) * (-1 : R) ^ ((((s.erase p).erase q).filter (· < r)).card +
          (((s.erase p).erase q).filter (· < t)).card + 1)) =
        (if p < q then (1 : R) else -1) * (if r < t then (1 : R) else -1) *
        (-1 : R) ^ ((s.filter (· < p)).card + (s.filter (· < q)).card + 1 +
          ((((s.erase p).erase q).filter (· < r)).card +
           (((s.erase p).erase q).filter (· < t)).card + 1)) := by
      rw [pow_add]; ring
    rw [hre]; congr 1
    apply sgnPair_pow_mod2
    omega
  have hstep1 := hstep ha hc hb hd hac hab had hbc.symm hcd hbd
  have hstep2 := hstep ha hd hb hc had hab hac hbd.symm hcd.symm hbc
  rw [hstep1, show -sgnPair (R := R) s a d * sgnPair (R := R) ((s.erase a).erase d) b c =
      -(sgnPair (R := R) s a d * sgnPair (R := R) ((s.erase a).erase d) b c) by ring, hstep2]
  have hfac : ∀ (P : Prop) [Decidable P], (-1 : R) ^ (if P then 1 else 0) = if P then -1 else 1 :=
    fun P _ => by split_ifs <;> simp
  simp only [pow_add, hfac]
  have hcomm_card :
      (s.filter (· < a)).card + (s.filter (· < d)).card +
        (s.filter (· < b)).card + (s.filter (· < c)).card =
      (s.filter (· < a)).card + (s.filter (· < c)).card +
        (s.filter (· < b)).card + (s.filter (· < d)).card := by ring
  rw [show (-1 : R) ^ (s.filter (· < a)).card * (-1 : R) ^ (s.filter (· < d)).card *
        (-1 : R) ^ (s.filter (· < b)).card * (-1 : R) ^ (s.filter (· < c)).card =
        (-1 : R) ^ (s.filter (· < a)).card * (-1 : R) ^ (s.filter (· < c)).card *
        (-1 : R) ^ (s.filter (· < b)).card * (-1 : R) ^ (s.filter (· < d)).card by ring]
  have hcb : (if c < b then (-1 : R) else 1) = -(if b < c then (-1 : R) else 1) := by
    rcases lt_or_gt_of_ne hbc with h | h <;> simp [h, not_lt.mpr h.le]
  have hdc : (if d < c then (-1 : R) else 1) = -(if c < d then (-1 : R) else 1) := by
    rcases lt_or_gt_of_ne hcd with h | h <;> simp [h, not_lt.mpr h.le]
  have hdb : (if d < b then (-1 : R) else 1) = -(if b < d then (-1 : R) else 1) := by
    rcases lt_or_gt_of_ne hbd with h | h <;> simp [h, not_lt.mpr h.le]
  rw [hcb, hdc, hdb]
  by_cases h1' : a < c <;> by_cases h2' : a < d <;> by_cases h3' : b < c <;>
    by_cases h4' : b < d <;> by_cases h5' : c < d <;>
    simp only [h1', h2', h3', h4', h5', ↓reduceIte] <;> ring

private def pfOn (M : ℕ → ℕ → R) (s : Finset ℕ) : R :=
  if h : s.card = 0 then 1
  else if h2 : s.card % 2 = 1 then 0
  else
    let a := s.min' (card_pos.mp (by omega))
    let t := s.erase a
    ∑ b ∈ t.attach, sgnPair (R := R) s a b.val * M a b.val * pfOn M (t.erase b.val)
termination_by s.card
decreasing_by
  have hb : b.val ∈ s.erase (s.min' (card_pos.mp (by omega))) := b.property
  have h1 : (s.erase (s.min' (card_pos.mp (by omega)))).card = s.card - 1 :=
    card_erase_of_mem (min'_mem _ _)
  have h2' : ((s.erase (s.min' (card_pos.mp (by omega)))).erase b.val).card =
      (s.erase (s.min' (card_pos.mp (by omega)))).card - 1 :=
    card_erase_of_mem hb
  omega

private lemma pfOn_empty (M : ℕ → ℕ → R) : pfOn M ∅ = 1 := by
  unfold pfOn; simp

private lemma pfOn_of_odd (M : ℕ → ℕ → R) {s : Finset ℕ} (h : s.card % 2 = 1) : pfOn M s = 0 := by
  unfold pfOn; have hne : s.card ≠ 0 := by omega
  simp [hne, h]

private lemma pfOn_pair (M : ℕ → ℕ → R) {a b : ℕ} (hab : a < b) :
    pfOn M {a, b} = M a b := by
  have hne : a ≠ b := hab.ne
  have hcard : ({a, b} : Finset ℕ).card = 2 := card_pair hne
  have hmin : ({a, b} : Finset ℕ).min' (by simp) = a := by
    apply le_antisymm (min'_le _ _ (by simp))
    refine le_min' _ _ _ fun x hx => ?_
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact le_rfl
    · exact hab.le
  rw [pfOn]
  simp only [hcard, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) % 2 ≠ 1 by omega, ↓reduceDIte, hmin]
  have her : ({a, b} : Finset ℕ).erase a = {b} := by
    rw [erase_insert (by simp [hne])]
  have hsgn : sgnPair (R := R) {a, b} a b = 1 := by
    unfold sgnPair; rw [if_pos hab]
    have : ({a, b} : Finset ℕ).filter (fun x => a < x ∧ x < b) = ∅ := by
      ext x; simp only [mem_filter, mem_insert, mem_singleton, notMem_empty, iff_false]
      rintro ⟨rfl | rfl, h1, h2⟩ <;> omega
    rw [this, card_empty, pow_zero]
  have hsum_eq :
      ∑ x ∈ ({a, b} : Finset ℕ).erase (({a, b} : Finset ℕ).min' (by simp)),
        sgnPair (R := R) {a, b} a x * M a x * pfOn M ((({a, b} : Finset ℕ).erase a).erase x) = M a b := by
    rw [hmin, her, sum_singleton, erase_singleton, pfOn_empty, hsgn, one_mul, mul_one]
  rw [← hsum_eq]
  exact sum_attach _ (fun x =>
    sgnPair (R := R) {a, b} a x * M a x * pfOn M ((({a, b} : Finset ℕ).erase a).erase x))

private lemma pfOn_expand_min (M : ℕ → ℕ → R) {s : Finset ℕ}
    (hs : s.card ≠ 0) (heven : s.card % 2 = 0) :
    let m := s.min' (card_pos.mp (Nat.pos_of_ne_zero hs))
    pfOn M s = ∑ b ∈ s.erase m, sgnPair (R := R) s m b * M m b * pfOn M ((s.erase m).erase b) := by
  intro m
  conv_lhs => rw [pfOn]
  simp only [hs, show s.card % 2 ≠ 1 by omega, ↓reduceDIte]
  exact sum_attach (s.erase m) (fun b => sgnPair (R := R) s m b * M m b * pfOn M ((s.erase m).erase b))

private lemma pfOn_expand_any (M : ℕ → ℕ → R)
    (hskew : ∀ x y, M x y = -M y x) :
    ∀ n : ℕ, ∀ s : Finset ℕ, s.card = n → s.card % 2 = 0 → ∀ a ∈ s,
      pfOn M s = ∑ c ∈ s.erase a, sgnPair (R := R) s a c * M a c * pfOn M ((s.erase a).erase c) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hcard heven a ha
    have hne : s.card ≠ 0 := by
      intro h0; rw [h0] at hcard
      have := card_pos.mpr ⟨a, ha⟩; omega
    set m := s.min' (card_pos.mp (Nat.pos_of_ne_zero hne)) with hm_def
    have hm : m ∈ s := min'_mem _ _
    by_cases ham : a = m
    · rw [ham]; exact pfOn_expand_min M hne heven
    have hma : m < a := lt_of_le_of_ne (min'_le s a ha) (Ne.symm ham)
    rw [pfOn_expand_min M hne heven]
    -- Split b = a out of s.erase m
    have ha_in_em : a ∈ s.erase m := mem_erase.mpr ⟨ham, ha⟩
    rw [← sum_erase_add _ _ ha_in_em]
    -- Expand each pfOn M ((s.erase m).erase b) along row a using IH!
    have hexp : ∀ b ∈ (s.erase m).erase a,
        pfOn M ((s.erase m).erase b) =
          ∑ c ∈ ((s.erase m).erase b).erase a,
            sgnPair (R := R) ((s.erase m).erase b) a c * M a c *
              pfOn M ((((s.erase m).erase b).erase a).erase c) := by
      intro b hb
      have hba : b ≠ a := (mem_erase.mp hb).1
      have hbm : b ≠ m := (mem_erase.mp (mem_erase.mp hb).2).1
      have hbs : b ∈ s := (mem_erase.mp (mem_erase.mp hb).2).2
      have hc1 : ((s.erase m).erase b).card = s.card - 2 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hbm, hbs⟩), card_erase_of_mem hm]; omega
      exact ih (s.card - 2) (by omega) ((s.erase m).erase b) hc1 (by omega) a
        (mem_erase.mpr ⟨hba.symm, mem_erase.mpr ⟨ham, ha⟩⟩)
    rw [sum_congr rfl fun b hb => by rw [hexp b hb]]
    simp_rw [mul_sum]
    -- On RHS, split c = m out of s.erase a
    have hm_in_ea : m ∈ s.erase a := mem_erase.mpr ⟨Ne.symm ham, hm⟩
    symm
    rw [← sum_erase_add _ _ hm_in_ea]
    -- Match the (m, a) and (a, m) terms
    have hpair_term :
        sgnPair (R := R) s a m * M a m * pfOn M ((s.erase a).erase m) =
        sgnPair (R := R) s m a * M m a * pfOn M ((s.erase m).erase a) := by
      rw [sgnPair_comm s hma.ne, hskew a m, erase_right_comm]; ring
    rw [hpair_term]
    congr 1
    -- Match the remaining double sums by swapping (b, c)
    let U := (s.erase m).erase a
    have hU : (s.erase a).erase m = U := erase_right_comm
    rw [hU]
    -- Expand pfOn M ((s.erase a).erase c) along row m on LHS
    have hexp_rhs : ∀ c ∈ U,
        pfOn M ((s.erase a).erase c) =
          ∑ b ∈ U.erase c,
            sgnPair (R := R) ((s.erase a).erase c) m b * M m b *
              pfOn M ((((s.erase a).erase c).erase m).erase b) := by
      intro c hc
      have hca : c ≠ a := (mem_erase.mp hc).1
      have hcm : c ≠ m := (mem_erase.mp (mem_erase.mp hc).2).1
      have hcs : c ∈ s := (mem_erase.mp (mem_erase.mp hc).2).2
      have hmin_ec : ((s.erase a).erase c).min' (by
          exact ⟨m, mem_erase.mpr ⟨hcm.symm, mem_erase.mpr ⟨Ne.symm ham, hm⟩⟩⟩) = m := by
        apply le_antisymm (min'_le _ _ (mem_erase.mpr ⟨hcm.symm, mem_erase.mpr ⟨Ne.symm ham, hm⟩⟩))
        exact le_min' _ _ _ fun x hx =>
          min'_le s x (mem_of_mem_erase (mem_of_mem_erase hx))
      have hc1 : ((s.erase a).erase c).card ≠ 0 := by
        intro h0
        have := card_pos.mpr ⟨m, mem_erase.mpr ⟨hcm.symm, mem_erase.mpr ⟨Ne.symm ham, hm⟩⟩⟩
        omega
      have hc2 : ((s.erase a).erase c).card % 2 = 0 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hca, hcs⟩), card_erase_of_mem ha]; omega
      have hmin := pfOn_expand_min M hc1 hc2
      dsimp only at hmin
      rw [hmin_ec] at hmin
      rw [hmin]
      have : ((s.erase a).erase c).erase m = U.erase c := by
        ext x; simp only [U, mem_erase]; tauto
      rw [this]
    rw [sum_congr rfl fun c hc => by rw [hexp_rhs c hc]]
    simp_rw [mul_sum]
    have hidx : ∀ b ∈ U, ((s.erase m).erase b).erase a = U.erase b := fun b _ => by
      ext x; simp only [U, mem_erase]; tauto
    have hidx2 : ∀ c ∈ U, ((s.erase a).erase c).erase m = U.erase c := fun c _ => by
      ext x; simp only [U, mem_erase]; tauto
    have hcomm_sum :
        ∑ c ∈ U, ∑ b ∈ U.erase c,
          sgnPair (R := R) s a c * M a c *
            (sgnPair (R := R) ((s.erase a).erase c) m b * M m b *
              pfOn M ((((s.erase a).erase c).erase m).erase b)) =
        ∑ b ∈ U, ∑ c ∈ U.erase b,
          sgnPair (R := R) s m b * M m b *
            (sgnPair (R := R) ((s.erase m).erase b) a c * M a c *
              pfOn M ((((s.erase m).erase b).erase a).erase c)) := by
      have h1 : ∀ c ∈ U, ∀ b ∈ U.erase c,
          sgnPair (R := R) s a c * M a c *
            (sgnPair (R := R) ((s.erase a).erase c) m b * M m b *
              pfOn M ((((s.erase a).erase c).erase m).erase b)) =
          sgnPair (R := R) s m b * M m b *
            (sgnPair (R := R) ((s.erase m).erase b) a c * M a c *
              pfOn M ((((s.erase m).erase b).erase a).erase c)) := by
        intro c hc b hb
        have hbc : b ≠ c := (mem_erase.mp hb).1
        have hbU : b ∈ U := (mem_erase.mp hb).2
        have hca : c ≠ a := (mem_erase.mp hc).1
        have hcm : c ≠ m := (mem_erase.mp (mem_erase.mp hc).2).1
        have hcs : c ∈ s := (mem_erase.mp (mem_erase.mp hc).2).2
        have hba : b ≠ a := (mem_erase.mp hbU).1
        have hbm : b ≠ m := (mem_erase.mp (mem_erase.mp hbU).2).1
        have hbs : b ∈ s := (mem_erase.mp (mem_erase.mp hbU).2).2
        have hsgn := sgnPair_comm_four (R := R) s hm hbs ha hcs
          hbm.symm hma.ne hcm.symm hba hbc hca.symm
        have hset : (((s.erase a).erase c).erase m).erase b =
            (((s.erase m).erase b).erase a).erase c := by
          ext x; simp only [mem_erase]; tauto
        rw [hset]
        calc sgnPair (R := R) s a c * M a c *
              (sgnPair (R := R) ((s.erase a).erase c) m b * M m b *
                pfOn M ((((s.erase m).erase b).erase a).erase c))
            = (sgnPair (R := R) s a c * sgnPair (R := R) ((s.erase a).erase c) m b) *
                (M m b * M a c * pfOn M ((((s.erase m).erase b).erase a).erase c)) := by ring
          _ = (sgnPair (R := R) s m b * sgnPair (R := R) ((s.erase m).erase b) a c) *
                (M m b * M a c * pfOn M ((((s.erase m).erase b).erase a).erase c)) := by rw [← hsgn]
          _ = _ := by ring
      rw [sum_congr rfl fun c hc => sum_congr rfl fun b hb => h1 c hc b hb]
      -- Swap the double sum over distinct pairs (c, b) in U
      have hfeq : ∀ x : ℕ, U.erase x = U.filter (· ≠ x) := fun x => by
        ext y; simp [mem_erase, mem_filter, and_comm]
      simp_rw [hfeq, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
      by_cases h : c = b
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [hcomm_sum]
    refine sum_congr rfl fun b hb => ?_
    rw [hidx b hb]

private lemma pfOn_eq_zero_of_dup (M : ℕ → ℕ → R)
    (hdiag : ∀ x, M x x = 0) (hskew : ∀ x y, M x y = -M y x)
    {s : Finset ℕ} {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    (heq : ∀ x ∈ s, M a x = M b x) : pfOn M s = 0 := by
  by_cases hodd : s.card % 2 = 1
  · exact pfOn_of_odd M hodd
  have heven : s.card % 2 = 0 := by omega
  have hMab : M a b = 0 := by rw [heq b hb, hdiag b]
  rw [pfOn_expand_any M hskew s.card s rfl heven a ha]
  have hb_in : b ∈ s.erase a := mem_erase.mpr ⟨hab.symm, hb⟩
  rw [← sum_erase_add _ _ hb_in, hMab, mul_zero, zero_mul, add_zero]
  let U := (s.erase a).erase b
  have hexp : ∀ c ∈ U, pfOn M ((s.erase a).erase c) =
      ∑ d ∈ U.erase c, sgnPair (R := R) ((s.erase a).erase c) b d * M b d *
        pfOn M (((s.erase a).erase c).erase b |>.erase d) := by
    intro c hc
    have hcb : c ≠ b := (mem_erase.mp hc).1
    have hca : c ≠ a := (mem_erase.mp (mem_erase.mp hc).2).1
    have hcs : c ∈ s := (mem_erase.mp (mem_erase.mp hc).2).2
    have hcard_ec : ((s.erase a).erase c).card % 2 = 0 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hca, hcs⟩), card_erase_of_mem ha]
      have hge : 2 ≤ s.card := by
        have := card_le_card (insert_subset ha (singleton_subset_iff.mpr hb)); rwa [card_pair hab] at this
      omega
    have h := pfOn_expand_any M hskew ((s.erase a).erase c).card ((s.erase a).erase c) rfl hcard_ec b
      (mem_erase.mpr ⟨hcb.symm, mem_erase.mpr ⟨hab.symm, hb⟩⟩)
    rw [h]
    have : ((s.erase a).erase c).erase b = U.erase c := by ext x; simp only [U, mem_erase]; tauto
    rw [this]
  rw [sum_congr rfl fun c hc => by rw [hexp c hc]]
  simp_rw [mul_sum]
  -- Antisymmetrize the double sum over distinct pairs (c, d) in U
  let F : ℕ → ℕ → R := fun c d =>
    sgnPair (R := R) s a c * M a c *
      (sgnPair (R := R) ((s.erase a).erase c) b d * M b d *
        pfOn M ((((s.erase a).erase c).erase b).erase d))
  change ∑ c ∈ U, ∑ d ∈ U.erase c, F c d = 0
  have hanti : ∀ c ∈ U, ∀ d ∈ U.erase c, F c d = -F d c := by
    intro c hc d hd
    have hdc : d ≠ c := (mem_erase.mp hd).1
    have hdU : d ∈ U := (mem_erase.mp hd).2
    have hcb : c ≠ b := (mem_erase.mp hc).1
    have hca : c ≠ a := (mem_erase.mp (mem_erase.mp hc).2).1
    have hcs : c ∈ s := (mem_erase.mp (mem_erase.mp hc).2).2
    have hdb : d ≠ b := (mem_erase.mp hdU).1
    have hda : d ≠ a := (mem_erase.mp (mem_erase.mp hdU).2).1
    have hds : d ∈ s := (mem_erase.mp (mem_erase.mp hdU).2).2
    have hsgn := sgnPair_swap_ac_bd (R := R) s ha hb hcs hds
      hab hca.symm hda.symm hcb.symm hdb.symm hdc.symm
    have hset : (((s.erase a).erase c).erase b).erase d =
        (((s.erase a).erase d).erase b).erase c := by
      ext x; simp only [mem_erase]; tauto
    have hmc : M b c = M a c := (heq c hcs).symm
    have hmd : M b d = M a d := (heq d hds).symm
    dsimp only [F]
    rw [hset, hmc, hmd]
    calc sgnPair (R := R) s a c * M a c *
          (sgnPair (R := R) ((s.erase a).erase c) b d * M a d *
            pfOn M ((((s.erase a).erase d).erase b).erase c))
        = (sgnPair (R := R) s a c * sgnPair (R := R) ((s.erase a).erase c) b d) *
            (M a c * M a d * pfOn M ((((s.erase a).erase d).erase b).erase c)) := by ring
      _ = (-sgnPair (R := R) s a d * sgnPair (R := R) ((s.erase a).erase d) b c) *
            (M a c * M a d * pfOn M ((((s.erase a).erase d).erase b).erase c)) := by rw [hsgn]
      _ = _ := by ring
  -- Split pairs by c < d vs d < c: pair cancellation! (works over ANY CommRing, even char 2!)
  have hsplit : ∀ c ∈ U, ∑ d ∈ U.erase c, F c d =
      (∑ d ∈ U.filter (c < ·), F c d) + (∑ d ∈ U.filter (· < c), F c d) := by
    intro c _
    have hpart : U.erase c = U.filter (c < ·) ∪ U.filter (· < c) := by
      ext d; simp only [mem_erase, mem_union, mem_filter]
      constructor
      · intro ⟨hdc, hd⟩; rcases lt_or_gt_of_ne hdc with h | h
        · exact Or.inr ⟨hd, h⟩
        · exact Or.inl ⟨hd, h⟩
      · rintro (⟨hd, h⟩ | ⟨hd, h⟩) <;> exact ⟨by omega, hd⟩
    have hdisj : Disjoint (U.filter (c < ·)) (U.filter (· < c)) := by
      rw [disjoint_left]; intro d h1 h2; simp only [mem_filter] at h1 h2; omega
    rw [hpart, sum_union hdisj]
  rw [sum_congr rfl hsplit, sum_add_distrib]
  have hswap : (∑ c ∈ U, ∑ d ∈ U.filter (· < c), F c d) =
      -(∑ c ∈ U, ∑ d ∈ U.filter (c < ·), F c d) := by
    simp_rw [sum_filter]
    rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun d hd => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun c hc => ?_
    by_cases h : d < c
    · simp only [h, ↓reduceIte]
      exact hanti c hc d (mem_erase.mpr ⟨h.ne, hd⟩)
    · simp [h]
  rw [hswap, add_neg_cancel]

private def bordAt (t : ℕ) (M : ℕ → ℕ → R) (r : ℕ → R) (x y : ℕ) : R :=
  if x = t then (if y = t then 0 else -r y)
  else (if y = t then r x else M x y)

private lemma bordAt_diag (t : ℕ) (M : ℕ → ℕ → R) (r : ℕ → R)
    (hdiag : ∀ x, M x x = 0) (x : ℕ) : bordAt t M r x x = 0 := by
  unfold bordAt; split_ifs <;> simp [hdiag]

private lemma bordAt_skew (t : ℕ) (M : ℕ → ℕ → R) (r : ℕ → R)
    (hskew : ∀ x y, M x y = -M y x) (x y : ℕ) : bordAt t M r x y = -bordAt t M r y x := by
  unfold bordAt
  by_cases hx : x = t <;> by_cases hy : y = t <;> simp [hx, hy, hskew x y]

private lemma pfOn_bordAt_congr (t : ℕ) (M : ℕ → ℕ → R) (r : ℕ → R) {s : Finset ℕ}
    (ht : t ∉ s) (t' : ℕ) (ht' : t' ∉ s)
    (hpos : ∀ x ∈ s, x < t) (hpos' : ∀ x ∈ s, x < t') :
    pfOn (bordAt t M r) (insert t s) = pfOn (bordAt t' M r) (insert t' s) := by
  suffices h : ∀ n : ℕ, ∀ s : Finset ℕ, s.card = n →
      t ∉ s → t' ∉ s → (∀ x ∈ s, x < t) → (∀ x ∈ s, x < t') →
      pfOn (bordAt t M r) (insert t s) = pfOn (bordAt t' M r) (insert t' s) from
    h s.card s rfl ht ht' hpos hpos'
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hcard ht ht' hpos hpos'
    by_cases heven : s.card % 2 = 0
    · rw [pfOn_of_odd _ (by rw [card_insert_of_notMem ht]; omega),
          pfOn_of_odd _ (by rw [card_insert_of_notMem ht']; omega)]
    have hodd : s.card % 2 = 1 := by omega
    have hne : s.Nonempty := card_pos.mp (by omega)
    set m := s.min' hne
    have hm : m ∈ s := min'_mem _ _
    have hmin_t : (insert t s).min' (by simp) = m := by
      apply le_antisymm (min'_le _ _ (mem_insert_of_mem hm))
      refine le_min' _ _ _ fun x hx => ?_
      rcases mem_insert.mp hx with rfl | hxs
      · exact (hpos m hm).le
      · exact min'_le s x hxs
    have hmin_t' : (insert t' s).min' (by simp) = m := by
      apply le_antisymm (min'_le _ _ (mem_insert_of_mem hm))
      refine le_min' _ _ _ fun x hx => ?_
      rcases mem_insert.mp hx with rfl | hxs
      · exact (hpos' m hm).le
      · exact min'_le s x hxs
    have hc1 : (insert t s).card ≠ 0 := by simp
    have hc2 : (insert t s).card % 2 = 0 := by rw [card_insert_of_notMem ht]; omega
    have hc1' : (insert t' s).card ≠ 0 := by simp
    have hc2' : (insert t' s).card % 2 = 0 := by rw [card_insert_of_notMem ht']; omega
    have e1 := pfOn_expand_min (bordAt t M r) hc1 hc2
    have e2 := pfOn_expand_min (bordAt t' M r) hc1' hc2'
    dsimp only at e1 e2
    rw [hmin_t] at e1; rw [hmin_t'] at e2
    rw [e1, e2]
    have hmt : m ≠ t := (hpos m hm).ne
    have hmt' : m ≠ t' := (hpos' m hm).ne
    have her1 : (insert t s).erase m = insert t (s.erase m) := erase_insert_of_ne hmt.symm
    have her2 : (insert t' s).erase m = insert t' (s.erase m) := erase_insert_of_ne hmt'.symm
    rw [her1, her2]
    rw [sum_insert (fun h => ht (mem_of_mem_erase h)), sum_insert (fun h => ht' (mem_of_mem_erase h))]
    have hsgn_t : sgnPair (R := R) (insert t s) m t = (-1 : R) ^ (s.card - 1) := by
      unfold sgnPair; rw [if_pos (hpos m hm)]
      congr 1
      have : (insert t s).filter (fun x => m < x ∧ x < t) = s.erase m := by
        ext x; simp only [mem_filter, mem_insert, mem_erase]
        constructor
        · rintro ⟨rfl | hxs, h1, h2⟩
          · omega
          · exact ⟨h1.ne', hxs⟩
        · intro ⟨hxm, hxs⟩
          exact ⟨Or.inr hxs, lt_of_le_of_ne (min'_le s x hxs) hxm.symm, hpos x hxs⟩
      rw [this, card_erase_of_mem hm]
    have hsgn_t' : sgnPair (R := R) (insert t' s) m t' = (-1 : R) ^ (s.card - 1) := by
      unfold sgnPair; rw [if_pos (hpos' m hm)]
      congr 1
      have : (insert t' s).filter (fun x => m < x ∧ x < t') = s.erase m := by
        ext x; simp only [mem_filter, mem_insert, mem_erase]
        constructor
        · rintro ⟨rfl | hxs, h1, h2⟩
          · omega
          · exact ⟨h1.ne', hxs⟩
        · intro ⟨hxm, hxs⟩
          exact ⟨Or.inr hxs, lt_of_le_of_ne (min'_le s x hxs) hxm.symm, hpos' x hxs⟩
      rw [this, card_erase_of_mem hm]
    have hhead :
        sgnPair (R := R) (insert t s) m t * bordAt t M r m t *
          pfOn (bordAt t M r) ((insert t (s.erase m)).erase t) =
        sgnPair (R := R) (insert t' s) m t' * bordAt t' M r m t' *
          pfOn (bordAt t' M r) ((insert t' (s.erase m)).erase t') := by
      rw [hsgn_t, hsgn_t', erase_insert (fun h => ht (mem_of_mem_erase h)),
          erase_insert (fun h => ht' (mem_of_mem_erase h))]
      simp only [bordAt, hmt, hmt', ↓reduceIte]
      have hpf_eq : ∀ u : Finset ℕ, t ∉ u → t' ∉ u →
          pfOn (bordAt t M r) u = pfOn (bordAt t' M r) u := by
        intro u htu ht'u
        have hgen : ∀ k : ℕ, ∀ u : Finset ℕ, u.card = k → t ∉ u → t' ∉ u →
            pfOn (bordAt t M r) u = pfOn (bordAt t' M r) u := by
          intro k; induction k using Nat.strong_induction_on with
          | _ k ihk =>
            intro u huk htu ht'u
            by_cases h0 : u.card = 0
            · rw [card_eq_zero.mp h0, pfOn_empty, pfOn_empty]
            by_cases ho : u.card % 2 = 1
            · rw [pfOn_of_odd _ ho, pfOn_of_odd _ ho]
            rw [pfOn_expand_min _ h0 (by omega), pfOn_expand_min _ h0 (by omega)]
            refine sum_congr rfl fun b hb => ?_
            have h1 : bordAt t M r (u.min' (card_pos.mp (Nat.pos_of_ne_zero h0))) b =
                bordAt t' M r (u.min' (card_pos.mp (Nat.pos_of_ne_zero h0))) b := by
              have ha := min'_mem u (card_pos.mp (Nat.pos_of_ne_zero h0))
              have hbs := mem_of_mem_erase hb
              simp [bordAt, show u.min' _ ≠ t from fun e => htu (e ▸ ha),
                    show b ≠ t from fun e => htu (e ▸ hbs),
                    show u.min' _ ≠ t' from fun e => ht'u (e ▸ ha),
                    show b ≠ t' from fun e => ht'u (e ▸ hbs)]
            rw [h1]
            have hsub : ((u.erase (u.min' (card_pos.mp (Nat.pos_of_ne_zero h0)))).erase b).card < k := by
              rw [card_erase_of_mem hb, card_erase_of_mem (min'_mem _ _)]; omega
            rw [ihk _ hsub _ rfl (fun h => htu (mem_of_mem_erase (mem_of_mem_erase h)))
                  (fun h => ht'u (mem_of_mem_erase (mem_of_mem_erase h)))]
        exact hgen u.card u rfl htu ht'u
      rw [hpf_eq _ (fun h => ht (mem_of_mem_erase h)) (fun h => ht' (mem_of_mem_erase h))]
    rw [hhead]; congr 1
    refine sum_congr rfl fun b hb => ?_
    have hbm : b ≠ m := (mem_erase.mp hb).1
    have hbs : b ∈ s := (mem_erase.mp hb).2
    have hbt : b ≠ t := (hpos b hbs).ne
    have hbt' : b ≠ t' := (hpos' b hbs).ne
    have hmb : m < b := lt_of_le_of_ne (min'_le s b hbs) hbm.symm
    have hsgn_eq : sgnPair (R := R) (insert t s) m b = sgnPair (R := R) (insert t' s) m b := by
      unfold sgnPair; rw [if_pos hmb, if_pos hmb]
      congr 1; congr 1; ext x; simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨rfl | hxs, h1, h2⟩
        · exact absurd (lt_trans h2 (hpos b hbs)) (lt_irrefl _)
        · exact ⟨Or.inr hxs, h1, h2⟩
      · rintro ⟨rfl | hxs, h1, h2⟩
        · exact absurd (lt_trans h2 (hpos' b hbs)) (lt_irrefl _)
        · exact ⟨Or.inr hxs, h1, h2⟩
    have hval : bordAt t M r m b = bordAt t' M r m b := by
      simp [bordAt, hmt, hbt, hmt', hbt']
    rw [hsgn_eq, hval, erase_insert_of_ne hbt.symm, erase_insert_of_ne hbt'.symm]
    congr 1
    have hcard_sub : ((s.erase m).erase b).card = s.card - 2 := by
      rw [card_erase_of_mem hb, card_erase_of_mem hm]; omega
    exact ih _ (by omega) ((s.erase m).erase b) rfl
      (fun h => ht (mem_of_mem_erase (mem_of_mem_erase h)))
      (fun h => ht' (mem_of_mem_erase (mem_of_mem_erase h)))
      (fun x hx => hpos x (mem_of_mem_erase (mem_of_mem_erase hx)))
      (fun x hx => hpos' x (mem_of_mem_erase (mem_of_mem_erase hx)))

private lemma pfOn_bordAt_eq_M (t : ℕ) (M : ℕ → ℕ → R) (r : ℕ → R) {u : Finset ℕ} (ht : t ∉ u) :
    pfOn (bordAt t M r) u = pfOn M u := by
  suffices h : ∀ k : ℕ, ∀ u : Finset ℕ, u.card = k → t ∉ u → pfOn (bordAt t M r) u = pfOn M u from
    h u.card u rfl ht
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro u huk ht
    by_cases h0 : u.card = 0
    · rw [card_eq_zero.mp h0, pfOn_empty, pfOn_empty]
    by_cases ho : u.card % 2 = 1
    · rw [pfOn_of_odd _ ho, pfOn_of_odd _ ho]
    rw [pfOn_expand_min _ h0 (by omega), pfOn_expand_min _ h0 (by omega)]
    refine sum_congr rfl fun b hb => ?_
    have ha := min'_mem u (card_pos.mp (Nat.pos_of_ne_zero h0))
    have hbs := mem_of_mem_erase hb
    have hm : bordAt t M r (u.min' (card_pos.mp (Nat.pos_of_ne_zero h0))) b =
        M (u.min' (card_pos.mp (Nat.pos_of_ne_zero h0))) b := by
      simp [bordAt, show u.min' _ ≠ t from fun e => ht (e ▸ ha),
            show b ≠ t from fun e => ht (e ▸ hbs)]
    have hsub : ((u.erase (u.min' (card_pos.mp (Nat.pos_of_ne_zero h0)))).erase b).card < k := by
      rw [card_erase_of_mem hb, card_erase_of_mem ha]; omega
    rw [hm, ih _ hsub _ rfl (fun h => ht (mem_of_mem_erase (mem_of_mem_erase h)))]

private def wedgeFn (M : ℕ → ℕ → R) (r v : ℕ → R) (x y : ℕ) : R :=
  M x y + r x * v y - r y * v x

private lemma sgnPair_bordAt_end (s : Finset ℕ) (t a : ℕ) (ha : a ∈ s) (hpos : ∀ x ∈ s, x < t) :
    sgnPair (R := R) (insert t s) a t = (-1 : R) ^ ((s.filter (a < ·)).card) := by
  unfold sgnPair; rw [if_pos (hpos a ha)]
  congr 1; congr 1; ext x; simp only [mem_filter, mem_insert]
  constructor
  · rintro ⟨rfl | hxs, h1, h2⟩
    · omega
    · exact ⟨hxs, h1⟩
  · intro ⟨hxs, h1⟩; exact ⟨Or.inr hxs, h1, hpos x hxs⟩

private lemma pfOn_add_wedge (M : ℕ → ℕ → R)
    (hdiag : ∀ x, M x x = 0) (hskew : ∀ x y, M x y = -M y x)
    (r v : ℕ → R) :
    ∀ n : ℕ, ∀ s : Finset ℕ, s.card = n → s.card % 2 = 0 →
      ∀ t : ℕ, (∀ x ∈ s, x < t) →
        pfOn (wedgeFn M r v) s - pfOn M s =
          ∑ i ∈ s, (-1 : R) ^ ((s.filter (i < ·)).card) * v i *
            pfOn (bordAt t M r) (insert t (s.erase i)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hcard heven t hpos
    by_cases h0 : s.card = 0
    · rw [card_eq_zero.mp h0, pfOn_empty, pfOn_empty, sub_self, sum_empty]
    have ht : t ∉ s := fun h => lt_irrefl t (hpos t h)
    have hne : s.Nonempty := card_pos.mp (Nat.pos_of_ne_zero h0)
    set m := s.min' hne
    have hm : m ∈ s := min'_mem _ _
    set u := s.erase m
    have hu_pos : ∀ x ∈ u, x < t := fun x hx => hpos x (mem_of_mem_erase hx)
    have hu_t : t ∉ u := fun h => ht (mem_of_mem_erase h)
    have hcard_u : u.card = s.card - 1 := card_erase_of_mem hm
    have hW_exp := pfOn_expand_min (wedgeFn M r v) h0 heven
    have hM_exp := pfOn_expand_min M h0 heven
    dsimp only at hW_exp hM_exp
    rw [hW_exp, hM_exp]
    -- Apply IH to each pfOn (wedgeFn M r v) (u.erase b)
    have hsub_ih : ∀ b ∈ u,
        pfOn (wedgeFn M r v) (u.erase b) =
          pfOn M (u.erase b) +
            ∑ i ∈ u.erase b, (-1 : R) ^ (((u.erase b).filter (i < ·)).card) * v i *
              pfOn (bordAt t M r) (insert t ((u.erase b).erase i)) := by
      intro b hb
      have hc : (u.erase b).card = s.card - 2 := by rw [card_erase_of_mem hb, hcard_u]; omega
      have h := ih (s.card - 2) (by omega) (u.erase b) hc (by omega) t
        (fun x hx => hu_pos x (mem_of_mem_erase hx))
      linear_combination h
    -- Also expand the i = m term on RHS along row t!
    have hm_rhs : (-1 : R) ^ ((s.filter (m < ·)).card) * v m *
        pfOn (bordAt t M r) (insert t u) =
        ∑ b ∈ u, sgnPair (R := R) s m b * (-r b * v m) * pfOn M (u.erase b) := by
      have ht_in : t ∈ insert t u := mem_insert_self t u
      have hcard_tu : (insert t u).card % 2 = 0 := by
        rw [card_insert_of_notMem hu_t, hcard_u]; omega
      rw [pfOn_expand_any (bordAt t M r) (bordAt_skew t M r hskew) _ _ rfl hcard_tu t ht_in]
      rw [erase_insert hu_t, mul_sum]
      refine sum_congr rfl fun b hb => ?_
      have hbt : b ≠ t := (hu_pos b hb).ne
      have hmb : m < b := lt_of_le_of_ne (min'_le s b (mem_of_mem_erase hb)) (mem_erase.mp hb).1.symm
      rw [pfOn_bordAt_eq_M t M r (fun h => hu_t (mem_of_mem_erase h))]
      simp only [bordAt, ↓reduceIte, hbt]
      -- Check sign equality: (-1)^(s.filter (m < ·)).card * sgnPair (insert t u) t b = -sgnPair s m b
      have hcm : (s.filter (m < ·)).card = u.card := by
        congr 1; ext x; simp only [u, mem_filter, mem_erase]
        constructor
        · intro ⟨hxs, hmx⟩; exact ⟨hmx.ne', hxs⟩
        · intro ⟨hxm, hxs⟩; exact ⟨hxs, lt_of_le_of_ne (min'_le s x hxs) hxm.symm⟩
      have htb : sgnPair (R := R) (insert t u) t b =
          -(-1 : R) ^ ((u.filter (b < ·)).card) := by
        unfold sgnPair; rw [if_neg (not_lt.mpr (hu_pos b hb).le)]
        congr 2; congr 1; ext x; simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨rfl | hxu, h1, h2⟩
          · omega
          · exact ⟨hxu, h1⟩
        · intro ⟨hxu, h1⟩; exact ⟨Or.inr hxu, h1, hu_pos x hxu⟩
      have hmb_sgn : sgnPair (R := R) s m b = (-1 : R) ^ ((u.filter (· < b)).card) := by
        unfold sgnPair; rw [if_pos hmb]
        congr 1; congr 1; ext x; simp only [u, mem_filter, mem_erase]
        constructor
        · intro ⟨hxs, h1, h2⟩; exact ⟨⟨h1.ne', hxs⟩, h2⟩
        · intro ⟨⟨hxm, hxs⟩, h2⟩; exact ⟨hxs, lt_of_le_of_ne (min'_le s x hxs) hxm.symm, h2⟩
      have hpart_u : u.card = (u.filter (· < b)).card + (u.filter (b < ·)).card + 1 := by
        have h1 : u = insert b (u.filter (· < b) ∪ u.filter (b < ·)) := by
          ext x; simp only [mem_insert, mem_union, mem_filter]
          constructor
          · intro hxu; rcases lt_trichotomy x b with h | h | h
            · exact Or.inr (Or.inl ⟨hxu, h⟩)
            · exact Or.inl h
            · exact Or.inr (Or.inr ⟨hxu, h⟩)
          · rintro (rfl | ⟨hxu, _⟩ | ⟨hxu, _⟩) <;> assumption
        have hdisj : Disjoint (u.filter (· < b)) (u.filter (b < ·)) := by
          rw [disjoint_left]; intro x h1 h2; simp only [mem_filter] at h1 h2; omega
        have hnb : b ∉ u.filter (· < b) ∪ u.filter (b < ·) := by simp [mem_union, mem_filter]
        conv_lhs => rw [h1]
        rw [card_insert_of_notMem hnb, card_union_of_disjoint hdisj]
      rw [hcm, htb, hmb_sgn, hpart_u]
      have hpow : (-1 : R) ^ ((u.filter (· < b)).card + (u.filter (b < ·)).card + 1) *
          (-(-1 : R) ^ (u.filter (b < ·)).card) = (-1 : R) ^ (u.filter (· < b)).card := by
        rw [pow_add, pow_add, pow_one]
        have : (-1 : R) ^ (u.filter (b < ·)).card * (-1 : R) ^ (u.filter (b < ·)).card = 1 := by
          rw [← pow_add, ← two_mul, pow_mul, show (-1 : R) ^ 2 = 1 by ring, one_pow]
        linear_combination (-1 : R) ^ (u.filter (· < b)).card * this
      calc (-1 : R) ^ ((u.filter (· < b)).card + (u.filter (b < ·)).card + 1) * v m *
            (-(-1 : R) ^ (u.filter (b < ·)).card * -r b * pfOn M (u.erase b))
          = ((-1 : R) ^ ((u.filter (· < b)).card + (u.filter (b < ·)).card + 1) *
              (-(-1 : R) ^ (u.filter (b < ·)).card)) * (-r b * v m * pfOn M (u.erase b)) := by ring
        _ = (-1 : R) ^ (u.filter (· < b)).card * (-r b * v m) * pfOn M (u.erase b) := by
            rw [hpow]; ring
    -- Expand each i ∈ u term on RHS along row m!
    have hi_rhs : ∀ i ∈ u,
        (-1 : R) ^ ((s.filter (i < ·)).card) * v i * pfOn (bordAt t M r) (insert t (s.erase i)) =
        sgnPair (R := R) s m i * (r m * v i) * pfOn M (u.erase i) +
          ∑ b ∈ u.erase i, sgnPair (R := R) s m b * M m b *
            ((-1 : R) ^ (((u.erase b).filter (i < ·)).card) * v i *
              pfOn (bordAt t M r) (insert t ((u.erase b).erase i))) := by
      intro i hi
      have hiu : i ∈ u := hi
      have him : i ≠ m := (mem_erase.mp hi).1
      have his : i ∈ s := (mem_erase.mp hi).2
      have hmi : m < i := lt_of_le_of_ne (min'_le s i his) him.symm
      have hm_in_si : m ∈ insert t (s.erase i) := mem_insert_of_mem (mem_erase.mpr ⟨him.symm, hm⟩)
      have hcard_si : (insert t (s.erase i)).card % 2 = 0 := by
        rw [card_insert_of_notMem (fun h => ht (mem_of_mem_erase h)), card_erase_of_mem his]; omega
      have hmin_si : (insert t (s.erase i)).min' ⟨m, hm_in_si⟩ = m := by
        apply le_antisymm (min'_le _ _ hm_in_si)
        refine le_min' _ _ _ fun x hx => ?_
        rcases mem_insert.mp hx with rfl | hxs
        · exact (hpos m hm).le
        · exact min'_le s x (mem_of_mem_erase hxs)
      have hexp_i := pfOn_expand_min (bordAt t M r) (by simp) hcard_si
      dsimp only at hexp_i
      rw [hmin_si] at hexp_i
      rw [hexp_i]
      have her_si : (insert t (s.erase i)).erase m = insert t (u.erase i) := by
        ext x; simp only [u, mem_erase, mem_insert]
        constructor
        · rintro ⟨hxm, rfl | ⟨hxi, hxs⟩⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxi, hxm, hxs⟩
        · rintro (rfl | ⟨hxi, hxm, hxs⟩)
          · exact ⟨(hpos m hm).ne', Or.inl rfl⟩
          · exact ⟨hxm, Or.inr ⟨hxi, hxs⟩⟩
      rw [her_si, sum_insert (fun h => hu_t (mem_of_mem_erase h)), mul_add]
      have hs_fi : (s.filter (i < ·)).card = (u.filter (i < ·)).card := by
        congr 1; ext x; simp only [u, mem_filter, mem_erase]
        constructor
        · intro ⟨hxs, hix⟩; exact ⟨⟨(lt_trans hmi hix).ne', hxs⟩, hix⟩
        · intro ⟨⟨_, hxs⟩, hix⟩; exact ⟨hxs, hix⟩
      congr 1
      · -- b = t term
        rw [erase_insert (fun h => hu_t (mem_of_mem_erase h)),
            pfOn_bordAt_eq_M t M r (fun h => hu_t (mem_of_mem_erase h))]
        have hmt : m ≠ t := (hpos m hm).ne
        simp only [bordAt, hmt, ↓reduceIte]
        have hsg1 : sgnPair (R := R) (insert t (s.erase i)) m t = (-1 : R) ^ (s.card - 2) := by
          unfold sgnPair; rw [if_pos (hpos m hm)]
          congr 1
          have : (insert t (s.erase i)).filter (fun x => m < x ∧ x < t) = u.erase i := by
            ext x; simp only [u, mem_filter, mem_insert, mem_erase]
            constructor
            · rintro ⟨rfl | ⟨hxi, hxs⟩, h1, h2⟩
              · omega
              · exact ⟨hxi, h1.ne', hxs⟩
            · intro ⟨hxi, hxm, hxs⟩
              exact ⟨Or.inr ⟨hxi, hxs⟩, lt_of_le_of_ne (min'_le s x hxs) hxm.symm, hpos x hxs⟩
          rw [this, card_erase_of_mem hi, hcard_u]; omega
        have hsg2 : sgnPair (R := R) s m i = (-1 : R) ^ ((u.filter (· < i)).card) := by
          unfold sgnPair; rw [if_pos hmi]
          congr 1; congr 1; ext x; simp only [u, mem_filter, mem_erase]
          constructor
          · intro ⟨hxs, h1, h2⟩; exact ⟨⟨h1.ne', hxs⟩, h2⟩
          · intro ⟨⟨hxm, hxs⟩, h2⟩; exact ⟨hxs, lt_of_le_of_ne (min'_le s x hxs) hxm.symm, h2⟩
        have hsf : (s.filter (i < ·)).card = (u.filter (i < ·)).card := hs_fi
        have hpart : (u.filter (i < ·)).card + (u.filter (· < i)).card + 1 = u.card := by
          have h1 : u = insert i (u.filter (· < i) ∪ u.filter (i < ·)) := by
            ext x; simp only [mem_insert, mem_union, mem_filter]
            constructor
            · intro hxu; rcases lt_trichotomy x i with h | h | h
              · exact Or.inr (Or.inl ⟨hxu, h⟩)
              · exact Or.inl h
              · exact Or.inr (Or.inr ⟨hxu, h⟩)
            · rintro (rfl | ⟨hxu, _⟩ | ⟨hxu, _⟩) <;> assumption
          have hdisj : Disjoint (u.filter (· < i)) (u.filter (i < ·)) := by
            rw [disjoint_left]; intro x h1 h2; simp only [mem_filter] at h1 h2; omega
          have hni : i ∉ u.filter (· < i) ∪ u.filter (i < ·) := by simp [mem_union, mem_filter]
          conv_rhs => rw [h1]
          rw [card_insert_of_notMem hni, card_union_of_disjoint hdisj]; ring
        rw [hsg1, hsg2, hsf]
        have hpow_eq : (-1 : R) ^ (u.filter (i < ·)).card * (-1 : R) ^ (s.card - 2) =
            (-1 : R) ^ (u.filter (· < i)).card := by
          rw [← pow_add]; apply sgnPair_pow_mod2; omega
        calc (-1 : R) ^ (u.filter (i < ·)).card * v i *
              ((-1 : R) ^ (s.card - 2) * r m * pfOn M (u.erase i))
            = ((-1 : R) ^ (u.filter (i < ·)).card * (-1 : R) ^ (s.card - 2)) *
                (r m * v i * pfOn M (u.erase i)) := by ring
          _ = (-1 : R) ^ (u.filter (· < i)).card * (r m * v i) * pfOn M (u.erase i) := by
              rw [hpow_eq]; ring
      · -- b ∈ u.erase i terms
        rw [mul_sum]
        refine sum_congr rfl fun b hb => ?_
        have hbi : b ≠ i := (mem_erase.mp hb).1
        have hbu : b ∈ u := (mem_erase.mp hb).2
        have hbm : b ≠ m := (mem_erase.mp hbu).1
        have hbs : b ∈ s := (mem_erase.mp hbu).2
        have hbt : b ≠ t := (hpos b hbs).ne
        have hmt : m ≠ t := (hpos m hm).ne
        have hmb : m < b := lt_of_le_of_ne (min'_le s b hbs) hbm.symm
        have hval : bordAt t M r m b = M m b := by simp [bordAt, hmt, hbt]
        have hset : (insert t (u.erase i)).erase b = insert t ((u.erase b).erase i) := by
          ext x; simp only [mem_erase, mem_insert]
          constructor
          · rintro ⟨hxb, rfl | ⟨hxi, hxu⟩⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hxi, hxb, hxu⟩
          · rintro (rfl | ⟨hxi, hxb, hxu⟩)
            · exact ⟨hbt.symm, Or.inl rfl⟩
            · exact ⟨hxb, Or.inr ⟨hxi, hxu⟩⟩
        rw [hval, hset]
        have hsf : (s.filter (i < ·)).card = (u.filter (i < ·)).card := hs_fi
        have hsb1 : sgnPair (R := R) (insert t (s.erase i)) m b =
            (-1 : R) ^ ((u.filter (· < b)).card - (if i < b then 1 else 0)) := by
          unfold sgnPair; rw [if_pos hmb]
          congr 1
          have : (insert t (s.erase i)).filter (fun x => m < x ∧ x < b) =
              (u.filter (· < b)).erase i := by
            ext x; simp only [u, mem_filter, mem_insert, mem_erase]
            constructor
            · rintro ⟨rfl | ⟨hxi, hxs⟩, h1, h2⟩
              · exact absurd (lt_trans h2 (hpos b hbs)) (lt_irrefl _)
              · exact ⟨hxi, ⟨h1.ne', hxs⟩, h2⟩
            · intro ⟨hxi, ⟨hxm, hxs⟩, h2⟩
              exact ⟨Or.inr ⟨hxi, hxs⟩, lt_of_le_of_ne (min'_le s x hxs) hxm.symm, h2⟩
          rw [this]
          by_cases hib : i < b
          · rw [if_pos hib, card_erase_of_mem (mem_filter.mpr ⟨hi, hib⟩)]
          · have hni : i ∉ u.filter (· < b) := fun h => hib (mem_filter.mp h).2
            rw [if_neg hib, Nat.sub_zero, erase_eq_of_notMem hni]
        have hsb2 : sgnPair (R := R) s m b = (-1 : R) ^ ((u.filter (· < b)).card) := by
          unfold sgnPair; rw [if_pos hmb]
          congr 1; congr 1; ext x; simp only [u, mem_filter, mem_erase]
          constructor
          · intro ⟨hxs, h1, h2⟩; exact ⟨⟨h1.ne', hxs⟩, h2⟩
          · intro ⟨⟨hxm, hxs⟩, h2⟩; exact ⟨hxs, lt_of_le_of_ne (min'_le s x hxs) hxm.symm, h2⟩
        have hfi : ((u.erase b).filter (i < ·)).card =
            (u.filter (i < ·)).card - (if i < b then 1 else 0) := by
          by_cases hib : i < b
          · rw [if_pos hib]
            have : (u.erase b).filter (i < ·) = (u.filter (i < ·)).erase b := by
              ext x; simp [mem_filter, mem_erase, and_comm, and_left_comm]
            rw [this, card_erase_of_mem (mem_filter.mpr ⟨hbu, hib⟩)]
          · rw [if_neg hib, Nat.sub_zero]; congr 1; ext x; simp only [mem_filter, mem_erase]
            constructor
            · exact fun ⟨⟨_, hx⟩, hix⟩ => ⟨hx, hix⟩
            · exact fun ⟨hx, hix⟩ => ⟨⟨fun e => hib (e ▸ hix), hx⟩, hix⟩
        rw [hsf, hsb1, hsb2, hfi]
        have hpow_eq : (-1 : R) ^ (u.filter (i < ·)).card *
            (-1 : R) ^ ((u.filter (· < b)).card - if i < b then 1 else 0) =
            (-1 : R) ^ (u.filter (· < b)).card *
            (-1 : R) ^ ((u.filter (i < ·)).card - if i < b then 1 else 0) := by
          rw [← pow_add, ← pow_add]; apply sgnPair_pow_mod2
          by_cases hib : i < b
          · rw [if_pos hib]
            have h1 : 1 ≤ (u.filter (i < ·)).card := card_pos.mpr ⟨b, mem_filter.mpr ⟨hbu, hib⟩⟩
            have h2 : 1 ≤ (u.filter (· < b)).card := card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, hib⟩⟩
            omega
          · rw [if_neg hib]; omega
        calc (-1 : R) ^ (u.filter (i < ·)).card * v i *
              ((-1 : R) ^ ((u.filter (· < b)).card - if i < b then 1 else 0) * M m b *
                pfOn (bordAt t M r) (insert t ((u.erase b).erase i)))
            = ((-1 : R) ^ (u.filter (i < ·)).card *
                (-1 : R) ^ ((u.filter (· < b)).card - if i < b then 1 else 0)) *
                (v i * M m b * pfOn (bordAt t M r) (insert t ((u.erase b).erase i))) := by ring
          _ = ((-1 : R) ^ (u.filter (· < b)).card *
                (-1 : R) ^ ((u.filter (i < ·)).card - if i < b then 1 else 0)) *
                (v i * M m b * pfOn (bordAt t M r) (insert t ((u.erase b).erase i))) := by rw [hpow_eq]
          _ = _ := by ring
    -- Now assemble LHS: substitute hsub_ih and split!
    have hW_split :
        (∑ b ∈ u, sgnPair (R := R) s m b * wedgeFn M r v m b * pfOn (wedgeFn M r v) (u.erase b)) -
        (∑ b ∈ u, sgnPair (R := R) s m b * M m b * pfOn M (u.erase b)) =
        (∑ b ∈ u, sgnPair (R := R) s m b * (r m * v b) * pfOn M (u.erase b)) +
        (∑ b ∈ u, sgnPair (R := R) s m b * (-r b * v m) * pfOn M (u.erase b)) +
        (∑ b ∈ u, ∑ i ∈ u.erase b, sgnPair (R := R) s m b * M m b *
          ((-1 : R) ^ (((u.erase b).filter (i < ·)).card) * v i *
            pfOn (bordAt t M r) (insert t ((u.erase b).erase i)))) +
        (∑ b ∈ u, ∑ i ∈ u.erase b, sgnPair (R := R) s m b * (r m * v b) *
          ((-1 : R) ^ (((u.erase b).filter (i < ·)).card) * v i *
            pfOn (bordAt t M r) (insert t ((u.erase b).erase i)))) +
        (∑ b ∈ u, ∑ i ∈ u.erase b, sgnPair (R := R) s m b * (-r b * v m) *
          ((-1 : R) ^ (((u.erase b).filter (i < ·)).card) * v i *
            pfOn (bordAt t M r) (insert t ((u.erase b).erase i)))) := by
      have hterm : ∀ b ∈ u,
          sgnPair (R := R) s m b * wedgeFn M r v m b * pfOn (wedgeFn M r v) (u.erase b) -
          sgnPair (R := R) s m b * M m b * pfOn M (u.erase b) =
          sgnPair (R := R) s m b * (r m * v b) * pfOn M (u.erase b) +
          sgnPair (R := R) s m b * (-r b * v m) * pfOn M (u.erase b) +
          (∑ i ∈ u.erase b, sgnPair (R := R) s m b * M m b *
            ((-1 : R) ^ (((u.erase b).filter (i < ·)).card) * v i *
              pfOn (bordAt t M r) (insert t ((u.erase b).erase i)))) +
          (∑ i ∈ u.erase b, sgnPair (R := R) s m b * (r m * v b) *
            ((-1 : R) ^ (((u.erase b).filter (i < ·)).card) * v i *
              pfOn (bordAt t M r) (insert t ((u.erase b).erase i)))) +
          (∑ i ∈ u.erase b, sgnPair (R := R) s m b * (-r b * v m) *
            ((-1 : R) ^ (((u.erase b).filter (i < ·)).card) * v i *
              pfOn (bordAt t M r) (insert t ((u.erase b).erase i)))) := by
        intro b hb
        rw [hsub_ih b hb]
        simp only [wedgeFn, ← mul_sum]
        ring
      rw [← sum_sub_distrib, sum_congr rfl hterm]
      simp only [sum_add_distrib]
    rw [hW_split]
    -- Show the two quadratic double sums vanish identically!
    have hquad1 :
        ∑ b ∈ u, ∑ i ∈ u.erase b, sgnPair (R := R) s m b * (r m * v b) *
          ((-1 : R) ^ (((u.erase b).filter (i < ·)).card) * v i *
            pfOn (bordAt t M r) (insert t ((u.erase b).erase i))) = 0 := by
      let G : ℕ → ℕ → R := fun b i =>
        sgnPair (R := R) s m b * (r m * v b) *
          ((-1 : R) ^ (((u.erase b).filter (i < ·)).card) * v i *
            pfOn (bordAt t M r) (insert t ((u.erase b).erase i)))
      change ∑ b ∈ u, ∑ i ∈ u.erase b, G b i = 0
      have hanti : ∀ b ∈ u, ∀ i ∈ u.erase b, G b i = -G i b := by
        intro b hb i hi
        have hib : i ≠ b := (mem_erase.mp hi).1
        have hiu : i ∈ u := (mem_erase.mp hi).2
        have hbm : b ≠ m := (mem_erase.mp hb).1
        have hbu : b ∈ s := (mem_erase.mp hb).2
        have him : i ≠ m := (mem_erase.mp hiu).1
        have his : i ∈ s := (mem_erase.mp hiu).2
        have hmb : m < b := lt_of_le_of_ne (min'_le s b hbu) hbm.symm
        have hmi : m < i := lt_of_le_of_ne (min'_le s i his) him.symm
        have hset : (u.erase b).erase i = (u.erase i).erase b := erase_right_comm
        have hsb : sgnPair (R := R) s m b = (-1 : R) ^ ((u.filter (· < b)).card) := by
          unfold sgnPair; rw [if_pos hmb]; congr 1; congr 1; ext x; simp only [u, mem_filter, mem_erase]
          constructor
          · intro ⟨hx, h1, h2⟩; exact ⟨⟨h1.ne', hx⟩, h2⟩
          · intro ⟨⟨hx, hxs⟩, h2⟩; exact ⟨hxs, lt_of_le_of_ne (min'_le s x hxs) hx.symm, h2⟩
        have hsi : sgnPair (R := R) s m i = (-1 : R) ^ ((u.filter (· < i)).card) := by
          unfold sgnPair; rw [if_pos hmi]; congr 1; congr 1; ext x; simp only [u, mem_filter, mem_erase]
          constructor
          · intro ⟨hx, h1, h2⟩; exact ⟨⟨h1.ne', hx⟩, h2⟩
          · intro ⟨⟨hx, hxs⟩, h2⟩; exact ⟨hxs, lt_of_le_of_ne (min'_le s x hxs) hx.symm, h2⟩
        have hfb : ((u.erase b).filter (i < ·)).card = (u.filter (i < ·)).card - (if i < b then 1 else 0) := by
          by_cases h : i < b
          · rw [if_pos h]
            have : (u.erase b).filter (i < ·) = (u.filter (i < ·)).erase b := by
              ext x; simp [mem_filter, mem_erase, and_comm, and_left_comm]
            rw [this, card_erase_of_mem (mem_filter.mpr ⟨hb, h⟩)]
          · rw [if_neg h, Nat.sub_zero]; congr 1; ext x; simp only [mem_filter, mem_erase]
            exact ⟨fun ⟨⟨_, hx⟩, hix⟩ => ⟨hx, hix⟩, fun ⟨hx, hix⟩ => ⟨⟨fun e => h (e ▸ hix), hx⟩, hix⟩⟩
        have hfi : ((u.erase i).filter (b < ·)).card = (u.filter (b < ·)).card - (if b < i then 1 else 0) := by
          by_cases h : b < i
          · rw [if_pos h]
            have : (u.erase i).filter (b < ·) = (u.filter (b < ·)).erase i := by
              ext x; simp [mem_filter, mem_erase, and_comm, and_left_comm]
            rw [this, card_erase_of_mem (mem_filter.mpr ⟨hiu, h⟩)]
          · rw [if_neg h, Nat.sub_zero]; congr 1; ext x; simp only [mem_filter, mem_erase]
            exact ⟨fun ⟨⟨_, hx⟩, hbx⟩ => ⟨hx, hbx⟩, fun ⟨hx, hbx⟩ => ⟨⟨fun e => h (e ▸ hbx), hx⟩, hbx⟩⟩
        have hpart : ∀ x ∈ u, (u.filter (· < x)).card + (u.filter (x < ·)).card + 1 = u.card := by
          intro x hx
          have h1 : u = insert x (u.filter (· < x) ∪ u.filter (x < ·)) := by
            ext y; simp only [mem_insert, mem_union, mem_filter]
            constructor
            · intro hy; rcases lt_trichotomy y x with h | h | h
              · exact Or.inr (Or.inl ⟨hy, h⟩)
              · exact Or.inl h
              · exact Or.inr (Or.inr ⟨hy, h⟩)
            · rintro (rfl | ⟨hy, _⟩ | ⟨hy, _⟩) <;> assumption
          have hd : Disjoint (u.filter (· < x)) (u.filter (x < ·)) := by
            rw [disjoint_left]; intro y h1 h2; simp only [mem_filter] at h1 h2; omega
          have hn : x ∉ u.filter (· < x) ∪ u.filter (x < ·) := by simp [mem_union, mem_filter]
          conv_rhs => rw [h1]
          rw [card_insert_of_notMem hn, card_union_of_disjoint hd]
        have hpb := hpart b hb
        have hpi := hpart i hiu
        dsimp only [G]
        rw [hset, hsb, hsi, hfb, hfi]
        have hpow_neg : (-1 : R) ^ (u.filter (· < b)).card *
            (-1 : R) ^ ((u.filter (i < ·)).card - if i < b then 1 else 0) =
            -((-1 : R) ^ (u.filter (· < i)).card *
              (-1 : R) ^ ((u.filter (b < ·)).card - if b < i then 1 else 0)) := by
          have hrhs : -((-1 : R) ^ (u.filter (· < i)).card *
              (-1 : R) ^ ((u.filter (b < ·)).card - if b < i then 1 else 0)) =
              (-1 : R) ^ ((u.filter (· < i)).card + ((u.filter (b < ·)).card - if b < i then 1 else 0) + 1) := by
            rw [pow_succ, pow_add]; ring
          rw [← pow_add, hrhs]
          apply sgnPair_pow_mod2
          rcases lt_or_gt_of_ne hib with h | h
          · rw [if_pos h, if_neg (not_lt.mpr h.le)]
            have : 1 ≤ (u.filter (i < ·)).card := card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, h⟩⟩
            omega
          · rw [if_neg (not_lt.mpr h.le), if_pos h]
            have : 1 ≤ (u.filter (b < ·)).card := card_pos.mpr ⟨i, mem_filter.mpr ⟨hiu, h⟩⟩
            omega
        calc (-1 : R) ^ (u.filter (· < b)).card * (r m * v b) *
              ((-1 : R) ^ ((u.filter (i < ·)).card - if i < b then 1 else 0) * v i *
                pfOn (bordAt t M r) (insert t ((u.erase i).erase b)))
            = ((-1 : R) ^ (u.filter (· < b)).card *
                (-1 : R) ^ ((u.filter (i < ·)).card - if i < b then 1 else 0)) *
                (r m * v b * v i * pfOn (bordAt t M r) (insert t ((u.erase i).erase b))) := by ring
          _ = -((-1 : R) ^ (u.filter (· < i)).card *
                (-1 : R) ^ ((u.filter (b < ·)).card - if b < i then 1 else 0)) *
                (r m * v b * v i * pfOn (bordAt t M r) (insert t ((u.erase i).erase b))) := by rw [hpow_neg]
          _ = _ := by ring
      have hsplit : ∀ b ∈ u, ∑ i ∈ u.erase b, G b i =
          (∑ i ∈ u.filter (b < ·), G b i) + (∑ i ∈ u.filter (· < b), G b i) := by
        intro b _
        have hpart : u.erase b = u.filter (b < ·) ∪ u.filter (· < b) := by
          ext i; simp only [mem_erase, mem_union, mem_filter]
          constructor
          · intro ⟨hib, hi⟩; rcases lt_or_gt_of_ne hib with h | h
            · exact Or.inr ⟨hi, h⟩
            · exact Or.inl ⟨hi, h⟩
          · rintro (⟨hi, h⟩ | ⟨hi, h⟩) <;> exact ⟨by omega, hi⟩
        have hd : Disjoint (u.filter (b < ·)) (u.filter (· < b)) := by
          rw [disjoint_left]; intro i h1 h2; simp only [mem_filter] at h1 h2; omega
        rw [hpart, sum_union hd]
      rw [sum_congr rfl hsplit, sum_add_distrib]
      have hsw : (∑ b ∈ u, ∑ i ∈ u.filter (· < b), G b i) =
          -(∑ b ∈ u, ∑ i ∈ u.filter (b < ·), G b i) := by
        simp_rw [sum_filter]; rw [sum_comm, ← sum_neg_distrib]
        refine sum_congr rfl fun i hi => ?_
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun b hb => ?_
        by_cases h : i < b
        · simp only [h, ↓reduceIte]; exact hanti b hb i (mem_erase.mpr ⟨h.ne, hi⟩)
        · simp [h]
      rw [hsw, add_neg_cancel]
    have hquad2 :
        ∑ b ∈ u, ∑ i ∈ u.erase b, sgnPair (R := R) s m b * (-r b * v m) *
          ((-1 : R) ^ (((u.erase b).filter (i < ·)).card) * v i *
            pfOn (bordAt t M r) (insert t ((u.erase b).erase i))) = 0 := by
      -- Swap sums to ∑ i ∈ u, v m * v i * (∑ b ∈ u.erase i, ± r b * pfOn (bordAt t M r) (insert t (u \ {i, b})))
      -- Each inner sum is the expansion of a skew matrix with two identical rows t and t+1!
      let r' : ℕ → R := fun x => if x = t then 0 else r x
      have hswap_bi :
          ∑ b ∈ u, ∑ i ∈ u.erase b, sgnPair (R := R) s m b * (-r b * v m) *
            ((-1 : R) ^ (((u.erase b).filter (i < ·)).card) * v i *
              pfOn (bordAt t M r) (insert t ((u.erase b).erase i))) =
          -(∑ i ∈ u, (-1 : R) ^ ((u.filter (i < ·)).card) * v m * v i *
            (∑ b ∈ u.erase i, sgnPair (R := R) (insert (t + 1) (insert t (u.erase i))) (t + 1) b *
              bordAt (t + 1) (bordAt t M r) r' (t + 1) b *
              pfOn (bordAt (t + 1) (bordAt t M r) r')
                (((insert (t + 1) (insert t (u.erase i))).erase (t + 1)).erase b))) := by
        have hfeq : ∀ x : ℕ, u.erase x = u.filter (· ≠ x) := fun x => by
          ext y; simp [mem_erase, mem_filter, and_comm]
        rw [← sum_neg_distrib]
        simp_rw [hfeq, sum_filter, mul_sum, ← sum_neg_distrib]
        rw [sum_comm]
        refine sum_congr rfl fun i hi => sum_congr rfl fun b hb => ?_
        by_cases hbi : b = i
        · simp [hbi]
        have hib : i ≠ b := Ne.symm hbi
        rw [if_pos hbi, if_pos hib]
        have hbt : b ≠ t := (hu_pos b hb).ne
        have hbt1 : b ≠ t + 1 := by have := hu_pos b hb; omega
        have hbm : b ≠ m := (mem_erase.mp hb).1
        have hbs : b ∈ s := (mem_erase.mp hb).2
        have hmb : m < b := lt_of_le_of_ne (min'_le s b hbs) hbm.symm
        have hti_not : t + 1 ∉ insert t (u.erase i) := by
          simp only [mem_insert, mem_erase]
          rintro (h | ⟨_, hxu⟩)
          · omega
          · have := hu_pos (t + 1) hxu; omega
        rw [← hfeq b, ← hfeq i, erase_insert hti_not]
        have hval : bordAt (t + 1) (bordAt t M r) r' (t + 1) b = -r b := by
          simp [bordAt, r', hbt, hbt1]
        have hset : (insert t (u.erase i)).erase b = insert t ((u.erase b).erase i) := by
          ext x; simp only [mem_erase, mem_insert]
          constructor
          · rintro ⟨hxb, rfl | ⟨hxi, hxu⟩⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hxi, hxb, hxu⟩
          · rintro (rfl | ⟨hxi, hxb, hxu⟩)
            · exact ⟨hbt.symm, Or.inl rfl⟩
            · exact ⟨hxb, Or.inr ⟨hxi, hxu⟩⟩
        have hpf_eq : pfOn (bordAt (t + 1) (bordAt t M r) r') (insert t ((u.erase b).erase i)) =
            pfOn (bordAt t M r) (insert t ((u.erase b).erase i)) :=
          pfOn_bordAt_eq_M (t + 1) (bordAt t M r) r' (by
            simp only [mem_insert, mem_erase]
            rintro (h | ⟨_, _, hxu⟩)
            · omega
            · have := hu_pos (t + 1) hxu; omega)
        rw [hval, hset, hpf_eq]
        -- Sign comparison!
        have hsg1 : sgnPair (R := R) s m b = (-1 : R) ^ ((u.filter (· < b)).card) := by
          unfold sgnPair; rw [if_pos hmb]; congr 1; congr 1; ext x; simp only [u, mem_filter, mem_erase]
          constructor
          · intro ⟨hx, h1, h2⟩; exact ⟨⟨h1.ne', hx⟩, h2⟩
          · intro ⟨⟨hx, hxs⟩, h2⟩; exact ⟨hxs, lt_of_le_of_ne (min'_le s x hxs) hx.symm, h2⟩
        have hsg2 : sgnPair (R := R) (insert (t + 1) (insert t (u.erase i))) (t + 1) b =
            -(-1 : R) ^ ((((u.erase i).filter (b < ·)).card) + 1) := by
          unfold sgnPair; rw [if_neg (not_lt.mpr (by have := hu_pos b hb; omega))]
          congr 2
          have : (insert (t + 1) (insert t (u.erase i))).filter (fun x => b < x ∧ x < t + 1) =
              insert t ((u.erase i).filter (b < ·)) := by
            ext x; simp only [mem_filter, mem_insert]
            constructor
            · rintro ⟨rfl | rfl | hxu, h1, h2⟩
              · omega
              · exact Or.inl rfl
              · exact Or.inr ⟨hxu, h1⟩
            · rintro (rfl | ⟨hxu, h1⟩)
              · exact ⟨Or.inr (Or.inl rfl), hu_pos b hb, by omega⟩
              · have := hu_pos x (mem_of_mem_erase hxu); exact ⟨Or.inr (Or.inr hxu), h1, by omega⟩
          rw [this, card_insert_of_notMem (fun h => hu_t (mem_of_mem_erase (mem_filter.mp h).1))]
        have hf1 : ((u.erase b).filter (i < ·)).card = (u.filter (i < ·)).card - (if i < b then 1 else 0) := by
          by_cases h : i < b
          · rw [if_pos h]
            have : (u.erase b).filter (i < ·) = (u.filter (i < ·)).erase b := by
              ext x; simp [mem_filter, mem_erase, and_comm, and_left_comm]
            rw [this, card_erase_of_mem (mem_filter.mpr ⟨hb, h⟩)]
          · rw [if_neg h, Nat.sub_zero]; congr 1; ext x; simp only [mem_filter, mem_erase]
            exact ⟨fun ⟨⟨_, hx⟩, hix⟩ => ⟨hx, hix⟩, fun ⟨hx, hix⟩ => ⟨⟨fun e => h (e ▸ hix), hx⟩, hix⟩⟩
        have hf2 : ((u.erase i).filter (b < ·)).card = (u.filter (b < ·)).card - (if b < i then 1 else 0) := by
          by_cases h : b < i
          · rw [if_pos h]
            have : (u.erase i).filter (b < ·) = (u.filter (b < ·)).erase i := by
              ext x; simp [mem_filter, mem_erase, and_comm, and_left_comm]
            rw [this, card_erase_of_mem (mem_filter.mpr ⟨hi, h⟩)]
          · rw [if_neg h, Nat.sub_zero]; congr 1; ext x; simp only [mem_filter, mem_erase]
            exact ⟨fun ⟨⟨_, hx⟩, hbx⟩ => ⟨hx, hbx⟩, fun ⟨hx, hbx⟩ => ⟨⟨fun e => h (e ▸ hbx), hx⟩, hbx⟩⟩
        have hpart : (u.filter (· < b)).card + (u.filter (b < ·)).card + 1 = u.card := by
          have h1 : u = insert b (u.filter (· < b) ∪ u.filter (b < ·)) := by
            ext y; simp only [mem_insert, mem_union, mem_filter]
            constructor
            · intro hy; rcases lt_trichotomy y b with h | h | h
              · exact Or.inr (Or.inl ⟨hy, h⟩)
              · exact Or.inl h
              · exact Or.inr (Or.inr ⟨hy, h⟩)
            · rintro (rfl | ⟨hy, _⟩ | ⟨hy, _⟩) <;> assumption
          have hd : Disjoint (u.filter (· < b)) (u.filter (b < ·)) := by
            rw [disjoint_left]; intro y h1 h2; simp only [mem_filter] at h1 h2; omega
          have hn : b ∉ u.filter (· < b) ∪ u.filter (b < ·) := by simp [mem_union, mem_filter]
          conv_rhs => rw [h1]
          rw [card_insert_of_notMem hn, card_union_of_disjoint hd]
        rw [hsg1, hsg2, hf1, hf2]
        have hpow_eq : (-1 : R) ^ (u.filter (· < b)).card *
            (-1 : R) ^ ((u.filter (i < ·)).card - if i < b then 1 else 0) =
            -((-1 : R) ^ (u.filter (i < ·)).card *
            (-(-1 : R) ^ (((u.filter (b < ·)).card - if b < i then 1 else 0) + 1))) := by
          rw [mul_neg, neg_neg, ← pow_add, ← pow_add]
          apply sgnPair_pow_mod2
          have hu_odd : u.card % 2 = 1 := by omega
          rcases lt_or_gt_of_ne hib with h | h
          · rw [if_pos h, if_neg (not_lt.mpr h.le)]
            have : 1 ≤ (u.filter (i < ·)).card := card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, h⟩⟩
            omega
          · rw [if_neg (not_lt.mpr h.le), if_pos h]
            have : 1 ≤ (u.filter (b < ·)).card := card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, h⟩⟩
            omega
        calc (-1 : R) ^ (u.filter (· < b)).card * (-r b * v m) *
              ((-1 : R) ^ ((u.filter (i < ·)).card - if i < b then 1 else 0) * v i *
                pfOn (bordAt t M r) (insert t ((u.erase b).erase i)))
            = ((-1 : R) ^ (u.filter (· < b)).card *
                (-1 : R) ^ ((u.filter (i < ·)).card - if i < b then 1 else 0)) *
                (-r b * v m * v i * pfOn (bordAt t M r) (insert t ((u.erase b).erase i))) := by ring
          _ = -((-1 : R) ^ (u.filter (i < ·)).card *
                (-(-1 : R) ^ (((u.filter (b < ·)).card - if b < i then 1 else 0) + 1))) *
                (-r b * v m * v i * pfOn (bordAt t M r) (insert t ((u.erase b).erase i))) := by rw [hpow_eq]
          _ = _ := by ring
      rw [hswap_bi, neg_eq_zero]
      refine sum_eq_zero fun i hi => ?_
      have hti_not : t + 1 ∉ insert t (u.erase i) := by
        simp only [mem_insert, mem_erase]
        rintro (h | ⟨_, hxu⟩)
        · omega
        · have := hu_pos (t + 1) hxu; omega
      have hS_even : (insert (t + 1) (insert t (u.erase i))).card % 2 = 0 := by
        rw [card_insert_of_notMem hti_not,
            card_insert_of_notMem (fun h => hu_t (mem_of_mem_erase h)), card_erase_of_mem hi]; omega
      let M2 := bordAt (t + 1) (bordAt t M r) r'
      have hM2_diag : ∀ x, M2 x x = 0 := bordAt_diag _ _ _ (bordAt_diag _ _ _ hdiag)
      have hM2_skew : ∀ x y, M2 x y = -M2 y x := bordAt_skew _ _ _ (bordAt_skew _ _ _ hskew)
      have hexp := pfOn_expand_any M2 hM2_skew _ (insert (t + 1) (insert t (u.erase i))) rfl hS_even
        (t + 1) (mem_insert_self _ _)
      have hzero : pfOn M2 (insert (t + 1) (insert t (u.erase i))) = 0 := by
        refine pfOn_eq_zero_of_dup M2 hM2_diag hM2_skew
          (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _)) (by omega) ?_
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · simp [M2, bordAt, r']
        rcases mem_insert.mp hx with rfl | hxu
        · simp [M2, bordAt, r']
        have hxt : x ≠ t := (hu_pos x (mem_of_mem_erase hxu)).ne
        have hxt1 : x ≠ t + 1 := by have := hu_pos x (mem_of_mem_erase hxu); omega
        simp [M2, bordAt, r', hxt, hxt1]
      rw [hzero] at hexp
      rw [erase_insert hti_not] at hexp
      rw [sum_insert (fun h => hu_t (mem_of_mem_erase h))] at hexp
      have hM2_t : M2 (t + 1) t = 0 := by simp [M2, bordAt, r']
      rw [hM2_t, mul_zero, zero_mul, zero_add] at hexp
      have hinner_eq : (∑ b ∈ u.erase i, sgnPair (R := R) (insert (t + 1) (insert t (u.erase i))) (t + 1) b *
            M2 (t + 1) b * pfOn M2 (((insert (t + 1) (insert t (u.erase i))).erase (t + 1)).erase b)) = 0 := by
        rw [erase_insert hti_not]; exact hexp.symm
      change _ * (∑ b ∈ u.erase i, sgnPair (R := R) (insert (t + 1) (insert t (u.erase i))) (t + 1) b *
            M2 (t + 1) b * pfOn M2 (((insert (t + 1) (insert t (u.erase i))).erase (t + 1)).erase b)) = 0
      rw [hinner_eq, mul_zero]
    rw [hquad1, hquad2, add_zero, add_zero]
    -- Now match the remaining 3 pieces with RHS (split i = m from i ∈ u)!
    rw [← sum_erase_add _ _ hm]
    rw [hm_rhs]
    have hrest : ∑ i ∈ u, (-1 : R) ^ ((s.filter (i < ·)).card) * v i *
        pfOn (bordAt t M r) (insert t (s.erase i)) =
        (∑ b ∈ u, sgnPair (R := R) s m b * (r m * v b) * pfOn M (u.erase b)) +
        (∑ b ∈ u, ∑ i ∈ u.erase b, sgnPair (R := R) s m b * M m b *
          ((-1 : R) ^ (((u.erase b).filter (i < ·)).card) * v i *
            pfOn (bordAt t M r) (insert t ((u.erase b).erase i)))) := by
      rw [sum_congr rfl hi_rhs, sum_add_distrib]
      congr 1
      -- Swap the double sum over distinct pairs (i, b) in u
      have hfeq : ∀ x : ℕ, u.erase x = u.filter (· ≠ x) := fun x => by
        ext y; simp [mem_erase, mem_filter, and_comm]
      simp_rw [hfeq, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun b _ => sum_congr rfl fun i _ => ?_
      by_cases h : b = i <;> simp [h, eq_comm]
    rw [hrest]; ring

-- Elementary congruence: add c * row a to row i and c * col a to col i (a ≠ i, both in s).
private def elemCongr (M : ℕ → ℕ → R) (a i : ℕ) (c : R) (x y : ℕ) : R :=
  wedgeFn M (fun z => -c * M a z) (fun z => if z = i then 1 else 0) x y

private lemma pfOn_congr_elem (M : ℕ → ℕ → R)
    (hdiag : ∀ x, M x x = 0) (hskew : ∀ x y, M x y = -M y x)
    {s : Finset ℕ} {a i : ℕ} (ha : a ∈ s) (hi : i ∈ s) (hai : a ≠ i) (c : R)
    (heven : s.card % 2 = 0) :
    pfOn (elemCongr M a i c) s = pfOn M s := by
  let t : ℕ := s.sup id + 1
  have hpos : ∀ x ∈ s, x < t := fun x hx => Nat.lt_succ_of_le (le_sup (f := id) hx)
  have h := pfOn_add_wedge M hdiag hskew (fun z => -c * M a z) (fun z => if z = i then 1 else 0)
    s.card s rfl heven t hpos
  have hrhs : ∑ j ∈ s, (-1 : R) ^ ((s.filter (j < ·)).card) * (if j = i then (1 : R) else 0) *
      pfOn (bordAt t M (fun z => -c * M a z)) (insert t (s.erase j)) = 0 := by
    rw [sum_eq_single i]
    · simp only [↓reduceIte, mul_one]
      have hzero : pfOn (bordAt t M (fun z => -c * M a z)) (insert t (s.erase i)) = 0 := by
        -- Compare row a (in s.erase i) and row t: row t = (c * M a z), wait: factor -c out of row t!
        have hscale : ∀ (k : ℕ) (u : Finset ℕ), u.card = k →
            t ∈ u → (∀ x ∈ u, x ≤ t) →
            pfOn (bordAt t M (fun z => -c * M a z)) u =
              c * pfOn (bordAt t M (fun z => -M a z)) u := by
          intro k; induction k using Nat.strong_induction_on with
          | _ k ihk =>
            intro u huk htu hle
            by_cases ho : u.card % 2 = 1
            · rw [pfOn_of_odd _ ho, pfOn_of_odd _ ho, mul_zero]
            have hev : u.card % 2 = 0 := by omega
            rw [pfOn_expand_any _ (bordAt_skew _ _ _ hskew) _ u rfl hev t htu,
                pfOn_expand_any _ (bordAt_skew _ _ _ hskew) _ u rfl hev t htu, mul_sum]
            refine sum_congr rfl fun b hb => ?_
            have hbt : b ≠ t := (mem_erase.mp hb).1
            simp only [bordAt, ↓reduceIte, hbt]
            have hnt : t ∉ (u.erase t).erase b := fun h => notMem_erase t u (mem_of_mem_erase h)
            rw [pfOn_bordAt_eq_M t _ _ hnt, pfOn_bordAt_eq_M t _ _ hnt]
            ring
        rw [hscale _ _ rfl (mem_insert_self t _) (fun x hx => by
          rcases mem_insert.mp hx with rfl | hxs
          · exact le_rfl
          · exact (hpos x (mem_of_mem_erase hxs)).le)]
        have hdup : pfOn (bordAt t M (fun z => -M a z)) (insert t (s.erase i)) = 0 := by
          refine pfOn_eq_zero_of_dup _ (bordAt_diag _ _ _ hdiag) (bordAt_skew _ _ _ hskew)
            (mem_insert_of_mem (mem_erase.mpr ⟨hai, ha⟩)) (mem_insert_self t _)
            (hpos a ha).ne ?_
          intro x hx
          rcases mem_insert.mp hx with rfl | hxs
          · simp [bordAt, (hpos a ha).ne, hdiag a]
          · have hxt : x ≠ t := (hpos x (mem_of_mem_erase hxs)).ne
            have hat : a ≠ t := (hpos a ha).ne
            simp only [bordAt, hat, hxt, ↓reduceIte, neg_neg]
        rw [hdup, mul_zero]
      rw [hzero, mul_zero]
    · intro j _ hji; simp [hji]
    · intro h; exact absurd hi h
  rw [hrhs] at h
  exact sub_eq_zero.mp h

-- Pfaffian squared equals determinant for any skew-symmetric matrix over a field (here ℚ)!
set_option maxHeartbeats 400000 in
private lemma pfOn_sq_eq_det_field {K : Type*} [Field K] :
    ∀ k : ℕ, ∀ (M : ℕ → ℕ → K) (s : Finset ℕ),
      s.card = 2 * k → (∀ x, M x x = 0) → (∀ x y, M x y = -M y x) →
      (pfOn M s) ^ 2 = (Matrix.of fun (i j : s) => M i.1 j.1).det := by
  intro k
  induction k with
  | zero =>
    intro M s hcard _ _
    have hs : s = ∅ := card_eq_zero.mp hcard
    subst hs
    rw [pfOn_empty, one_pow]
    exact (Matrix.det_isEmpty (A := Matrix.of fun (i j : (∅ : Finset ℕ)) => M i.1 j.1)).symm
  | succ k ih =>
    intro M s hcard hdiag hskew
    have hne : s.card ≠ 0 := by omega
    have heven : s.card % 2 = 0 := by omega
    have hsn : s.Nonempty := card_pos.mp (Nat.pos_of_ne_zero hne)
    set m := s.min' hsn
    have hm : m ∈ s := min'_mem _ _
    -- Case 1: entire row m is 0 -> both sides are 0
    by_cases hrow0 : ∀ b ∈ s.erase m, M m b = 0
    · have hpf0 : pfOn M s = 0 := by
        rw [pfOn_expand_min M hne heven]
        exact sum_eq_zero fun b hb => by rw [hrow0 b hb, mul_zero, zero_mul]
      have hdet0 : (Matrix.of fun (i j : s) => M i.1 j.1).det = 0 := by
        apply Matrix.det_eq_zero_of_row_eq_zero ⟨m, hm⟩
        intro j
        by_cases hj : j.1 = m
        · simp [hj, hdiag]
        · exact hrow0 j.1 (mem_erase.mpr ⟨hj, j.2⟩)
      rw [hpf0, hdet0]; ring
    -- Case 2: pick some b ∈ s.erase m with d := M m b ≠ 0
    push Not at hrow0
    obtain ⟨b, hb, hd⟩ := hrow0
    have hbm : b ≠ m := (mem_erase.mp hb).1
    have hbs : b ∈ s := (mem_erase.mp hb).2
    set d : K := M m b
    set u : Finset ℕ := (s.erase m).erase b
    have hcard_u : u.card = 2 * k := by
      rw [card_erase_of_mem hb, card_erase_of_mem hm]; omega
    -- Build the Schur complement matrix: for x, y ∈ u, S x y = M x y + (M b x * M m y - M m x * M b y) / d
    -- Notice eliminating row/col x ∈ u via:
    --   row x += -(M m x / d) * row b + (M b x / d) * row m
    --   col x += -(M m x / d) * col b + (M b x / d) * col m
    -- leaves row m, row b with only (m, b) = d, (b, m) = -d nonzero, and the (u × u) block is S!
    let S : ℕ → ℕ → K := fun x y =>
      M x y + (M b x * M m y - M m x * M b y) / d
    have hS_diag : ∀ x, S x x = 0 := fun x => by dsimp only [S]; rw [hdiag x]; ring
    have hS_skew : ∀ x y, S x y = -S y x := fun x y => by
      dsimp only [S]; rw [hskew x y]; ring
    -- Congruence matrix C : Matrix s s K with det C = 1 such that C * M * C^T is block-diagonal
    -- C x y = if x = y then 1 else if x ∈ u ∧ y = b then -M m x / d else if x ∈ u ∧ y = m then M b x / d else 0
    let C : Matrix s s K := Matrix.of fun x y =>
      if x.1 = y.1 then 1
      else if x.1 ∈ u ∧ y.1 = b then -M m x.1 / d
      else if x.1 ∈ u ∧ y.1 = m then M b x.1 / d
      else 0
    let Ms : Matrix s s K := Matrix.of fun x y => M x.1 y.1
    let N : Matrix s s K := C * Ms * C.transpose
    have hN_apply : ∀ x y : s, N x y =
        (if x.1 = m then if y.1 = b then d else 0
         else if x.1 = b then if y.1 = m then -d else 0
         else if y.1 = m ∨ y.1 = b then 0
         else S x.1 y.1) := by
      have hCx : ∀ (x : s) (f : s → K),
          ∑ y : s, C x y * f y =
            f x + (if x.1 ∈ u then (-M m x.1 / d) * f ⟨b, hbs⟩ + (M b x.1 / d) * f ⟨m, hm⟩ else 0) := by
        intro x f
        by_cases hxu : x.1 ∈ u
        · have hxb : x.1 ≠ b := (mem_erase.mp hxu).1
          have hxm : x.1 ≠ m := (mem_erase.mp (mem_erase.mp hxu).2).1
          have heq : ∀ y : s, C x y * f y =
              (if y = x then f x else 0) +
              (if y = ⟨b, hbs⟩ then (-M m x.1 / d) * f ⟨b, hbs⟩ else 0) +
              (if y = ⟨m, hm⟩ then (M b x.1 / d) * f ⟨m, hm⟩ else 0) := by
            intro y
            by_cases h1 : y = x
            · rw [h1]
              have hxb' : x ≠ ⟨b, hbs⟩ := fun e => hxb (congrArg Subtype.val e)
              have hxm' : x ≠ ⟨m, hm⟩ := fun e => hxm (congrArg Subtype.val e)
              simp only [C, Matrix.of_apply, ↓reduceIte, hxb', hxm', one_mul, add_zero]
            · by_cases h2 : y = ⟨b, hbs⟩
              · subst h2
                have hbm' : (⟨b, hbs⟩ : s) ≠ ⟨m, hm⟩ := fun e => hbm (congrArg Subtype.val e)
                simp only [C, Matrix.of_apply, hxu, hxb, hbm', h1, ↓reduceIte, true_and, zero_add, add_zero]
              · by_cases h3 : y = ⟨m, hm⟩
                · subst h3
                  simp only [C, Matrix.of_apply, hxu, hxm, hbm.symm, h1, h2, ↓reduceIte, true_and, zero_add]
                · have hyx : x.1 ≠ y.1 := fun e => h1 (Subtype.ext e.symm)
                  have hyb : y.1 ≠ b := fun e => h2 (Subtype.ext e)
                  have hym : y.1 ≠ m := fun e => h3 (Subtype.ext e)
                  simp only [C, Matrix.of_apply, hyx, hyb, hym, h1, h2, h3, ↓reduceIte, and_false,
                    zero_mul, add_zero]
          simp only [heq, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte, hxu]
          ring
        · have heq : ∀ y : s, C x y * f y = if y = x then f x else 0 := by
            intro y
            by_cases h1 : y = x
            · rw [h1]; simp only [C, Matrix.of_apply, ↓reduceIte, one_mul]
            · have hyx : x.1 ≠ y.1 := fun e => h1 (Subtype.ext e.symm)
              simp only [C, Matrix.of_apply, hyx, hxu, h1, ↓reduceIte, false_and, zero_mul]
          simp only [heq, sum_ite_eq', mem_univ, ↓reduceIte, hxu, add_zero]
      intro x y
      change ∑ z : s, (∑ w : s, C x w * Ms w z) * C y z = _
      have hrew : ∀ z : s, ∑ w : s, C x w * Ms w z =
          M x.1 z.1 + (if x.1 ∈ u then -M m x.1 / d * M b z.1 + M b x.1 / d * M m z.1 else 0) :=
        fun z => hCx x (fun w => Ms w z)
      simp_rw [hrew]
      rw [show (∑ z : s, (M x.1 z.1 + if x.1 ∈ u then -M m x.1 / d * M b z.1 + M b x.1 / d * M m z.1 else 0) * C y z) =
          ∑ z : s, C y z * (M x.1 z.1 + if x.1 ∈ u then -M m x.1 / d * M b z.1 + M b x.1 / d * M m z.1 else 0) by
        exact sum_congr rfl fun _ _ => mul_comm _ _]
      rw [hCx y]
      have hmb_val : M b m = -d := hskew b m
      have hmm_val : M m m = 0 := hdiag m
      have hbb_val : M b b = 0 := hdiag b
      by_cases hxm : x.1 = m <;> by_cases hxb : x.1 = b <;>
        by_cases hym : y.1 = m <;> by_cases hyb : y.1 = b
      all_goals try exact absurd (hxm.symm.trans hxb) hbm.symm
      all_goals try exact absurd (hym.symm.trans hyb) hbm.symm
      all_goals
        have hmu : m ∉ u := fun h => notMem_erase m s (mem_of_mem_erase h)
        have hbu : b ∉ u := notMem_erase b (s.erase m)
        have hxu : x.1 ∈ u ↔ ¬(x.1 = m ∨ x.1 = b) := by
          simp only [u, mem_erase]; exact ⟨fun ⟨h1, h2, _⟩ => by tauto, fun h => ⟨by tauto, by tauto, x.2⟩⟩
        have hyu : y.1 ∈ u ↔ ¬(y.1 = m ∨ y.1 = b) := by
          simp only [u, mem_erase]; exact ⟨fun ⟨h1, h2, _⟩ => by tauto, fun h => ⟨by tauto, by tauto, y.2⟩⟩
        simp only [hxm, hxb, hym, hyb, hxu, hyu, hmu, hbu, hbm, hbm.symm, or_self, or_true, true_or,
          not_false_eq_true, ↓reduceIte, add_zero, hmm_val, hbb_val, hmb_val, S]
        try rw [show M m b = d from rfl]
        try rw [hskew x.1 m]
        try rw [hskew x.1 b]
        try field_simp [hd]
        try ring
    -- det C = 1 (reorder placing m, b first: C is lower-triangular with 1s on diagonal!)
    have hdetC : C.det = 1 := by
      let e : (Fin 2 ⊕ u) ≃ s :=
        { toFun := fun
            | Sum.inl 0 => ⟨m, hm⟩
            | Sum.inl 1 => ⟨b, hbs⟩
            | Sum.inr x => ⟨x.1, mem_of_mem_erase (mem_of_mem_erase x.2)⟩
          invFun := fun x =>
            if hx1 : x.1 = m then Sum.inl 0
            else if hx2 : x.1 = b then Sum.inl 1
            else Sum.inr ⟨x.1, mem_erase.mpr ⟨hx2, mem_erase.mpr ⟨hx1, x.2⟩⟩⟩
          left_inv := by
            rintro (a | ⟨x, hx⟩)
            · fin_cases a
              · simp
              · simp [hbm]
            · have h1 : x ≠ b := (mem_erase.mp hx).1
              have h2 : x ≠ m := (mem_erase.mp (mem_erase.mp hx).2).1
              simp [h1, h2]
          right_inv := by
            intro ⟨x, hx⟩
            by_cases h1 : x = m
            · subst h1; simp
            · by_cases h2 : x = b
              · subst h2; simp [h1]
              · simp [h1, h2] }
      have hre : C.det = (C.submatrix e e).det := (Matrix.det_reindex_self e.symm C).symm
      rw [hre]
      let B11 : Matrix (Fin 2) (Fin 2) K := 1
      let B21 : Matrix u (Fin 2) K := Matrix.of fun x a =>
        if a = 0 then M b x.1 / d else -M m x.1 / d
      let B22 : Matrix u u K := 1
      have hblk : C.submatrix e e = Matrix.fromBlocks B11 0 B21 B22 := by
        ext (a | x) (c | y)
        · fin_cases a <;> fin_cases c <;>
            simp [C, e, B11, hbm, hbm.symm,
                  show m ∉ u by simp [u], show b ∉ u by simp [u]]
        · have hy1 : y.1 ≠ b := (mem_erase.mp y.2).1
          have hy2 : y.1 ≠ m := (mem_erase.mp (mem_erase.mp y.2).2).1
          fin_cases a <;> simp [C, e, hy1, hy2, hy1.symm, hy2.symm, show m ∉ u by simp [u], show b ∉ u by simp [u]]
        · have hx1 : x.1 ≠ b := (mem_erase.mp x.2).1
          have hx2 : x.1 ≠ m := (mem_erase.mp (mem_erase.mp x.2).2).1
          fin_cases c <;> simp [C, e, B21, x.2, hx1, hx2, hbm.symm]
        · by_cases hxy : x = y
          · subst hxy; simp [C, e, B22]
          · have h1 : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
            have hy1 : y.1 ≠ b := (mem_erase.mp y.2).1
            have hy2 : y.1 ≠ m := (mem_erase.mp (mem_erase.mp y.2).2).1
            simp [C, e, B22, hxy, h1, hy1, hy2]
      rw [hblk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, one_mul]
    -- det N = d^2 * det (S|_u)
    have hdetN : N.det = d ^ 2 * (Matrix.of fun i j : u => S i.1 j.1).det := by
      let e : (Fin 2 ⊕ u) ≃ s :=
        { toFun := fun
            | Sum.inl 0 => ⟨m, hm⟩
            | Sum.inl 1 => ⟨b, hbs⟩
            | Sum.inr x => ⟨x.1, mem_of_mem_erase (mem_of_mem_erase x.2)⟩
          invFun := fun x =>
            if hx1 : x.1 = m then Sum.inl 0
            else if hx2 : x.1 = b then Sum.inl 1
            else Sum.inr ⟨x.1, mem_erase.mpr ⟨hx2, mem_erase.mpr ⟨hx1, x.2⟩⟩⟩
          left_inv := by
            rintro (a | ⟨x, hx⟩)
            · fin_cases a
              · simp
              · simp [hbm]
            · have h1 : x ≠ b := (mem_erase.mp hx).1
              have h2 : x ≠ m := (mem_erase.mp (mem_erase.mp hx).2).1
              simp [h1, h2]
          right_inv := by
            intro ⟨x, hx⟩
            by_cases h1 : x = m
            · subst h1; simp
            · by_cases h2 : x = b
              · subst h2; simp [h1]
              · simp [h1, h2] }
      have hre : N.det = (N.submatrix e e).det := (Matrix.det_reindex_self e.symm N).symm
      rw [hre]
      let J : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![0, d], ![-d, 0]]
      let Su : Matrix u u K := Matrix.of fun i j => S i.1 j.1
      have hblk : N.submatrix e e = Matrix.fromBlocks J 0 0 Su := by
        ext (a | x) (c | y)
        · fin_cases a <;> fin_cases c <;> simp [hN_apply, e, J, hbm, hbm.symm]
        · have hy1 : y.1 ≠ b := (mem_erase.mp y.2).1
          have hy2 : y.1 ≠ m := (mem_erase.mp (mem_erase.mp y.2).2).1
          fin_cases a <;> simp [hN_apply, e, hy1, hy2, hbm]
        · have hx1 : x.1 ≠ b := (mem_erase.mp x.2).1
          have hx2 : x.1 ≠ m := (mem_erase.mp (mem_erase.mp x.2).2).1
          fin_cases c <;> simp [hN_apply, e, hx1, hx2, hbm, hbm.symm]
        · have hx1 : x.1 ≠ b := (mem_erase.mp x.2).1
          have hx2 : x.1 ≠ m := (mem_erase.mp (mem_erase.mp x.2).2).1
          have hy1 : y.1 ≠ b := (mem_erase.mp y.2).1
          have hy2 : y.1 ≠ m := (mem_erase.mp (mem_erase.mp y.2).2).1
          simp [hN_apply, e, Su, hx1, hx2, hy1, hy2]
      rw [hblk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_two]
      simp [J]; ring
    have hdetMs : Ms.det = d ^ 2 * (Matrix.of fun i j : u => S i.1 j.1).det := by
      have : N.det = Ms.det := by
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetC]; ring
      rw [← this, hdetN]
    -- Now prove pfOn M s = sgnPair s m b * d * pfOn S u by applying elemCongr for every x ∈ u!
    have hpfMs : pfOn M s = sgnPair (R := K) s m b * d * pfOn S u := by
      -- Apply elemCongr sequentially over any subset w ⊆ u:
      let step (M' : ℕ → ℕ → K) (x : ℕ) : ℕ → ℕ → K :=
        elemCongr (elemCongr M' b x (-M m x / d)) m x (M b x / d)
      -- Even simpler: direct function Nfn x y = N's entry formula!
      let Nfn (x y : ℕ) : K :=
        if x = m then if y = b then d else 0
        else if x = b then if y = m then -d else 0
        else if y = m ∨ y = b then 0
        else S x y
      -- Prove pfOn Nfn s = pfOn M s by iterating elemCongr (a=b then a=m) over w ⊆ u!
      have hpf_iter : ∀ (w : Finset ℕ), w ⊆ u →
          pfOn (fun x y =>
            let cx : K := if x ∈ w then -M m x / d else 0
            let cy : K := if y ∈ w then -M m y / d else 0
            let dx : K := if x ∈ w then M b x / d else 0
            let dy : K := if y ∈ w then M b y / d else 0
            M x y + cx * M b y + dx * M m y + cy * M x b + dy * M x m +
              (dx * cy - cx * dy) * d) s = pfOn M s := by
        intro w
        induction w using Finset.induction_on with
        | empty =>
          intro _; congr 1; ext x y; simp
        | @insert z w hzw ihw =>
          intro hw
          have hzu : z ∈ u := hw (mem_insert_self z w)
          have hzb : z ≠ b := (mem_erase.mp hzu).1
          have hzm : z ≠ m := (mem_erase.mp (mem_erase.mp hzu).2).1
          have hzs : z ∈ s := mem_of_mem_erase (mem_of_mem_erase hzu)
          have hsub : w ⊆ u := fun x hx => hw (mem_insert_of_mem hx)
          let Mw : ℕ → ℕ → K := fun x y =>
            let cx : K := if x ∈ w then -M m x / d else 0
            let cy : K := if y ∈ w then -M m y / d else 0
            let dx : K := if x ∈ w then M b x / d else 0
            let dy : K := if y ∈ w then M b y / d else 0
            M x y + cx * M b y + dx * M m y + cy * M x b + dy * M x m +
              (dx * cy - cx * dy) * d
          have hMw_diag : ∀ x, Mw x x = 0 := fun x => by
            dsimp only [Mw]; rw [hdiag x, hskew x b, hskew x m]; ring
          have hMw_skew : ∀ x y, Mw x y = -Mw y x := fun x y => by
            dsimp only [Mw]; rw [hskew x y, hskew x b, hskew x m, hskew y b, hskew y m]; ring
          have hbw : b ∉ w := fun h => (mem_erase.mp (hsub h)).1 rfl
          have hmw : m ∉ w := fun h => (mem_erase.mp (mem_of_mem_erase (hsub h))).1 rfl
          have hmb_val : M m b = d := rfl
          have hbm_val : M b m = -d := by rw [hskew b m, hmb_val]
          have hMw_bz : ∀ y, Mw b y = M b y - (if y ∈ w then M b y else 0) := by
            intro y; dsimp only [Mw]
            rw [if_neg hbw, if_neg hbw, hdiag b, hbm_val]
            by_cases hy : y ∈ w <;> simp only [hy, ↓reduceIte] <;> field_simp [hd] <;> ring
          have hMw_m : ∀ y, Mw m y = M m y - (if y ∈ w then M m y else 0) := by
            intro y; dsimp only [Mw]
            rw [if_neg hmw, if_neg hmw, hdiag m, hmb_val]
            by_cases hy : y ∈ w <;> simp only [hy, ↓reduceIte] <;> field_simp [hd] <;> ring
          -- Step 1: elemCongr Mw b z (-M m z / d)
          let M1 := elemCongr Mw b z (-M m z / d)
          have hM1_eq : pfOn M1 s = pfOn Mw s :=
            pfOn_congr_elem Mw hMw_diag hMw_skew hbs hzs hzb.symm (-M m z / d) heven
          have hM1_diag : ∀ x, M1 x x = 0 := fun x => by
            dsimp only [M1, elemCongr, wedgeFn]; rw [hMw_diag]; ring
          have hM1_skew : ∀ x y, M1 x y = -M1 y x := fun x y => by
            dsimp only [M1, elemCongr, wedgeFn]; rw [hMw_skew x y]; ring
          -- Step 2: elemCongr M1 m z (M b z / d)
          let M2 := elemCongr M1 m z (M b z / d)
          have hM2_eq : pfOn M2 s = pfOn M1 s :=
            pfOn_congr_elem M1 hM1_diag hM1_skew hm hzs hzm.symm (M b z / d) heven
          -- Show M2 equals the (insert z w) matrix on all x, y!
          have hM2_fn : ∀ x y, M2 x y =
              (let cx : K := if x ∈ insert z w then -M m x / d else 0
               let cy : K := if y ∈ insert z w then -M m y / d else 0
               let dx : K := if x ∈ insert z w then M b x / d else 0
               let dy : K := if y ∈ insert z w then M b y / d else 0
               M x y + cx * M b y + dx * M m y + cy * M x b + dy * M x m +
                 (dx * cy - cx * dy) * d) := by
            intro x y
            have hM1_m : ∀ t, M1 m t = Mw m t + (if t = z then -(-M m z / d) * (-d) else 0) := by
              intro t
              dsimp only [M1, elemCongr, wedgeFn]
              by_cases ht : t = z
              · subst ht
                simp only [if_true, if_neg hzm.symm]
                rw [hMw_bz m, if_neg hmw, hbm_val]; ring
              · simp only [ht, if_false, if_neg hzm.symm]; ring
            have hM1_val : ∀ u v, M1 u v =
                Mw u v + (if v = z then -(-M m z / d) * Mw b u else 0) +
                         (if u = z then (-M m z / d) * Mw b v else 0) := by
              intro u v; dsimp only [M1, elemCongr, wedgeFn]; split_ifs <;> ring
            dsimp only [M2]
            change M1 x y + (-(M b z / d) * M1 m x) * (if y = z then 1 else 0) -
                (-(M b z / d) * M1 m y) * (if x = z then 1 else 0) = _
            rw [hM1_val x y, hM1_m x, hM1_m y]
            have hzz_bz : Mw b z = M b z := by rw [hMw_bz z, if_neg hzw]; ring
            have hzz_mz : Mw m z = M m z := by rw [hMw_m z, if_neg hzw]; ring
            by_cases hxz : x = z <;> by_cases hyz : y = z
            · subst hxz; subst hyz
              simp only [if_true, mem_insert, true_or, hMw_diag, hdiag, hzw]
              field_simp [hd]
              rw [hskew y b, hskew y m]; ring
            · subst hxz
              simp only [hyz, if_true, if_false, mem_insert, true_or, false_or, hzz_bz, hzz_mz, hzw]
              rw [hMw_bz y, hMw_m y]
              dsimp only [Mw]; simp only [hzw, if_false]
              by_cases hyw : y ∈ w <;> simp only [hyw, if_true, if_false] <;> field_simp [hd] <;>
                (try rw [hskew x b, hskew x m]) <;> ring
            · subst hyz
              simp only [hxz, if_true, if_false, mem_insert, true_or, false_or, hzz_bz, hzz_mz, hzw]
              rw [hMw_bz x, hMw_m x]
              dsimp only [Mw]; simp only [hzw, if_false]
              by_cases hxw : x ∈ w <;> simp only [hxw, if_true, if_false] <;> field_simp [hd] <;>
                (try rw [hskew x b, hskew x m]) <;> ring
            · simp only [hxz, hyz, if_false, mem_insert, false_or]
              dsimp only [Mw]; ring
          rw [show (fun x y => _) = M2 from funext fun x => funext fun y => (hM2_fn x y).symm,
              hM2_eq, hM1_eq, ihw hsub]
      have hNfn_eq : pfOn Nfn s = pfOn M s := by
        have h := hpf_iter u (Subset.refl u)
        have heq_mat : ∀ x ∈ s, ∀ y ∈ s,
            (let cx : K := if x ∈ u then -M m x / d else 0
             let cy : K := if y ∈ u then -M m y / d else 0
             let dx : K := if x ∈ u then M b x / d else 0
             let dy : K := if y ∈ u then M b y / d else 0
             M x y + cx * M b y + dx * M m y + cy * M x b + dy * M x m +
               (dx * cy - cx * dy) * d) = Nfn x y := by
          intro x hx y hy
          by_cases hxm : x = m <;> by_cases hxb : x = b <;>
            by_cases hym : y = m <;> by_cases hyb : y = b
          all_goals try exact absurd (hxm.symm.trans hxb) hbm.symm
          all_goals try exact absurd (hym.symm.trans hyb) hbm.symm
          all_goals
            have hmu : m ∉ u := fun h => notMem_erase m s (mem_of_mem_erase h)
            have hbu : b ∉ u := notMem_erase b (s.erase m)
            have hxu : x ∈ u ↔ ¬(x = m ∨ x = b) := by
              simp only [u, mem_erase]; exact ⟨fun ⟨h1, h2, _⟩ => by tauto, fun h => ⟨by tauto, by tauto, hx⟩⟩
            have hyu : y ∈ u ↔ ¬(y = m ∨ y = b) := by
              simp only [u, mem_erase]; exact ⟨fun ⟨h1, h2, _⟩ => by tauto, fun h => ⟨by tauto, by tauto, hy⟩⟩
            simp only [hxm, hxb, hym, hyb, hxu, hyu, hmu, hbu, hbm, hbm.symm, or_self, or_true, true_or,
              not_false_eq_true, ↓reduceIte, Nfn, S, hdiag m, hdiag b, hskew b m]
            try rw [show M m b = d from rfl]
            try rw [hskew x m]
            try rw [hskew x b]
            try field_simp [hd]
            try ring
        rw [← h]
        have hpf_congr : ∀ (n' : ℕ) (w : Finset ℕ), w.card = n' → w ⊆ s →
            pfOn Nfn w = pfOn (fun x y =>
              let cx : K := if x ∈ u then -M m x / d else 0
              let cy : K := if y ∈ u then -M m y / d else 0
              let dx : K := if x ∈ u then M b x / d else 0
              let dy : K := if y ∈ u then M b y / d else 0
              M x y + cx * M b y + dx * M m y + cy * M x b + dy * M x m +
                (dx * cy - cx * dy) * d) w := by
          intro n'; induction n' using Nat.strong_induction_on with
          | _ n' ihn =>
            intro w hwc hws
            by_cases hw0 : w.card = 0
            · rw [card_eq_zero.mp hw0, pfOn_empty, pfOn_empty]
            by_cases hwo : w.card % 2 = 1
            · rw [pfOn_of_odd _ hwo, pfOn_of_odd _ hwo]
            rw [pfOn_expand_min _ hw0 (by omega), pfOn_expand_min _ hw0 (by omega)]
            refine sum_congr rfl fun z hz => ?_
            have hmin := min'_mem w (card_pos.mp (Nat.pos_of_ne_zero hw0))
            rw [(heq_mat _ (hws hmin) _ (hws (mem_of_mem_erase hz))).symm]
            congr 1
            exact ihn _ (by rw [card_erase_of_mem hz, card_erase_of_mem hmin]; omega) _ rfl
              (fun x hx => hws (mem_of_mem_erase (mem_of_mem_erase hx)))
        exact hpf_congr s.card s rfl (Subset.refl s)
      have hpf_N : pfOn Nfn s = sgnPair (R := K) s m b * d * pfOn S u := by
        rw [pfOn_expand_min Nfn hne heven, sum_eq_single b]
        · have hm_b : Nfn m b = d := by simp [Nfn]
          rw [hm_b]
          congr 1
          have hpf_u : ∀ (n' : ℕ) (w : Finset ℕ), w.card = n' → w ⊆ u →
              pfOn Nfn w = pfOn S w := by
            intro n'; induction n' using Nat.strong_induction_on with
            | _ n' ihn =>
              intro w hwc hws
              by_cases hw0 : w.card = 0
              · rw [card_eq_zero.mp hw0, pfOn_empty, pfOn_empty]
              by_cases hwo : w.card % 2 = 1
              · rw [pfOn_of_odd _ hwo, pfOn_of_odd _ hwo]
              rw [pfOn_expand_min _ hw0 (by omega), pfOn_expand_min _ hw0 (by omega)]
              refine sum_congr rfl fun z hz => ?_
              have hmin := min'_mem w (card_pos.mp (Nat.pos_of_ne_zero hw0))
              have hm_u := hws hmin
              have hz_u := hws (mem_of_mem_erase hz)
              have hval : Nfn (w.min' (card_pos.mp (Nat.pos_of_ne_zero hw0))) z =
                  S (w.min' (card_pos.mp (Nat.pos_of_ne_zero hw0))) z := by
                simp [Nfn, (mem_erase.mp hm_u).1, (mem_erase.mp (mem_of_mem_erase hm_u)).1,
                      (mem_erase.mp hz_u).1, (mem_erase.mp (mem_of_mem_erase hz_u)).1]
              rw [hval]; congr 1
              exact ihn _ (by rw [card_erase_of_mem hz, card_erase_of_mem hmin]; omega) _ rfl
                (fun x hx => hws (mem_of_mem_erase (mem_of_mem_erase hx)))
          exact hpf_u u.card u rfl (Subset.refl u)
        · intro c hc hcb
          have hm_def : s.min' (card_pos.mp (Nat.pos_of_ne_zero hne)) = m := rfl
          dsimp only [Nfn]
          rw [hm_def, if_pos rfl, if_neg hcb, mul_zero, zero_mul]
        · intro h; exact absurd hb h
      rw [← hNfn_eq, hpf_N]
    rw [hpfMs, hdetMs]
    have hsgn_sq : (sgnPair (R := K) s m b) ^ 2 = 1 := by
      unfold sgnPair; split_ifs
      · rw [← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow]
      · rw [neg_sq, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow]
    rw [mul_pow, mul_pow, hsgn_sq, one_mul, ih S u hcard_u hS_diag hS_skew]

private lemma pfOn_cast_eq {M : ℕ → ℕ → ℤ} (s : Finset ℕ) :
    ((pfOn M s : ℤ) : ℚ) = pfOn (fun x y => (M x y : ℚ)) s := by
  suffices h : ∀ k : ℕ, ∀ s : Finset ℕ, s.card = k →
      ((pfOn M s : ℤ) : ℚ) = pfOn (fun x y => (M x y : ℚ)) s from h s.card s rfl
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro s hcard
    by_cases h0 : s.card = 0
    · rw [card_eq_zero.mp h0, pfOn_empty, pfOn_empty]; simp
    by_cases ho : s.card % 2 = 1
    · rw [pfOn_of_odd _ ho, pfOn_of_odd _ ho]; simp
    rw [pfOn_expand_min _ h0 (by omega), pfOn_expand_min _ h0 (by omega)]
    push_cast
    refine sum_congr rfl fun b hb => ?_
    have hmin := min'_mem s (card_pos.mp (Nat.pos_of_ne_zero h0))
    have hsg : ((sgnPair (R := ℤ) s (s.min' (card_pos.mp (Nat.pos_of_ne_zero h0))) b : ℤ) : ℚ) =
        sgnPair (R := ℚ) s (s.min' (card_pos.mp (Nat.pos_of_ne_zero h0))) b := by
      unfold sgnPair; split_ifs <;> push_cast <;> rfl
    rw [hsg, ih _ (by rw [card_erase_of_mem hb, card_erase_of_mem hmin]; omega) _ rfl]

private lemma pfOn_sq_eq_det_int {M : ℕ → ℕ → ℤ} {s : Finset ℕ}
    (heven : s.card % 2 = 0) (hdiag : ∀ x, M x x = 0) (hskew : ∀ x y, M x y = -M y x) :
    (pfOn M s) ^ 2 = (Matrix.of fun i j : s => M i.1 j.1).det := by
  have hk : s.card = 2 * (s.card / 2) := by omega
  have hq := pfOn_sq_eq_det_field (K := ℚ) (s.card / 2) (fun x y => (M x y : ℚ)) s hk
    (fun x => by simp [hdiag x]) (fun x y => by simp [hskew x y])
  rw [← pfOn_cast_eq] at hq
  have hdet : ((Matrix.of fun i j : s => M i.1 j.1).det : ℚ) =
      (Matrix.of fun i j : s => (M i.1 j.1 : ℚ)).det := by
    have := (Int.castRingHom ℚ).map_det (Matrix.of fun i j : s => M i.1 j.1)
    simpa [Matrix.map] using this
  rw [← hdet] at hq
  exact_mod_cast hq

-- ============================================================
-- Part 2B: Stembridge (1990) Minor Summation Formula
-- ============================================================

private def rowSumA (A : ℕ → ℕ → R) (N i : ℕ) : R :=
  ∑ c ∈ range N, A i c

private def skewA (A : ℕ → ℕ → R) (N i j : ℕ) : R :=
  ∑ c ∈ range N, ∑ d ∈ (range N).filter (c < ·), (A i c * A j d - A i d * A j c)

private lemma skewA_diag (A : ℕ → ℕ → R) (N i : ℕ) : skewA A N i i = 0 := by
  unfold skewA; refine sum_eq_zero fun c _ => sum_eq_zero fun d _ => by ring

private lemma skewA_skew (A : ℕ → ℕ → R) (N i j : ℕ) : skewA A N i j = -skewA A N j i := by
  unfold skewA; rw [← sum_neg_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun d _ => by ring

private lemma skewA_succ (A : ℕ → ℕ → R) (N i j : ℕ) :
    skewA A (N + 1) i j = wedgeFn (skewA A N) (rowSumA A N) (fun k => A k N) i j := by
  unfold skewA wedgeFn rowSumA
  rw [sum_range_succ]
  have hlast : (range (N + 1)).filter (N < ·) = ∅ := by
    ext d; simp [mem_filter, mem_range]
  rw [hlast, sum_empty, add_zero]
  have hinner : ∀ c ∈ range N,
      (range (N + 1)).filter (c < ·) = insert N ((range N).filter (c < ·)) := by
    intro c hc; ext d; simp only [mem_filter, mem_range, mem_insert] at hc ⊢; omega
  have hnotN : ∀ c, N ∉ (range N).filter (c < ·) := fun c h => by
    simp [mem_filter, mem_range] at h
  rw [sum_congr rfl fun c hc => by rw [hinner c hc, sum_insert (hnotN c)]]
  rw [sum_add_distrib]
  rw [show (∑ x ∈ range N, (A i x * A j N - A i N * A j x)) =
      (∑ x ∈ range N, A i x) * A j N - (∑ x ∈ range N, A j x) * A i N by
    rw [sum_sub_distrib, ← sum_mul]
    congr 1
    rw [sum_mul]; refine sum_congr rfl fun x _ => mul_comm _ _]
  ring

private def minorDet (A : ℕ → ℕ → R) (s d : Finset ℕ) : R :=
  if h : s.card = d.card then
    (Matrix.of fun (i j : Fin s.card) =>
      A (s.orderEmbOfFin rfl i) (d.orderEmbOfFin h.symm j)).det
  else 0

private def sumMinors (A : ℕ → ℕ → R) (N : ℕ) (s : Finset ℕ) : R :=
  ∑ d ∈ (range N).powersetCard s.card, minorDet A s d

private lemma minorDet_empty (A : ℕ → ℕ → R) : minorDet A ∅ ∅ = 1 := by
  unfold minorDet; rw [dif_pos rfl]
  exact Matrix.det_eq_one_of_card_eq_zero (by rw [Fintype.card_fin]; rfl)

private lemma minorDet_insert_last (A : ℕ → ℕ → R) {s d : Finset ℕ} {N : ℕ}
    (hs : s.Nonempty) (hcard : s.card = d.card + 1) (hd : ∀ x ∈ d, x < N) :
    minorDet A s (insert N d) =
      ∑ i ∈ s, (-1 : R) ^ ((s.filter (i < ·)).card) * A i N * minorDet A (s.erase i) d := by
  have hN : N ∉ d := fun h => lt_irrefl N (hd N h)
  have hcs : s.card = (insert N d).card := by rw [card_insert_of_notMem hN, hcard]
  have hpos_s : 0 < s.card := card_pos.mpr hs
  unfold minorDet
  rw [dif_pos hcs]
  have hlast_eq : (insert N d).orderEmbOfFin hcs.symm ⟨d.card, by omega⟩ = N := by
    apply le_antisymm
    · have hmem : (insert N d).orderEmbOfFin hcs.symm ⟨d.card, by omega⟩ ∈ insert N d :=
        orderEmbOfFin_mem _ _ _
      rcases mem_insert.mp hmem with h | h
      · exact h.le
      · exact (hd _ h).le
    · by_contra hlt
      push Not at hlt
      have hall : ∀ j : Fin s.card, (insert N d).orderEmbOfFin hcs.symm j ∈ d := by
        intro j
        have hj : (insert N d).orderEmbOfFin hcs.symm j ≤
            (insert N d).orderEmbOfFin hcs.symm ⟨d.card, by omega⟩ :=
          ((insert N d).orderEmbOfFin hcs.symm).monotone (show j.1 ≤ d.card by omega)
        have hmem := orderEmbOfFin_mem (insert N d) hcs.symm j
        rcases mem_insert.mp hmem with h | h
        · rw [h] at hj; omega
        · exact h
      have : s.card ≤ d.card := by
        calc s.card = Fintype.card (Fin s.card) := (Fintype.card_fin _).symm
          _ ≤ Fintype.card d := Fintype.card_le_of_injective
              (fun j : Fin s.card => (⟨(insert N d).orderEmbOfFin hcs.symm j, hall j⟩ : d))
              (fun j1 j2 he => by
                have hv : ((insert N d).orderEmbOfFin hcs.symm) j1 = ((insert N d).orderEmbOfFin hcs.symm) j2 :=
                  congrArg (Subtype.val : ↥d → ℕ) he
                exact ((insert N d).orderEmbOfFin hcs.symm).strictMono.injective hv)
          _ = d.card := Fintype.card_coe d
      omega
  -- Expand determinant along the last column by reindexing Fin s.card ≃ Fin (d.card + 1)!
  let e_s : Fin (d.card + 1) ≃ Fin s.card := finCongr hcard.symm
  let M : Matrix (Fin (d.card + 1)) (Fin (d.card + 1)) R := Matrix.of fun i j =>
    A (s.orderEmbOfFin rfl (e_s i)) ((insert N d).orderEmbOfFin hcs.symm (e_s j))
  have hdet_re : (Matrix.of fun i j : Fin s.card =>
      A (s.orderEmbOfFin rfl i) ((insert N d).orderEmbOfFin hcs.symm j)).det = M.det := by
    rw [← Matrix.det_reindex_self e_s.symm]
    congr 1
  change (Matrix.of fun i j : Fin s.card =>
      A (s.orderEmbOfFin rfl i) ((insert N d).orderEmbOfFin hcs.symm j)).det = _
  rw [hdet_re, Matrix.det_succ_column M (Fin.last d.card)]
  have hbij_sum :
      ∑ i : Fin (d.card + 1), (-1 : R) ^ (i.1 + (Fin.last d.card).1) * M i (Fin.last d.card) *
        (M.submatrix i.succAbove (Fin.last d.card).succAbove).det =
      ∑ x ∈ s, (-1 : R) ^ ((s.filter (x < ·)).card) * A x N * minorDet A (s.erase x) d := by
    refine sum_bij (fun (i : Fin (d.card + 1)) _ => s.orderEmbOfFin rfl (e_s i)) ?_ ?_ ?_ ?_
    · intro i _; exact orderEmbOfFin_mem s rfl (e_s i)
    · intro i1 _ i2 _ h; exact e_s.injective ((s.orderEmbOfFin rfl).injective h)
    · intro x hx
      have hmem : x ∈ Set.range (s.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hx
      obtain ⟨k, rfl⟩ := hmem
      exact ⟨e_s.symm k, mem_univ _, by simp⟩
    · intro i _
      have hi_mem : s.orderEmbOfFin rfl (e_s i) ∈ s := orderEmbOfFin_mem s rfl (e_s i)
      have hcard_er : (s.erase (s.orderEmbOfFin rfl (e_s i))).card = d.card := by
        rw [card_erase_of_mem hi_mem, hcard]; omega
      unfold minorDet
      rw [dif_pos hcard_er]
      have hM_entry : M i (Fin.last d.card) = A (s.orderEmbOfFin rfl (e_s i)) N := by
        simp only [M, Matrix.of_apply]
        congr 1
      have hsign : (-1 : R) ^ (i.1 + (Fin.last d.card).1) =
          (-1 : R) ^ ((s.filter (s.orderEmbOfFin rfl (e_s i) < ·)).card) := by
        apply sgnPair_pow_mod2
        have hflt : (s.filter (s.orderEmbOfFin rfl (e_s i) < ·)).card =
            (univ.filter fun k : Fin (d.card + 1) => i < k).card := by
          symm
          refine card_bij (fun k _ => s.orderEmbOfFin rfl (e_s k)) ?_ ?_ ?_
          · intro k hk
            exact mem_filter.mpr ⟨orderEmbOfFin_mem s rfl (e_s k),
              (s.orderEmbOfFin rfl).strictMono (show e_s k > e_s i from (mem_filter.mp hk).2)⟩
          · intro k1 _ k2 _ h; exact e_s.injective ((s.orderEmbOfFin rfl).injective h)
          · intro x hx
            obtain ⟨hxs, hlt⟩ := mem_filter.mp hx
            have : x ∈ Set.range (s.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hxs
            obtain ⟨k, rfl⟩ := this
            exact ⟨e_s.symm k, mem_filter.mpr ⟨mem_univ _, by
              have hlt' : e_s i < k := (s.orderEmbOfFin rfl).lt_iff_lt.mp hlt
              change i.1 < (e_s.symm k).1; exact hlt'⟩, by simp⟩
        have hfin_card : (univ.filter fun k : Fin (d.card + 1) => i < k).card = d.card - i.1 := by
          have : (univ.filter fun k : Fin (d.card + 1) => i < k) = Ioi i := by ext k; simp
          rw [this, Fin.card_Ioi]; omega
        simp only [Fin.val_last]; omega
      rw [hM_entry, hsign]
      congr 1
      let e_er : Fin d.card ≃ Fin (s.erase (s.orderEmbOfFin rfl (e_s i))).card := finCongr hcard_er.symm
      have hrow_emb : ∀ p : Fin d.card,
          s.orderEmbOfFin rfl (e_s (i.succAbove p)) =
            (s.erase (s.orderEmbOfFin rfl (e_s i))).orderEmbOfFin rfl (e_er p) := by
        let g : Fin d.card → ℕ := fun p => s.orderEmbOfFin rfl (e_s (i.succAbove p))
        have hg_sm : StrictMono g := fun p1 p2 hp =>
          (s.orderEmbOfFin rfl).strictMono (show (e_s (i.succAbove p1)).1 < (e_s (i.succAbove p2)).1 from
            Fin.strictMono_succAbove i hp)
        let e1 : Fin d.card ↪o ℕ := OrderEmbedding.ofStrictMono g hg_sm
        let e2 : Fin d.card ↪o ℕ :=
          (Fin.castOrderIso hcard_er.symm).toOrderEmbedding.trans ((s.erase (s.orderEmbOfFin rfl (e_s i))).orderEmbOfFin rfl)
        have hrange_eq : Set.range e1 = Set.range e2 := by
          ext x; constructor
          · rintro ⟨p, rfl⟩
            have hmem_er : g p ∈ s.erase (s.orderEmbOfFin rfl (e_s i)) :=
              mem_erase.mpr ⟨fun h => Fin.succAbove_ne i p (e_s.injective ((s.orderEmbOfFin rfl).injective h)),
                orderEmbOfFin_mem s rfl _⟩
            have : g p ∈ Set.range ((s.erase (s.orderEmbOfFin rfl (e_s i))).orderEmbOfFin rfl) := by
              rw [range_orderEmbOfFin]; exact hmem_er
            obtain ⟨q, hq⟩ := this
            exact ⟨e_er.symm q, by
              have hq' : ((s.erase (s.orderEmbOfFin rfl (e_s i))).orderEmbOfFin rfl) q = e1 p := hq
              exact (congrArg _ (show Fin.cast hcard_er.symm (e_er.symm q) = q from Fin.ext rfl)).trans hq'⟩
          · rintro ⟨p, rfl⟩
            have hmem_er : e2 p ∈ s.erase (s.orderEmbOfFin rfl (e_s i)) :=
              orderEmbOfFin_mem (s.erase (s.orderEmbOfFin rfl (e_s i))) rfl _
            have hne : e2 p ≠ s.orderEmbOfFin rfl (e_s i) := (mem_erase.mp hmem_er).1
            have hxs : e2 p ∈ s := (mem_erase.mp hmem_er).2
            have : e2 p ∈ Set.range (s.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hxs
            obtain ⟨k, hk⟩ := this
            have hki : e_s.symm k ≠ i := fun h => hne (by
              have hk' : k = e_s i := by rw [← h, Equiv.apply_symm_apply]
              rw [← hk, hk'])
            obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq hki
            exact ⟨q, by change g q = e2 p; dsimp only [g]; rw [hq, Equiv.apply_symm_apply, hk]⟩
        have huniq := orderEmb_eq_of_range_eq e1 e2 hrange_eq
        intro p
        have := congrArg (fun f : Fin d.card ↪o ℕ => f p) huniq
        exact this
      have hcol_emb : ∀ q : Fin d.card,
          (insert N d).orderEmbOfFin hcs.symm (e_s ((Fin.last d.card).succAbove q)) =
            d.orderEmbOfFin rfl q := by
        let g : Fin d.card → ℕ := fun p =>
          (insert N d).orderEmbOfFin hcs.symm (e_s ((Fin.last d.card).succAbove p))
        have hg_sm : StrictMono g := fun p1 p2 hp =>
          ((insert N d).orderEmbOfFin hcs.symm).strictMono (show (e_s ((Fin.last d.card).succAbove p1)).1 <
            (e_s ((Fin.last d.card).succAbove p2)).1 from Fin.strictMono_succAbove (Fin.last d.card) hp)
        let e1 : Fin d.card ↪o ℕ := OrderEmbedding.ofStrictMono g hg_sm
        have hrange_eq : Set.range e1 = Set.range (d.orderEmbOfFin rfl) := by
          rw [range_orderEmbOfFin]
          have hsub : Set.range g ⊆ (d : Set ℕ) := by
            rintro _ ⟨p, rfl⟩
            have hlt : g p < N := by
              rw [← hlast_eq]
              exact ((insert N d).orderEmbOfFin hcs.symm).strictMono (by
                change ((Fin.last d.card).succAbove p).1 < d.card
                rw [Fin.succAbove_last]; exact p.2)
            have hmem : g p ∈ insert N d := orderEmbOfFin_mem (insert N d) hcs.symm _
            rcases mem_insert.mp hmem with h | h
            · rw [h] at hlt; exact absurd hlt (lt_irrefl N)
            · exact h
          exact Set.eq_of_subset_of_card_le hsub (by
            have hc1 : Fintype.card (Set.range (e1 : Fin d.card → ℕ)) = d.card := by
              have h := Fintype.card_congr (Equiv.ofInjective (e1 : Fin d.card → ℕ) e1.injective)
              rw [Fintype.card_fin] at h; exact h.symm
            have hc2 : Fintype.card ↑(d : Set ℕ) = d.card := by
              simp [Fintype.card_coe]
            rw [hc2]
            exact le_of_eq hc1.symm)
        have huniq := orderEmb_eq_of_range_eq e1 (d.orderEmbOfFin rfl) hrange_eq
        intro q
        have := congrArg (fun f : Fin d.card ↪o ℕ => f q) huniq
        simpa [e1, g] using this
      rw [← Matrix.det_reindex_self e_er]
      congr 1; ext p q
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, M]
      rw [hrow_emb (e_er.symm p), hcol_emb (e_er.symm q)]
      simp only [Equiv.apply_symm_apply]
      have hdeq : (d.orderEmbOfFin rfl) (e_er.symm q) = (d.orderEmbOfFin hcard_er.symm) q := by
        let e1 : Fin (s.erase (s.orderEmbOfFin rfl (e_s i))).card ↪o ℕ := d.orderEmbOfFin hcard_er.symm
        let e2 : Fin (s.erase (s.orderEmbOfFin rfl (e_s i))).card ↪o ℕ :=
          (Fin.castOrderIso hcard_er).toOrderEmbedding.trans (d.orderEmbOfFin rfl)
        have huniq := orderEmb_eq_of_range_eq e1 e2 (by
          rw [show Set.range e1 = (d : Set ℕ) from range_orderEmbOfFin d hcard_er.symm]
          ext x; simp [e2, range_orderEmbOfFin])
        exact (congrArg (fun f => f q) huniq).symm
      rw [hdeq]
  exact hbij_sum

private lemma sumMinors_succ (A : ℕ → ℕ → R) (N : ℕ) (s : Finset ℕ) :
    sumMinors A (N + 1) s = sumMinors A N s +
      if s.Nonempty then
        ∑ i ∈ s, (-1 : R) ^ ((s.filter (i < ·)).card) * A i N * sumMinors A N (s.erase i)
      else 0 := by
  unfold sumMinors
  by_cases hs : s.Nonempty
  · rw [if_pos hs]
    have hsplit : (range (N + 1)).powersetCard s.card =
        (range N).powersetCard s.card ∪
        (((range N).powersetCard (s.card - 1)).image (insert N)) := by
      ext d; simp only [mem_powersetCard, mem_union, mem_image]
      constructor
      · intro ⟨hd_sub, hd_card⟩
        by_cases hNd : N ∈ d
        · right
          refine ⟨d.erase N, ⟨?_, ?_⟩, insert_erase hNd⟩
          · intro x hx
            have := hd_sub (mem_of_mem_erase hx)
            simp only [mem_range] at this ⊢
            have hne : x ≠ N := (mem_erase.mp hx).1
            omega
          · rw [card_erase_of_mem hNd, hd_card]
        · left
          refine ⟨fun x hx => ?_, hd_card⟩
          have := hd_sub hx
          simp only [mem_range] at this ⊢
          have hne : x ≠ N := fun e => hNd (e ▸ hx)
          omega
      · rintro (⟨hd_sub, hd_card⟩ | ⟨e, ⟨he_sub, he_card⟩, rfl⟩)
        · exact ⟨fun x hx => mem_range.mpr (by have := mem_range.mp (hd_sub hx); omega), hd_card⟩
        · have hN_e : N ∉ e := fun h => lt_irrefl N (mem_range.mp (he_sub h))
          refine ⟨fun x hx => ?_, ?_⟩
          · rcases mem_insert.mp hx with rfl | hxe
            · exact mem_range.mpr (Nat.lt_succ_self x)
            · exact mem_range.mpr (by have := mem_range.mp (he_sub hxe); omega)
          · rw [card_insert_of_notMem hN_e, he_card]
            have := card_pos.mpr hs; omega
    have hdisj : Disjoint ((range N).powersetCard s.card)
        (((range N).powersetCard (s.card - 1)).image (insert N)) := by
      rw [disjoint_left]; intro d h1 h2
      obtain ⟨e, _, rfl⟩ := mem_image.mp h2
      have := mem_range.mp ((mem_powersetCard.mp h1).1 (mem_insert_self N e))
      omega
    rw [hsplit, sum_union hdisj, sum_image]
    · congr 1
      have hterm : ∀ e ∈ (range N).powersetCard (s.card - 1),
          minorDet A s (insert N e) =
            ∑ i ∈ s, (-1 : R) ^ ((s.filter (i < ·)).card) * A i N * minorDet A (s.erase i) e := by
        intro e he
        obtain ⟨he_sub, he_card⟩ := mem_powersetCard.mp he
        exact minorDet_insert_last A hs (by have := card_pos.mpr hs; omega)
          (fun x hx => mem_range.mp (he_sub hx))
      rw [sum_congr rfl hterm, sum_comm]
      refine sum_congr rfl fun i hi => ?_
      rw [← mul_sum, card_erase_of_mem hi]
    · intro e1 he1 e2 he2 h
      have hN1 : N ∉ e1 := fun hN => lt_irrefl N (mem_range.mp ((mem_powersetCard.mp he1).1 hN))
      have hN2 : N ∉ e2 := fun hN => lt_irrefl N (mem_range.mp ((mem_powersetCard.mp he2).1 hN))
      have := congrArg (fun u => u.erase N) h
      simpa [erase_insert hN1, erase_insert hN2] using this
  · rw [if_neg hs, add_zero]
    have hempty : s = ∅ := not_nonempty_iff_eq_empty.mp hs
    subst hempty
    simp [powersetCard_zero]

private theorem stembridge_minor_summation (A : ℕ → ℕ → R) :
    ∀ N : ℕ, ∀ s : Finset ℕ, ∀ t : ℕ, (∀ x ∈ s, x < t) →
      sumMinors A N s =
        if s.card % 2 = 0 then pfOn (skewA A N) s
        else pfOn (bordAt t (skewA A N) (rowSumA A N)) (insert t s) := by
  intro N
  induction N with
  | zero =>
    intro s t hpos
    by_cases h0 : s.card = 0
    · rw [card_eq_zero.mp h0]
      simp [sumMinors, minorDet_empty, pfOn_empty]
    · have hpow : (range 0).powersetCard s.card = ∅ := by
        simp [powersetCard_eq_empty, Nat.pos_of_ne_zero h0]
      unfold sumMinors; rw [hpow, sum_empty]
      have hsk0 : ∀ x y, skewA A 0 x y = 0 := fun x y => by simp [skewA]
      have hrs0 : ∀ x, rowSumA A 0 x = 0 := fun x => by simp [rowSumA]
      have ht : t ∉ s := fun h => lt_irrefl t (hpos t h)
      split_ifs with hev
      · rw [pfOn_expand_min _ h0 hev]
        exact (sum_eq_zero fun b _ => by simp [hsk0]).symm
      · have hc0 : (insert t s).card ≠ 0 := by simp
        have hc2 : (insert t s).card % 2 = 0 := by rw [card_insert_of_notMem ht]; omega
        rw [pfOn_expand_min _ hc0 hc2]
        exact (sum_eq_zero fun b _ => by simp [bordAt, hsk0, hrs0]).symm
  | succ N ih =>
    intro s t hpos
    have ht : t ∉ s := fun h => lt_irrefl t (hpos t h)
    rw [sumMinors_succ]
    by_cases h0 : s.card = 0
    · have hs : s = ∅ := card_eq_zero.mp h0
      subst hs
      simp [sumMinors, minorDet_empty, pfOn_empty]
    have hs : s.Nonempty := card_pos.mp (Nat.pos_of_ne_zero h0)
    rw [if_pos hs]
    by_cases hev : s.card % 2 = 0
    · rw [if_pos hev, ih s t hpos, if_pos hev]
      have hwedge : skewA A (N + 1) = wedgeFn (skewA A N) (rowSumA A N) (fun k => A k N) := by
        ext i j; exact skewA_succ A N i j
      rw [hwedge]
      have hadd := pfOn_add_wedge (skewA A N) (skewA_diag A N) (skewA_skew A N)
        (rowSumA A N) (fun k => A k N) s.card s rfl hev t hpos
      have hstep : pfOn (wedgeFn (skewA A N) (rowSumA A N) (fun k => A k N)) s =
          pfOn (skewA A N) s +
            ∑ i ∈ s, (-1 : R) ^ ((s.filter (i < ·)).card) * A i N *
              pfOn (bordAt t (skewA A N) (rowSumA A N)) (insert t (s.erase i)) := by
        linear_combination hadd
      rw [hstep]; congr 1
      refine sum_congr rfl fun i hi => ?_
      rw [ih (s.erase i) t (fun x hx => hpos x (mem_of_mem_erase hx))]
      have hodd : (s.erase i).card % 2 = 1 := by rw [card_erase_of_mem hi]; omega
      rw [if_neg (by omega)]
    · rw [if_neg hev, ih s t hpos, if_neg hev]
      let M := skewA A N
      let r := rowSumA A N
      let B := bordAt t M r
      let re : ℕ → R := fun x => if x = t then -1 else r x
      let ve : ℕ → R := fun x => if x = t then 0 else A x N
      have hB_eq : bordAt t (skewA A (N + 1)) (rowSumA A (N + 1)) = wedgeFn B re ve := by
        ext x y
        by_cases hx : x = t <;> by_cases hy : y = t
        · simp [bordAt, wedgeFn, B, re, ve, hx, hy]
        · simp only [bordAt, wedgeFn, B, re, ve, hx, hy, rowSumA, sum_range_succ, ↓reduceIte,
            mul_zero, sub_zero, neg_one_mul, neg_add_rev]
          dsimp only [r, rowSumA]; ring
        · simp only [bordAt, wedgeFn, B, re, ve, hx, hy, rowSumA, sum_range_succ, ↓reduceIte,
            mul_zero, add_zero]
          dsimp only [r, rowSumA]; ring
        · simp only [bordAt, wedgeFn, B, re, ve, hx, hy, skewA_succ, ↓reduceIte, r, M]
      rw [hB_eq]
      have hts_even : (insert t s).card % 2 = 0 := by rw [card_insert_of_notMem ht]; omega
      have hpos1 : ∀ x ∈ insert t s, x < t + 1 := fun x hx => by
        rcases mem_insert.mp hx with rfl | hxs
        · omega
        · have := hpos x hxs; omega
      have hadd := pfOn_add_wedge B (bordAt_diag t M r (skewA_diag A N))
        (bordAt_skew t M r (skewA_skew A N)) re ve _ (insert t s) rfl hts_even (t + 1) hpos1
      have hstep : pfOn (wedgeFn B re ve) (insert t s) =
          pfOn B (insert t s) +
            ∑ i ∈ insert t s, (-1 : R) ^ (((insert t s).filter (i < ·)).card) * ve i *
              pfOn (bordAt (t + 1) B re) (insert (t + 1) ((insert t s).erase i)) := by
        linear_combination hadd
      rw [hstep]; congr 1
      rw [sum_insert ht]
      simp only [ve, ↓reduceIte, mul_zero, zero_mul, zero_add]
      refine sum_congr rfl fun i hi => ?_
      have hit : i ≠ t := (hpos i hi).ne
      simp only [hit, ↓reduceIte]
      rw [ih (s.erase i) t (fun x hx => hpos x (mem_of_mem_erase hx))]
      have hev_i : (s.erase i).card % 2 = 0 := by rw [card_erase_of_mem hi]; omega
      rw [if_pos hev_i]
      have hred : pfOn (bordAt (t + 1) B re) (insert (t + 1) (insert t (s.erase i))) =
          -pfOn M (s.erase i) := by
        let B2 := bordAt (t + 1) B re
        let U := s.erase i
        have hU_t : t ∉ U := fun h => ht (mem_of_mem_erase h)
        have hU_t1 : t + 1 ∉ insert t U := by
          simp only [mem_insert]
          rintro (h | hxu)
          · omega
          · have := hpos (t + 1) (mem_of_mem_erase hxu); omega
        have hcard_all : (insert (t + 1) (insert t U)).card % 2 = 0 := by
          have hUc : U.card % 2 = 0 := hev_i
          rw [card_insert_of_notMem hU_t1, card_insert_of_notMem hU_t]; omega
        let B3 := elemCongr B2 t (t + 1) (-1)
        have hB3_pf : pfOn B3 (insert (t + 1) (insert t U)) = pfOn B2 (insert (t + 1) (insert t U)) :=
          pfOn_congr_elem B2 (bordAt_diag _ _ _ (bordAt_diag _ _ _ (skewA_diag A N)))
            (bordAt_skew _ _ _ (bordAt_skew _ _ _ (skewA_skew A N)))
            (mem_insert_of_mem (mem_insert_self t U)) (mem_insert_self (t + 1) _)
            (by omega) (-1) hcard_all
        rw [← hB3_pf]
        have hB2_skew : ∀ x y, B2 x y = -B2 y x :=
          bordAt_skew _ _ _ (bordAt_skew _ _ _ (skewA_skew A N))
        rw [pfOn_expand_any B3 (fun x y => by
              dsimp only [B3, elemCongr, wedgeFn]
              rw [hB2_skew x y]; ring)
            _ _ rfl hcard_all (t + 1) (mem_insert_self _ _)]
        rw [erase_insert hU_t1, sum_eq_single t]
        · have hB3_val : B3 (t + 1) t = 1 := by simp [B3, elemCongr, wedgeFn, B2, bordAt, B, re]
          have hsgn_val : sgnPair (R := R) (insert (t + 1) (insert t U)) (t + 1) t = -1 := by
            unfold sgnPair; rw [if_neg (by omega)]
            have : (insert (t + 1) (insert t U)).filter (fun x => t < x ∧ x < t + 1) = ∅ := by
              ext x; simp only [mem_filter, notMem_empty, iff_false, not_and]; omega
            rw [this, card_empty, pow_zero]
          have hpf_rest : pfOn B3 U = pfOn M U := by
            have heq_U : ∀ x ∈ U, ∀ y ∈ U, B3 x y = M x y := by
              intro x hx y hy
              have hxt : x ≠ t := (hpos x (mem_of_mem_erase hx)).ne
              have hyt : y ≠ t := (hpos y (mem_of_mem_erase hy)).ne
              have hxt1 : x ≠ t + 1 := by have := hpos x (mem_of_mem_erase hx); omega
              have hyt1 : y ≠ t + 1 := by have := hpos y (mem_of_mem_erase hy); omega
              simp [B3, elemCongr, wedgeFn, B2, bordAt, B, hxt, hyt, hxt1, hyt1]
            have hcongr : ∀ k : ℕ, ∀ w : Finset ℕ, w.card = k → w ⊆ U → pfOn B3 w = pfOn M w := by
              intro k; induction k using Nat.strong_induction_on with
              | _ k ihk =>
                intro w hwc hwU
                by_cases hw0 : w.card = 0
                · rw [card_eq_zero.mp hw0, pfOn_empty, pfOn_empty]
                by_cases hwo : w.card % 2 = 1
                · rw [pfOn_of_odd _ hwo, pfOn_of_odd _ hwo]
                rw [pfOn_expand_min _ hw0 (by omega), pfOn_expand_min _ hw0 (by omega)]
                refine sum_congr rfl fun b hb => ?_
                have hmin := min'_mem w (card_pos.mp (Nat.pos_of_ne_zero hw0))
                rw [heq_U _ (hwU hmin) _ (hwU (mem_of_mem_erase hb))]
                congr 1
                exact ihk _ (by rw [card_erase_of_mem hb, card_erase_of_mem hmin]; omega) _ rfl
                  (fun x hx => hwU (mem_of_mem_erase (mem_of_mem_erase hx)))
            exact hcongr U.card U rfl (Subset.refl U)
          rw [erase_insert hU_t, hsgn_val, hB3_val, hpf_rest]; ring
        · intro x hx hxt
          have hxU : x ∈ U := (mem_insert.mp hx).resolve_left hxt
          have hxt1 : x ≠ t + 1 := by have := hpos x (mem_of_mem_erase hxU); omega
          have hB3_0 : B3 (t + 1) x = 0 := by simp [B3, elemCongr, wedgeFn, B2, bordAt, B, re, hxt, hxt1]
          rw [hB3_0, mul_zero, zero_mul]
        · intro h; exact absurd (mem_insert_self t U) h
      rw [erase_insert_of_ne hit.symm, hred]
      have hcard_flt : ((insert t s).filter (i < ·)).card = (s.filter (i < ·)).card + 1 := by
        have : (insert t s).filter (i < ·) = insert t (s.filter (i < ·)) := by
          ext x; simp only [mem_filter, mem_insert]
          constructor
          · rintro ⟨rfl | hxs, hix⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hxs, hix⟩
          · rintro (rfl | ⟨hxs, hix⟩)
            · exact ⟨Or.inl rfl, hpos i hi⟩
            · exact ⟨Or.inr hxs, hix⟩
        rw [this, card_insert_of_notMem (fun h => ht (mem_filter.mp h).1)]
      rw [hcard_flt, pow_succ]; ring

end PfOn

-- ============================================================
-- Part 2C: Connect bsum n (rootSlice n) to Pfaffian & det(B_n / B̃_n)
-- ============================================================

private def A_entry (i c : ℕ) : ℤ :=
  if i ≤ c then (Nat.choose i (c - i) : ℤ) else 0

private lemma A_entry_eq_zero_of_gt {i c : ℕ} (h : 2 * i < c) : A_entry i c = 0 := by
  unfold A_entry
  rw [if_pos (by omega)]
  have := Nat.choose_eq_zero_of_lt (show i < c - i by omega)
  simp [this]

private lemma A_entry_rowSum {i N : ℕ} (hN : 2 * i < N) :
    rowSumA A_entry N i = (2 : ℤ) ^ i := by
  unfold rowSumA
  have hfilt : ∑ c ∈ range N, A_entry i c =
      ∑ c ∈ (range N).filter (fun c => i ≤ c ∧ c ≤ 2 * i), A_entry i c := by
    symm; apply sum_subset (filter_subset _ _)
    intro c hc hn
    have : ¬ (i ≤ c ∧ c ≤ 2 * i) := fun h => hn (mem_filter.mpr ⟨hc, h⟩)
    by_cases h1 : i ≤ c
    · exact A_entry_eq_zero_of_gt (by omega)
    · simp [A_entry, h1]
  rw [hfilt]
  have hsum : ∑ c ∈ (range N).filter (fun c => i ≤ c ∧ c ≤ 2 * i), A_entry i c =
      ∑ k ∈ range (i + 1), (Nat.choose i k : ℤ) := by
    refine sum_bij (fun c _ => c - i) ?_ ?_ ?_ ?_
    · intro c hc; obtain ⟨_, h1, h2⟩ := mem_filter.mp hc; exact mem_range.mpr (by omega)
    · intro c1 hc1 c2 hc2 h; obtain ⟨_, h1, _⟩ := mem_filter.mp hc1; obtain ⟨_, h2, _⟩ := mem_filter.mp hc2; omega
    · intro k hk; rw [mem_range] at hk
      exact ⟨i + k, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, by omega⟩, by omega⟩
    · intro c hc; obtain ⟨_, h1, _⟩ := mem_filter.mp hc; simp [A_entry, h1]
  rw [hsum]
  exact_mod_cast Nat.sum_range_choose i

private lemma bsum_rootSlice_eq_sumMinors (n : ℕ) :
    bsum n (rootSlice n) = sumMinors A_entry (2 * n + 1) (range n) := by
  unfold bsum sumMinors
  have hcard_rn : (range n).card = n := card_range n
  refine sum_bij (fun (d : Slice n) _ => univ.image d) ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨hbnd, hanti⟩ := memChannels.mp hd
    refine mem_powersetCard.mpr ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨j, _, rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (Nat.lt_succ_of_le (hbnd j))
    · rw [card_image_of_injective _ hanti.injective, card_univ, Fintype.card_fin, hcard_rn]
  · intro d1 hd1 d2 hd2 heq
    have h1 := (memChannels.mp hd1).2
    have h2 := (memChannels.mp hd2).2
    have hrev1 : StrictMono (fun j : Fin n => d1 j.rev) := fun a b h => h1 (Fin.rev_lt_rev.mpr h)
    have hrev2 : StrictMono (fun j : Fin n => d2 j.rev) := fun a b h => h2 (Fin.rev_lt_rev.mpr h)
    have hrng : Set.range (fun j : Fin n => d1 j.rev) = Set.range (fun j : Fin n => d2 j.rev) := by
      ext x; constructor
      · rintro ⟨j, rfl⟩
        have : d1 j.rev ∈ univ.image d2 := by rw [← heq]; exact mem_image.mpr ⟨j.rev, mem_univ _, rfl⟩
        obtain ⟨k, _, hk⟩ := mem_image.mp this
        exact ⟨k.rev, by simpa using hk⟩
      · rintro ⟨j, rfl⟩
        have : d2 j.rev ∈ univ.image d1 := by rw [heq]; exact mem_image.mpr ⟨j.rev, mem_univ _, rfl⟩
        obtain ⟨k, _, hk⟩ := mem_image.mp this
        exact ⟨k.rev, by simpa using hk⟩
    have huniq := orderEmb_eq_of_range_eq
      (OrderEmbedding.ofStrictMono _ hrev1) (OrderEmbedding.ofStrictMono _ hrev2) hrng
    funext j
    have := congrArg (fun f : Fin n ↪o ℕ => f j.rev) huniq
    simpa using this
  · intro s hs
    obtain ⟨hs_sub, hs_card⟩ := mem_powersetCard.mp hs
    rw [hcard_rn] at hs_card
    let d : Slice n := fun j => s.orderEmbOfFin hs_card j.rev
    refine ⟨d, memChannels.mpr ⟨fun j => ?_, fun a b h => ?_⟩, ?_⟩
    · have := mem_range.mp (hs_sub (orderEmbOfFin_mem s hs_card j.rev)); dsimp only [d]; omega
    · exact (s.orderEmbOfFin hs_card).strictMono (Fin.rev_lt_rev.mpr h)
    · ext x; constructor
      · intro hx; obtain ⟨j, _, rfl⟩ := mem_image.mp hx; exact orderEmbOfFin_mem s hs_card j.rev
      · intro hx
        have : x ∈ Set.range (s.orderEmbOfFin hs_card) := by rw [range_orderEmbOfFin]; exact hx
        obtain ⟨j, rfl⟩ := this
        exact mem_image.mpr ⟨j.rev, mem_univ _, by simp [d]⟩
  · intro d hd
    obtain ⟨_, hanti⟩ := memChannels.mp hd
    have hcd : (range n).card = (univ.image d).card := by
      rw [hcard_rn, card_image_of_injective _ hanti.injective, card_univ, Fintype.card_fin]
    unfold bminor minorDet
    rw [dif_pos hcd]
    have hrow : ∀ i : Fin (range n).card, (range n).orderEmbOfFin rfl i = i.1 := by
      have he : (Fin.castOrderIso hcard_rn).toOrderEmbedding.trans
          (OrderEmbedding.ofStrictMono (fun j : Fin n => j.1) fun a b h => h) =
          (range n).orderEmbOfFin rfl := by
        apply orderEmb_eq_of_range_eq
        ext x; constructor
        · rintro ⟨i, rfl⟩
          simp only [RelEmbedding.trans_apply, OrderIso.coe_toOrderEmbedding,
            range_orderEmbOfFin, mem_coe, mem_range]
          exact ((Fin.castOrderIso hcard_rn) i).2
        · intro hx
          have : x ∈ Set.range ((range n).orderEmbOfFin rfl) := hx
          rw [range_orderEmbOfFin, mem_coe, mem_range] at this
          exact ⟨⟨x, by rw [hcard_rn]; exact this⟩, rfl⟩
      intro i
      have h1 := congrArg (fun f : Fin (range n).card ↪o ℕ => f i) he
      exact h1.symm
    have hcol : ∀ j : Fin (range n).card,
        (univ.image d).orderEmbOfFin hcd.symm j = d (finCongr hcard_rn j).rev := by
      let g : Fin (range n).card → ℕ := fun j => d (finCongr hcard_rn j).rev
      have hg_sm : StrictMono g := fun a b h => hanti (Fin.rev_lt_rev.mpr (show (finCongr hcard_rn a).1 < (finCongr hcard_rn b).1 from h))
      have he := orderEmb_eq_of_range_eq
        ((univ.image d).orderEmbOfFin hcd.symm) (OrderEmbedding.ofStrictMono g hg_sm) (by
          rw [range_orderEmbOfFin]; ext x; constructor
          · intro hx; obtain ⟨j, _, rfl⟩ := mem_image.mp hx
            exact ⟨(finCongr hcard_rn).symm j.rev, by simp [g]⟩
          · rintro ⟨j, rfl⟩; exact mem_image.mpr ⟨(finCongr hcard_rn j).rev, mem_univ _, rfl⟩)
      intro j
      exact congrArg (fun f : Fin (range n).card ↪o ℕ => f j) he
    let e_fin : Fin (range n).card ≃ Fin n := (finCongr hcard_rn).trans Fin.revPerm
    rw [← Matrix.det_reindex_self e_fin.symm]
    congr 1; ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, Equiv.symm_symm, hrow, hcol]
    have hxi : rootSlice n (e_fin i) = i.1 := by
      simp [rootSlice, e_fin, Fin.revPerm, Fin.val_rev]; omega
    have hdj : d (e_fin j) = d (finCongr hcard_rn j).rev := rfl
    have hmin : min n i.1 = i.1 := min_eq_right (by omega)
    simp only [pathsBinom, hxi, hdj, hmin, A_entry]

-- ============================================================
-- Part 3: B_fn closed form, Pascal step, and T_n^2 = det(wMat n)
-- ============================================================

private def B_fn (i j : ℕ) : ℤ :=
  (∑ t ∈ range (2 * j - i), (Nat.choose (i + j) t : ℤ)) -
  (∑ t ∈ (range (i + j + 1)).filter (fun t => 2 * j < i + t), (Nat.choose (i + j) t : ℤ))

private lemma skewA_eq_B {i j N : ℕ} (hi : 2 * i < N) (hj : 2 * j < N) :
    skewA A_entry N i j = B_fn i j := by
  have hsum_eq : ∀ (P : ℕ → ℕ → Prop) [DecidableRel P],
      (∑ c ∈ range N, ∑ d ∈ (range N).filter (P c), A_entry i c * A_entry j d) =
      ∑ u ∈ range (i + 1), ∑ v ∈ (range (j + 1)).filter (fun v => P (i + u) (j + v)),
        (Nat.choose i u : ℤ) * (Nat.choose j v : ℤ) := by
    intro P _
    have h1 : ∀ c ∈ range N,
        ∑ d ∈ (range N).filter (P c), A_entry i c * A_entry j d =
        if i ≤ c ∧ c ≤ 2 * i then
          ∑ v ∈ (range (j + 1)).filter (fun v => P c (j + v)),
            (Nat.choose i (c - i) : ℤ) * (Nat.choose j v : ℤ)
        else 0 := by
      intro c _
      by_cases hci : i ≤ c ∧ c ≤ 2 * i
      · rw [if_pos hci]
        have hf : ∑ d ∈ (range N).filter (P c), A_entry i c * A_entry j d =
            ∑ d ∈ (range N).filter (fun d => P c d ∧ j ≤ d ∧ d ≤ 2 * j), A_entry i c * A_entry j d := by
          symm; apply sum_subset (fun d hd => by
            obtain ⟨hr, hp, _⟩ := mem_filter.mp hd; exact mem_filter.mpr ⟨hr, hp⟩)
          intro d hd hn
          obtain ⟨hr, hp⟩ := mem_filter.mp hd
          have : ¬ (j ≤ d ∧ d ≤ 2 * j) := fun h => hn (mem_filter.mpr ⟨hr, hp, h⟩)
          have h0 : A_entry j d = 0 := by
            by_cases hjd : j ≤ d
            · exact A_entry_eq_zero_of_gt (by omega)
            · simp [A_entry, hjd]
          simp [h0]
        rw [hf]
        refine sum_bij (fun d _ => d - j) ?_ ?_ ?_ ?_
        · intro d hd; obtain ⟨_, hp, h1, h2⟩ := mem_filter.mp hd
          refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
          simpa [Nat.add_sub_cancel' h1] using hp
        · intro d1 hd1 d2 hd2 h
          obtain ⟨_, _, h1, _⟩ := mem_filter.mp hd1; obtain ⟨_, _, h2, _⟩ := mem_filter.mp hd2; omega
        · intro v hv; obtain ⟨hr, hp⟩ := mem_filter.mp hv; rw [mem_range] at hr
          exact ⟨j + v, mem_filter.mpr ⟨mem_range.mpr (by omega), hp, by omega, by omega⟩, by omega⟩
        · intro d hd; obtain ⟨_, _, h1, _⟩ := mem_filter.mp hd; simp [A_entry, hci.1, h1]
      · rw [if_neg hci]
        have h0 : A_entry i c = 0 := by
          by_cases h : i ≤ c
          · exact A_entry_eq_zero_of_gt (by omega)
          · simp [A_entry, h]
        simp [h0]
    rw [sum_congr rfl h1, ← sum_filter]
    refine sum_bij (fun c _ => c - i) ?_ ?_ ?_ ?_
    · intro c hc; obtain ⟨_, h1, h2⟩ := mem_filter.mp hc; exact mem_range.mpr (by omega)
    · intro c1 hc1 c2 hc2 h; obtain ⟨_, h1, _⟩ := mem_filter.mp hc1; obtain ⟨_, h2, _⟩ := mem_filter.mp hc2; omega
    · intro u hu; rw [mem_range] at hu
      exact ⟨i + u, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, by omega⟩, by omega⟩
    · intro c hc; obtain ⟨_, h1, _⟩ := mem_filter.mp hc
      simp only [Nat.add_sub_cancel' h1]
  have hvand_fiber : ∀ (S : ℕ → Prop) [DecidablePred S],
      ∑ p ∈ (range (i + 1) ×ˢ range (j + 1)).filter (fun p => S (p.1 + (j - p.2))),
        (Nat.choose i p.1 : ℤ) * (Nat.choose j p.2 : ℤ) =
      ∑ t ∈ (range (i + j + 1)).filter S, (Nat.choose (i + j) t : ℤ) := by
    intro S _
    rw [← sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + (j - p.2))
      (t := (range (i + j + 1)).filter S)
      (fun p hp => by
        obtain ⟨hp_prod, hS⟩ := mem_filter.mp hp
        obtain ⟨hu, hv⟩ := mem_product.mp hp_prod
        have hu' : p.1 ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hu)
        have hv' : p.2 ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hv)
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), hS⟩)]
    refine sum_congr rfl fun t ht => ?_
    have ht_le : t ≤ i + j := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp ht).1)
    have hS : S t := (mem_filter.mp ht).2
    have hnat : ∑ u ∈ range (t + 1), Nat.choose i u * Nat.choose j (t - u) = Nat.choose (i + j) t := by
      have := Nat.add_choose_eq i j t
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => Nat.choose i a * Nat.choose j b)] at this
      exact this.symm
    have heq_t : ∑ p ∈ ((range (i + 1) ×ˢ range (j + 1)).filter (fun p => S (p.1 + (j - p.2)))).filter
          (fun p => p.1 + (j - p.2) = t),
          (Nat.choose i p.1 : ℤ) * (Nat.choose j p.2 : ℤ) =
        ∑ u ∈ range (t + 1), (Nat.choose i u : ℤ) * (Nat.choose j (t - u) : ℤ) := by
      symm
      rw [show (∑ u ∈ range (t + 1), (Nat.choose i u : ℤ) * (Nat.choose j (t - u) : ℤ)) =
          ∑ u ∈ (range (t + 1)).filter (fun u => u ≤ i ∧ t - u ≤ j),
            (Nat.choose i u : ℤ) * (Nat.choose j (t - u) : ℤ) by
        symm; apply sum_subset (filter_subset _ _)
        intro u hu hn
        have : ¬ (u ≤ i ∧ t - u ≤ j) := fun h => hn (mem_filter.mpr ⟨hu, h⟩)
        by_cases h1 : u ≤ i
        · simp [Nat.choose_eq_zero_of_lt (show j < t - u by omega)]
        · simp [Nat.choose_eq_zero_of_lt (show i < u by omega)]]
      refine sum_bij (fun u _ => (u, j - (t - u))) ?_ ?_ ?_ ?_
      · intro u hu; obtain ⟨hr, h1, h2⟩ := mem_filter.mp hu; rw [mem_range] at hr
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
          ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩, by rwa [show u + (j - (j - (t - u))) = t by omega]⟩, by omega⟩
      · intro u1 _ u2 _ h; exact congrArg Prod.fst h
      · intro p hp
        obtain ⟨hp1, hpt⟩ := mem_filter.mp hp
        obtain ⟨hp_prod, _⟩ := mem_filter.mp hp1
        obtain ⟨hu, hv⟩ := mem_product.mp hp_prod
        have hu' : p.1 ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hu)
        have hv' : p.2 ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hv)
        exact ⟨p.1, mem_filter.mpr ⟨mem_range.mpr (by omega), hu', by omega⟩, by ext <;> dsimp; omega⟩
      · intro u hu; obtain ⟨_, _, h2⟩ := mem_filter.mp hu
        simp only [Nat.choose_symm h2]
    rw [heq_t]; exact_mod_cast hnat
  have hlt_eq :
      (∑ c ∈ range N, ∑ d ∈ (range N).filter (c < ·), A_entry i c * A_entry j d) =
      ∑ t ∈ range (2 * j - i), (Nat.choose (i + j) t : ℤ) := by
    rw [hsum_eq (fun c d => c < d)]
    have h1 :
        ∑ u ∈ range (i + 1), ∑ v ∈ (range (j + 1)).filter (fun v => i + u < j + v),
          (Nat.choose i u : ℤ) * (Nat.choose j v : ℤ) =
        ∑ p ∈ (range (i + 1) ×ˢ range (j + 1)).filter (fun p => i + (p.1 + (j - p.2)) < 2 * j),
          (Nat.choose i p.1 : ℤ) * (Nat.choose j p.2 : ℤ) := by
      rw [sum_filter, sum_product]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_filter]
      refine sum_congr rfl fun v hv => ?_
      have hv' : v ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hv)
      by_cases h : i + u < j + v <;> by_cases h2 : i + (u + (j - v)) < 2 * j
      · simp [h, h2]
      · omega
      · omega
      · simp [h, h2]
    rw [h1, hvand_fiber (fun t => i + t < 2 * j)]
    have hsub : (range (i + j + 1)).filter (fun t => i + t < 2 * j) ⊆ range (2 * j - i) := fun t ht => by
      simp only [mem_filter, mem_range] at ht ⊢; omega
    refine sum_subset hsub fun t ht hn => ?_
    simp only [mem_filter, mem_range, not_and, not_lt] at ht hn
    have hge : i + j < t := by
      by_contra hle; exact not_lt.mpr (hn (by omega)) (by omega)
    simp [Nat.choose_eq_zero_of_lt hge]
  have hgt_eq :
      (∑ c ∈ range N, ∑ d ∈ (range N).filter (fun d => d < c), A_entry i c * A_entry j d) =
      ∑ t ∈ (range (i + j + 1)).filter (fun t => 2 * j < i + t), (Nat.choose (i + j) t : ℤ) := by
    rw [hsum_eq (fun c d => d < c)]
    have h1 :
        ∑ u ∈ range (i + 1), ∑ v ∈ (range (j + 1)).filter (fun v => j + v < i + u),
          (Nat.choose i u : ℤ) * (Nat.choose j v : ℤ) =
        ∑ p ∈ (range (i + 1) ×ˢ range (j + 1)).filter (fun p => 2 * j < i + (p.1 + (j - p.2))),
          (Nat.choose i p.1 : ℤ) * (Nat.choose j p.2 : ℤ) := by
      rw [sum_filter, sum_product]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_filter]
      refine sum_congr rfl fun v hv => ?_
      have hv' : v ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hv)
      by_cases h : j + v < i + u <;> by_cases h2 : 2 * j < i + (u + (j - v))
      · simp [h, h2]
      · omega
      · omega
      · simp [h, h2]
    rw [h1, hvand_fiber (fun t => 2 * j < i + t)]
  unfold skewA B_fn
  rw [← hlt_eq, ← hgt_eq]
  simp_rw [sum_sub_distrib]
  congr 1
  simp_rw [sum_filter]
  rw [sum_comm]

-- Rewrite B_fn using symmetry: B_fn i j = 2 * ∑_{t < 2j-i} C(i+j, t) + C(i+j, 2j-i) - 2^(i+j)
private lemma B_fn_eq_sym (i j : ℕ) :
    B_fn i j =
      2 * (∑ t ∈ range (2 * j - i), (Nat.choose (i + j) t : ℤ)) +
      (if i ≤ 2 * j then (Nat.choose (i + j) (2 * j - i) : ℤ) else 0) -
      (2 : ℤ) ^ (i + j) := by
  unfold B_fn
  have htot : ∑ t ∈ range (i + j + 1), (Nat.choose (i + j) t : ℤ) = (2 : ℤ) ^ (i + j) := by
    exact_mod_cast Nat.sum_range_choose (i + j)
  have hpart :
      (∑ t ∈ range (i + j + 1), (Nat.choose (i + j) t : ℤ)) =
      (∑ t ∈ range (2 * j - i), (Nat.choose (i + j) t : ℤ)) +
      (if i ≤ 2 * j then (Nat.choose (i + j) (2 * j - i) : ℤ) else 0) +
      (∑ t ∈ (range (i + j + 1)).filter (fun t => 2 * j < i + t), (Nat.choose (i + j) t : ℤ)) := by
    have hsum_lt : ∑ t ∈ (range (i + j + 1)).filter (fun t => i + t < 2 * j), (Nat.choose (i + j) t : ℤ) =
        ∑ t ∈ range (2 * j - i), (Nat.choose (i + j) t : ℤ) := by
      have hsub : (range (i + j + 1)).filter (fun t => i + t < 2 * j) ⊆ range (2 * j - i) := fun t ht => by
        simp only [mem_filter, mem_range] at ht ⊢; omega
      refine sum_subset hsub fun t ht hn => ?_
      simp only [mem_filter, mem_range, not_and, not_lt] at ht hn
      have hge : i + j < t := by
        by_contra hle; exact not_lt.mpr (hn (by omega)) (by omega)
      simp [Nat.choose_eq_zero_of_lt hge]
    have h1 : (range (i + j + 1)) =
        (range (i + j + 1)).filter (fun t => i + t ≤ 2 * j) ∪
        (range (i + j + 1)).filter (fun t => 2 * j < i + t) := by
      ext t; simp only [mem_union, mem_filter]
      exact ⟨fun h => (le_or_gt (i + t) (2 * j)).imp (fun le => ⟨h, le⟩) (fun gt => ⟨h, gt⟩),
        fun h => h.elim And.left And.left⟩
    have hd1 : Disjoint ((range (i + j + 1)).filter (fun t => i + t ≤ 2 * j))
        ((range (i + j + 1)).filter (fun t => 2 * j < i + t)) := by
      rw [disjoint_left]; intro t h1 h2; simp only [mem_filter] at h1 h2; omega
    conv_lhs => rw [h1]
    rw [sum_union hd1]
    congr 1
    by_cases hle : i ≤ 2 * j
    · rw [if_pos hle]
      by_cases hbd : 2 * j - i ≤ i + j
      · have h2 : (range (i + j + 1)).filter (fun t => i + t ≤ 2 * j) =
            insert (2 * j - i) ((range (i + j + 1)).filter (fun t => i + t < 2 * j)) := by
          ext t; simp only [mem_filter, mem_insert, mem_range]
          constructor
          · rintro ⟨ht, h⟩; rcases eq_or_lt_of_le h with heq | hlt
            · exact Or.inl (by omega)
            · exact Or.inr ⟨ht, hlt⟩
          · rintro (rfl | ⟨ht, hlt⟩)
            · exact ⟨by omega, by omega⟩
            · exact ⟨ht, by omega⟩
        have hnot : (2 * j - i) ∉ (range (i + j + 1)).filter (fun t => i + t < 2 * j) := by
          simp only [mem_filter]; omega
        rw [h2, sum_insert hnot, hsum_lt, add_comm]
      · have hge : i + j < 2 * j - i := by omega
        have heq_f : (range (i + j + 1)).filter (fun t => i + t ≤ 2 * j) =
            (range (i + j + 1)).filter (fun t => i + t < 2 * j) := by
          ext t; simp only [mem_filter, mem_range]; constructor <;> (rintro ⟨ht, h⟩; exact ⟨ht, by omega⟩)
        rw [heq_f, hsum_lt, Nat.choose_eq_zero_of_lt hge, Nat.cast_zero, add_zero]
    · rw [if_neg hle, add_zero]
      have heq_f : (range (i + j + 1)).filter (fun t => i + t ≤ 2 * j) = range (2 * j - i) := by
        ext t; simp only [mem_filter, mem_range]; omega
      rw [heq_f]
  linarith [htot, hpart]

-- Pascal step: for all i ≥ 1 and j ≥ 0,
-- B_fn i j - 2 * B_fn (i - 1) j = -(C(i+j+1, 2i-j) + C(i+j, 2i-j-1))!
private lemma B_fn_pascal_step {i j : ℕ} (hi : 1 ≤ i) :
    B_fn i j - 2 * B_fn (i - 1) j =
      -((if j ≤ 2 * i then (Nat.choose (i + j + 1) (2 * i - j) : ℤ) else 0) +
        (if j + 1 ≤ 2 * i then (Nat.choose (i + j) (2 * i - j - 1) : ℤ) else 0)) := by
  have hsum_pascal : ∀ k m : ℕ,
      (∑ t ∈ range k, (Nat.choose (m + 1) t : ℤ)) =
      2 * (∑ t ∈ range k, (Nat.choose m t : ℤ)) -
        (if 1 ≤ k then (Nat.choose m (k - 1) : ℤ) else 0) := by
    intro k m
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, sum_range_succ, ih]
      by_cases hk : k = 0
      · subst hk; simp
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
        rw [if_pos hk1, if_pos (by omega)]
        have hp : Nat.choose (m + 1) k = Nat.choose m (k - 1) + Nat.choose m k := by
          have hk_eq : k = (k - 1) + 1 := by omega
          conv_lhs => rw [hk_eq, Nat.choose_succ_succ]
          rw [Nat.succ_eq_add_one, ← hk_eq]
        have hpz : (Nat.choose (m + 1) k : ℤ) = (Nat.choose m (k - 1) : ℤ) + (Nat.choose m k : ℤ) := by
          exact_mod_cast hp
        rw [hpz, show k + 1 - 1 = k by omega]; ring
  rw [B_fn_eq_sym i j, B_fn_eq_sym (i - 1) j]
  have hm : i + j = (i - 1 + j) + 1 := by omega
  have hpow : (2 : ℤ) ^ (i + j) = 2 * (2 : ℤ) ^ (i - 1 + j) := by rw [hm, pow_succ]; ring
  rw [hpow]
  set m := i - 1 + j
  rw [hm, hsum_pascal (2 * j - i) m]
  -- Now compare the boundary terms for every relative ordering of i and 2*j
  by_cases h1 : i + 1 ≤ 2 * j
  · have h2 : 2 * j - (i - 1) = (2 * j - i) + 1 := by omega
    have h3 : 1 ≤ 2 * j - i := by omega
    rw [h2, sum_range_succ, if_pos (show i ≤ 2 * j by omega), if_pos (show i - 1 ≤ 2 * j by omega),
        if_pos h3]
    have hp1 : (Nat.choose (m + 1) (2 * j - i) : ℤ) =
        (Nat.choose m (2 * j - i - 1) : ℤ) + (Nat.choose m (2 * j - i) : ℤ) := by
      have hk : 2 * j - i = (2 * j - i - 1) + 1 := by omega
      have hnat : Nat.choose (m + 1) (2 * j - i) =
          Nat.choose m (2 * j - i - 1) + Nat.choose m (2 * j - i) := by
        conv_lhs => rw [hk, Nat.choose_succ_succ]
        rw [Nat.succ_eq_add_one, ← hk]
      exact_mod_cast hnat
    have hp2 : (Nat.choose (m + 1) (2 * j - i + 1) : ℤ) =
        (Nat.choose m (2 * j - i) : ℤ) + (Nat.choose m (2 * j - i + 1) : ℤ) := by
      exact_mod_cast Nat.choose_succ_succ m (2 * j - i)
    -- Target: -(C(m+2, 2i-j) + C(m+1, 2i-j-1)) = -(C(m+2, 2j-i+2) + C(m+1, 2j-i+2))?
    -- Actually simplify LHS = -3*C(m, 2j-i) - 2*C(m, 2j-i+1) - C(m, 2j-i-1)? Check algebra:
    -- LHS = -3*C(m, 2j-i-1) - C(m, 2j-i)!
    have hsimp_lhs :
        (2 * (2 * ∑ t ∈ range (2 * j - i), (Nat.choose m t : ℤ) - (Nat.choose m (2 * j - i - 1) : ℤ)) +
          (Nat.choose (m + 1) (2 * j - i) : ℤ) - 2 * (2 : ℤ) ^ m) -
        2 * (2 * ((∑ t ∈ range (2 * j - i), (Nat.choose m t : ℤ)) + (Nat.choose m (2 * j - i) : ℤ)) +
          (Nat.choose m (2 * j - i + 1) : ℤ) - (2 : ℤ) ^ m) =
        -((Nat.choose m (2 * j - i - 1) : ℤ) + 3 * (Nat.choose m (2 * j - i) : ℤ) +
          2 * (Nat.choose m (2 * j - i + 1) : ℤ)) := by
      rw [hp1]; ring
    rw [hsimp_lhs]
    -- Show RHS = -(C(m, k-1) + 3*C(m, k) + 2*C(m, k+1)) where k = 2j - i!
    -- Since C(m+2, k+2) = C(m+1, k+1) + C(m+1, k+2) = C(m, k) + 2*C(m, k+1) + C(m, k+2)
    -- Actually C(m+2, 2i-j) = C(m+2, 2j-i+1) = C(m+1, 2j-i) + C(m+1, 2j-i+1) = C(m,k-1)+2C(m,k)+C(m,k+1)
    -- and C(m+1, 2i-j-1) = C(m+1, 2j-i+1) = C(m,k)+C(m,k+1)! Sum = C(m,k-1)+3C(m,k)+2C(m,k+1)!
    by_cases hj1 : j ≤ 2 * i
    · have hle1 : 2 * j - i + 1 ≤ m + 2 := by omega
      have hsym1 : Nat.choose (m + 2) (2 * i - j) = Nat.choose (m + 2) (2 * j - i + 1) := by
        rw [show m + 2 = i + j + 1 by omega, ← Nat.choose_symm (by omega : 2 * j - i + 1 ≤ i + j + 1)]
        congr 1; omega
      have hp_a : (Nat.choose (m + 2) (2 * j - i + 1) : ℤ) =
          (Nat.choose m (2 * j - i - 1) : ℤ) + 2 * (Nat.choose m (2 * j - i) : ℤ) +
          (Nat.choose m (2 * j - i + 1) : ℤ) := by
        have e1 : Nat.choose (m + 2) (2 * j - i + 1) =
            Nat.choose (m + 1) (2 * j - i) + Nat.choose (m + 1) (2 * j - i + 1) :=
          Nat.choose_succ_succ (m + 1) (2 * j - i)
        have e2 : Nat.choose (m + 1) (2 * j - i) =
            Nat.choose m (2 * j - i - 1) + Nat.choose m (2 * j - i) := by
          have hk : 2 * j - i = (2 * j - i - 1) + 1 := by omega
          conv_lhs => rw [hk, Nat.choose_succ_succ]
          rw [Nat.succ_eq_add_one, ← hk]
        have e3 : Nat.choose (m + 1) (2 * j - i + 1) =
            Nat.choose m (2 * j - i) + Nat.choose m (2 * j - i + 1) :=
          Nat.choose_succ_succ m (2 * j - i)
        exact_mod_cast (by omega : Nat.choose (m + 2) (2 * j - i + 1) =
          Nat.choose m (2 * j - i - 1) + 2 * Nat.choose m (2 * j - i) + Nat.choose m (2 * j - i + 1))
      rw [if_pos hj1, show m + 1 + 1 = m + 2 by omega, hsym1, hp_a]
      by_cases hj2 : j + 1 ≤ 2 * i
      · have hsym2 : Nat.choose (m + 1) (2 * i - j - 1) = Nat.choose (m + 1) (2 * j - i + 1) := by
          rw [show m + 1 = i + j by omega, ← Nat.choose_symm (by omega : 2 * j - i + 1 ≤ i + j)]
          congr 1; omega
        rw [if_pos hj2, hsym2, hp2]; ring
      · rw [if_neg hj2]
        have hz1 : Nat.choose m (2 * j - i) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have hz2 : Nat.choose m (2 * j - i + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hz1, hz2]; push_cast; ring
    · have hgt : 2 * i < j := by omega
      have hz0 : Nat.choose m (2 * j - i - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have hz1 : Nat.choose m (2 * j - i) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have hz2 : Nat.choose m (2 * j - i + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [if_neg hj1, if_neg (by omega), hz0, hz1, hz2]; simp
  · -- Case i = 2j or 2j < i
    by_cases h2 : i = 2 * j
    · subst h2
      have hk0 : 2 * j - 2 * j = 0 := by omega
      have hk1 : 2 * j - (2 * j - 1) = 1 := by omega
      rw [hk0, sum_range_zero, if_pos (show 2 * j ≤ 2 * j by omega),
          if_pos (show 2 * j - 1 ≤ 2 * j by omega), if_neg (by omega)]
      have hj_pos : 1 ≤ j := by omega
      rw [hk1, sum_range_one]
      have hj1 : j ≤ 2 * (2 * j) := by omega
      have hj2 : j + 1 ≤ 2 * (2 * j) := by omega
      rw [if_pos hj1, if_pos hj2]
      have hs1 : Nat.choose (m + 1 + 1) (2 * (2 * j) - j) = Nat.choose (m + 2) 1 := by
        rw [show m + 1 + 1 = m + 2 by omega, show 2 * (2 * j) - j = m + 2 - 1 by omega,
            Nat.choose_symm (by omega : 1 ≤ m + 2)]
      have hs2 : Nat.choose (m + 1) (2 * (2 * j) - j - 1) = Nat.choose (m + 1) 1 := by
        rw [show 2 * (2 * j) - j - 1 = m + 1 - 1 by omega,
            Nat.choose_symm (by omega : 1 ≤ m + 1)]
      rw [hs1, hs2, Nat.choose_one_right, Nat.choose_one_right, Nat.choose_zero_right,
          Nat.choose_zero_right, Nat.choose_one_right]
      push_cast; ring
    · -- 2j + 1 ≤ i: all sums are 0!
      have hk0 : 2 * j - i = 0 := by omega
      have hk1 : 2 * j - (i - 1) = 0 := by omega
      rw [hk0, hk1, sum_range_zero, if_neg (show ¬ i ≤ 2 * j by omega), if_neg (by omega)]
      by_cases h3 : i - 1 = 2 * j
      · rw [if_pos (by omega)]
        have hj1 : j ≤ 2 * i := by omega
        have hj2 : j + 1 ≤ 2 * i := by omega
        rw [if_pos hj1, if_pos hj2]
        have hs1 : Nat.choose (m + 1 + 1) (2 * i - j) = 1 := by
          rw [show 2 * i - j = m + 1 + 1 by omega, Nat.choose_self]
        have hs2 : Nat.choose (m + 1) (2 * i - j - 1) = 1 := by
          rw [show 2 * i - j - 1 = m + 1 by omega, Nat.choose_self]
        rw [hs1, hs2, Nat.choose_zero_right]; push_cast; ring
      · rw [if_neg (by omega)]
        have h1z : (if j ≤ 2 * i then (Nat.choose (m + 1 + 1) (2 * i - j) : ℤ) else 0) = 0 := by
          split_ifs with h
          · simp [Nat.choose_eq_zero_of_lt (show m + 1 + 1 < 2 * i - j by omega)]
          · rfl
        have h2z : (if j + 1 ≤ 2 * i then (Nat.choose (m + 1) (2 * i - j - 1) : ℤ) else 0) = 0 := by
          split_ifs with h
          · simp [Nat.choose_eq_zero_of_lt (show m + 1 < 2 * i - j - 1 by omega)]
          · rfl
        rw [h1z, h2z]; ring

private def wMat (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    (if j.1 ≤ 2 * i.1 then (Nat.choose (i.1 + j.1 + 1) (2 * i.1 - j.1) : ℤ) else 0) +
    (if j.1 + 1 ≤ 2 * i.1 then (Nat.choose (i.1 + j.1) (2 * i.1 - j.1 - 1) : ℤ) else 0)

private lemma B_fn_zero_row (j : ℕ) : B_fn 0 j = if j = 0 then 0 else (2 : ℤ) ^ j := by
  by_cases hj : j = 0
  · subst hj
    simp only [B_fn, ↓reduceIte, mul_zero, Nat.sub_zero, zero_add, range_zero, sum_empty, zero_sub,
      neg_eq_zero]
    refine sum_eq_zero fun t ht => ?_
    simp only [mem_filter, mem_range] at ht; omega
  · rw [B_fn_eq_sym 0 j, if_pos (by omega), if_neg hj]
    have hsum : ∑ t ∈ range (2 * j), (Nat.choose j t : ℤ) = (2 : ℤ) ^ j := by
      have : ∑ t ∈ range (2 * j), (Nat.choose j t : ℤ) = ∑ t ∈ range (j + 1), (Nat.choose j t : ℤ) := by
        symm; apply sum_subset (range_mono (by omega))
        intro t ht hn; rw [mem_range] at ht hn
        simp [Nat.choose_eq_zero_of_lt (show j < t by omega)]
      rw [this]; exact_mod_cast Nat.sum_range_choose j
    have hc0 : Nat.choose j (2 * j) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp only [Nat.sub_zero, zero_add, hsum, hc0, Nat.cast_zero, add_zero]; ring

private lemma skew_det_eq_zero_of_odd {n : ℕ} (hodd : n % 2 = 1) (M : Matrix (Fin n) (Fin n) ℤ)
    (hskew : M.transpose = -M) : M.det = 0 := by
  have h1 : M.det = (-M).det := by rw [← hskew, Matrix.det_transpose]
  have h2 : (-M).det = (-1 : ℤ) ^ n * M.det := by
    rw [Matrix.det_neg, Fintype.card_fin]
  have hneg : (-1 : ℤ) ^ n = -1 := by
    rw [show n = 2 * (n / 2) + 1 by omega, pow_succ, pow_mul]; norm_num
  rw [h2, hneg] at h1; omega

-- Main Part 3 theorem: T_n^2 = (wMat n).det for ALL n ≥ 1!
theorem bsum_sq_eq_det_wMat (n : ℕ) (hn : 1 ≤ n) :
    (bsum n (rootSlice n)) ^ 2 = (wMat n).det := by
  let N := 2 * n + 1
  let B : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => B_fn i.1 j.1
  let B_bord : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := Matrix.of fun i j =>
    bordAt n B_fn (fun k => (2 : ℤ) ^ k) i.1 j.1
  have hB_skew : B.transpose = -B := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply, B]
    have hi : 2 * i.1 < N := by omega
    have hj : 2 * j.1 < N := by omega
    rw [← skewA_eq_B hi hj, ← skewA_eq_B hj hi]
    exact skewA_skew A_entry N j.1 i.1
  have hBb_skew : B_bord.transpose = -B_bord := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply, B_bord]
    have hx : i.1 < n → 2 * i.1 < N := fun h => by omega
    have hy : j.1 < n → 2 * j.1 < N := fun h => by omega
    by_cases h1 : i.1 < n <;> by_cases h2 : j.1 < n
    · simp only [bordAt, h1.ne, h2.ne, ↓reduceIte]
      rw [← skewA_eq_B (hx h1) (hy h2), ← skewA_eq_B (hy h2) (hx h1)]
      exact skewA_skew A_entry N j.1 i.1
    · simp [bordAt, show j.1 = n by omega, h1.ne]
    · simp [bordAt, show i.1 = n by omega, h2.ne]
    · simp [bordAt, show i.1 = n by omega, show j.1 = n by omega]
  -- Row-elimination matrix E : Fin n × Fin n with 1 on diag, -2 on subdiag (det E = 1!)
  let E : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j =>
    if i.1 = j.1 then 1 else if i.1 = j.1 + 1 then -2 else 0
  have hdetE : E.det = 1 := by
    have htri : E.BlockTriangular OrderDual.toDual := by
      intro i j hij
      have hlt : i.1 < j.1 := hij
      simp [E, hlt.ne, show i.1 ≠ j.1 + 1 by omega]
    rw [Matrix.det_of_isLowerTriangular E (by intro i j hij; exact htri hij)]
    refine prod_eq_one fun i _ => by simp [E]
  -- Define the three matrices sharing rows 1..n-1 = wMat n, differing only in row 0:
  let M_e0 : Matrix (Fin n) (Fin n) ℤ := wMat n
  let M_pow : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.updateRow (wMat n) ⟨0, by omega⟩ (fun j => (2 : ℤ) ^ j.1)
  let M_B0 : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.updateRow (wMat n) ⟨0, by omega⟩ (fun j => B_fn 0 j.1)
  -- Linearity in row 0: det M_pow = det M_e0 + det M_B0!
  have hrow0 : (fun j : Fin n => (2 : ℤ) ^ j.1) =
      (fun j => wMat n ⟨0, by omega⟩ j) + (fun j => B_fn 0 j.1) := by
    ext j
    simp only [Pi.add_apply, wMat, Matrix.of_apply, B_fn_zero_row]
    by_cases hj : j.1 = 0 <;> simp [hj]
  have hlin : M_pow.det = M_e0.det + M_B0.det := by
    dsimp only [M_pow, M_e0, M_B0]
    rw [hrow0, Matrix.det_updateRow_add]
    congr 1; congr 1; ext i j
    by_cases hi : i = ⟨0, by omega⟩
    · subst hi; simp
    · simp [hi]
  -- Sign-flip diagonal matrix D : 1 at row 0, -1 at rows 1..n-1 (det D = (-1)^(n-1))
  let D : Matrix (Fin n) (Fin n) ℤ := Matrix.diagonal fun i => if i.1 = 0 then (1 : ℤ) else -1
  have hdetD : D.det = (-1 : ℤ) ^ (n - 1) := by
    rw [Matrix.det_diagonal]
    have hfilt : ∏ i : Fin n, (if i.1 = 0 then (1 : ℤ) else -1) =
        ∏ i ∈ univ.filter (fun i : Fin n => i.1 ≠ 0), (-1 : ℤ) := by
      rw [← prod_filter_mul_prod_filter_not univ (fun i : Fin n => i.1 ≠ 0)]
      have h1 : ∏ i ∈ univ.filter (fun i : Fin n => i.1 ≠ 0), (if i.1 = 0 then (1 : ℤ) else -1) =
          ∏ i ∈ univ.filter (fun i : Fin n => i.1 ≠ 0), (-1 : ℤ) :=
        prod_congr rfl fun i hi => if_neg (mem_filter.mp hi).2
      have h2 : ∏ i ∈ univ.filter (fun i : Fin n => ¬ i.1 ≠ 0), (if i.1 = 0 then (1 : ℤ) else -1) = 1 :=
        prod_eq_one fun i hi => by have := (mem_filter.mp hi).2; push Not at this; simp [this]
      rw [h1, h2, mul_one]
    rw [hfilt, prod_const]
    congr 1
    have hcard0 : (univ.filter (fun i : Fin n => i.1 ≠ 0)) = univ.erase ⟨0, by omega⟩ := by
      ext i; simp [Fin.ext_iff]
    rw [hcard0, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  -- Compute E * B = D * M_B0!
  have hEB : E * B = D * M_B0 := by
    ext i j
    simp only [Matrix.mul_apply, E, B, D, M_B0, Matrix.of_apply]
    by_cases hi0 : i.1 = 0
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi_eq, sum_eq_single ⟨0, by omega⟩]
      · simp [Matrix.diagonal_apply, Matrix.updateRow_self]
      · intro k _ hk
        have hkne : (0 : ℕ) ≠ k.1 := fun h => hk (Fin.ext h.symm)
        have hkne2 : (0 : ℕ) ≠ k.1 + 1 := by omega
        simp [hkne]
      · intro h; exact absurd (mem_univ _) h
    · have hi_ne : i ≠ ⟨0, by omega⟩ := fun h => hi0 (congrArg Fin.val h)
      have hi1 : 1 ≤ i.1 := Nat.pos_of_ne_zero hi0
      let ip : Fin n := ⟨i.1 - 1, by omega⟩
      have hne_ip : i ≠ ip := fun h => by have := congrArg Fin.val h; dsimp [ip] at this; omega
      have hsum : ∑ k : Fin n, (if i.1 = k.1 then (1 : ℤ) else if i.1 = k.1 + 1 then -2 else 0) * B_fn k.1 j.1 =
          B_fn i.1 j.1 - 2 * B_fn (i.1 - 1) j.1 := by
        have hpart : ∀ k : Fin n,
            (if i.1 = k.1 then (1 : ℤ) else if i.1 = k.1 + 1 then -2 else 0) * B_fn k.1 j.1 =
            (if k = i then B_fn i.1 j.1 else 0) + (if k = ip then -2 * B_fn (i.1 - 1) j.1 else 0) := by
          intro k
          by_cases h1 : k = i
          · subst h1; simp [hne_ip]
          · by_cases h2 : k = ip
            · subst h2
              have hv : ip.1 = i.1 - 1 := rfl
              rw [if_neg h1, if_pos rfl, hv, if_neg (show i.1 ≠ i.1 - 1 by omega),
                  if_pos (show i.1 = i.1 - 1 + 1 by omega), zero_add]
            · have hk1 : i.1 ≠ k.1 := fun e => h1 (Fin.ext e.symm)
              have hk2 : i.1 ≠ k.1 + 1 := fun e => h2 (Fin.ext (by dsimp [ip]; omega))
              simp [h1, h2, hk1, hk2]
        simp only [hpart, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]; ring
      rw [hsum, B_fn_pascal_step hi1]
      simp only [Matrix.diagonal_apply, ite_mul, neg_one_mul, zero_mul, sum_ite_eq,
        mem_univ, ↓reduceIte, if_neg hi0, Matrix.updateRow_ne hi_ne, wMat, Matrix.of_apply]
  have hdetB : B.det = (-1 : ℤ) ^ (n - 1) * M_B0.det := by
    have := congrArg Matrix.det hEB
    rw [Matrix.det_mul, Matrix.det_mul, hdetE, one_mul, hdetD] at this
    exact this
  -- Compute det B_bord = (-1)^(n-1) * M_pow.det!
  have hdetBb : B_bord.det = (-1 : ℤ) ^ (n - 1) * M_pow.det := by
    let Eb : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := Matrix.of fun i j =>
      if i.1 = j.1 then 1 else if i.1 < n ∧ i.1 = j.1 + 1 then -2 else 0
    have hdetEb : Eb.det = 1 := by
      rw [Matrix.det_of_isLowerTriangular Eb (by
        intro i j hij; have hlt : i.1 < j.1 := hij
        simp [Eb, hlt.ne, show ¬ (i.1 < n ∧ i.1 = j.1 + 1) by omega])]
      refine prod_eq_one fun i _ => by simp [Eb]
    have hprod_bord := congrArg Matrix.det (rfl : Eb * B_bord = Eb * B_bord)
    rw [Matrix.det_mul, hdetEb, one_mul] at hprod_bord
    -- Last column of Eb * B_bord has ONLY entry (0, n) = 1!
    have hlast_col : ∀ i : Fin (n + 1), (Eb * B_bord) i (Fin.last n) = if i = 0 then 1 else 0 := by
      intro i
      simp only [Matrix.mul_apply, Eb, B_bord, Matrix.of_apply, Fin.val_last]
      by_cases hi0 : i.1 = 0
      · have hi_eq : i = 0 := Fin.ext hi0
        rw [hi_eq, sum_eq_single 0]
        · simp [bordAt, show (0 : ℕ) ≠ n by omega]
        · intro k _ hk
          have hkne : (0 : ℕ) ≠ k.1 := fun h => hk (Fin.ext h.symm)
          have hkne2 : (0 : ℕ) ≠ k.1 + 1 := by omega
          simp [hkne]
        · intro h; exact absurd (mem_univ _) h
      · have hi_ne : i ≠ 0 := fun h => hi0 (congrArg Fin.val h)
        rw [if_neg hi_ne]
        by_cases hin : i.1 < n
        · let ip : Fin (n + 1) := ⟨i.1 - 1, by omega⟩
          have hne_ip : i ≠ ip := fun h => by have := congrArg Fin.val h; dsimp [ip] at this; omega
          have hsum : ∑ k : Fin (n + 1),
              (if i.1 = k.1 then (1 : ℤ) else if i.1 < n ∧ i.1 = k.1 + 1 then -2 else 0) *
                bordAt n B_fn (fun t => (2 : ℤ) ^ t) k.1 n =
              (2 : ℤ) ^ i.1 - 2 * (2 : ℤ) ^ (i.1 - 1) := by
            have hpart : ∀ k : Fin (n + 1),
                (if i.1 = k.1 then (1 : ℤ) else if i.1 < n ∧ i.1 = k.1 + 1 then -2 else 0) *
                  bordAt n B_fn (fun t => (2 : ℤ) ^ t) k.1 n =
                (if k = i then (2 : ℤ) ^ i.1 else 0) + (if k = ip then -2 * (2 : ℤ) ^ (i.1 - 1) else 0) := by
              intro k
              by_cases h1 : k = i
              · subst h1; simp [bordAt, hin.ne, hne_ip]
              · by_cases h2 : k = ip
                · subst h2
                  have hv : ip.1 = i.1 - 1 := rfl
                  rw [if_neg h1, if_pos rfl, hv, if_neg (show i.1 ≠ i.1 - 1 by omega),
                      if_pos ⟨hin, show i.1 = i.1 - 1 + 1 by omega⟩, zero_add]
                  simp only [bordAt, show i.1 - 1 ≠ n by omega, ↓reduceIte]
                · have hk1 : i.1 ≠ k.1 := fun e => h1 (Fin.ext e.symm)
                  have hk2 : i.1 ≠ k.1 + 1 := fun e => h2 (Fin.ext (by dsimp [ip]; omega))
                  simp [h1, h2, hk1, hk2]
            simp only [hpart, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]; ring
          rw [hsum, show (2 : ℤ) ^ i.1 = 2 * (2 : ℤ) ^ (i.1 - 1) by
            have he : i.1 = (i.1 - 1) + 1 := by omega
            conv_lhs => rw [he, pow_succ]
            ring]
          ring
        · have hieq : i.1 = n := by omega
          rw [sum_eq_single (Fin.last n)]
          · simp [bordAt, hieq]
          · intro k _ hk; have : k.1 ≠ n := fun h => hk (Fin.ext h)
            simp [hieq, show n ≠ k.1 from this.symm]
          · intro h; exact absurd (mem_univ _) h
    -- Expand (Eb * B_bord).det along last column!
    rw [show B_bord.det = (Eb * B_bord).det by rw [Matrix.det_mul, hdetEb, one_mul]]
    rw [Matrix.det_succ_column (Eb * B_bord) (Fin.last n), sum_eq_single 0]
    · simp only [Fin.val_zero, Fin.val_last, zero_add, hlast_col 0, ↓reduceIte, mul_one]
      have hsub_eq : (Eb * B_bord).submatrix (0 : Fin (n + 1)).succAbove (Fin.last n).succAbove =
          Matrix.of fun i j : Fin n =>
            if h : i.1 = n - 1 then -(2 : ℤ) ^ j.1
            else (D * M_B0) ⟨i.1 + 1, by have := i.2; omega⟩ j := by
        ext i j
        simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Fin.succAbove_last, Matrix.mul_apply,
          Eb, B_bord, Matrix.of_apply, D, M_B0]
        by_cases hil : i.1 = n - 1
        · rw [dif_pos hil, sum_eq_single (Fin.last n)]
          · have hsn : i.succ.1 = n := by have := i.2; simp only [Fin.val_succ]; omega
            simp only [hsn, Fin.val_last, ↓reduceIte, bordAt, Fin.val_castSucc, j.isLt.ne, one_mul]
          · intro k _ hk
            have hsn : i.succ.1 = n := by have := i.2; simp only [Fin.val_succ]; omega
            have hkn : k.1 ≠ n := fun h => hk (Fin.ext h)
            rw [if_neg (by omega : i.succ.1 ≠ k.1), if_neg (by omega : ¬ (i.succ.1 < n ∧ i.succ.1 = k.1 + 1)), zero_mul]
          · intro h; exact absurd (mem_univ _) h
        · rw [dif_neg hil]
          have hlt : i.succ.1 < n := by simp only [Fin.val_succ]; have := i.2; omega
          let ip : Fin (n + 1) := ⟨i.1, by omega⟩
          have hne_ip : i.succ ≠ ip := fun h => by have := congrArg Fin.val h; simp [ip] at this
          have hsum : ∑ k : Fin (n + 1),
              (if i.succ.1 = k.1 then (1 : ℤ) else if i.succ.1 < n ∧ i.succ.1 = k.1 + 1 then -2 else 0) *
                bordAt n B_fn (fun t => (2 : ℤ) ^ t) k.1 j.castSucc.1 =
              B_fn (i.1 + 1) j.1 - 2 * B_fn i.1 j.1 := by
            have hpart : ∀ k : Fin (n + 1),
                (if i.succ.1 = k.1 then (1 : ℤ) else if i.succ.1 < n ∧ i.succ.1 = k.1 + 1 then -2 else 0) *
                  bordAt n B_fn (fun t => (2 : ℤ) ^ t) k.1 j.castSucc.1 =
                (if k = i.succ then B_fn (i.1 + 1) j.1 else 0) + (if k = ip then -2 * B_fn i.1 j.1 else 0) := by
              intro k
              by_cases h1 : k = i.succ
              · subst h1
                rw [if_pos rfl, if_pos rfl, if_neg hne_ip, add_zero, one_mul]
                simp only [bordAt, Fin.val_succ, Fin.val_castSucc, if_neg (by omega : i.1 + 1 ≠ n), if_neg j.isLt.ne]
              · by_cases h2 : k = ip
                · subst h2
                  have hne_si : i.succ.1 ≠ ip.1 := fun e => by simp [ip] at e
                  have heq_si : i.succ.1 = ip.1 + 1 := by simp [ip]
                  rw [if_neg h1, if_pos rfl, if_neg hne_si, if_pos ⟨hlt, heq_si⟩, zero_add]
                  simp only [bordAt, ip, Fin.val_castSucc, if_neg i.isLt.ne, if_neg j.isLt.ne]
                · have hk1 : i.succ.1 ≠ k.1 := fun e => h1 (Fin.ext e.symm)
                  have hk2 : i.succ.1 ≠ k.1 + 1 := fun e => h2 (Fin.ext (by dsimp [ip]; simp at e; omega))
                  simp only [h1, h2, hk1, hk2, and_false, ↓reduceIte, zero_mul, add_zero]
            simp only [hpart, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]; ring
          rw [hsum, show B_fn (i.1 + 1) j.1 - 2 * B_fn i.1 j.1 =
              B_fn (i.1 + 1) j.1 - 2 * B_fn (i.1 + 1 - 1) j.1 from rfl,
              B_fn_pascal_step (by omega : 1 ≤ i.1 + 1)]
          have hne0_s : (⟨i.1 + 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ :=
            fun h => by have := congrArg Fin.val h; dsimp at this; omega
          simp only [Matrix.diagonal_apply, ite_mul, neg_one_mul, zero_mul, sum_ite_eq,
            mem_univ, ↓reduceIte, Matrix.updateRow_ne hne0_s, if_neg (show i.1 + 1 ≠ 0 by omega),
            wMat, Matrix.of_apply]
      rw [hsub_eq]
      -- Cyclic shift row n-1 to row 0: sign is (-1)^(n-1); negate all rows: sign is (-1)^n!
      let rotEquiv : Equiv.Perm (Fin n) :=
        Equiv.ofBijective (fun i : Fin n => (⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n)) (by
          have hinj : Function.Injective (fun i : Fin n => (⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n)) := by
            intro a b h; have hv := congrArg Fin.val h; dsimp at hv
            by_cases ha : a.1 + 1 < n <;> by_cases hb : b.1 + 1 < n
            · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv; exact Fin.ext (by omega)
            · rw [Nat.mod_eq_of_lt ha, show b.1 + 1 = n by omega, Nat.mod_self] at hv; omega
            · rw [show a.1 + 1 = n by omega, Nat.mod_self, Nat.mod_eq_of_lt hb] at hv; omega
            · exact Fin.ext (by omega)
          exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩)
      have hcyc : (Matrix.of fun i j : Fin n =>
            if h : i.1 = n - 1 then -(2 : ℤ) ^ j.1
            else (D * M_B0) ⟨i.1 + 1, by have := i.2; omega⟩ j) =
          -(M_pow.submatrix rotEquiv id) := by
        ext i j
        simp only [Matrix.of_apply, Matrix.neg_apply, Matrix.submatrix_apply, id_eq,
          M_pow, M_B0, Matrix.diagonal_mul, D]
        by_cases hil : i.1 = n - 1
        · rw [dif_pos hil]
          have hmod : (i.1 + 1) % n = 0 := by rw [show i.1 + 1 = n by omega, Nat.mod_self]
          have heq0 : rotEquiv i = ⟨0, by omega⟩ := Fin.ext hmod
          rw [heq0, Matrix.updateRow_self]
        · rw [dif_neg hil]
          have hmod : (i.1 + 1) % n = i.1 + 1 := Nat.mod_eq_of_lt (by have := i.2; omega)
          have hne0' : (⟨i.1 + 1, by have := i.2; omega⟩ : Fin n) ≠ ⟨0, by omega⟩ :=
            fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have heq_r : rotEquiv i = ⟨i.1 + 1, by have := i.2; omega⟩ := Fin.ext hmod
          rw [heq_r, Matrix.updateRow_ne hne0', Matrix.updateRow_ne hne0']
          simp only [show i.1 + 1 ≠ 0 by omega, ↓reduceIte, neg_one_mul]
      rw [hcyc, Matrix.det_neg, Fintype.card_fin, Matrix.det_permute]
      have hsign_cyc : Equiv.Perm.sign rotEquiv = (-1 : ℤˣ) ^ (n - 1) := by
        have hfin : rotEquiv = finRotate n := by
          ext i
          cases n with
          | zero => omega
          | succ m =>
            simp only [rotEquiv]
            by_cases h : i.1 < m
            · change (i.1 + 1) % (m + 1) = (finRotate (m + 1) i).1
              have hilt : i < Fin.last m := by show i.1 < m; exact h
              rw [finRotate_apply, Nat.mod_eq_of_lt (by omega : i.1 + 1 < m + 1), Fin.val_add_one_of_lt hilt]
            · have hi_eq : i.1 = m := by omega
              change (i.1 + 1) % (m + 1) = (finRotate (m + 1) i).1
              rw [finRotate_apply, show i.1 + 1 = m + 1 by omega, Nat.mod_self,
                  show i = Fin.last m from Fin.ext hi_eq]
              simp [Fin.add_def]
        rw [hfin]
        exact sign_finRotate n
      rw [hsign_cyc]
      have hpow_tot : (-1 : ℤ) ^ n * (-1 : ℤ) ^ n * ((-1 : ℤ) ^ (n - 1)) = (-1 : ℤ) ^ (n - 1) := by
        have hnn : (-1 : ℤ) ^ n * (-1 : ℤ) ^ n = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        rw [hnn, one_mul]
      push_cast; linear_combination M_pow.det * hpow_tot
    · intro i _ hi; simp [hlast_col i, hi]
    · intro h; exact absurd (mem_univ _) h
  -- Now finish BOTH parities using Stembridge + pfOn_sq_eq_det_int + skew_det_eq_zero_of_odd!
  rw [bsum_rootSlice_eq_sumMinors]
  have hstem := stembridge_minor_summation A_entry (2 * n + 1) (range n) n (fun x hx => mem_range.mp hx)
  rw [hstem]
  by_cases hev : n % 2 = 0
  · rw [card_range, if_pos hev]
    have hsq := pfOn_sq_eq_det_int (M := skewA A_entry (2 * n + 1)) (s := range n)
      (by rw [card_range]; exact hev) (skewA_diag _ _) (skewA_skew _ _)
    rw [hsq]
    have hdet_eq : (Matrix.of fun i j : range n => skewA A_entry (2 * n + 1) i.1 j.1).det = B.det := by
      let e : Fin n ≃ range n :=
        { toFun := fun i => ⟨i.1, mem_range.mpr i.2⟩
          invFun := fun i => ⟨i.1, mem_range.mp i.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Matrix.det_reindex_self e.symm]
      congr 1; ext i j
      have hi_lt : (e.symm.symm i).1 < n := mem_range.mp (e.symm.symm i).2
      have hj_lt : (e.symm.symm j).1 < n := mem_range.mp (e.symm.symm j).2
      exact skewA_eq_B (by omega) (by omega)
    rw [hdet_eq, hdetB]
    have hBb_zero : B_bord.det = 0 := skew_det_eq_zero_of_odd (by omega) B_bord hBb_skew
    have hpow_zero : M_pow.det = 0 := by
      have hneg1 : (-1 : ℤ) ^ (n - 1) = -1 := by
        rw [show n - 1 = 2 * (n / 2 - 1) + 1 by omega, pow_succ, pow_mul]; norm_num
      rw [hdetBb, hneg1] at hBb_zero; omega
    have hMB0 : M_B0.det = -M_e0.det := by linarith [hlin, hpow_zero]
    have hneg1 : (-1 : ℤ) ^ (n - 1) = -1 := by
      rw [show n - 1 = 2 * (n / 2 - 1) + 1 by omega, pow_succ, pow_mul]; norm_num
    rw [hneg1, hMB0]; ring
  · have hodd : n % 2 = 1 := by omega
    rw [card_range, if_neg hev]
    have hsq := pfOn_sq_eq_det_int
      (M := bordAt n (skewA A_entry (2 * n + 1)) (rowSumA A_entry (2 * n + 1)))
      (s := insert n (range n))
      (by rw [card_insert_of_notMem (by simp), card_range]; omega)
      (bordAt_diag _ _ _ (skewA_diag _ _)) (bordAt_skew _ _ _ (skewA_skew _ _))
    rw [hsq]
    have hdet_eq : (Matrix.of fun (i j : ↥(insert n (range n))) =>
          bordAt n (skewA A_entry (2 * n + 1)) (rowSumA A_entry (2 * n + 1)) i.1 j.1).det =
        B_bord.det := by
      have hmem_iff : ∀ k : ℕ, k ∈ insert n (range n) ↔ k < n + 1 := fun k => by
        simp [mem_insert, mem_range]; omega
      let e : Fin (n + 1) ≃ ↥(insert n (range n)) :=
        { toFun := fun i => ⟨i.1, (hmem_iff i.1).mpr i.2⟩
          invFun := fun i => ⟨i.1, (hmem_iff i.1).mp i.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Matrix.det_reindex_self e.symm]
      congr 1; ext i j
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, Equiv.symm_symm,
        Equiv.coe_fn_mk, B_bord, e, bordAt]
      by_cases hi : i.1 = n <;> by_cases hj : j.1 = n
      · simp [hi, hj]
      · simp [hi, hj, A_entry_rowSum (by omega : 2 * j.1 < 2 * n + 1)]
      · simp [hi, hj, A_entry_rowSum (by omega : 2 * i.1 < 2 * n + 1)]
      · simp only [hi, hj, ↓reduceIte]
        have hi_lt : i.1 < n := by have := i.2; omega
        have hj_lt : j.1 < n := by have := j.2; omega
        exact skewA_eq_B (i := i.1) (j := j.1) (N := 2 * n + 1) (by omega) (by omega)
    rw [hdet_eq, hdetBb]
    have hB_zero : B.det = 0 := skew_det_eq_zero_of_odd hodd B hB_skew
    have hpos1 : (-1 : ℤ) ^ (n - 1) = 1 := by
      rw [show n - 1 = 2 * (n / 2) by omega, pow_mul]; norm_num
    have hMB0_zero : M_B0.det = 0 := by
      rw [hdetB, hpos1, one_mul] at hB_zero; exact hB_zero
    rw [hpos1, one_mul, hlin, hMB0_zero, add_zero]

end OMA.Proof_mo_256498_R2_H3



-- =========================================================================
-- Part 4 for mo-256498.R2.H3:
-- Desnanot-Jacobi (Dodgson condensation) + Krattenthaler determinant K_n(x, y)
-- + exact ratio for det(wMat n)
-- =========================================================================


namespace R2H3Part4

open Finset Matrix Polynomial

-- Helper embeddings for Desnanot-Jacobi submatrices on Fin (n + 2)
def dropFirst {n : ℕ} : Fin (n + 1) → Fin (n + 2) := Fin.succ
def dropLast {n : ℕ} : Fin (n + 1) → Fin (n + 2) := Fin.castSucc
def midIdx {n : ℕ} : Fin n → Fin (n + 2) := fun i => i.castSucc.succ

-- Reorder Fin (n + 2) into Fin 2 ⊕ Fin n putting 0 and last first
def splitEnds (n : ℕ) : Fin 2 ⊕ Fin n ≃ Fin (n + 2) where
  toFun := fun x => match x with
    | Sum.inl 0 => 0
    | Sum.inl 1 => Fin.last (n + 1)
    | Sum.inr i => midIdx i
  invFun := fun k =>
    if h0 : k = 0 then Sum.inl 0
    else if hL : k = Fin.last (n + 1) then Sum.inl 1
    else Sum.inr ⟨k.1 - 1, by
      have h1 : k.1 ≠ 0 := fun h => h0 (Fin.ext h)
      have h2 : k.1 ≠ n + 1 := fun h => hL (Fin.ext h)
      omega⟩
  left_inv := by
    rintro (a | i)
    · fin_cases a
      · simp
      · simp [Fin.ext_iff]
    · have h1 : midIdx i ≠ 0 := Fin.succ_ne_zero _
      have h2 : midIdx i ≠ Fin.last (n + 1) := by
        intro h
        have := congrArg Fin.val h
        simp [midIdx, Fin.last] at this
        omega
      simp [midIdx]
  right_inv := by
    intro k
    by_cases h0 : k = 0
    · simp [h0]
    · by_cases hL : k = Fin.last (n + 1)
      · simp [hL]
      · simp only [h0, hL, ↓reduceDIte]
        apply Fin.ext
        have h1 : k.1 ≠ 0 := fun h => h0 (Fin.ext h)
        simp only [midIdx, Fin.val_succ, Fin.val_castSucc]; omega

-- Adjugate entries at the 4 corners equal signed (n+1)x(n+1) minors
lemma adjugate_zero_zero {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) R) :
    M.adjugate 0 0 = (M.submatrix dropFirst dropFirst).det := by
  rw [Matrix.adjugate_apply]
  -- Expand det (updateRow M 0 (Pi.single 0 1)) along row 0
  rw [Matrix.det_succ_row_zero]
  rw [Finset.sum_eq_single (0 : Fin (n + 2))]
  · rw [Fin.val_zero, pow_zero, one_mul, Matrix.updateRow_self, Pi.single_eq_same, one_mul]
    congr 1
  · intro j _ hj
    simp [Matrix.updateRow_self, Pi.single_eq_of_ne hj]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma adjugate_last_last {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) R) :
    M.adjugate (Fin.last (n + 1)) (Fin.last (n + 1)) = (M.submatrix dropLast dropLast).det := by
  rw [Matrix.adjugate_apply]
  rw [Matrix.det_succ_row _ (Fin.last (n + 1))]
  rw [Finset.sum_eq_single (Fin.last (n + 1))]
  · simp only [Matrix.updateRow_self, Pi.single_eq_same, Fin.val_last]
    have hsign : (-1 : R) ^ ((n + 1) + (n + 1)) = 1 := by
      rw [← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [hsign, one_mul, one_mul]
    congr 1
    ext i j
    simp [dropLast, Matrix.submatrix_apply, Fin.succAbove_last]
  · intro j _ hj
    simp [Matrix.updateRow_self, Pi.single_eq_of_ne hj]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma adjugate_zero_last {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) R) :
    M.adjugate 0 (Fin.last (n + 1)) = (-1 : R) ^ (n + 1) * (M.submatrix dropLast dropFirst).det := by
  rw [Matrix.adjugate_apply]
  rw [Matrix.det_succ_row _ (Fin.last (n + 1))]
  rw [Finset.sum_eq_single (0 : Fin (n + 2))]
  · simp only [Matrix.updateRow_self, Pi.single_eq_same, Fin.val_last, Fin.val_zero, add_zero, mul_one]
    congr 2
    ext i j
    simp [dropLast, dropFirst, Matrix.submatrix_apply, Fin.succAbove_last, Fin.succAbove_zero]
  · intro j _ hj
    simp [Matrix.updateRow_self, Pi.single_eq_of_ne hj]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma adjugate_last_zero {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) R) :
    M.adjugate (Fin.last (n + 1)) 0 = (-1 : R) ^ (n + 1) * (M.submatrix dropFirst dropLast).det := by
  rw [Matrix.adjugate_apply]
  rw [Matrix.det_succ_row_zero]
  rw [Finset.sum_eq_single (Fin.last (n + 1))]
  · simp only [Matrix.updateRow_self, Pi.single_eq_same, Fin.val_last, mul_one]
    congr 2
    ext i j
    simp [dropFirst, dropLast, Matrix.submatrix_apply, Fin.succAbove_last]
  · intro j _ hj
    simp [Matrix.updateRow_self, Pi.single_eq_of_ne hj]
  · intro h; exact absurd (Finset.mem_univ _) h

-- Weak Desnanot-Jacobi (with an extra factor of M.det on both sides, valid over any CommRing)
lemma desnanot_jacobi_mul_det {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) R) :
    M.det * (M.det * (M.submatrix midIdx midIdx).det) =
    M.det * ((M.submatrix dropFirst dropFirst).det * (M.submatrix dropLast dropLast).det -
             (M.submatrix dropLast dropFirst).det * (M.submatrix dropFirst dropLast).det) := by
  let A := M.adjugate
  let e := splitEnds n
  -- Build B in the splitEnds basis: block lower-triangular [[A_ends, 0], [A_mid_ends, I]]
  let B : Matrix (Fin (n + 2)) (Fin (n + 2)) R := Matrix.of fun i j =>
    if j = 0 then A i 0
    else if j = Fin.last (n + 1) then A i (Fin.last (n + 1))
    else if i = j then 1 else 0
  have hB_block : B.submatrix e e =
      Matrix.fromBlocks
        (Matrix.of ![![A 0 0, A 0 (Fin.last (n + 1))],
                     ![A (Fin.last (n + 1)) 0, A (Fin.last (n + 1)) (Fin.last (n + 1))]])
        0
        (Matrix.of fun i (c : Fin 2) => if c = 0 then A (midIdx i) 0 else A (midIdx i) (Fin.last (n + 1)))
        1 := by
    ext (a | i) (b | j)
    · fin_cases a <;> fin_cases b <;>
        simp [B, e, splitEnds, Matrix.of_apply, Matrix.submatrix_apply]
    · have h1 : midIdx j ≠ 0 := Fin.succ_ne_zero _
      have h2 : midIdx j ≠ Fin.last (n + 1) := by
        intro h; have := congrArg Fin.val h; simp [midIdx, Fin.last] at this; omega
      fin_cases a
      · have h3 : (0 : Fin (n + 2)) ≠ midIdx j := h1.symm
        simp [B, e, splitEnds, Matrix.of_apply, h1, h2, h3]
      · have h3 : Fin.last (n + 1) ≠ midIdx j := h2.symm
        simp [B, e, splitEnds, Matrix.of_apply, h1, h2, h3]
    · fin_cases b <;> simp [B, e, splitEnds, Matrix.of_apply, Matrix.submatrix_apply]
    · have h1 : midIdx j ≠ 0 := Fin.succ_ne_zero _
      have h2 : midIdx j ≠ Fin.last (n + 1) := by
        intro h; have := congrArg Fin.val h; simp [midIdx, Fin.last] at this; omega
      have hinj : midIdx i = midIdx j ↔ i = j := by
        simp [midIdx, Fin.ext_iff]
      simp [B, e, splitEnds, h1, h2, hinj, Matrix.one_apply]
  have hdetB : B.det =
      (M.submatrix dropFirst dropFirst).det * (M.submatrix dropLast dropLast).det -
      (M.submatrix dropLast dropFirst).det * (M.submatrix dropFirst dropLast).det := by
    have hperm : B.det = (B.submatrix e e).det := (Matrix.det_submatrix_equiv_self e B).symm
    rw [hperm, hB_block, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, A, adjugate_zero_zero, adjugate_last_last, adjugate_zero_last, adjugate_last_zero]
    have hsq : (-1 : R) ^ (n + 1) * (-1 : R) ^ (n + 1) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    calc (M.submatrix dropFirst dropFirst).det * (M.submatrix dropLast dropLast).det -
          ((-1 : R) ^ (n + 1) * (M.submatrix dropLast dropFirst).det) *
            ((-1 : R) ^ (n + 1) * (M.submatrix dropFirst dropLast).det)
        = (M.submatrix dropFirst dropFirst).det * (M.submatrix dropLast dropLast).det -
          ((-1 : R) ^ (n + 1) * (-1 : R) ^ (n + 1)) *
            ((M.submatrix dropLast dropFirst).det * (M.submatrix dropFirst dropLast).det) := by ring
      _ = (M.submatrix dropFirst dropFirst).det * (M.submatrix dropLast dropLast).det -
          (M.submatrix dropLast dropFirst).det * (M.submatrix dropFirst dropLast).det := by
          rw [hsq, one_mul]
  -- Compute M * B column by column using M * A = M.det • 1
  have hMA : M * A = M.det • (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) R) := Matrix.mul_adjugate M
  have hMB_entry : ∀ i j : Fin (n + 2), (M * B) i j =
      if j = 0 then (if i = 0 then M.det else 0)
      else if j = Fin.last (n + 1) then (if i = Fin.last (n + 1) then M.det else 0)
      else M i j := by
    intro i j
    by_cases hj0 : j = 0
    · subst hj0
      have hcol : (M * B) i 0 = (M * A) i 0 := by
        simp only [Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ => by simp [B]
      rw [hcol, hMA]
      simp [Matrix.one_apply]
    · by_cases hjL : j = Fin.last (n + 1)
      · subst hjL
        have hcol : (M * B) i (Fin.last (n + 1)) = (M * A) i (Fin.last (n + 1)) := by
          simp only [Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ => by simp [B, hj0]
        rw [hcol, hMA]
        simp [hj0, Matrix.one_apply]
      · simp only [hj0, hjL, ↓reduceIte, Matrix.mul_apply]
        rw [Finset.sum_eq_single j]
        · simp [B, hj0, hjL]
        · intro k _ hkj; simp [B, hj0, hjL, hkj]
        · intro h; exact absurd (Finset.mem_univ _) h
  have hMB_block : (M * B).submatrix e e =
      Matrix.fromBlocks
        (Matrix.of ![![M.det, 0], ![0, M.det]])
        (Matrix.of fun (a : Fin 2) j => M (e (Sum.inl a)) (midIdx j))
        0
        (M.submatrix midIdx midIdx) := by
    ext (a | i) (b | j)
    · fin_cases a <;> fin_cases b
      · change (M * B) 0 0 = M.det
        exact (hMB_entry 0 0).trans (if_pos rfl)
      · change (M * B) 0 (Fin.last (n + 1)) = 0
        rw [hMB_entry 0 (Fin.last (n + 1))]; simp [Fin.ext_iff]
      · change (M * B) (Fin.last (n + 1)) 0 = 0
        rw [hMB_entry (Fin.last (n + 1)) 0]; simp [Fin.ext_iff]
      · change (M * B) (Fin.last (n + 1)) (Fin.last (n + 1)) = M.det
        rw [hMB_entry (Fin.last (n + 1)) (Fin.last (n + 1))]; simp
    · have h1 : midIdx j ≠ 0 := Fin.succ_ne_zero _
      have h2 : midIdx j ≠ Fin.last (n + 1) := by
        intro h; have := congrArg Fin.val h; simp [midIdx, Fin.last] at this; omega
      fin_cases a <;> simp [Matrix.submatrix_apply, hMB_entry, e, splitEnds, h1, h2]
    · have h1 : midIdx i ≠ 0 := Fin.succ_ne_zero _
      have h2 : midIdx i ≠ Fin.last (n + 1) := by
        intro h; have := congrArg Fin.val h; simp [midIdx, Fin.last] at this; omega
      fin_cases b
      · simp [Matrix.submatrix_apply, hMB_entry, e, splitEnds, h1]
      · simp [Matrix.submatrix_apply, hMB_entry, e, splitEnds, h2]
    · have h1 : midIdx j ≠ 0 := Fin.succ_ne_zero _
      have h2 : midIdx j ≠ Fin.last (n + 1) := by
        intro h; have := congrArg Fin.val h; simp [midIdx, Fin.last] at this; omega
      simp [Matrix.submatrix_apply, hMB_entry, e, splitEnds, h1, h2]
  have hdetMB : (M * B).det = M.det * (M.det * (M.submatrix midIdx midIdx).det) := by
    have hperm : (M * B).det = ((M * B).submatrix e e).det := (Matrix.det_submatrix_equiv_self e (M * B)).symm
    rw [hperm, hMB_block, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero, mul_assoc]
  rw [← hdetMB, Matrix.det_mul, hdetB]

-- Full Desnanot-Jacobi identity over any CommRing with IsDomain (via charpoly cancellation in R[X])
theorem desnanot_jacobi {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) R) :
    M.det * (M.submatrix midIdx midIdx).det =
    (M.submatrix dropFirst dropFirst).det * (M.submatrix dropLast dropLast).det -
    (M.submatrix dropLast dropFirst).det * (M.submatrix dropFirst dropLast).det := by
  let P : Matrix (Fin (n + 2)) (Fin (n + 2)) R[X] := Matrix.scalar (Fin (n + 2)) X - M.map C
  have hP_det_ne : P.det ≠ 0 := by
    have hch : P.det = M.charpoly := rfl
    rw [hch]
    exact M.charpoly_monic.ne_zero
  have hmul := desnanot_jacobi_mul_det P
  have heq : P.det * (P.submatrix midIdx midIdx).det =
      (P.submatrix dropFirst dropFirst).det * (P.submatrix dropLast dropLast).det -
      (P.submatrix dropLast dropFirst).det * (P.submatrix dropFirst dropLast).det :=
    mul_left_cancel₀ hP_det_ne hmul
  -- Evaluate at X = 0 using RingHom.map_det: evalRingHom 0 maps P to -M
  have hev := congrArg (Polynomial.evalRingHom (0 : R)) heq
  have hmap : ∀ {k : ℕ} (f g : Fin k → Fin (n + 2)),
      (P.submatrix f g).map (Polynomial.evalRingHom (0 : R)) = -(M.submatrix f g) := by
    intro k f g
    ext i j
    simp only [Matrix.map_apply, Matrix.submatrix_apply, P, Matrix.sub_apply,
      Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.neg_apply,
      Polynomial.coe_evalRingHom]
    split_ifs <;> simp
  have hdet_ev : ∀ {k : ℕ} (f g : Fin k → Fin (n + 2)),
      Polynomial.evalRingHom (0 : R) (P.submatrix f g).det = (-1 : R) ^ k * (M.submatrix f g).det := by
    intro k f g
    rw [RingHom.map_det, show (Polynomial.evalRingHom (0 : R)).mapMatrix (P.submatrix f g) =
      (P.submatrix f g).map (Polynomial.evalRingHom (0 : R)) from rfl, hmap, Matrix.det_neg, Fintype.card_fin]
  have hP0 : Polynomial.evalRingHom (0 : R) P.det = (-1 : R) ^ (n + 2) * M.det := by
    have h1 := hdet_ev id id
    simpa using h1
  simp only [map_mul, map_sub, hP0, hdet_ev] at hev
  have hsign1 : (-1 : R) ^ (n + 2) * (-1 : R) ^ n = 1 := by
    rw [← pow_add, show n + 2 + n = 2 * (n + 1) by omega, pow_mul, neg_one_sq, one_pow]
  have hsign2 : (-1 : R) ^ (n + 1) * (-1 : R) ^ (n + 1) = 1 := by
    rw [← pow_add, show n + 1 + (n + 1) = 2 * (n + 1) by omega, pow_mul, neg_one_sq, one_pow]
  calc M.det * (M.submatrix midIdx midIdx).det
      = ((-1 : R) ^ (n + 2) * (-1 : R) ^ n) * (M.det * (M.submatrix midIdx midIdx).det) := by
        rw [hsign1, one_mul]
    _ = ((-1 : R) ^ (n + 2) * M.det) * ((-1 : R) ^ n * (M.submatrix midIdx midIdx).det) := by ring
    _ = ((-1 : R) ^ (n + 1) * (M.submatrix dropFirst dropFirst).det) *
          ((-1 : R) ^ (n + 1) * (M.submatrix dropLast dropLast).det) -
        ((-1 : R) ^ (n + 1) * (M.submatrix dropLast dropFirst).det) *
          ((-1 : R) ^ (n + 1) * (M.submatrix dropFirst dropLast).det) := hev
    _ = ((-1 : R) ^ (n + 1) * (-1 : R) ^ (n + 1)) *
          ((M.submatrix dropFirst dropFirst).det * (M.submatrix dropLast dropLast).det -
           (M.submatrix dropLast dropFirst).det * (M.submatrix dropFirst dropLast).det) := by ring
    _ = (M.submatrix dropFirst dropFirst).det * (M.submatrix dropLast dropLast).det -
        (M.submatrix dropLast dropFirst).det * (M.submatrix dropFirst dropLast).det := by
        rw [hsign2, one_mul]

-- =========================================================================
-- Krattenthaler determinant K_n(x, y) via Amdeberhan's Dodgson condensation
-- =========================================================================

def invFact (k : ℤ) : ℚ :=
  if k < 0 then 0 else ((k.toNat.factorial : ℚ))⁻¹

def kratMat (n : ℕ) (x y : ℤ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j =>
    (((x + y + (i.1 : ℤ) + (j.1 : ℤ) - 1).toNat.factorial : ℚ)) *
      invFact (x + 2 * (i.1 : ℤ) - (j.1 : ℤ)) *
      invFact (y + 2 * (j.1 : ℤ) - (i.1 : ℤ))

def risingQ (a : ℤ) (k : ℕ) : ℚ :=
  ∏ r ∈ Finset.range k, ((a + (r : ℤ) : ℤ) : ℚ)

def kratTerm (x y : ℤ) (i : ℕ) : ℚ :=
  ((i.factorial : ℚ) * ((x + y + (i : ℤ) - 1).toNat.factorial : ℚ) *
    risingQ (2 * x + y + 2 * (i : ℤ)) i * risingQ (x + 2 * y + 2 * (i : ℤ)) i) /
  (((x + 2 * (i : ℤ)).toNat.factorial : ℚ) * ((y + 2 * (i : ℤ)).toNat.factorial : ℚ))

def kratFormula (n : ℕ) (x y : ℤ) : ℚ :=
  if n = 0 then 1
  else if x < 0 ∨ y < 0 then 0
  else ∏ i ∈ Finset.range n, kratTerm x y i

lemma risingQ_pos {a : ℤ} (ha : 0 < a) (k : ℕ) : 0 < risingQ a k := by
  unfold risingQ
  refine Finset.prod_pos fun r _ => ?_
  have : (0 : ℤ) < a + (r : ℤ) := by omega
  exact_mod_cast this

lemma kratTerm_pos {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 1 ≤ x + y) (i : ℕ) :
    0 < kratTerm x y i := by
  unfold kratTerm
  have h1 : (0 : ℚ) < (i.factorial : ℚ) := by exact_mod_cast Nat.factorial_pos i
  have h2 : (0 : ℚ) < ((x + y + (i : ℤ) - 1).toNat.factorial : ℚ) := by
    exact_mod_cast Nat.factorial_pos _
  have h3 : (0 : ℚ) < risingQ (2 * x + y + 2 * (i : ℤ)) i := by
    cases i with
    | zero => simp [risingQ]
    | succ k => exact risingQ_pos (by omega) _
  have h4 : (0 : ℚ) < risingQ (x + 2 * y + 2 * (i : ℤ)) i := by
    cases i with
    | zero => simp [risingQ]
    | succ k => exact risingQ_pos (by omega) _
  have h5 : (0 : ℚ) < ((x + 2 * (i : ℤ)).toNat.factorial : ℚ) := by
    exact_mod_cast Nat.factorial_pos _
  have h6 : (0 : ℚ) < ((y + 2 * (i : ℤ)).toNat.factorial : ℚ) := by
    exact_mod_cast Nat.factorial_pos _
  positivity

lemma kratFormula_pos {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 1 ≤ x + y) (n : ℕ) :
    0 < kratFormula n x y := by
  unfold kratFormula
  by_cases hn : n = 0
  · simp [hn]
  · have hnot : ¬ (x < 0 ∨ y < 0) := by omega
    simp only [hn, hnot, ↓reduceIte]
    exact Finset.prod_pos fun i _ => kratTerm_pos hx hy hxy i

lemma kratMat_det_of_neg {n : ℕ} (hn : 1 ≤ n) {x y : ℤ} (hneg : x < 0 ∨ y < 0) :
    (kratMat n x y).det = 0 := by
  rcases hneg with hx | hy
  · refine Matrix.det_eq_zero_of_row_eq_zero ⟨0, by omega⟩ fun j => ?_
    simp only [kratMat, Matrix.of_apply, invFact]
    have hlt : x + 2 * ((0 : ℕ) : ℤ) - (j.1 : ℤ) < 0 := by push_cast; omega
    simp only [hlt, ↓reduceIte, mul_zero, zero_mul]
  · refine Matrix.det_eq_zero_of_column_eq_zero ⟨0, by omega⟩ fun i => ?_
    simp only [kratMat, Matrix.of_apply, invFact]
    have hlt : y + 2 * ((0 : ℕ) : ℤ) - (i.1 : ℤ) < 0 := by push_cast; omega
    simp only [hlt, ↓reduceIte, mul_zero]

-- Submatrix shift identities for kratMat (n + 2) x y
lemma kratMat_submatrix_mid (n : ℕ) (x y : ℤ) :
    (kratMat (n + 2) x y).submatrix midIdx midIdx = kratMat n (x + 1) (y + 1) := by
  ext i j
  simp only [Matrix.submatrix_apply, kratMat, Matrix.of_apply, midIdx, Fin.val_succ, Fin.val_castSucc]
  have h1 : x + y + ((i.1 + 1 : ℕ) : ℤ) + ((j.1 + 1 : ℕ) : ℤ) - 1 =
      (x + 1) + (y + 1) + (i.1 : ℤ) + (j.1 : ℤ) - 1 := by push_cast; ring
  have h2 : x + 2 * ((i.1 + 1 : ℕ) : ℤ) - ((j.1 + 1 : ℕ) : ℤ) =
      (x + 1) + 2 * (i.1 : ℤ) - (j.1 : ℤ) := by push_cast; ring
  have h3 : y + 2 * ((j.1 + 1 : ℕ) : ℤ) - ((i.1 + 1 : ℕ) : ℤ) =
      (y + 1) + 2 * (j.1 : ℤ) - (i.1 : ℤ) := by push_cast; ring
  rw [h1, h2, h3]

lemma kratMat_submatrix_dropFirst_dropFirst (n : ℕ) (x y : ℤ) :
    (kratMat (n + 2) x y).submatrix dropFirst dropFirst = kratMat (n + 1) (x + 1) (y + 1) := by
  ext i j
  simp only [Matrix.submatrix_apply, kratMat, Matrix.of_apply, dropFirst, Fin.val_succ]
  have h1 : x + y + ((i.1 + 1 : ℕ) : ℤ) + ((j.1 + 1 : ℕ) : ℤ) - 1 =
      (x + 1) + (y + 1) + (i.1 : ℤ) + (j.1 : ℤ) - 1 := by push_cast; ring
  have h2 : x + 2 * ((i.1 + 1 : ℕ) : ℤ) - ((j.1 + 1 : ℕ) : ℤ) =
      (x + 1) + 2 * (i.1 : ℤ) - (j.1 : ℤ) := by push_cast; ring
  have h3 : y + 2 * ((j.1 + 1 : ℕ) : ℤ) - ((i.1 + 1 : ℕ) : ℤ) =
      (y + 1) + 2 * (j.1 : ℤ) - (i.1 : ℤ) := by push_cast; ring
  rw [h1, h2, h3]

lemma kratMat_submatrix_dropLast_dropLast (n : ℕ) (x y : ℤ) :
    (kratMat (n + 2) x y).submatrix dropLast dropLast = kratMat (n + 1) x y := by
  ext i j
  simp only [Matrix.submatrix_apply, kratMat, Matrix.of_apply, dropLast, Fin.val_castSucc]

lemma kratMat_submatrix_dropFirst_dropLast (n : ℕ) (x y : ℤ) :
    (kratMat (n + 2) x y).submatrix dropFirst dropLast = kratMat (n + 1) (x + 2) (y - 1) := by
  ext i j
  simp only [Matrix.submatrix_apply, kratMat, Matrix.of_apply, dropFirst, dropLast,
    Fin.val_succ, Fin.val_castSucc]
  have h1 : x + y + ((i.1 + 1 : ℕ) : ℤ) + (j.1 : ℤ) - 1 =
      (x + 2) + (y - 1) + (i.1 : ℤ) + (j.1 : ℤ) - 1 := by push_cast; ring
  have h2 : x + 2 * ((i.1 + 1 : ℕ) : ℤ) - (j.1 : ℤ) =
      (x + 2) + 2 * (i.1 : ℤ) - (j.1 : ℤ) := by push_cast; ring
  have h3 : y + 2 * (j.1 : ℤ) - ((i.1 + 1 : ℕ) : ℤ) =
      (y - 1) + 2 * (j.1 : ℤ) - (i.1 : ℤ) := by push_cast; ring
  rw [h1, h2, h3]

lemma kratMat_submatrix_dropLast_dropFirst (n : ℕ) (x y : ℤ) :
    (kratMat (n + 2) x y).submatrix dropLast dropFirst = kratMat (n + 1) (x - 1) (y + 2) := by
  ext i j
  simp only [Matrix.submatrix_apply, kratMat, Matrix.of_apply, dropFirst, dropLast,
    Fin.val_succ, Fin.val_castSucc]
  have h1 : x + y + (i.1 : ℤ) + ((j.1 + 1 : ℕ) : ℤ) - 1 =
      (x - 1) + (y + 2) + (i.1 : ℤ) + (j.1 : ℤ) - 1 := by push_cast; ring
  have h2 : x + 2 * (i.1 : ℤ) - ((j.1 + 1 : ℕ) : ℤ) =
      (x - 1) + 2 * (i.1 : ℤ) - (j.1 : ℤ) := by push_cast; ring
  have h3 : y + 2 * ((j.1 + 1 : ℕ) : ℤ) - (i.1 : ℤ) =
      (y + 2) + 2 * (j.1 : ℤ) - (i.1 : ℤ) := by push_cast; ring
  rw [h1, h2, h3]

-- Rising product step: risingQ a (k + 1) = a * risingQ (a + 1) k
lemma risingQ_succ_left (a : ℤ) (k : ℕ) :
    risingQ a (k + 1) = (a : ℚ) * risingQ (a + 1) k := by
  unfold risingQ
  rw [Finset.prod_range_succ']
  simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun r _ => ?_
  push_cast; ring

lemma toNat_factorial_succ {z : ℤ} (hz : 0 ≤ z) :
    (((z + 1).toNat.factorial : ℚ)) = ((z : ℚ) + 1) * ((z.toNat.factorial : ℚ)) := by
  have h1 : (z + 1).toNat = z.toNat + 1 := by omega
  rw [h1, Nat.factorial_succ]
  push_cast
  have h2 : (z.toNat : ℚ) = (z : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hz
  rw [h2]

-- Ratio 1: kratTerm x y (n + 1) / kratTerm (x + 1) (y + 1) n
lemma kratTerm_ratio {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 1 ≤ x + y) (n : ℕ) :
    kratTerm x y (n + 1) / kratTerm (x + 1) (y + 1) n =
    ((n : ℚ) + 1) * (2 * (x : ℚ) + (y : ℚ) + 2 * (n : ℚ) + 2) *
      ((x : ℚ) + 2 * (y : ℚ) + 2 * (n : ℚ) + 2) /
    (((x : ℚ) + (y : ℚ) + (n : ℚ) + 1) * ((x : ℚ) + 2 * (n : ℚ) + 2) *
      ((y : ℚ) + 2 * (n : ℚ) + 2)) := by
  unfold kratTerm
  have hfac_n : ((n + 1).factorial : ℚ) = ((n : ℚ) + 1) * (n.factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfac_xy : (((x + 1 + (y + 1) + (n : ℤ) - 1).toNat.factorial : ℚ)) =
      ((x : ℚ) + (y : ℚ) + (n : ℚ) + 1) * (((x + y + ((n + 1 : ℕ) : ℤ) - 1).toNat.factorial : ℚ)) := by
    have heq : x + 1 + (y + 1) + (n : ℤ) - 1 = (x + y + ((n + 1 : ℕ) : ℤ) - 1) + 1 := by push_cast; ring
    rw [heq, toNat_factorial_succ (by omega)]
    push_cast; ring
  have hfac_x : (((x + 2 * ((n + 1 : ℕ) : ℤ)).toNat.factorial : ℚ)) =
      ((x : ℚ) + 2 * (n : ℚ) + 2) * (((x + 1 + 2 * (n : ℤ)).toNat.factorial : ℚ)) := by
    have heq : x + 2 * ((n + 1 : ℕ) : ℤ) = (x + 1 + 2 * (n : ℤ)) + 1 := by push_cast; ring
    rw [heq, toNat_factorial_succ (by omega)]
    push_cast; ring
  have hfac_y : (((y + 2 * ((n + 1 : ℕ) : ℤ)).toNat.factorial : ℚ)) =
      ((y : ℚ) + 2 * (n : ℚ) + 2) * (((y + 1 + 2 * (n : ℤ)).toNat.factorial : ℚ)) := by
    have heq : y + 2 * ((n + 1 : ℕ) : ℤ) = (y + 1 + 2 * (n : ℤ)) + 1 := by push_cast; ring
    rw [heq, toNat_factorial_succ (by omega)]
    push_cast; ring
  have hr1 : risingQ (2 * x + y + 2 * ((n + 1 : ℕ) : ℤ)) (n + 1) =
      (2 * (x : ℚ) + (y : ℚ) + 2 * (n : ℚ) + 2) * risingQ (2 * (x + 1) + (y + 1) + 2 * (n : ℤ)) n := by
    rw [risingQ_succ_left]
    have h1 : (2 * x + y + 2 * ((n + 1 : ℕ) : ℤ)) + 1 = 2 * (x + 1) + (y + 1) + 2 * (n : ℤ) := by
      push_cast; ring
    rw [h1]; push_cast; ring
  have hr2 : risingQ (x + 2 * y + 2 * ((n + 1 : ℕ) : ℤ)) (n + 1) =
      ((x : ℚ) + 2 * (y : ℚ) + 2 * (n : ℚ) + 2) * risingQ ((x + 1) + 2 * (y + 1) + 2 * (n : ℤ)) n := by
    rw [risingQ_succ_left]
    have h1 : (x + 2 * y + 2 * ((n + 1 : ℕ) : ℤ)) + 1 = (x + 1) + 2 * (y + 1) + 2 * (n : ℤ) := by
      push_cast; ring
    rw [h1]; push_cast; ring
  rw [hfac_n, hfac_xy, hfac_x, hfac_y, hr1, hr2]
  have hpos1 : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have hpos2 : (((x + y + ((n + 1 : ℕ) : ℤ) - 1).toNat.factorial : ℚ)) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos _).ne'
  have hpos3 : (((x + 1 + 2 * (n : ℤ)).toNat.factorial : ℚ)) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos _).ne'
  have hpos4 : (((y + 1 + 2 * (n : ℤ)).toNat.factorial : ℚ)) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos _).ne'
  have hpos5 : risingQ (2 * (x + 1) + (y + 1) + 2 * (n : ℤ)) n ≠ 0 :=
    (risingQ_pos (by omega) n).ne'
  have hpos6 : risingQ ((x + 1) + 2 * (y + 1) + 2 * (n : ℤ)) n ≠ 0 :=
    (risingQ_pos (by omega) n).ne'
  have hpos7 : (x : ℚ) + (y : ℚ) + (n : ℚ) + 1 ≠ 0 := by
    have : (0 : ℤ) < x + y + (n : ℤ) + 1 := by omega
    exact_mod_cast this.ne'
  have hpos8 : (x : ℚ) + 2 * (n : ℚ) + 2 ≠ 0 := by
    have : (0 : ℤ) < x + 2 * (n : ℤ) + 2 := by omega
    exact_mod_cast this.ne'
  have hpos9 : (y : ℚ) + 2 * (n : ℚ) + 2 ≠ 0 := by
    have : (0 : ℤ) < y + 2 * (n : ℤ) + 2 := by omega
    exact_mod_cast this.ne'
  field_simp [hpos1, hpos2, hpos3, hpos4, hpos5, hpos6, hpos7, hpos8, hpos9]

-- Ratio 2: kratFormula (n+1) (x+2) (y-1) * kratFormula (n+1) (x-1) (y+2) /
--          (kratFormula (n+1) (x+1) (y+1) * kratFormula (n+1) x y)
lemma kratFormula_ratio2 {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 1 ≤ x + y) (n : ℕ) :
    (kratFormula (n + 1) (x + 2) (y - 1) * kratFormula (n + 1) (x - 1) (y + 2)) /
      (kratFormula (n + 1) (x + 1) (y + 1) * kratFormula (n + 1) x y) =
    ((x : ℚ) + (y : ℚ)) * (x : ℚ) * (y : ℚ) /
      (((x : ℚ) + (y : ℚ) + (n : ℚ) + 1) * ((x : ℚ) + 2 * (n : ℚ) + 2) *
        ((y : ℚ) + 2 * (n : ℚ) + 2)) := by
  by_cases hx0 : x = 0
  · subst hx0
    have h0 : kratFormula (n + 1) (-1) (y + 2) = 0 := by simp [kratFormula]
    simp [h0]
  · by_cases hy0 : y = 0
    · subst hy0
      have h0 : kratFormula (n + 1) (x + 2) (-1) = 0 := by simp [kratFormula]
      simp [h0]
    · have hx1 : 1 ≤ x := by omega
      have hy1 : 1 ≤ y := by omega
      -- Both numerator and denominator are finite products over range (n + 1); induct on n
      induction n with
      | zero =>
        have hnot1 : ¬ (x + 2 < 0 ∨ y - 1 < 0) := by omega
        have hnot2 : ¬ (x - 1 < 0 ∨ y + 2 < 0) := by omega
        have hnot3 : ¬ (x + 1 < 0 ∨ y + 1 < 0) := by omega
        have hnot4 : ¬ (x < 0 ∨ y < 0) := by omega
        simp only [kratFormula, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          hnot1, hnot2, hnot3, hnot4, kratTerm, risingQ,
          Nat.cast_zero, mul_zero, add_zero]
        have hxy1 : ((x + y + 1).toNat.factorial : ℚ) = ((x : ℚ) + (y : ℚ) + 1) * ((x + y).toNat.factorial : ℚ) := by
          have := toNat_factorial_succ (z := x + y) (by omega); push_cast at this; exact this
        have hxy0 : ((x + y).toNat.factorial : ℚ) = ((x : ℚ) + (y : ℚ)) * ((x + y - 1).toNat.factorial : ℚ) := by
          have := toNat_factorial_succ (z := x + y - 1) (by omega)
          simpa [sub_add_cancel] using this
        have hx2 : ((x + 2).toNat.factorial : ℚ) = ((x : ℚ) + 2) * ((x + 1).toNat.factorial : ℚ) := by
          have := toNat_factorial_succ (z := x + 1) (by omega)
          push_cast at this
          rw [show x + 1 + 1 = x + 2 by ring] at this
          rw [this]; ring
        have hx0' : ((x).toNat.factorial : ℚ) = (x : ℚ) * ((x - 1).toNat.factorial : ℚ) := by
          have := toNat_factorial_succ (z := x - 1) (by omega)
          simpa [sub_add_cancel] using this
        have hy2 : ((y + 2).toNat.factorial : ℚ) = ((y : ℚ) + 2) * ((y + 1).toNat.factorial : ℚ) := by
          have := toNat_factorial_succ (z := y + 1) (by omega)
          push_cast at this
          rw [show y + 1 + 1 = y + 2 by ring] at this
          rw [this]; ring
        have hy0' : ((y).toNat.factorial : ℚ) = (y : ℚ) * ((y - 1).toNat.factorial : ℚ) := by
          have := toNat_factorial_succ (z := y - 1) (by omega)
          simpa [sub_add_cancel] using this
        simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.factorial_zero, Nat.cast_one,
          one_mul, mul_one, Nat.cast_zero, add_zero, mul_zero]
        have ha : x + 2 + (y - 1) - 1 = x + y := by ring
        have hb : x - 1 + (y + 2) - 1 = x + y := by ring
        have hc : x + 1 + (y + 1) - 1 = x + y + 1 := by ring
        rw [ha, hb, hc, hxy1, hxy0, hx2, hx0', hy2, hy0']
        have hne1 : ((x + y - 1).toNat.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have hne2 : ((x + 1).toNat.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have hne3 : ((x - 1).toNat.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have hne4 : ((y + 1).toNat.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have hne5 : ((y - 1).toNat.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have hne6 : (x : ℚ) + (y : ℚ) + 1 ≠ 0 := by
          have : (0 : ℤ) < x + y + 1 := by omega
          exact_mod_cast this.ne'
        have hne7 : (x : ℚ) + 2 ≠ 0 := by
          have : (0 : ℤ) < x + 2 := by omega
          exact_mod_cast this.ne'
        have hne8 : (y : ℚ) + 2 ≠ 0 := by
          have : (0 : ℤ) < y + 2 := by omega
          exact_mod_cast this.ne'
        have hne9 : (x : ℚ) ≠ 0 := by exact_mod_cast hx0
        have hne10 : (y : ℚ) ≠ 0 := by exact_mod_cast hy0
        have hne11 : (x : ℚ) + (y : ℚ) ≠ 0 := by
          have : (0 : ℤ) < x + y := by omega
          exact_mod_cast this.ne'
        field_simp [hne1, hne2, hne3, hne4, hne5, hne6, hne7, hne8, hne9, hne10, hne11]
      | succ n ih =>
        -- Peel off the (n + 1)-th factor from all 4 products
        have hpeel : ∀ (a b : ℤ), 0 ≤ a → 0 ≤ b →
            kratFormula (n + 2) a b = kratFormula (n + 1) a b * kratTerm a b (n + 1) := by
          intro a b ha hb
          have hnot : ¬ (a < 0 ∨ b < 0) := by omega
          simp only [kratFormula, Nat.add_eq_zero_iff, one_ne_zero, OfNat.ofNat_ne_zero,
            and_false, ↓reduceIte, hnot, Finset.prod_range_succ]
        rw [hpeel (x + 2) (y - 1) (by omega) (by omega),
          hpeel (x - 1) (y + 2) (by omega) (by omega),
          hpeel (x + 1) (y + 1) (by omega) (by omega),
          hpeel x y hx hy]
        have hsplit :
            (kratFormula (n + 1) (x + 2) (y - 1) * kratTerm (x + 2) (y - 1) (n + 1) *
              (kratFormula (n + 1) (x - 1) (y + 2) * kratTerm (x - 1) (y + 2) (n + 1))) /
            (kratFormula (n + 1) (x + 1) (y + 1) * kratTerm (x + 1) (y + 1) (n + 1) *
              (kratFormula (n + 1) x y * kratTerm x y (n + 1))) =
            ((kratFormula (n + 1) (x + 2) (y - 1) * kratFormula (n + 1) (x - 1) (y + 2)) /
              (kratFormula (n + 1) (x + 1) (y + 1) * kratFormula (n + 1) x y)) *
            ((kratTerm (x + 2) (y - 1) (n + 1) * kratTerm (x - 1) (y + 2) (n + 1)) /
              (kratTerm (x + 1) (y + 1) (n + 1) * kratTerm x y (n + 1))) := by ring
        rw [hsplit, ih]
        -- Compute the single-factor ratio at i = n + 1
        set m : ℕ := n + 1
        have hterm_ratio :
            (kratTerm (x + 2) (y - 1) m * kratTerm (x - 1) (y + 2) m) /
              (kratTerm (x + 1) (y + 1) m * kratTerm x y m) =
            (((x : ℚ) + (y : ℚ) + (m : ℚ)) * ((x : ℚ) + 2 * (m : ℚ)) * ((y : ℚ) + 2 * (m : ℚ))) /
            (((x : ℚ) + (y : ℚ) + (m : ℚ) + 1) * ((x : ℚ) + 2 * (m : ℚ) + 2) *
              ((y : ℚ) + 2 * (m : ℚ) + 2)) := by
          unfold kratTerm
          have hr1a : 2 * (x + 2) + (y - 1) + 2 * (m : ℤ) = 2 * (x + 1) + (y + 1) + 2 * (m : ℤ) := by ring
          have hr1b : 2 * (x - 1) + (y + 2) + 2 * (m : ℤ) = 2 * x + y + 2 * (m : ℤ) := by ring
          have hr2a : (x + 2) + 2 * (y - 1) + 2 * (m : ℤ) = x + 2 * y + 2 * (m : ℤ) := by ring
          have hr2b : (x - 1) + 2 * (y + 2) + 2 * (m : ℤ) = (x + 1) + 2 * (y + 1) + 2 * (m : ℤ) := by ring
          have ha : x + 2 + (y - 1) + (m : ℤ) - 1 = x + y + (m : ℤ) := by ring
          have hb : x - 1 + (y + 2) + (m : ℤ) - 1 = x + y + (m : ℤ) := by ring
          have hc : x + 1 + (y + 1) + (m : ℤ) - 1 = x + y + (m : ℤ) + 1 := by ring
          rw [hr1a, hr1b, hr2a, hr2b, ha, hb, hc]
          have hxy1 : ((x + y + (m : ℤ) + 1).toNat.factorial : ℚ) =
              ((x : ℚ) + (y : ℚ) + (m : ℚ) + 1) * ((x + y + (m : ℤ)).toNat.factorial : ℚ) := by
            have := toNat_factorial_succ (z := x + y + (m : ℤ)) (by omega)
            push_cast at this ⊢; exact this
          have hxy0 : ((x + y + (m : ℤ)).toNat.factorial : ℚ) =
              ((x : ℚ) + (y : ℚ) + (m : ℚ)) * ((x + y + (m : ℤ) - 1).toNat.factorial : ℚ) := by
            have := toNat_factorial_succ (z := x + y + (m : ℤ) - 1) (by omega)
            simpa [sub_add_cancel] using this
          have hx2 : ((x + 2 + 2 * (m : ℤ)).toNat.factorial : ℚ) =
              ((x : ℚ) + 2 * (m : ℚ) + 2) * ((x + 1 + 2 * (m : ℤ)).toNat.factorial : ℚ) := by
            have heq : x + 2 + 2 * (m : ℤ) = (x + 1 + 2 * (m : ℤ)) + 1 := by ring
            rw [heq, toNat_factorial_succ (by omega)]; push_cast; ring
          have hx0' : ((x + 2 * (m : ℤ)).toNat.factorial : ℚ) =
              ((x : ℚ) + 2 * (m : ℚ)) * ((x - 1 + 2 * (m : ℤ)).toNat.factorial : ℚ) := by
            have heq : x + 2 * (m : ℤ) = (x - 1 + 2 * (m : ℤ)) + 1 := by ring
            rw [heq, toNat_factorial_succ (by omega)]; push_cast; ring
          have hy2 : ((y + 2 + 2 * (m : ℤ)).toNat.factorial : ℚ) =
              ((y : ℚ) + 2 * (m : ℚ) + 2) * ((y + 1 + 2 * (m : ℤ)).toNat.factorial : ℚ) := by
            have heq : y + 2 + 2 * (m : ℤ) = (y + 1 + 2 * (m : ℤ)) + 1 := by ring
            rw [heq, toNat_factorial_succ (by omega)]; push_cast; ring
          have hy0' : ((y + 2 * (m : ℤ)).toNat.factorial : ℚ) =
              ((y : ℚ) + 2 * (m : ℚ)) * ((y - 1 + 2 * (m : ℤ)).toNat.factorial : ℚ) := by
            have heq : y + 2 * (m : ℤ) = (y - 1 + 2 * (m : ℤ)) + 1 := by ring
            rw [heq, toNat_factorial_succ (by omega)]; push_cast; ring
          rw [hxy1, hxy0, hx2, hx0', hy2, hy0']
          have hne_m : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
          have hne_r1 : risingQ (2 * (x + 1) + (y + 1) + 2 * (m : ℤ)) m ≠ 0 := (risingQ_pos (by omega) m).ne'
          have hne_r2 : risingQ (2 * x + y + 2 * (m : ℤ)) m ≠ 0 := (risingQ_pos (by omega) m).ne'
          have hne_r3 : risingQ (x + 2 * y + 2 * (m : ℤ)) m ≠ 0 := (risingQ_pos (by omega) m).ne'
          have hne_r4 : risingQ ((x + 1) + 2 * (y + 1) + 2 * (m : ℤ)) m ≠ 0 := (risingQ_pos (by omega) m).ne'
          have hne_f1 : ((x + y + (m : ℤ) - 1).toNat.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
          have hne_f2 : ((x + 1 + 2 * (m : ℤ)).toNat.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
          have hne_f3 : ((x - 1 + 2 * (m : ℤ)).toNat.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
          have hne_f4 : ((y + 1 + 2 * (m : ℤ)).toNat.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
          have hne_f5 : ((y - 1 + 2 * (m : ℤ)).toNat.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
          have hne_p1 : (x : ℚ) + (y : ℚ) + (m : ℚ) ≠ 0 := by
            have : (0 : ℤ) < x + y + (m : ℤ) := by omega
            exact_mod_cast this.ne'
          have hne_p2 : (x : ℚ) + (y : ℚ) + (m : ℚ) + 1 ≠ 0 := by
            have : (0 : ℤ) < x + y + (m : ℤ) + 1 := by omega
            exact_mod_cast this.ne'
          have hne_p3 : (x : ℚ) + 2 * (m : ℚ) ≠ 0 := by
            have : (0 : ℤ) < x + 2 * (m : ℤ) := by omega
            exact_mod_cast this.ne'
          have hne_p4 : (x : ℚ) + 2 * (m : ℚ) + 2 ≠ 0 := by
            have : (0 : ℤ) < x + 2 * (m : ℤ) + 2 := by omega
            exact_mod_cast this.ne'
          have hne_p5 : (y : ℚ) + 2 * (m : ℚ) ≠ 0 := by
            have : (0 : ℤ) < y + 2 * (m : ℤ) := by omega
            exact_mod_cast this.ne'
          have hne_p6 : (y : ℚ) + 2 * (m : ℚ) + 2 ≠ 0 := by
            have : (0 : ℤ) < y + 2 * (m : ℤ) + 2 := by omega
            exact_mod_cast this.ne'
          field_simp [hne_m, hne_r1, hne_r2, hne_r3, hne_r4, hne_f1, hne_f2, hne_f3, hne_f4, hne_f5,
            hne_p1, hne_p2, hne_p3, hne_p4, hne_p5, hne_p6]
        rw [hterm_ratio]
        have hne_a : (x : ℚ) + (y : ℚ) + (n : ℚ) + 1 ≠ 0 := by
          have : (0 : ℤ) < x + y + (n : ℤ) + 1 := by omega
          exact_mod_cast this.ne'
        have hne_b : (x : ℚ) + 2 * (n : ℚ) + 2 ≠ 0 := by
          have : (0 : ℤ) < x + 2 * (n : ℤ) + 2 := by omega
          exact_mod_cast this.ne'
        have hne_c : (y : ℚ) + 2 * (n : ℚ) + 2 ≠ 0 := by
          have : (0 : ℤ) < y + 2 * (n : ℤ) + 2 := by omega
          exact_mod_cast this.ne'
        have hne_d : (x : ℚ) + (y : ℚ) + ((n + 1 : ℕ) : ℚ) + 1 ≠ 0 := by
          have : (0 : ℤ) < x + y + ((n + 1 : ℕ) : ℤ) + 1 := by omega
          exact_mod_cast this.ne'
        have hne_e : (x : ℚ) + 2 * ((n + 1 : ℕ) : ℚ) + 2 ≠ 0 := by
          have : (0 : ℤ) < x + 2 * ((n + 1 : ℕ) : ℤ) + 2 := by omega
          exact_mod_cast this.ne'
        have hne_f : (y : ℚ) + 2 * ((n + 1 : ℕ) : ℚ) + 2 ≠ 0 := by
          have : (0 : ℤ) < y + 2 * ((n + 1 : ℕ) : ℤ) + 2 := by omega
          exact_mod_cast this.ne'
        have hm_cast : (m : ℚ) = (n : ℚ) + 1 := by simp [m]
        rw [hm_cast]

        field_simp [hne_a, hne_b, hne_c, hne_d, hne_e, hne_f]
        ring

-- Dodgson condensation identity for kratFormula
lemma kratFormula_dodgson {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 1 ≤ x + y) (n : ℕ) :
    kratFormula (n + 2) x y * kratFormula n (x + 1) (y + 1) =
    kratFormula (n + 1) (x + 1) (y + 1) * kratFormula (n + 1) x y -
    kratFormula (n + 1) (x + 2) (y - 1) * kratFormula (n + 1) (x - 1) (y + 2) := by
  have hden_ne : kratFormula (n + 1) (x + 1) (y + 1) * kratFormula (n + 1) x y ≠ 0 :=
    mul_ne_zero (kratFormula_pos (by omega) (by omega) (by omega) (n + 1)).ne'
      (kratFormula_pos hx hy hxy (n + 1)).ne'
  have hr1 : (kratFormula (n + 2) x y * kratFormula n (x + 1) (y + 1)) /
      (kratFormula (n + 1) (x + 1) (y + 1) * kratFormula (n + 1) x y) =
      kratTerm x y (n + 1) / kratTerm (x + 1) (y + 1) n := by
    have hnot1 : ¬ (x < 0 ∨ y < 0) := by omega
    have hnot2 : ¬ (x + 1 < 0 ∨ y + 1 < 0) := by omega
    have hf1 : kratFormula (n + 2) x y = kratFormula (n + 1) x y * kratTerm x y (n + 1) := by
      simp [kratFormula, hnot1, Finset.prod_range_succ]
    have hf2 : kratFormula (n + 1) (x + 1) (y + 1) = kratFormula n (x + 1) (y + 1) * kratTerm (x + 1) (y + 1) n := by
      by_cases hn0 : n = 0
      · subst hn0; simp [kratFormula, hnot2]
      · simp [kratFormula, hnot2, hn0, Finset.prod_range_succ]
    rw [hf1, hf2]
    have h1 : kratFormula (n + 1) x y ≠ 0 := (kratFormula_pos hx hy hxy (n + 1)).ne'
    have h2 : kratFormula n (x + 1) (y + 1) ≠ 0 := (kratFormula_pos (by omega) (by omega) (by omega) n).ne'
    have h3 : kratTerm (x + 1) (y + 1) n ≠ 0 := (kratTerm_pos (by omega) (by omega) (by omega) n).ne'
    field_simp [h1, h2, h3]
  have hsum : (kratFormula (n + 2) x y * kratFormula n (x + 1) (y + 1)) /
        (kratFormula (n + 1) (x + 1) (y + 1) * kratFormula (n + 1) x y) +
      (kratFormula (n + 1) (x + 2) (y - 1) * kratFormula (n + 1) (x - 1) (y + 2)) /
        (kratFormula (n + 1) (x + 1) (y + 1) * kratFormula (n + 1) x y) = 1 := by
    rw [hr1, kratTerm_ratio hx hy hxy n, kratFormula_ratio2 hx hy hxy n]
    have hne1 : (x : ℚ) + (y : ℚ) + (n : ℚ) + 1 ≠ 0 := by
      have : (0 : ℤ) < x + y + (n : ℤ) + 1 := by omega
      exact_mod_cast this.ne'
    have hne2 : (x : ℚ) + 2 * (n : ℚ) + 2 ≠ 0 := by
      have : (0 : ℤ) < x + 2 * (n : ℤ) + 2 := by omega
      exact_mod_cast this.ne'
    have hne3 : (y : ℚ) + 2 * (n : ℚ) + 2 ≠ 0 := by
      have : (0 : ℤ) < y + 2 * (n : ℤ) + 2 := by omega
      exact_mod_cast this.ne'
    field_simp [hne1, hne2, hne3]
    ring
  rw [← add_div, div_eq_one_iff_eq hden_ne] at hsum
  linarith

-- Main Krattenthaler determinant theorem via strong induction + Desnanot-Jacobi
theorem det_kratMat_eq_kratFormula :
    ∀ (n : ℕ) (x y : ℤ), 1 ≤ x + y → (kratMat n x y).det = kratFormula n x y := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y hxy
    match n with
    | 0 => simp [kratFormula]
    | 1 =>
      by_cases hneg : x < 0 ∨ y < 0
      · rw [kratMat_det_of_neg le_rfl hneg]
        simp [kratFormula, hneg]
      · simp only [kratMat, Matrix.det_fin_one, Matrix.of_apply, Fin.val_zero, Nat.cast_zero,
          add_zero, mul_zero, sub_zero, invFact, kratFormula, one_ne_zero, hneg, ↓reduceIte,
          Finset.prod_range_one, kratTerm, risingQ, Finset.prod_range_zero, Nat.factorial_zero,
          Nat.cast_one, one_mul, mul_one]
        have hx : ¬ x < 0 := fun h => hneg (Or.inl h)
        have hy : ¬ y < 0 := fun h => hneg (Or.inr h)
        simp only [hx, hy, ↓reduceIte]
        ring
    | m + 2 =>
      by_cases hneg : x < 0 ∨ y < 0
      · rw [kratMat_det_of_neg (by omega) hneg]
        simp [kratFormula, hneg]
      · have hx : 0 ≤ x := by omega
        have hy : 0 ≤ y := by omega
        have hdj := desnanot_jacobi (kratMat (m + 2) x y)
        rw [kratMat_submatrix_mid, kratMat_submatrix_dropFirst_dropFirst,
          kratMat_submatrix_dropLast_dropLast, kratMat_submatrix_dropLast_dropFirst,
          kratMat_submatrix_dropFirst_dropLast] at hdj
        rw [ih m (by omega) (x + 1) (y + 1) (by omega),
          ih (m + 1) (by omega) (x + 1) (y + 1) (by omega),
          ih (m + 1) (by omega) x y hxy,
          ih (m + 1) (by omega) (x - 1) (y + 2) (by omega),
          ih (m + 1) (by omega) (x + 2) (y - 1) (by omega)] at hdj
        have hform := kratFormula_dodgson hx hy hxy m
        have hmid_ne : kratFormula m (x + 1) (y + 1) ≠ 0 :=
          (kratFormula_pos (by omega) (by omega) (by omega) m).ne'
        have hmul_eq : (kratMat (m + 2) x y).det * kratFormula m (x + 1) (y + 1) =
            kratFormula (m + 2) x y * kratFormula m (x + 1) (y + 1) := by
          linarith [hdj, hform]
        exact mul_right_cancel₀ hmid_ne hmul_eq

-- =========================================================================
-- Corollary: exact determinant ratio for wMat n
-- =========================================================================

def wMat (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    (if j.1 ≤ 2 * i.1 then (Nat.choose (i.1 + j.1 + 1) (2 * i.1 - j.1) : ℤ) else 0) +
    (if j.1 + 1 ≤ 2 * i.1 then (Nat.choose (i.1 + j.1) (2 * i.1 - j.1 - 1) : ℤ) else 0)

lemma wMat_eq_scale_kratMat (n : ℕ) (i j : Fin n) :
    ((wMat n i j : ℤ) : ℚ) = (3 * (i.1 : ℚ) + 1) * kratMat n 0 1 i j := by
  simp only [wMat, kratMat, Matrix.of_apply, invFact]
  have ha : (0 : ℤ) + 1 + (i.1 : ℤ) + (j.1 : ℤ) - 1 = ((i.1 + j.1 : ℕ) : ℤ) := by push_cast; ring
  rw [ha, Int.toNat_natCast]
  by_cases h1 : j.1 ≤ 2 * i.1
  · by_cases h2 : i.1 ≤ 2 * j.1 + 1
    · have hnot1 : ¬ (0 + 2 * (i.1 : ℤ) - (j.1 : ℤ) < 0) := by omega
      have hnot2 : ¬ (1 + 2 * (j.1 : ℤ) - (i.1 : ℤ) < 0) := by omega
      have ht1 : (0 + 2 * (i.1 : ℤ) - (j.1 : ℤ)).toNat = 2 * i.1 - j.1 := by omega
      have ht2 : (1 + 2 * (j.1 : ℤ) - (i.1 : ℤ)).toNat = 2 * j.1 + 1 - i.1 := by omega
      simp only [h1, hnot1, hnot2, ↓reduceIte, ht1, ht2]
      have hchoose1 : (Nat.choose (i.1 + j.1 + 1) (2 * i.1 - j.1) : ℚ) =
          ((i.1 + j.1 + 1).factorial : ℚ) /
            (((2 * i.1 - j.1).factorial : ℚ) * ((2 * j.1 + 1 - i.1).factorial : ℚ)) := by
        have hle : 2 * i.1 - j.1 ≤ i.1 + j.1 + 1 := by omega
        have hsub : i.1 + j.1 + 1 - (2 * i.1 - j.1) = 2 * j.1 + 1 - i.1 := by omega
        rw [Nat.choose_eq_factorial_div_factorial hle, Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hle)
          (by exact_mod_cast (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)).ne'), hsub]
        push_cast; rfl
      by_cases h3 : j.1 + 1 ≤ 2 * i.1
      · simp only [h3, ↓reduceIte]
        have hchoose2 : (Nat.choose (i.1 + j.1) (2 * i.1 - j.1 - 1) : ℚ) =
            ((i.1 + j.1).factorial : ℚ) /
              (((2 * i.1 - j.1 - 1).factorial : ℚ) * ((2 * j.1 + 1 - i.1).factorial : ℚ)) := by
          have hle : 2 * i.1 - j.1 - 1 ≤ i.1 + j.1 := by omega
          have hsub : i.1 + j.1 - (2 * i.1 - j.1 - 1) = 2 * j.1 + 1 - i.1 := by omega
          rw [Nat.choose_eq_factorial_div_factorial hle, Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hle)
            (by exact_mod_cast (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)).ne'), hsub]
          push_cast; rfl
        push_cast
        rw [hchoose1, hchoose2]
        have hf1 : ((i.1 + j.1 + 1).factorial : ℚ) =
            ((i.1 : ℚ) + (j.1 : ℚ) + 1) * ((i.1 + j.1).factorial : ℚ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hf2 : ((2 * i.1 - j.1).factorial : ℚ) =
            (2 * (i.1 : ℚ) - (j.1 : ℚ)) * ((2 * i.1 - j.1 - 1).factorial : ℚ) := by
          have heq : 2 * i.1 - j.1 = (2 * i.1 - j.1 - 1) + 1 := by omega
          conv_lhs => rw [heq, Nat.factorial_succ]
          push_cast
          have hsub : ((2 * i.1 - j.1 - 1 : ℕ) : ℚ) = 2 * (i.1 : ℚ) - (j.1 : ℚ) - 1 := by
            have : (2 * i.1 - j.1 - 1) + j.1 + 1 = 2 * i.1 := by omega
            have hq : ((2 * i.1 - j.1 - 1 : ℕ) : ℚ) + (j.1 : ℚ) + 1 = 2 * (i.1 : ℚ) := by exact_mod_cast this
            linarith
          rw [hsub]; ring
        rw [hf1, hf2]
        have hne1 : ((2 * i.1 - j.1 - 1).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have hne2 : ((2 * j.1 + 1 - i.1).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have hne3 : (2 * (i.1 : ℚ) - (j.1 : ℚ)) ≠ 0 := by
          have : (0 : ℤ) < 2 * (i.1 : ℤ) - (j.1 : ℤ) := by omega
          exact_mod_cast this.ne'
        have hne3' : (i.1 : ℚ) * 2 - (j.1 : ℚ) ≠ 0 := fun h => hne3 (by linarith)
        field_simp [hne1, hne2, hne3, hne3']
        ring
      · -- 2 * i.1 = j.1
        have heq : j.1 = 2 * i.1 := by omega
        simp only [heq]
        push_cast
        have hsub1 : 2 * i.1 - 2 * i.1 = 0 := by omega
        have hsub2 : 2 * (2 * i.1) + 1 - i.1 = 3 * i.1 + 1 := by omega
        have hadd : i.1 + 2 * i.1 = 3 * i.1 := by omega
        rw [hsub1, hsub2, hadd, Nat.choose_zero_right]
        rw [if_neg (by omega : ¬ (2 * i.1 + 1 ≤ 2 * i.1))]
        have hf : ((3 * i.1 + 1).factorial : ℚ) = (3 * (i.1 : ℚ) + 1) * ((3 * i.1).factorial : ℚ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        rw [hf]
        have hne1 : ((3 * i.1).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have hne2 : (3 * (i.1 : ℚ) + 1) ≠ 0 := by positivity
        simp only [Nat.factorial_zero, Nat.cast_one, inv_one, mul_one, add_zero]
        field_simp [hne1, hne2]
    · -- i.1 > 2 * j.1 + 1: both sides are 0
      have hlt : 1 + 2 * (j.1 : ℤ) - (i.1 : ℤ) < 0 := by omega
      have hc1 : Nat.choose (i.1 + j.1 + 1) (2 * i.1 - j.1) = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      have hc2 : Nat.choose (i.1 + j.1) (2 * i.1 - j.1 - 1) = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      simp [hlt, hc1, hc2]
  · -- j.1 > 2 * i.1: both sides are 0
    have hnot3 : ¬ (j.1 + 1 ≤ 2 * i.1) := by omega
    have hlt : 0 + 2 * (i.1 : ℤ) - (j.1 : ℤ) < 0 := by omega
    simp only [h1, hnot3, hlt, ↓reduceIte, add_zero, mul_zero, zero_mul, Int.cast_zero]

lemma det_wMat_ratio (n : ℕ) :
    (wMat (n + 1)).det * ((∏ r ∈ Finset.range (n + 1), (n + 1 + r : ℕ) : ℕ) : ℤ) ^ 2 =
    (wMat n).det * ((∏ r ∈ Finset.range (n + 1), (2 * n + 1 + r : ℕ) : ℕ) : ℤ) ^ 2 := by
  -- Prove in ℚ using det_kratMat_eq_kratFormula
  suffices hq :
      ((wMat (n + 1)).det : ℚ) * ((∏ r ∈ Finset.range (n + 1), (n + 1 + r : ℕ) : ℕ) : ℚ) ^ 2 =
      ((wMat n).det : ℚ) * ((∏ r ∈ Finset.range (n + 1), (2 * n + 1 + r : ℕ) : ℕ) : ℚ) ^ 2 by
    exact_mod_cast hq
  have hdet_w : ∀ m : ℕ, ((wMat m).det : ℚ) =
      (∏ i ∈ Finset.range m, (3 * (i : ℚ) + 1)) * kratFormula m 0 1 := by
    intro m
    have hmap : ((wMat m).map (Int.castRingHom ℚ)) =
        Matrix.diagonal (fun i : Fin m => (3 * (i.1 : ℚ) + 1)) * kratMat m 0 1 := by
      ext i j
      simp [Matrix.diagonal_mul, wMat_eq_scale_kratMat]
    have h1 : ((wMat m).det : ℚ) = ((wMat m).map (Int.castRingHom ℚ)).det := by
      rw [show (wMat m).map (Int.castRingHom ℚ) = (Int.castRingHom ℚ).mapMatrix (wMat m) from rfl,
          ← RingHom.map_det]; rfl
    rw [h1, hmap, Matrix.det_mul, Matrix.det_diagonal, det_kratMat_eq_kratFormula m 0 1 (by omega)]
    congr 1
    exact Fin.prod_univ_eq_prod_range (fun i => (3 * (i : ℚ) + 1)) m
  rw [hdet_w (n + 1), hdet_w n]
  have hnot : ¬ ((0 : ℤ) < 0 ∨ (1 : ℤ) < 0) := by omega
  have hstep : kratFormula (n + 1) 0 1 = kratFormula n 0 1 * kratTerm 0 1 n := by
    by_cases hn0 : n = 0
    · subst hn0; simp [kratFormula]
    · simp [kratFormula, hn0, Finset.prod_range_succ]
  rw [hstep, Finset.prod_range_succ]
  -- Cancel common factor (∏ i ∈ range n, (3i+1)) * kratFormula n 0 1 and verify single-step identity
  suffices h1 :
      (3 * (n : ℚ) + 1) * kratTerm 0 1 n *
        ((∏ r ∈ Finset.range (n + 1), ((n + 1 + r : ℕ) : ℚ))) ^ 2 =
      ((∏ r ∈ Finset.range (n + 1), ((2 * n + 1 + r : ℕ) : ℚ))) ^ 2 by
    have hcast1 : ((∏ r ∈ Finset.range (n + 1), (n + 1 + r : ℕ) : ℕ) : ℚ) =
        ∏ r ∈ Finset.range (n + 1), ((n + 1 + r : ℕ) : ℚ) := by push_cast; rfl
    have hcast2 : ((∏ r ∈ Finset.range (n + 1), (2 * n + 1 + r : ℕ) : ℕ) : ℚ) =
        ∏ r ∈ Finset.range (n + 1), ((2 * n + 1 + r : ℕ) : ℚ) := by push_cast; rfl
    rw [hcast1, hcast2]
    linear_combination (∏ i ∈ Finset.range n, (3 * (i : ℚ) + 1)) * kratFormula n 0 1 * h1
  -- Relate rising products to factorials: (∏ r ∈ range k, (a + r)) * a! = (a + k)!
  have hprod_fac : ∀ a k : ℕ,
      (a.factorial : ℚ) * (∏ r ∈ Finset.range k, ((a + 1 + r : ℕ) : ℚ)) = ((a + k).factorial : ℚ) := by
    intro a k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ← mul_assoc, ih, ← add_assoc, Nat.factorial_succ]
      push_cast; ring
  have hr1 : risingQ (2 * 0 + 1 + 2 * (n : ℤ)) n =
      ∏ r ∈ Finset.range n, ((2 * n + 1 + r : ℕ) : ℚ) := by
    unfold risingQ
    refine Finset.prod_congr rfl fun r _ => by push_cast; ring
  have hr2 : risingQ (0 + 2 * 1 + 2 * (n : ℤ)) n =
      ∏ r ∈ Finset.range n, ((2 * n + 2 + r : ℕ) : ℚ) := by
    unfold risingQ
    refine Finset.prod_congr rfl fun r _ => by push_cast; ring
  have hris_top1 : ∏ r ∈ Finset.range (n + 1), ((2 * n + 1 + r : ℕ) : ℚ) =
      (3 * (n : ℚ) + 1) * ∏ r ∈ Finset.range n, ((2 * n + 1 + r : ℕ) : ℚ) := by
    rw [Finset.prod_range_succ, mul_comm]; push_cast; ring
  have hris_top2 : ∏ r ∈ Finset.range (n + 1), ((2 * n + 1 + r : ℕ) : ℚ) =
      (2 * (n : ℚ) + 1) * ∏ r ∈ Finset.range n, ((2 * n + 2 + r : ℕ) : ℚ) := by
    rw [Finset.prod_range_succ']
    simp only [add_zero]
    rw [mul_comm]
    congr 1
    · push_cast; ring
    · refine Finset.prod_congr rfl fun r _ => by push_cast; ring
  have hbot : (n.factorial : ℚ) * (∏ r ∈ Finset.range (n + 1), ((n + 1 + r : ℕ) : ℚ)) =
      ((2 * n + 1).factorial : ℚ) := by
    simpa [two_mul, add_assoc] using hprod_fac n (n + 1)
  have hfac_2n1 : ((2 * n + 1).factorial : ℚ) = (2 * (n : ℚ) + 1) * ((2 * n).factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  unfold kratTerm
  have h01 : ((0 : ℤ) + 1 + (n : ℤ) - 1).toNat = n := by omega
  have h02 : ((0 : ℤ) + 2 * (n : ℤ)).toNat = 2 * n := by omega
  have h03 : ((1 : ℤ) + 2 * (n : ℤ)).toNat = 2 * n + 1 := by omega
  rw [h01, h02, h03, hr1, hr2]
  have hne1 : ((2 * n).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hne2 : (2 * (n : ℚ) + 1) ≠ 0 := by positivity
  have hne3 : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  rw [hfac_2n1]
  have hbot_sq : (n.factorial : ℚ) ^ 2 * (∏ r ∈ Finset.range (n + 1), ((n + 1 + r : ℕ) : ℚ)) ^ 2 =
      ((2 * (n : ℚ) + 1) * ((2 * n).factorial : ℚ)) ^ 2 := by
    rw [← mul_pow, hbot, hfac_2n1]
  have htop_sq : (∏ r ∈ Finset.range (n + 1), ((2 * n + 1 + r : ℕ) : ℚ)) ^ 2 =
      (3 * (n : ℚ) + 1) * (2 * (n : ℚ) + 1) *
        (∏ r ∈ Finset.range n, ((2 * n + 1 + r : ℕ) : ℚ)) *
        (∏ r ∈ Finset.range n, ((2 * n + 2 + r : ℕ) : ℚ)) := by
    calc (∏ r ∈ Finset.range (n + 1), ((2 * n + 1 + r : ℕ) : ℚ)) ^ 2
        = (∏ r ∈ Finset.range (n + 1), ((2 * n + 1 + r : ℕ) : ℚ)) *
          (∏ r ∈ Finset.range (n + 1), ((2 * n + 1 + r : ℕ) : ℚ)) := sq _
      _ = ((3 * (n : ℚ) + 1) * ∏ r ∈ Finset.range n, ((2 * n + 1 + r : ℕ) : ℚ)) *
          ((2 * (n : ℚ) + 1) * ∏ r ∈ Finset.range n, ((2 * n + 2 + r : ℕ) : ℚ)) :=
          congrArg₂ (· * ·) hris_top1 hris_top2
      _ = _ := by ring
  rw [htop_sq]
  have hlhs : (3 * (n : ℚ) + 1) *
        ((n.factorial : ℚ) * (n.factorial : ℚ) *
          (∏ r ∈ Finset.range n, ((2 * n + 1 + r : ℕ) : ℚ)) *
          (∏ r ∈ Finset.range n, ((2 * n + 2 + r : ℕ) : ℚ)) /
          (((2 * n).factorial : ℚ) * ((2 * (n : ℚ) + 1) * ((2 * n).factorial : ℚ)))) *
        (∏ r ∈ Finset.range (n + 1), ((n + 1 + r : ℕ) : ℚ)) ^ 2 =
      (3 * (n : ℚ) + 1) * (∏ r ∈ Finset.range n, ((2 * n + 1 + r : ℕ) : ℚ)) *
        (∏ r ∈ Finset.range n, ((2 * n + 2 + r : ℕ) : ℚ)) *
        ((n.factorial : ℚ) ^ 2 * (∏ r ∈ Finset.range (n + 1), ((n + 1 + r : ℕ) : ℚ)) ^ 2) /
        (((2 * n).factorial : ℚ) * ((2 * (n : ℚ) + 1) * ((2 * n).factorial : ℚ))) := by ring
  rw [hlhs, hbot_sq]
  field_simp [hne1, hne2]

end R2H3Part4

namespace CountTSSCPP

open OMA.S_mo_256498

-- Credit: @MonMothma1ABY for the empty-cube argument.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c021a7e2f294f07db6803ac12d9b16a80569f153/reductions/mo-256498.R2.lean#L2106-L2115 (via LTS Wiki)
theorem empty : Nat.card (SelfComplementary (2*0)) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  constructor
  · constructor
    intro a b
    apply Subtype.ext
    apply Subtype.ext
    ext p
    exact Fin.elim0 p.val.1
  · exact ⟨⟨⟨∅, by simp⟩, fun p => Fin.elim0 p.val.1⟩⟩

/-- Identify the squared count directly with the determinant. -/
theorem square (n : ℕ) :
    (Nat.card (SelfComplementary (2*n)) : ℤ)^2 = (R2H3Part4.wMat n).det := by
  cases n with
  | zero => rw [empty, Nat.cast_one, one_pow, Matrix.det_isEmpty]
  | succ n =>
    rw [ordinary]
    exact OMA.Proof_mo_256498_R2_H3.bsum_sq_eq_det_wMat (n+1) (by omega)

/-- Taking nonnegative square roots gives a recurrence over natural numbers. -/
theorem adjacent (n : ℕ) :
    Nat.card (SelfComplementary (2*(n+1))) * (n+1).ascFactorial (n+1) =
    Nat.card (SelfComplementary (2*n)) * (2*n+1).ascFactorial (n+1) := by
  rw [Nat.ascFactorial_eq_prod_range, Nat.ascFactorial_eq_prod_range]
  apply Int.ofNat_inj.mp
  rw [Nat.cast_mul, Nat.cast_mul]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, square, square]
  exact R2H3Part4.det_wMat_ratio n

/-- Each factor moves up by one and the final factor contributes (2n)!. -/
lemma move (n : ℕ) :
    (∏ k ∈ range (n+1), (n+1+k).factorial) =
      (n+1).ascFactorial (n+1) * ((∏ k ∈ range n, (n+k).factorial) * (2*n).factorial) := by
  rw [Nat.ascFactorial_eq_prod_range, show 2*n = n+n by omega,
    ← prod_range_succ (fun k => (n+k).factorial) n, ← prod_mul_distrib]
  exact prod_congr rfl fun k _ => by
    rw [show n+1+k = n+k+1 by omega, Nat.factorial_succ]

theorem formula (n : ℕ) :
    Nat.card (SelfComplementary (2*n)) * (∏ k ∈ range n, (n+k).factorial) =
      ∏ k ∈ range n, (3*k+1).factorial := by
  induction n with
  | zero => rw [empty]; simp
  | succ n ih =>
    rw [move, ← mul_assoc, adjacent, prod_range_succ (fun k => (3*k+1).factorial) n, ← ih]
    have last : (2*n).factorial * (2*n+1).ascFactorial (n+1) = (3*n+1).factorial := by
      rw [Nat.factorial_mul_ascFactorial, show 2*n+(n+1)=3*n+1 by omega]
    rw [← last]
    ac_rfl

end CountTSSCPP

theorem OMA.solution : OMA.R_mo_256498_R1.H2 := CountTSSCPP.formula
