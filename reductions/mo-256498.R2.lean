import OMAStatements.S_mo_256498

-- Reduction mo-256498.R2 of "quantum" symmetric plane partitions beget alternating sign matrices?
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_256498_R2

open OMA.S_mo_256498 Polynomial Finset Function
open scoped Classical

/- We use the model by sorted orbits in the statement. A diagonal slice
of a downset gives nonintersecting tracks. Row multilinearity kills
collisions and evaluates the orbit polynomial as a sum of q-Pascal
minors. The middle cut of a self-complementary downset instead gives
a bounded triangular array. Its level sets give a second family of
paths and hence ordinary binomial minors. For alternating-sign
matrices the successive column sums are the states of an incidence
matrix.

The algebra at the end uses paired successive sizes. It removes the
common powers of 1 - X² before evaluation at -1.

Background: Okada's determinant approach to qTSPP, the q-product of
Koutschan, Kauers and Zeilberger (arXiv:1002.4384), and the Gog and
Magog path models discussed by Fischer (arXiv:1804.07054). -/
/- Each of the four problems concerns only explicit finite matrices.
For the two polynomial transitions, the indices at most m are idle
positions. They pad smaller minors to the common size m. The other
block is the q-Pascal matrix, with the weight of the descending steps.
The two transition laws have already had all common factors removed. -/

def H1 : Prop :=
  let Slice (m : ℕ) := Fin m → ℕ
  let channels (m B : ℕ) : Finset (Slice m) :=
    (Fintype.piFinset fun _ : Fin m => range (B+1)).filter StrictAnti
  let starts (m : ℕ) : Finset (Slice m) :=
    (channels m (m+m)).filter fun x => ∀ i, x i ≤ m → x i = m-i.val
  let gaussian : ℕ → ℕ → ℤ[X] :=
    Nat.rec (motive := fun _ => ℕ → ℤ[X]) (fun j => if j = 0 then 1 else 0)
      (fun _ p j => Nat.casesOn j 1 (fun k => X^(k+1)*p (k+1) + p k))
  let stair (j : ℕ) := ∑ k ∈ range j, (k+1)
  let kernel (m x d : ℕ) : ℤ[X] :=
    if x ≤ m then (if x = d then 1 else 0)
    else if d ≤ m then 0
    else X^(d-m+stair (x-m-1)) * gaussian (d-m-1) (x-m-1)
  let qpSum (m : ℕ) : ℤ[X] :=
    ∑ x ∈ starts m, ∑ d ∈ channels m (m+m),
      (Matrix.of fun i j => kernel m (x i) (d j)).det
  let factor (d : ℕ) : ℤ[X] := 1 - X^d
  let stripe (a k : ℕ) := ∏ r ∈ range k, factor (a+2*r)
  ∀ n : ℕ, qpSum (2*n+1) * stripe (2*n+1) (n+1) = qpSum (2*n) * stripe (4*n+2) (n+1)

def H2 : Prop :=
  let Slice (m : ℕ) := Fin m → ℕ
  let channels (m B : ℕ) : Finset (Slice m) :=
    (Fintype.piFinset fun _ : Fin m => range (B+1)).filter StrictAnti
  let starts (m : ℕ) : Finset (Slice m) :=
    (channels m (m+m)).filter fun x => ∀ i, x i ≤ m → x i = m-i.val
  let gaussian : ℕ → ℕ → ℤ[X] :=
    Nat.rec (motive := fun _ => ℕ → ℤ[X]) (fun j => if j = 0 then 1 else 0)
      (fun _ p j => Nat.casesOn j 1 (fun k => X^(k+1)*p (k+1) + p k))
  let stair (j : ℕ) := ∑ k ∈ range j, (k+1)
  let kernel (m x d : ℕ) : ℤ[X] :=
    if x ≤ m then (if x = d then 1 else 0)
    else if d ≤ m then 0
    else X^(d-m+stair (x-m-1)) * gaussian (d-m-1) (x-m-1)
  let qpSum (m : ℕ) : ℤ[X] :=
    ∑ x ∈ starts m, ∑ d ∈ channels m (m+m),
      (Matrix.of fun i j => kernel m (x i) (d j)).det
  let factor (d : ℕ) : ℤ[X] := 1 - X^d
  let stripe (a k : ℕ) := ∏ r ∈ range k, factor (a+2*r)
  ∀ n : ℕ, qpSum (2*n+2) * stripe (2*n+2) (n+1) = qpSum (2*n+1) * stripe (4*n+5) (n+1)

/- The third matrix has entries binom(i, d-i), with rows and
selected columns both in decreasing order. -/
def H3 : Prop :=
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
  let rising (a k : ℕ) : ℕ := ∏ r ∈ range k, (a+r)
  ∀ n : ℕ, bsum (n+1) (rootSlice (n+1)) * (rising (n+1) (n+1) : ℤ) =
    bsum n (rootSlice n) * (rising (2*n+1) (n+1) : ℤ)

/- The last matrix is a zero-one incidence matrix on finite sets.
Its relevant entry counts walks from the empty to the full set. -/
def H4 : Prop :=
  let edge {n : ℕ} (s t : Finset (Fin n)) : Prop :=
    t.card = s.card + 1 ∧ ∀ j : Fin n, (t.filter (· ≤ j)).card =
      (s.filter (· ≤ j)).card ∨ (t.filter (· ≤ j)).card = (s.filter (· ≤ j)).card + 1

  let transfer (n : ℕ) :
      Matrix (Finset (Fin n)) (Finset (Fin n)) ℕ :=
    Matrix.of fun s t => if edge s t then 1 else 0
  let ascents (n : ℕ) := (transfer n ^ n) ∅ univ
  let rising (a k : ℕ) : ℕ := ∏ r ∈ range k, (a+r)
  ∀ n : ℕ, ascents (n+1) * rising (n+1) (n+1) = ascents n * rising (2*n+1) (n+1)

section Correspondences

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma quantum (m : ℕ) : orbitEnumerator m = (
  let Slice (m : ℕ) := Fin m → ℕ
  let channels (m B : ℕ) : Finset (Slice m) :=
    (Fintype.piFinset fun _ : Fin m => range (B+1)).filter StrictAnti
  let starts (m : ℕ) : Finset (Slice m) :=
    (channels m (m+m)).filter fun x => ∀ i, x i ≤ m → x i = m-i.val
  let gaussian : ℕ → ℕ → ℤ[X] :=
    Nat.rec (motive := fun _ => ℕ → ℤ[X]) (fun j => if j = 0 then 1 else 0)
      (fun _ p j => Nat.casesOn j 1 (fun k => X^(k+1)*p (k+1) + p k))
  let stair (j : ℕ) := ∑ k ∈ range j, (k+1)
  let kernel (m x d : ℕ) : ℤ[X] :=
    if x ≤ m then (if x = d then 1 else 0)
    else if d ≤ m then 0
    else X^(d-m+stair (x-m-1)) * gaussian (d-m-1) (x-m-1)
  let qpSum (m : ℕ) : ℤ[X] :=
    ∑ x ∈ starts m, ∑ d ∈ channels m (m+m),
      (Matrix.of fun i j => kernel m (x i) (d j)).det
  qpSum m) := by
  /- Position r in row i on diagonal displacement t corresponds to
  the sorted orbit (i,i+r,i+r+t). -/
  let cell {m : ℕ} (i t : Fin m) (r : ℕ) (hb : i.val+r+t.val < m) : Orbit m :=
    ⟨(i, ⟨i.val+r, by omega⟩, ⟨i.val+r+t.val,hb⟩), by
      constructor <;> simp only [Fin.le_def] <;> omega⟩

  let seen {m : ℕ} (P : PlanePartition m) (i t : Fin m) (r : ℕ) : Prop :=
    ∃ hb : i.val+r+t.val < m, cell i t r hb ∈ P.val

  have earlier {m : ℕ} {P : PlanePartition m} {i t i' t' : Fin m}
      {r r' : ℕ} (h : seen P i t r)
      (h1 : i' ≤ i) (h2 : i'.val + r' ≤ i.val + r)
      (h3 : i'.val + r' + t'.val ≤ i.val + r + t.val) : seen P i' t' r' := by
    obtain ⟨hb,hc⟩ := h
    exact ⟨h3.trans_lt hb, P.property _ hc _ h1 h2 h3⟩

  have finiteRow {m : ℕ} (P : PlanePartition m) (i t : Fin m) :
      ∃ r, ¬ seen P i t r := by
    refine ⟨m, ?_⟩
    rintro ⟨hb,_⟩
    omega

  let height {m : ℕ} (P : PlanePartition m) (i t : Fin m) : ℕ :=
    Nat.find (finiteRow P i t)

  have below {m : ℕ} {P : PlanePartition m} {i t : Fin m} {r : ℕ} :
      r < height P i t ↔ seen P i t r := by
    constructor
    · intro h
      exact of_not_not (Nat.find_min (finiteRow P i t) h)
    · intro hr
      by_contra! h
      apply Nat.find_spec (finiteRow P i t)
      exact earlier hr le_rfl (Nat.add_le_add_left h _) (by change i.val + height P i t + t.val ≤ _; omega)

  /- Nonintersecting paths. At displacement t a path is either at zero
  and gone, or in the open positive chamber with strictly ordered labels.
  At each successive displacement it stays put or drops by one. -/
  let Paths (m : ℕ) :=
    {h : Fin m → Fin m → ℕ //
     (∀ i t, 0 < h i t → i.val + h i t + t.val ≤ m) ∧
     (∀ i j t, i ≤ j → 0 < h j t → j.val + h j t ≤ i.val + h i t) ∧
     (∀ i s t, s ≤ t → h i t ≤ h i s ∧ h i s + s.val ≤ h i t + t.val)}

  let pack {m : ℕ} (P : PlanePartition m) : Paths m := by
    refine ⟨height P, ?_, ?_, ?_⟩
    · intro i t hp
      obtain ⟨hb,_⟩ := below.mp (show height P i t - 1 < height P i t by omega)
      omega
    · intro i j t hij hp
      have hb := below.mp (show height P j t - 1 < height P j t by omega)
      have e : j.val + (height P j t - 1) - i.val < height P i t := by
        exact below.mpr (earlier hb hij (by omega) (by omega))
      omega
    · intro i s t hst
      constructor
      · by_contra! h
        exact (lt_irrefl _) (below.mpr (earlier (below.mp h) (le_refl i) le_rfl
          (show i.val + height P i s + s.val ≤ _ by omega)))
      · by_contra! h
        have hb := below.mp (show height P i t + (t.val - s.val) < height P i s by omega)
        have e : height P i t < height P i t :=
          below.mpr (earlier hb le_rfl (by omega) (by omega))
        exact (lt_irrefl _) e

  let gap {m : ℕ} (p : Orbit m) : Fin m :=
    ⟨p.val.2.2.val - p.val.2.1.val, by omega⟩

  let place {m : ℕ} (p : Orbit m) : ℕ :=
    p.val.2.1.val - p.val.1.val

  have recoverCell {m : ℕ} (p : Orbit m) :
      ∃ hb, cell p.val.1 (gap p) (place p) hb = p := by
    have h1 := p.property.1
    have h2 := p.property.2
    refine ⟨by simp only [gap,place]; omega, ?_⟩
    apply Subtype.ext
    refine Prod.ext rfl ?_
    apply Prod.ext <;> apply Fin.ext <;> simp only [cell, gap, place] <;> omega

  have cellCoords {m : ℕ} (i t : Fin m) (r : ℕ) (hb : i.val + r + t.val < m) :
      gap (cell i t r hb) = t ∧ place (cell i t r hb) = r := by
    constructor
    · apply Fin.ext; simp only [gap, cell]; omega
    · simp only [place, cell]; omega

  let unpack {m : ℕ} (h : Paths m) : PlanePartition m := by
    refine ⟨univ.filter (fun p : Orbit m => place p < h.val p.val.1 (gap p)), ?_⟩
    intro p hp q h1 h2 h3
    have he := (mem_filter.mp hp).2
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    have hl := h.property.2.1 _ _ (gap p) h1 (by omega)
    have ep : p.val.1.val + place p = p.val.2.1.val := Nat.add_sub_of_le p.property.1
    have eq : q.val.1.val + place q = q.val.2.1.val := Nat.add_sub_of_le q.property.1
    have sp : p.val.2.1.val + (gap p).val = p.val.2.2.val := Nat.add_sub_of_le p.property.2
    have sq : q.val.2.1.val + (gap q).val = q.val.2.2.val := Nat.add_sub_of_le q.property.2
    rcases le_total (gap q) (gap p) with hs | hs
    · have := (h.property.2.2 q.val.1 _ _ hs).1
      omega
    · have := (h.property.2.2 q.val.1 _ _ hs).2
      omega

  have unpack_mem {m : ℕ} (h : Paths m) (p : Orbit m) :
      p ∈ (unpack h).val ↔ place p < h.val p.val.1 (gap p) := by
    simp [unpack]

  have pack_mem {m : ℕ} (P : PlanePartition m) (p : Orbit m) :
      place p < (pack P).val p.val.1 (gap p) ↔ p ∈ P.val := by
    change place p < height P p.val.1 (gap p) ↔ _
    obtain ⟨hb,he⟩ := recoverCell p
    rw [below]
    constructor
    · rintro ⟨_,hc⟩
      rwa [he] at hc
    · intro hp
      exact ⟨hb, he.symm ▸ hp⟩

  let pathsEquiv (m : ℕ) : PlanePartition m ≃ Paths m := {
    toFun := pack

    invFun := unpack
    left_inv := by
      intro P
      apply Subtype.ext
      exact Finset.ext (fun p => (unpack_mem (pack P) p).trans (pack_mem P p))
    right_inv := by
      intro h
      apply Subtype.ext
      funext i t
      change height (unpack h) i t = h.val i t
      have e {a b : ℕ} (hf : ∀ r, r < a ↔ r < b) : a = b := by
        have h1 := hf a
        have h2 := hf b
        omega
      apply e
      intro r
      rw [below]
      constructor
      · rintro ⟨hb,hc⟩
        obtain ⟨ht,hr⟩ := cellCoords i t r hb
        rw [unpack_mem, ht, hr] at hc
        exact hc
      · intro hr
        have hb : i.val + r + t.val < m := by
          have := h.property.1 i t (by omega)
          omega
        obtain ⟨ht,he⟩ := cellCoords i t r hb
        refine ⟨hb, ?_⟩
        rw [unpack_mem, ht, he]
        exact hr }

  /- Every occupied orbit corresponds to exactly one unit of height,
  with coordinates the first label, last gap and first gap. -/
  have area {m : ℕ} (P : PlanePartition m) :
      P.val.card = ∑ i : Fin m, ∑ t : Fin m, (pack P).val i t := by
    let split := fun p : Orbit m => (p.val.1, gap p)
    have hm : Set.MapsTo split (↑P.val) (↑(univ : Finset (Fin m × Fin m))) :=
      fun _ _ => mem_univ _
    rw [card_eq_sum_card_fiberwise hm, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro t _
    conv => rhs; rw [← card_range ((pack P).val i t)]
    apply Finset.card_bij (fun p _ => place p)
    · intro p hp
      obtain ⟨hm, he⟩ := mem_filter.mp hp
      have hv := (pack_mem P p).mpr hm
      obtain ⟨h1,h2⟩ := Prod.mk.inj (show (p.val.1, gap p) = (i,t) from he)
      rw [h1,h2] at hv
      exact mem_range.mpr hv
    · intro p hp q hq e
      have hf : (p.val.1, gap p) = (q.val.1, gap q) :=
        (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
      obtain ⟨h1,h2⟩ := Prod.mk.inj hf
      have ha := p.property.1
      have hb := p.property.2
      have hc := q.property.1
      have hd := q.property.2
      have ho := congrArg Fin.val h2
      simp only [gap] at ho
      unfold place at e
      apply Subtype.ext
      refine Prod.ext h1 ?_
      apply Prod.ext <;> apply Fin.ext <;> omega
    · intro r hr
      have hlt : r < height P i t := mem_range.mp hr
      obtain ⟨hb, hp⟩ := below.mp hlt
      obtain ⟨h1,h2⟩ := cellCoords i t r hb
      exact ⟨cell i t r hb, mem_filter.mpr ⟨hp, Prod.ext rfl h1⟩, h2⟩

  /- A positive track can move up one in absolute coordinates or stand
  still. Once the moving wall b catches it, it is frozen. -/
  let choices (b x : ℕ) : Finset ℕ := Icc x (if b < x then x+1 else x)

  have memChoices {b x y : ℕ} :
      y ∈ choices b x ↔ x ≤ y ∧ y ≤ x+1 ∧ (x ≤ b → y = x) := by
    unfold choices
    rw [mem_Icc]
    split <;> omega

  let oneTrack : ℕ → ℕ → ℕ → ℕ → ℤ[X] :=
    Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℤ[X])
      (fun _ x d => if x = d then 1 else 0)
      (fun _ p b x d => X^(x-b) * ∑ y ∈ choices b x, p (b+1) y d)
  have track0 (b x d : ℕ) : oneTrack 0 b x d = if x=d then 1 else 0 := rfl
  have trackS (r b x d : ℕ) : oneTrack (r+1) b x d =
      X^(x-b) * ∑ y ∈ choices b x, oneTrack r (b+1) y d := rfl

  let Slice (m : ℕ) := Fin m → ℕ

  let minor {m : ℕ} (r b : ℕ) (x d : Slice m) : ℤ[X] :=
    (Matrix.of (fun i j => oneTrack r b (x i) (d j))).det

  let advance {m : ℕ} (b : ℕ) (x : Slice m) : Finset (Slice m) :=
    (Fintype.piFinset (fun i => choices b (x i))).filter StrictAnti

  have memAdvance {m b : ℕ} {x y : Slice m} :
      y ∈ advance b x ↔ (∀ i, y i ∈ choices b (x i)) ∧ StrictAnti y := by
    unfold advance; rw [mem_filter, Fintype.mem_piFinset]

  have collision {m b : ℕ} {x y : Slice m} (hx : StrictAnti x)
      (hc : ∀ i, y i ∈ choices b (x i)) (hy : ¬StrictAnti y) (r : ℕ) (d : Slice m) :
      minor r (b+1) y d = 0 := by
    unfold StrictAnti at hy
    push Not at hy
    obtain ⟨i,j,hij,hij'⟩ := hy
    have he : y i = y j := by
      have hi := memChoices.mp (hc i)
      have hj := memChoices.mp (hc j)
      have := hx hij
      omega
    unfold minor
    apply Matrix.det_zero_of_row_eq hij.ne
    funext k
    simp [he]

  have expandMinor {m : ℕ} (r b : ℕ) (x d : Slice m) (hx : StrictAnti x) :
      minor (r+1) b x d =
        X^(∑ i, (x i-b)) * ∑ y ∈ advance b x, minor r (b+1) y d := by
    let F := (Matrix.detRowAlternating (n := Fin m) (R := ℤ[X])).toMultilinearMap
    let v := fun (_ : Fin m) (a : ℕ) (j : Fin m) => oneTrack r (b+1) a (d j)
    let u := fun i => choices b (x i)
    have he : minor (r+1) b x d =
        F (fun i => (X : ℤ[X])^(x i-b) • ∑ a ∈ u i, v i a) := by
      unfold minor
      change Matrix.det _ = Matrix.det (Matrix.of _)
      congr 1
      ext i j : 1
      simp [trackS, Finset.sum_apply, u, v]
    rw [he, F.map_smul_univ, F.map_sum_finset, prod_pow_eq_pow_sum, smul_eq_mul]
    congr 1
    unfold advance
    symm
    apply sum_subset (filter_subset _ _)
    intro y hy hn
    exact collision hx (Fintype.mem_piFinset.mp hy) (fun h => hn (mem_filter.mpr ⟨hy,h⟩)) r d

  have initialMinor {m : ℕ} (b : ℕ) (x d : Slice m)
      (hx : StrictAnti x) (hd : StrictAnti d) :
      minor 0 b x d = if x = d then 1 else 0 := by
    unfold minor
    split
    · rename_i h
      subst d
      have he : Matrix.of (fun i j => oneTrack 0 b (x i) (x j)) = 1 := by
        ext i j : 1
        simp [track0, Matrix.one_apply, hx.injective.eq_iff]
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
      rw [prod_eq_zero (mem_univ i) (by simp [track0,hi]), mul_zero]

  let channels (m B : ℕ) : Finset (Slice m) :=
    (Fintype.piFinset fun _ : Fin m => range (B+1)).filter StrictAnti

  have memChannels {m B : ℕ} {x : Slice m} :
      x ∈ channels m B ↔ (∀ i, x i ≤ B) ∧ StrictAnti x := by
    unfold channels
    rw [mem_filter, Fintype.mem_piFinset]
    simp

  let minorSum {m : ℕ} (r b : ℕ) (x : Slice m) : ℤ[X] :=
    ∑ d ∈ channels m (b+r), minor r b x d

  have startMinorSum {m : ℕ} (b : ℕ) (x : Slice m) (hx : StrictAnti x) :
      minorSum 0 b x = if (∀ i, x i ≤ b) then 1 else 0 := by
    unfold minorSum
    simp only [add_zero]
    trans ∑ d ∈ channels m b, if x = d then (1 : ℤ[X]) else 0
    · exact sum_congr rfl fun d hd => initialMinor b x d hx (memChannels.mp hd).2
    · erw [sum_ite_eq]
      by_cases h : ∀ i, x i ≤ b
      · have hm : x ∈ channels m (b) := memChannels.mpr ⟨h,hx⟩
        rw [if_pos hm, if_pos h]
      · have hm : x ∉ channels m (b) := fun e => h (memChannels.mp e).1
        rw [if_neg hm, if_neg h]

  have expandSum {m : ℕ} (r b : ℕ) (x : Slice m) (hx : StrictAnti x) :
      minorSum (r+1) b x =
        X^(∑ i, (x i-b)) * ∑ y ∈ advance b x, minorSum r (b+1) y := by
    unfold minorSum
    simp_rw [expandMinor r b x _ hx]
    rw [← mul_sum, sum_comm, show b+(r+1)=b+1+r by omega]


  let Strip (m r : ℕ) :=
    {h : Fin m → ℕ → ℕ //
      (∀ i t, 0 < h i t → h i t + t ≤ r) ∧
      (∀ i j t, i < j → 0 < h j t → h j t < h i t) ∧
      (∀ i t, h i (t+1) ≤ h i t ∧ h i t ≤ h i (t+1)+1)}

  have outside {m r : ℕ} (h : Strip m r) (i : Fin m) {t : ℕ}
      (ht : r ≤ t) : h.val i t = 0 := by
    by_contra! he
    have := h.property.1 i t (by omega)
    omega

  let shortCode {m r : ℕ} (h : Strip m r) (i : Fin m) (t : Fin r) :
      Fin (r+1) := ⟨h.val i t.val, by
    by_cases hh : 0 < h.val i t.val
    · have := h.property.1 i t.val hh
      omega
    · omega⟩

  let stripFintype (m r : ℕ) : Fintype (Strip m r) :=
    Fintype.ofInjective shortCode (by
      intro f g h
      apply Subtype.ext
      funext i t
      by_cases ht : t < r
      · exact congrArg Fin.val (congrFun (congrFun h i) ⟨t,ht⟩)
      · rw [outside f i (by omega : r ≤ t), outside g i (by omega : r ≤ t)])

  let tailStrip {m r : ℕ} (h : Strip m (r+1)) : Strip m r := by
    refine ⟨fun i t => h.val i (t+1), ?_, ?_, fun i t => h.property.2.2 i (t+1)⟩
    · intro i t hp
      have := h.property.1 i (t+1) hp
      change h.val i (t+1) + t ≤ r
      omega
    · exact fun i j t => h.property.2.1 i j (t+1)

  let mass {m r : ℕ} (h : Strip m r) : ℕ :=
    ∑ t ∈ range r, ∑ i, h.val i t

  have massStep {m r : ℕ} (h : Strip m (r+1)) :
      mass h = (∑ i, h.val i 0) + mass (tailStrip h) := by
    unfold mass
    rw [sum_range_succ', add_comm]

  let begins {m : ℕ} (r b : ℕ) (x : Slice m) : Finset (Strip m r) :=
    univ.filter fun h => ∀ i, h.val i 0 = x i - b

  have memBegins {m r b : ℕ} {x : Slice m} {h : Strip m r} :
      h ∈ begins r b x ↔ ∀ i, h.val i 0 = x i - b := by simp [begins]

  let liftNext {m r : ℕ} (b : ℕ) (x : Slice m) (g : Strip m r) : Slice m :=
    fun i => if x i ≤ b then x i else b+1+g.val i 0

  have chop {m r b : ℕ} {x : Slice m} (hx : StrictAnti x)
      (h : Strip m (r+1)) (hh : h ∈ begins (r+1) b x) :
      liftNext b x (tailStrip h) ∈ advance b x ∧
      tailStrip h ∈ begins r (b+1) (liftNext b x (tailStrip h)) := by
    rw [memAdvance, memBegins]
    have hi := memBegins.mp hh
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro i
      have := h.property.2.2 i 0
      have hh' := hi i
      rw [memChoices]
      simp only [liftNext, tailStrip]
      split <;> omega
    · intro i j hij
      have hs := hx hij
      have ha := h.property.2.2 i 0
      have hb := h.property.2.2 j 0
      have hc := h.property.2.1 i j (0+1) hij
      have hi' := hi i
      have hj' := hi j
      simp only [liftNext, tailStrip]
      by_cases hp : 0 < h.val j (0+1)
      · specialize hc hp
        split_ifs <;> omega
      · split_ifs <;> omega
    · intro i
      have := h.property.2.2 i 0
      have hi' := hi i
      simp only [liftNext, tailStrip]
      split <;> omega

  let prepend {m r b : ℕ} {x y : Slice m} (hx : StrictAnti x)
      (hy : y ∈ advance b x) (g : Strip m r) (hg : g ∈ begins r (b+1) y) :
      Strip m (r+1) := by
    have hc := (memAdvance.mp hy).1
    have hv := memBegins.mp hg
    refine ⟨fun i t => Nat.casesOn t (x i - b) (g.val i), ?_, ?_, ?_⟩
    · intro i t
      cases t with
      | zero =>
        have := memChoices.mp (hc i)
        have he := hv i
        have hb := g.property.1 i 0
        have hg' : g.val i 0 ≤ r := by
          by_cases hh : 0 < g.val i 0
          · exact hb hh
          · omega
        change 0 < x i - b → x i - b + 0 ≤ r+1
        omega
      | succ t =>
        intro hp
        have := g.property.1 i t hp
        change g.val i t + (t+1) ≤ r+1
        omega
    · intro i j t hij
      cases t with
      | zero =>
        change 0 < x j - b → x j - b < x i - b
        have := hx hij
        omega
      | succ t => exact g.property.2.1 i j t hij
    · intro i t
      cases t with
      | zero =>
        have := memChoices.mp (hc i)
        have he := hv i
        change g.val i 0 ≤ x i - b ∧ x i - b ≤ g.val i 0 + 1
        omega
      | succ t => exact g.property.2.2 i t

  have unlift {m r b : ℕ} {x y : Slice m} (hy : y ∈ advance b x)
      (g : Strip m r) (hg : g ∈ begins r (b+1) y) :
      liftNext b x g = y := by
    funext i
    have := memChoices.mp ((memAdvance.mp hy).1 i)
    have he := memBegins.mp hg i
    unfold liftNext
    split <;> omega

  have countStep {m : ℕ} (r b : ℕ) (x : Slice m) (hx : StrictAnti x) :
      (∑ h ∈ begins (r+1) b x, (X:ℤ[X])^(mass h)) =
      X^(∑ i, (x i-b)) * ∑ y ∈ advance b x, ∑ g ∈ begins r (b+1) y, X^(mass g) := by
    rw [sum_sigma' (σ := fun _ => Strip m r), mul_sum]
    apply Finset.sum_bij (fun h _ => Sigma.mk (β := fun _ : Slice m => Strip m r)
       (liftNext b x (tailStrip h)) (tailStrip h))
    · exact fun h hh => mem_sigma.mpr (chop hx h hh)
    · intro h hh g hg he
      have ht : tailStrip h = tailStrip g := congrArg (fun z => z.2) he
      apply Subtype.ext
      funext i t
      cases t with
      | zero => exact (memBegins.mp hh i).trans (memBegins.mp hg i).symm
      | succ t => exact congrArg (fun z : Strip m r => z.val i t) ht
    · rintro ⟨y,g⟩ h
      obtain ⟨hy,hg⟩ := mem_sigma.mp h
      refine ⟨prepend hx hy g hg, memBegins.mpr (fun i => rfl), ?_⟩
      change Sigma.mk (β := fun _ : Slice m => Strip m r) (liftNext b x g) g = ⟨y,g⟩
      rw [unlift hy g hg]
    · intro h hh
      rw [massStep, pow_add]
      simp_rw [memBegins.mp hh]

  have countZero {m : ℕ} (b : ℕ) (x : Slice m) :
      (∑ h ∈ begins 0 b x, (X:ℤ[X])^(mass h)) =
      if (∀ i, x i ≤ b) then 1 else 0 := by
    split
    · rename_i hb
      let z : Strip m 0 := ⟨fun _ _ => 0, by simp⟩
      have hz : begins 0 b x = {z} := by
        ext g
        rw [mem_singleton, memBegins]
        constructor
        · intro _
          apply Subtype.ext
          funext i t
          exact outside g i (Nat.zero_le _)
        · rintro rfl i
          exact (Nat.sub_eq_zero_of_le (hb i)).symm
      simp [hz, mass]
    · rename_i hne
      have he : begins 0 b x = ∅ := by
        apply eq_empty_of_forall_notMem
        intro g hg
        apply hne
        intro i
        have hz := outside g i (Nat.le_refl 0)
        have := memBegins.mp hg i
        omega
      rw [he, sum_empty]

  have lindstrom {m : ℕ} (r b : ℕ) (x : Slice m) (hx : StrictAnti x) :
      (∑ h ∈ begins r b x, (X:ℤ[X])^(mass h)) = minorSum r b x := by
    induction r generalizing b x with
    | zero => rw [countZero, startMinorSum b x hx]
    | succ r ih =>
      rw [countStep r b x hx, expandSum r b x hx]
      congr 1
      exact sum_congr rfl fun y hy => ih (b+1) y (memAdvance.mp hy).2

  have spread {m r : ℕ} (h : Strip m r) {i j : Fin m} (t : ℕ)
      (hij : i ≤ j) (hp : 0 < h.val j t) :
      j.val + h.val j t ≤ i.val + h.val i t := by
    cases m with
    | zero => exact Fin.elim0 i
    | succ m => induction j using Fin.induction with
      | zero =>
        have he : i = 0 := le_antisymm hij (Fin.zero_le _)
        rw [he]
      | succ j ih =>
        rcases hij.eq_or_lt with he|hl
        · rw [he]
        have h1 := h.property.2.1 j.castSucc j.succ t Fin.castSucc_lt_succ hp
        have hs : j.succ.val = j.castSucc.val + 1 := rfl
        have h2 := ih (by omega) (by omega)
        omega

  have spaceTime {m r : ℕ} (h : Strip m r) (i : Fin m) {s t : ℕ} (hst : s ≤ t) :
      h.val i t ≤ h.val i s ∧ h.val i s + s ≤ h.val i t + t := by
    induction t, hst using Nat.le_induction with
    | base => exact ⟨le_rfl, le_rfl⟩
    | succ t _ ih =>
      have := h.property.2.2 i t
      omega

  let stripPaths {m : ℕ} (h : Strip m m) : Paths m := by
    refine ⟨fun i t => h.val i t.val, ?_, ?_, ?_⟩
    · intro i t hp
      have hi := i.isLt
      let z : Fin m := ⟨0,by omega⟩
      change 0 < h.val i t.val at hp
      have hz := spread h t.val (show z ≤ i from Nat.zero_le _) hp
      have he : z.val = 0 := rfl
      have := h.property.1 z t.val (by omega)
      change i.val + h.val i t.val + t.val ≤ m
      omega
    · exact fun _ _ t hij hp => spread h t.val hij hp
    · exact fun i _ _ hst => spaceTime h i hst

  let pathStrip {m : ℕ} (h : Paths m) : Strip m m := by
    refine ⟨fun i t => if ht : t < m then h.val i ⟨t,ht⟩ else 0, ?_, ?_, ?_⟩
    · intro i t
      dsimp only
      split
      · rename_i ht
        intro hp
        have : i.val + h.val i ⟨t,ht⟩ + t ≤ m := h.property.1 i ⟨t,ht⟩ hp
        omega
      · simp
    · intro i j t hij
      dsimp only
      split
      · rename_i ht
        intro hp
        have := h.property.2.1 i j ⟨t,ht⟩ hij.le hp
        omega
      · simp
    · intro i t
      dsimp only
      by_cases ht : t < m
      · rw [dif_pos ht]
        by_cases ht' : t+1 < m
        · rw [dif_pos ht']
          have h1 := h.property.2.2 i ⟨t,ht⟩ ⟨t+1,ht'⟩ (Nat.le_succ t)
          simp only at h1
          omega
        · rw [dif_neg ht']
          by_cases hp : 0 < h.val i ⟨t,ht⟩
          · have : i.val + h.val i ⟨t,ht⟩ + t ≤ m := h.property.1 i ⟨t,ht⟩ hp
            omega
          · omega
      · rw [dif_neg ht, dif_neg (by omega : ¬ t+1 < m)]
        simp

  let equivStrip (m : ℕ) : Paths m ≃ Strip m m := {
    toFun := pathStrip

    invFun := stripPaths
    left_inv h := by
      apply Subtype.ext
      funext i t
      simp [stripPaths, pathStrip]
    right_inv h := by
      apply Subtype.ext
      funext i t
      simp only [stripPaths, pathStrip]
      split
      · rfl
      · exact (outside h i (by omega : m ≤ t)).symm }

  let starts (m : ℕ) : Finset (Slice m) :=
    (channels m (m+m)).filter fun x => ∀ i, x i ≤ m → x i = m-i.val

  let firstRow {m : ℕ} (h : Strip m m) : Slice m :=
    fun i => if h.val i 0 = 0 then m-i.val else m+h.val i 0

  have firstRow_valid {m : ℕ} (h : Strip m m) :
      firstRow h ∈ starts m ∧ h ∈ begins m m (firstRow h) := by
    unfold starts; rw [mem_filter, memChannels, memBegins]
    unfold firstRow
    refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
    · intro i
      split
      · omega
      · have := h.property.1 i 0 (by omega)
        omega
    · intro i j hij
      dsimp only
      by_cases hp : 0 < h.val j 0
      · have := h.property.2.1 i j 0 hij hp
        split_ifs <;> omega
      · split_ifs <;> omega
    · intro i
      split <;> omega
    · intro i
      split <;> omega

  have weightsFromStrips (m : ℕ) :
      orbitEnumerator m = ∑ h : Strip m m, (X:ℤ[X])^(mass h) := by
    unfold orbitEnumerator
    refine @Fintype.sum_equiv _ _ ℤ[X] (Fintype.ofFinite (PlanePartition m))
      (stripFintype m m) _ ((pathsEquiv m).trans (equivStrip m)) _ _ ?_
    intro P
    apply congrArg (fun d : ℕ => (X:ℤ[X])^d)
    rw [area, sum_comm]
    change _ = ∑ t ∈ range m, ∑ i, (pathStrip (pack P)).val i t
    rw [← Fin.sum_univ_eq_sum_range (fun t => ∑ i, (pathStrip (pack P)).val i t)]
    simp [pathStrip]

  have allMinors (m : ℕ) :
      orbitEnumerator m = ∑ x ∈ starts m, minorSum m m x := by
    rw [weightsFromStrips]
    symm
    trans ∑ x ∈ starts m, ∑ h ∈ begins m m x, (X:ℤ[X])^(mass h)
    · apply sum_congr rfl
      intro x hx
      exact (lindstrom m m x (memChannels.mp (mem_filter.mp hx).1).2).symm
    symm
    rw [sum_sigma' (σ := fun _ => Strip m m)]
    apply Finset.sum_bij (fun h _ => Sigma.mk (β := fun _ : Slice m => Strip m m)
      (firstRow h) h)
    · exact fun h _ => mem_sigma.mpr (firstRow_valid h)
    · exact fun _ _ _ _ he => congrArg (fun z => z.2) he
    · rintro ⟨x,h⟩ hx
      obtain ⟨ha,hb⟩ := mem_sigma.mp hx
      change x ∈ starts m at ha
      change h ∈ begins m m x at hb
      have e : firstRow h = x := by
        funext i
        have hi := memBegins.mp hb i
        have hc : x i ≤ m → x i = m-i.val := (mem_filter.mp ha).2 i
        unfold firstRow
        split
        · exact (hc (by omega)).symm
        · omega
      refine ⟨h,mem_univ _,?_⟩
      rw [e]
    · exact fun _ _ => rfl

  let gaussian : ℕ → ℕ → ℤ[X] :=
    Nat.rec (motive := fun _ => ℕ → ℤ[X]) (fun j => if j = 0 then 1 else 0)
      (fun _ p j => Nat.casesOn j 1 (fun k => X^(k+1)*p (k+1) + p k))

  have gauss0 (j : ℕ) : gaussian 0 j = if j=0 then 1 else 0 := rfl
  have gaussZ (n : ℕ) : gaussian (n+1) 0 = 1 := rfl
  have gaussS (n j : ℕ) : gaussian (n+1) (j+1) =
      X^(j+1) * gaussian n (j+1) + gaussian n j := rfl

  let stair (j : ℕ) := ∑ k ∈ range j, (k+1)

  have frozen {b x : ℕ} (hx : x ≤ b) (r d : ℕ) :
      oneTrack r b x d = if x = d then 1 else 0 := by
    induction r generalizing b with
    | zero => rfl
    | succ r ih =>
      have e : choices b x = {x} := by ext a; rw [memChoices, mem_singleton]; omega
      rw [trackS, e, sum_singleton, Nat.sub_eq_zero_of_le hx, pow_zero, one_mul]
      exact ih (by omega)

  have tooEarly {x d : ℕ} (he : d < x) (r b : ℕ) :
      oneTrack r b x d = 0 := by
    induction r generalizing x b with
    | zero => simp [track0, he.ne']
    | succ r ih =>
      rw [trackS]
      suffices (∑ y ∈ choices b x, oneTrack r (b+1) y d) = 0 by rw [this, mul_zero]
      exact sum_eq_zero fun y hy => ih (he.trans_le (memChoices.mp hy).1) (b+1)

  have singleStep (r b j d : ℕ) :
      oneTrack (r+1) b (b+1+j) d =
        X^(1+j) * (oneTrack r (b+1) (b+1+j) d + oneTrack r (b+1) (b+1+j+1) d) := by
    have hc : choices b (b+1+j) = {b+1+j,b+1+j+1} := by
      ext a; rw [memChoices, mem_insert, mem_singleton]; omega
    rw [trackS, hc, sum_insert (by simp), sum_singleton, show b+1+j-b = 1+j by omega]

  have evaluateTrack (r b j n : ℕ) (hr : n < r) :
      oneTrack r b (b+1+j) (b+1+n) =
        X^(n+1+stair j) * gaussian n j := by
    induction n generalizing j b r with
    | zero =>
      cases r with
      | zero => omega
      | succ r =>
        cases j with
        | zero =>
          rw [singleStep, tooEarly (by omega : b+1+0 < b+1+0+1), frozen (by omega : b+1+0 ≤ b+1)]
          simp [stair, gauss0]
        | succ j =>
          erw [tooEarly (by omega : b+1+0 < b+1+(j+1)) (r+1) b]
          simp [gauss0]
    | succ n ih =>
      cases r with
      | zero => omega
      | succ r =>
        rw [singleStep, show b+1+(n+1) = b+1+1+n by omega]
        cases j with
        | zero =>
          rw [frozen (by omega : b+1+0 ≤ b+1), if_neg (by omega),
             show b+1+0+1=b+1+1+0 by omega, ih r (b+1) 0 (by omega)]
          have hz : gaussian n 0 = 1 := by cases n <;> simp [gauss0, gaussZ]
          simp [stair, gaussZ, hz, pow_succ]
          ring
        | succ j =>
          rw [show b+1+(j+1)+1=b+1+1+(j+1) by omega, show b+1+(j+1)=b+1+1+j by omega,
            ih r (b+1) j (by omega), ih r (b+1) (j+1) (by omega), gaussS]
          have he : stair (j+1) = stair j + (j+1) := sum_range_succ _ _
          rw [he, show 1+(j+1) = j+1+1 by omega]
          simp only [pow_add]
          ring


  let kernel (m x d : ℕ) : ℤ[X] :=
    if x ≤ m then (if x = d then 1 else 0)
    else if d ≤ m then 0
    else X^(d-m+stair (x-m-1)) * gaussian (d-m-1) (x-m-1)

  have kernel_eq (m x d : ℕ) (hd : d ≤ m+m) :
      oneTrack m m x d = kernel m x d := by
    unfold kernel
    split
    · rename_i hx; exact frozen hx _ _
    · split
      · exact tooEarly (by omega) _ _
      · have he := evaluateTrack m m (x-m-1) (d-m-1) (by omega)
        rw [show m+1+(x-m-1)=x by omega, show m+1+(d-m-1)=d by omega,
          show d-m-1+1=d-m by omega] at he
        exact he

  let qpSum (m : ℕ) : ℤ[X] :=
    ∑ x ∈ starts m, ∑ d ∈ channels m (m+m),
      (Matrix.of fun i j => kernel m (x i) (d j)).det

  have qpascal_sum (m : ℕ) : orbitEnumerator m = qpSum m := by
    unfold qpSum; rw [allMinors]
    apply sum_congr rfl
    intro x _
    unfold minorSum
    apply sum_congr rfl
    intro d hd
    unfold minor
    congr 1
    ext i j : 1
    exact kernel_eq m (x i) (d j) ((memChannels.mp hd).1 j)
  exact qpascal_sum m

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

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma matrixPower (n : ℕ) : Finite (AlternatingSignMatrix n) ∧ Nat.card (AlternatingSignMatrix n) = (
  let edge {n : ℕ} (s t : Finset (Fin n)) : Prop :=
    t.card = s.card + 1 ∧ ∀ j : Fin n, (t.filter (· ≤ j)).card =
      (s.filter (· ≤ j)).card ∨ (t.filter (· ≤ j)).card = (s.filter (· ≤ j)).card + 1

  let transfer (n : ℕ) :
      Matrix (Finset (Fin n)) (Finset (Fin n)) ℕ :=
    Matrix.of fun s t => if edge s t then 1 else 0
  let ascents (n : ℕ) := (transfer n ^ n) ∅ univ
  ascents n) := by
  /- Prefixes indexed by cuts, including the empty and the full cut. -/
  let partialLine {n : ℕ} (a : Fin n → ℤ) (i : Fin (n+1)) : ℤ :=
    ∑ j ∈ univ.filter (fun j : Fin n => j.castSucc < i), a j

  have partialZero {n : ℕ} (a : Fin n → ℤ) : partialLine a 0 = 0 := by
    simp [partialLine]

  have partialLast {n : ℕ} (a : Fin n → ℤ) :
      partialLine a (Fin.last n) = ∑ j, a j := by
    simp [partialLine, Fin.castSucc_lt_last]

  have partialSucc {n : ℕ} (a : Fin n → ℤ) (i : Fin n) :
      partialLine a i.succ = ∑ j ∈ univ.filter (· ≤ i), a j := by
    simp [partialLine, Fin.castSucc_lt_succ_iff]

  have partialAdd {n : ℕ} (a : Fin n → ℤ) (i : Fin n) :
      partialLine a i.succ = a i + partialLine a i.castSucc := by
    rw [partialSucc]
    have hf : (univ.filter (· ≤ i)) =
        insert i (univ.filter (fun j : Fin n => j.castSucc < i.castSucc)) := by
      ext j
      simp [le_iff_eq_or_lt]
    rw [hf, sum_insert (by simp)]

  have partialDiff {n : ℕ} (a : Fin (n+1) → ℤ) (i : Fin (n+1)) :
      partialLine (fun j => a j.succ - a j.castSucc) i = a i - a 0 := by
    induction i using Fin.induction with
    | zero => rw [partialZero, sub_self]
    | succ i ih => rw [partialAdd, ih]; ring

  let Gog (n : ℕ) :=
    {s : Fin (n+1) → Finset (Fin n) //
      s 0 = ∅ ∧ s (Fin.last n) = univ ∧
      (∀ i : Fin n, (s i.succ).card = (s i.castSucc).card + 1) ∧
      ∀ i j : Fin n, ((s i.succ).filter (· ≤ j)).card =
          ((s i.castSucc).filter (· ≤ j)).card ∨
        ((s i.succ).filter (· ≤ j)).card =
          ((s i.castSucc).filter (· ≤ j)).card + 1}

  let lineTable {n : ℕ} (A : AlternatingSignMatrix n) (i : Fin (n+1)) : Finset (Fin n) :=
    univ.filter (fun j => partialLine (fun k => A.val k j) i = 1)

  have lineCode {n : ℕ} (A : AlternatingSignMatrix n) (i : Fin (n+1)) (j : Fin n) :
      (if j ∈ lineTable A i then (1 : ℤ) else 0) = partialLine (fun k => A.val k j) i := by
    induction i using Fin.induction with
    | zero => simp [lineTable, partialZero]
    | succ i _ =>
      have h := (A.property.2 j).2 i
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with he | he <;> simp [lineTable, partialSucc, he]

  have lineIncrement {n : ℕ} (A : AlternatingSignMatrix n) (i : Fin n)
      (s : Finset (Fin n)) :
      ((s.filter (· ∈ lineTable A i.succ)).card : ℤ) -
        (s.filter (· ∈ lineTable A i.castSucc)).card = ∑ j ∈ s, A.val i j := by
    rw [← Finset.sum_boole, ← Finset.sum_boole, ← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [lineCode, lineCode, partialAdd]
    ring

  let toGog {n : ℕ} (A : AlternatingSignMatrix n) : Gog n := by
    refine ⟨lineTable A, ?_, ?_, ?_, ?_⟩
    · ext j; simp [lineTable, partialZero]
    · ext j; simp [lineTable, partialLast, (A.property.2 j).1]
    · intro i
      have e := lineIncrement A i univ
      rw [(A.property.1 i).1] at e
      simpa only [filter_mem_eq_inter, univ_inter] using
        (show (univ.filter (· ∈ lineTable A i.succ)).card =
          (univ.filter (· ∈ lineTable A i.castSucc)).card + 1 by omega)
    · intro i j
      have e := lineIncrement A i (univ.filter (· ≤ j))
      have h := (A.property.1 i).2 j
      rw [← e] at h
      have hf (T : Finset (Fin n)) :
          ((univ.filter (· ≤ j)).filter (· ∈ T)) = T.filter (· ≤ j) := by
        ext; simp [and_comm]
      rw [hf, hf] at h
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      omega

  let rowBit {n : ℕ} (s : Gog n) (j : Fin n) (i : Fin (n+1)) : ℤ :=
    if j ∈ s.val i then 1 else 0

  have deltaColumn {n : ℕ} (s : Gog n) (j : Fin n) (i : Fin (n+1)) :
      partialLine (fun k => rowBit s j k.succ - rowBit s j k.castSucc) i =
        rowBit s j i := by
    rw [partialDiff]
    simp [rowBit, s.property.1]

  have deltaRow {n : ℕ} (s : Gog n) (i : Fin n) (S : Finset (Fin n)) :
      ∑ j ∈ S, (rowBit s j i.succ - rowBit s j i.castSucc) =
        ((S.filter (· ∈ s.val i.succ)).card : ℤ) - (S.filter (· ∈ s.val i.castSucc)).card := by
    simp only [rowBit, Finset.sum_sub_distrib, Finset.sum_boole]

  let fromGog {n : ℕ} (s : Gog n) : AlternatingSignMatrix n := by
    let A := Matrix.of (fun i j : Fin n => rowBit s j i.succ - rowBit s j i.castSucc)
    refine ⟨A, ?_, ?_⟩
    · intro i
      constructor
      · change ∑ j, (rowBit s j i.succ - rowBit s j i.castSucc) = 1
        rw [deltaRow]
        simp only [filter_mem_eq_inter, univ_inter, s.property.2.2.1]
        omega
      · intro j
        change (∑ k ∈ univ.filter (· ≤ j), (rowBit s k i.succ - rowBit s k i.castSucc)) ∈
          ({0,1} : Set ℤ)
        have hf (T : Finset (Fin n)) :
            ((univ.filter (· ≤ j)).filter (· ∈ T)) = T.filter (· ≤ j) := by
          ext; simp [and_comm]
        rw [deltaRow, hf, hf]
        have h := s.property.2.2.2 i j
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        omega
    · intro j
      constructor
      · rw [← partialLast]
        change partialLine (fun k => rowBit s j k.succ - rowBit s j k.castSucc) _ = 1
        rw [deltaColumn]
        simp [rowBit, s.property.2.1]
      · intro i
        rw [← partialSucc]
        change partialLine (fun k => rowBit s j k.succ - rowBit s j k.castSucc) _ ∈
          ({0,1} : Set ℤ)
        rw [deltaColumn]
        unfold rowBit
        split <;> simp

  let gogEquiv (n : ℕ) : AlternatingSignMatrix n ≃ Gog n := {
    toFun := toGog
    invFun := fromGog
    left_inv A := by
      apply Subtype.ext
      ext i j
      change (if j ∈ lineTable A i.succ then (1 : ℤ) else 0) -
        (if j ∈ lineTable A i.castSucc then (1 : ℤ) else 0) = A.val i j
      rw [lineCode, lineCode, partialAdd]
      ring
    right_inv s := by
      apply Subtype.ext
      funext i
      ext j
      change j ∈ lineTable (fromGog s) i ↔ j ∈ s.val i
      simp only [lineTable, mem_filter, mem_univ, true_and]
      change partialLine (fun k => rowBit s j k.succ - rowBit s j k.castSucc) i = 1 ↔ _
      rw [deltaColumn]
      simp [rowBit] }

  let edge {n : ℕ} (s t : Finset (Fin n)) : Prop :=
    t.card = s.card + 1 ∧ ∀ j : Fin n, (t.filter (· ≤ j)).card =
      (s.filter (· ≤ j)).card ∨ (t.filter (· ≤ j)).card = (s.filter (· ≤ j)).card + 1

  let transfer (n : ℕ) :
      Matrix (Finset (Fin n)) (Finset (Fin n)) ℕ :=
    Matrix.of fun s t => if edge s t then 1 else 0

  let follows {n : ℕ} (r : ℕ) (s t : Finset (Fin n))
      (u : Fin (r+1) → Finset (Fin n)) : Prop :=
    u 0 = s ∧ u (Fin.last r) = t ∧ ∀ i : Fin r, edge (u i.castSucc) (u i.succ)

  have edgeStep {n r : ℕ} (a b c : Finset (Fin n))
      (u : Fin (r+1) → Finset (Fin n)) :
      follows (r+1) a b (Fin.cons c u) ↔ c = a ∧ edge c (u 0) ∧ follows r (u 0) b u := by
    unfold follows
    rw [Fin.forall_fin_succ]
    rw [show Fin.last (r+1) = (Fin.last r).succ by rfl]
    simp
    tauto

  have transferCount {n : ℕ} (r : ℕ) (a b : Finset (Fin n)) :
      (transfer n ^ r) a b =
        ∑ u : Fin (r+1) → Finset (Fin n), if follows r a b u then 1 else 0 := by
    induction r generalizing a with
    | zero =>
      have he (u : Fin 1 → Finset (Fin n)) :
          follows 0 a b u ↔ u = (fun _ => a) ∧ a=b := by
        have h : Fin.last 0 = 0 := rfl
        have hu : u = (fun _ => a) ↔ u 0 = a :=
          ⟨fun e => congrFun e 0, fun e => funext fun i => by rwa [Subsingleton.elim i 0]⟩
        simp [follows, h, hu]
        grind
      simp_rw [he]
      rw [pow_zero, Matrix.one_apply, Finset.sum_eq_single_of_mem (fun _ => a) (mem_univ _) (by
        intro u _ hu; simp [hu])]
      simp
    | succ r ih =>
      rw [pow_succ', Matrix.mul_apply]
      simp_rw [ih, Finset.mul_sum]
      rw [sum_comm]
      conv_rhs =>
        rw [← (Fin.consEquiv (fun _ : Fin (r+1+1) => Finset (Fin n))).sum_comp,
            Fintype.sum_prod_type, sum_comm]
      apply sum_congr rfl
      intro u _
      rw [sum_eq_single_of_mem (u 0) (mem_univ _) (by
        intro c _ hc; simp [follows, Ne.symm hc])]
      symm
      rw [sum_eq_single_of_mem a (mem_univ _) (by
        intro c _ hc; simp [Fin.consEquiv, edgeStep, hc])]
      change (if follows (r+1) a b (Fin.cons a u) then 1 else 0) = _
      unfold transfer
      simp only [edgeStep, Matrix.of_apply]
      split_ifs <;> first | rfl | omega | tauto

  let ascents (n : ℕ) := (transfer n ^ n) ∅ univ

  have countGog (n : ℕ) : Nat.card (Gog n) = ascents n := by
    unfold ascents; rw [transferCount]
    unfold Gog
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    erw [Finset.sum_boole]
    simp only [Nat.cast_id]
    congr 1
    ext u
    simp [follows, edge, forall_and]
  have fg : Finite (Gog n) := by unfold Gog; infer_instance
  exact ⟨Finite.of_injective (gogEquiv n) (gogEquiv n).injective, (Nat.card_congr (gogEquiv n)).trans (countGog n)⟩

end Correspondences

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_256498.main := by
  intro h₁ h₂ h₃ h₄
  have oddNoSC (n : ℕ) : Nat.card (SelfComplementary (2*n+1)) = 0 := by
    let i : Fin (2*n+1) := ⟨n,by omega⟩
    let p : Orbit (2*n+1) := ⟨(i,i,i),le_rfl,le_rfl⟩
    have hi : i.rev = i := by apply Fin.ext; simp only [Fin.val_rev, i]; omega
    have hr : reflectedOrbit p = p := by
      apply Subtype.ext; simp [reflectedOrbit, p, hi]
    have empty : IsEmpty (SelfComplementary (2*n+1)) := by
      constructor
      intro P
      have h := P.property p
      rw [hr] at h
      tauto
    let _ : Fintype (SelfComplementary (2*n+1)) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff.mpr empty]
  let factor (d : ℕ) : ℤ[X] := 1 - X^d
  let stripe (a k : ℕ) := ∏ r ∈ range k, factor (a+2*r)
  let reduced (a k : ℕ) : ℤ[X] :=
    ∏ r ∈ range k, ∑ i ∈ range (a+r), ((X : ℤ[X])^2)^i
  let rising (a k : ℕ) : ℕ := ∏ r ∈ range k, (a+r)

  have stripeEven (a k : ℕ) :
      stripe (2*a) k = reduced a k * factor 2 ^ k := by
    unfold stripe reduced
    conv_rhs =>
      rhs
      rw [← card_range k, ← prod_const]
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun r _ => ?_
    unfold factor
    rw [geom_sum_mul_neg, ← pow_mul, mul_add]

  have reducedEval (a k : ℕ) :
      (reduced a k).eval (-1) = (rising a k : ℤ) := by
    simp [reduced, rising, eval_prod, eval_finsetSum]

  have stripeOddEval (a k : ℕ) :
      (stripe (2*a+1) k).eval (-1) = (2:ℤ)^k := by
    unfold stripe
    rw [eval_prod]
    conv_rhs => rw [← card_range k, ← prod_const]
    refine prod_congr rfl fun r _ => ?_
    rw [show 2*a+1+2*r=2*(a+r)+1 by omega]
    simp [factor, pow_succ, pow_mul]

  have factorNZ {d : ℕ} (hd : 0 < d) : factor d ≠ 0 := by
    intro e
    have h := congrArg (Polynomial.eval 0) e
    simp [factor, zero_pow (by omega : d ≠ 0)] at h

  let RecA (W : ℕ → ℤ[X]) (n : ℕ) : Prop :=
    W (2*n+1) * stripe (2*n+1) (n+1) = W (2*n) * stripe (4*n+2) (n+1)

  let RecB (W : ℕ → ℤ[X]) (n : ℕ) : Prop :=
    W (2*n+2) * stripe (2*n+2) (n+1) = W (2*n+1) * stripe (4*n+5) (n+1)

  have vanish {W : ℕ → ℤ[X]} {n : ℕ} (ha : RecA W n) :
      (W (2*n+1)).eval (-1) = 0 := by
    unfold RecA at ha
    rw [show 4*n+2 = 2*(2*n+1) by omega, stripeEven] at ha
    have h := congrArg (Polynomial.eval (-1)) ha
    simp only [eval_mul, stripeOddEval, eval_pow] at h
    have e : (factor 2).eval (-1) = 0 := by norm_num [factor]
    rw [e, zero_pow (Nat.succ_ne_zero _), mul_zero, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (by positivity)

  have signedStep {W : ℕ → ℤ[X]} {n : ℕ} (ha : RecA W n) (hb : RecB W n) :
      (W (2*n+2)).eval (-1) * (rising (n+1) (n+1) : ℤ) =
      (W (2*n)).eval (-1) * (rising (2*n+1) (n+1) : ℤ) := by
    unfold RecA at ha
    unfold RecB at hb
    rw [show 4*n+2 = 2*(2*n+1) by omega, stripeEven] at ha
    rw [show (2*n+2) = 2*(n+1) by omega, stripeEven,
        show 4*n+5 = 2*(2*n+2)+1 by omega] at hb
    have aux : W (2*(n+1)) * reduced (n+1) (n+1) * stripe (2*n+1) (n+1) =
        W (2*n) * reduced (2*n+1) (n+1) * stripe (2*(2*n+2)+1) (n+1) := by
      apply mul_right_cancel₀ (pow_ne_zero (n+1) (factorNZ (by decide : 0 < 2)))
      calc
        _ = W (2*(n+1)) * (reduced (n+1) (n+1) * factor 2 ^ (n+1)) *
            stripe (2*n+1) (n+1) := by ring
        _ = W (2*n+1) * stripe (2*n+1) (n+1) * stripe (2*(2*n+2)+1) (n+1) := by
          rw [hb]; ring
        _ = _ := by rw [ha]; ring
    have h := congrArg (Polynomial.eval (-1)) aux
    simp only [eval_mul, stripeOddEval, reducedEval] at h
    rw [show 2*(n+1) = 2*n+2 by omega] at h
    exact mul_right_cancel₀ (by positivity) h

  let ByLevel (m : ℕ) := Σ c : Fin m, Σ b : Fin (c.val + 1), Fin (b.val + 1)

  let levels (m : ℕ) : Orbit m ≃ ByLevel m := {
    toFun p := ⟨p.val.2.2, ⟨p.val.2.1.val, Nat.lt_succ_of_le p.property.2⟩,
      ⟨p.val.1.val, Nat.lt_succ_of_le p.property.1⟩⟩
    invFun p := ⟨(⟨p.2.2.val, by omega⟩, ⟨p.2.1.val, by omega⟩, p.1), by
      simp only [Fin.le_def]; constructor <;> omega⟩
    left_inv _ := rfl
    right_inv _ := rfl }

  let levelProd (f : ℕ → ℤ[X]) (c : ℕ) :=
    ∏ b ∈ range (c+1), ∏ a ∈ range (b+1), f (a+b+c+1)

  have levelsProd (f : ℕ → ℤ[X]) (m : ℕ) :
      (∏ p : Orbit m, f (orbitIndex p)) = ∏ c ∈ range m, levelProd f c := by
    rw [Fintype.prod_equiv (levels m) (fun p => f (orbitIndex p))
      (fun t => f (t.2.2.val+t.2.1.val+t.1.val+1)) (by intro p; rfl)]
    unfold ByLevel
    rw [Fintype.prod_sigma, ← Fin.prod_univ_eq_prod_range (levelProd f)]
    refine prod_congr rfl fun c _ => ?_
    unfold levelProd
    rw [Fintype.prod_sigma, ← Fin.prod_univ_eq_prod_range
      (fun b => ∏ a ∈ range (b+1), f (a+b+c.val+1))]
    exact prod_congr rfl fun b _ => Fin.prod_univ_eq_prod_range
      (fun a => f (a+b.val+c.val+1)) _

  let sharedCore (c : ℕ) :=
    ∏ b ∈ range (c+1), ∏ a ∈ range b, factor (a+b+c+1+1)
  let bottom (c : ℕ) := ∏ b ∈ range (c+1), factor (b+c+1)
  let top (c : ℕ) := ∏ b ∈ range (c+1), factor (2*b+c+2)

  have splitBottom (c : ℕ) :
      levelProd factor c = sharedCore c * bottom c := by
    unfold levelProd sharedCore bottom
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun b _ => ?_
    rw [prod_range_succ']
    simp only [zero_add]
    congr 1
    exact prod_congr rfl fun a _ => congrArg factor (by omega)

  have splitTop (c : ℕ) :
      levelProd (fun i => factor (i+1)) c = sharedCore c * top c := by
    unfold levelProd sharedCore top
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun b _ => ?_
    rw [prod_range_succ]
    congr 2; omega

  have separate (a n : ℕ) :
      (∏ i ∈ range (2*n), factor (i+a)) = stripe a n * stripe (a+1) n := by
    unfold stripe
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2*(n+1)=2*n+1+1 by omega, prod_range_succ, prod_range_succ, ih,
         prod_range_succ, prod_range_succ (fun r => factor (a+1+2*r))]
      rw [show 2*n+a=a+2*n by omega, show 2*n+1+a=a+1+2*n by omega]
      ring

  have topSplit (c k : ℕ) (h : k ≤ c+1) :
      top c = stripe (c+2) k * stripe (c+2+2*k) (c+1-k) := by
    unfold top stripe
    conv_lhs => rw [← Nat.add_sub_of_le h, prod_range_add]
    congr 1
    · exact prod_congr rfl fun i _ => congrArg factor (by omega)
    · exact prod_congr rfl fun i _ => congrArg factor (by omega)

  have bottomEven (n : ℕ) :
      bottom (2*n) = stripe (2*n+1) (n+1) * stripe (2*n+2) n := by
    unfold bottom
    rw [prod_range_succ]
    simp_rw [add_assoc]
    rw [separate]
    unfold stripe
    rw [prod_range_succ]
    rw [show 2*n+(2*n+1)=2*n+1+2*n by omega]
    ring

  have bottomOdd (n : ℕ) :
      bottom (2*n+1) = stripe (2*n+2) (n+1) * stripe (2*n+3) (n+1) := by
    unfold bottom
    rw [show 2*n+1+1=2*(n+1) by omega]
    simp_rw [add_assoc]
    exact separate (2*n+2) (n+1)

  have stepLevel {W : ℕ → ℤ[X]} (ha : ∀ n, RecA W n) (hb : ∀ n, RecB W n) (c : ℕ) :
      W (c+1) * levelProd factor c = W c * levelProd (fun i => factor (i+1)) c := by
    rw [splitTop, splitBottom]
    rcases Nat.even_or_odd c with ⟨n,hn⟩ | ⟨n,hn⟩
    · rw [hn, ← two_mul, bottomEven, topSplit _ n (by omega),
         show 2*n+2+2*n = 4*n+2 by omega, show 2*n+1-n = n+1 by omega]
      calc
        _ = (W (2*n+1) * stripe (2*n+1) (n+1)) *
            (sharedCore (2*n) * stripe (2*n+2) n) := by ring
        _ = _ := by rw [ha n]; ring
    · rw [hn, bottomOdd, topSplit _ (n+1) (by omega),
         show 2*n+1+2+2*(n+1) = 4*n+5 by omega, show 2*n+1+1-(n+1) = n+1 by omega]
      calc
        _ = (W (2*n+2) * stripe (2*n+2) (n+1)) *
            (sharedCore (2*n+1) * stripe (2*n+3) (n+1)) := by ring
        _ = _ := by rw [hb n]; ring

  have weightedProduct {W : ℕ → ℤ[X]} (h0 : W 0 = 1)
      (ha : ∀ n, RecA W n) (hb : ∀ n, RecB W n) (m : ℕ) :
      W m * (∏ p : Orbit m, (1 - X ^ orbitIndex p)) =
        ∏ p : Orbit m, (1 - X ^ (orbitIndex p + 1)) := by
    change W m * (∏ p : Orbit m, factor (orbitIndex p)) =
      ∏ p : Orbit m, factor (orbitIndex p + 1)
    rw [levelsProd factor, levelsProd (fun i => factor (i+1))]
    induction m with
    | zero => simp [h0]
    | succ m ih =>
      rw [prod_range_succ, prod_range_succ, ← ih, mul_left_comm, stepLevel ha hb m]
      ring



  have firstWeight : orbitEnumerator 0 = 1 := by
    let e : PlanePartition 0 := ⟨∅, by simp⟩
    have ue (p : PlanePartition 0) : p = e := by
      apply Subtype.ext
      ext t
      exact Fin.elim0 t.val.1
    let _ : Fintype (PlanePartition 0) := Fintype.ofFinite _
    unfold orbitEnumerator
    rw [Fintype.sum_eq_single e (by intro p hp; exact (hp (ue p)).elim)]
    simp [e]
  let stepCount (A : ℕ → ℕ) : Prop :=
    ∀ n, A (n+1) * rising (n+1) (n+1) = A n * rising (2*n+1) (n+1)

  have evenCount (A : ℕ → ℕ) (hA : stepCount A) (h0 : A 0 = 1)
      (ha : ∀ n, RecA orbitEnumerator n) (hb : ∀ n, RecB orbitEnumerator n) (n : ℕ) :
      (orbitEnumerator (2*n)).eval (-1) = (A n : ℤ) := by
    induction n with
    | zero => simp [h0, firstWeight]
    | succ n ih =>
      have nz : 0 < rising (n+1) (n+1) :=
        Finset.prod_pos (by intro r _; omega)
      apply mul_right_cancel₀ (show (rising (n+1) (n+1) : ℤ) ≠ 0 by positivity)
      rw [show 2*(n+1) = 2*n+2 by omega, signedStep (ha n) (hb n), ih,
          ← Nat.cast_mul, ← Nat.cast_mul, hA n]
  have ha : ∀ n, RecA orbitEnumerator n := by
    intro n
    unfold RecA
    rw [quantum, quantum]
    exact h₁ n
  have hb : ∀ n, RecB orbitEnumerator n := by
    intro n
    unfold RecB
    rw [quantum, quantum]
    exact h₂ n
  have hm : stepCount (fun n => Nat.card (SelfComplementary (2*n))) := by
    intro n
    dsimp only
    apply Int.ofNat_inj.mp
    rw [Nat.cast_mul, Nat.cast_mul, ordinary, ordinary]
    exact h₃ n
  have hg : stepCount (fun n => Nat.card (AlternatingSignMatrix n)) := by
    intro n
    dsimp only
    rw [(matrixPower (n+1)).2, (matrixPower n).2]
    exact h₄ n
  have c0 : Nat.card (SelfComplementary (2*0)) = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    constructor
    · constructor
      intro a b
      apply Subtype.ext
      apply Subtype.ext
      ext p
      exact Fin.elim0 p.val.1
    · exact ⟨⟨⟨∅, by simp⟩, fun p => Fin.elim0 p.val.1⟩⟩
  have a0 : Nat.card (AlternatingSignMatrix 0) = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    constructor
    · constructor
      intro a b
      apply Subtype.ext
      ext i j
      exact Fin.elim0 i
    · exact ⟨⟨0,fun i => Fin.elim0 i,fun j => Fin.elim0 j⟩⟩
  have em := evenCount (fun n => Nat.card (SelfComplementary (2*n))) hm c0 ha hb
  have eg := evenCount (fun n => Nat.card (AlternatingSignMatrix n)) hg a0 ha hb
  refine ⟨?_,?_,?_⟩
  · intro m
    have hp := weightedProduct firstWeight ha hb m
    let chosen := (inferInstance : Fintype (Orbit m))
    have he (e : Fintype (Orbit m)) :
        orbitEnumerator m * (∏ p ∈ @Finset.univ (Orbit m) e, (1 - X ^ orbitIndex p)) =
          ∏ p ∈ @Finset.univ (Orbit m) e, (1 - X ^ (orbitIndex p + 1)) := by
      rw [Subsingleton.elim e chosen]
      exact hp
    exact he (Fintype.ofFinite _)
  · intro m
    rcases Nat.even_or_odd m with ⟨n,hn⟩ | ⟨n,hn⟩
    · rw [hn, ← two_mul]; exact em n
    · rw [hn, vanish (ha n), oddNoSC, Nat.cast_zero]
  · intro n
    have ef := (matrixPower n).1
    let _ : Fintype (SelfComplementary (2*n)) := Fintype.ofFinite _
    let _ : Fintype (AlternatingSignMatrix n) := Fintype.ofFinite _
    have he : Nat.card (SelfComplementary (2*n)) = Nat.card (AlternatingSignMatrix n) :=
      Int.ofNat_inj.mp ((em n).symm.trans (eg n))
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at he
    exact ⟨Fintype.equivOfCardEq he⟩

end OMA.R_mo_256498_R2
