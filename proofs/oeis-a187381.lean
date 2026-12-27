import OMAStatements.S_oeis_a187381
import Mathlib

/-! The general translation-counting and power-series lemmas follow Genbox’s proof in
PR 23762. The final section certifies the enumeration and coefficients for this move set. -/

namespace OMA.TourCount

abbrev Point := ℤ × ℤ

private def coordValues {k : ℕ} (f : Fin (k+1) → ℤ) : Finset ℤ :=
  Finset.univ.image f

private theorem value_member {k : ℕ} (f : Fin (k+1) → ℤ) (i : Fin (k+1)) :
    f i ∈ coordValues f := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

private theorem coord_nonempty {k : ℕ} (f : Fin (k+1) → ℤ) :
    (coordValues f).Nonempty := ⟨f 0, value_member f 0⟩

def low {k : ℕ} (f : Fin (k+1) → ℤ) : ℤ :=
  (coordValues f).min' (coord_nonempty f)

def high {k : ℕ} (f : Fin (k+1) → ℤ) : ℤ :=
  (coordValues f).max' (coord_nonempty f)

def span {k : ℕ} (f : Fin (k+1) → ℤ) : ℕ := (high f - low f).toNat

theorem low_le {k : ℕ} (f : Fin (k+1) → ℤ) (i : Fin (k+1)) :
    low f ≤ f i := Finset.min'_le _ _ (value_member f i)

theorem le_high {k : ℕ} (f : Fin (k+1) → ℤ) (i : Fin (k+1)) :
    f i ≤ high f := Finset.le_max' _ _ (value_member f i)

theorem at_low {k : ℕ} (f : Fin (k+1) → ℤ) : ∃ i, f i = low f :=
  let ⟨i, _, h⟩ := Finset.mem_image.1 (Finset.min'_mem (coordValues f) _); ⟨i, h⟩

theorem at_high {k : ℕ} (f : Fin (k+1) → ℤ) : ∃ i, f i = high f :=
  let ⟨i, _, h⟩ := Finset.mem_image.1 (Finset.max'_mem (coordValues f) _); ⟨i, h⟩

theorem span_cast {k : ℕ} (f : Fin (k+1) → ℤ) :
    ((span f : ℕ) : ℤ) = high f - low f :=
  Int.toNat_of_nonneg (sub_nonneg.mpr ((low_le f 0).trans (le_high f 0)))

def GoodShift {k : ℕ} (n : ℕ) (f : Fin (k+1) → ℤ) :=
  {x : ℤ // ∀ i, 0 ≤ x + f i ∧ x + f i < n}

private theorem shift_low {k n : ℕ} {f : Fin (k+1) → ℤ}
    (c : GoodShift n f) : 0 ≤ c.val + low f :=
  (at_low f).elim fun i eq => eq ▸ (c.property i).1

private theorem shift_high {k n : ℕ} {f : Fin (k+1) → ℤ}
    (c : GoodShift n f) : c.val + high f < n :=
  (at_high f).elim fun i eq => eq ▸ (c.property i).2

private def shiftIndex {k : ℕ} (n : ℕ) (f : Fin (k+1) → ℤ) (c : GoodShift n f) :
    Fin (n - span f) :=
  ⟨(c.val + low f).toNat, by
    have := Int.toNat_of_nonneg (shift_low c); have := shift_high c; have := span_cast f; omega⟩

private def indexShift {k : ℕ} (n : ℕ) (f : Fin (k+1) → ℤ) (u : Fin (n - span f)) :
    GoodShift n f :=
  ⟨u.val - low f, fun i => by
    have := span_cast f; have := low_le f i; have := le_high f i; have := u.isLt; omega⟩

def shifts {k : ℕ} (n : ℕ) (f : Fin (k+1) → ℤ) :
    GoodShift n f ≃ Fin (n - span f) where
  toFun := shiftIndex n f
  invFun := indexShift n f
  left_inv c := Subtype.ext <| show (((c.val + low f).toNat : ℕ) : ℤ) - low f = c.val by
    rw [Int.toNat_of_nonneg (shift_low c)]; omega
  right_inv u := Fin.ext <| show ((u.val : ℤ) - low f + low f).toNat = u.val by simp

def Inside (n : ℕ) (p : Point) : Prop :=
  (0 ≤ p.1 ∧ p.1 < n) ∧ (0 ≤ p.2 ∧ p.2 < n)

def Offsets {k : ℕ} (n : ℕ) (walk : Fin (k+1) → Point) :=
  {t : Point // ∀ i, Inside n (t + walk i)}

private def separate {k : ℕ} (n : ℕ) (walk : Fin (k+1) → Point) :
    Offsets n walk ≃
      GoodShift n (fun i => (walk i).1) × GoodShift n (fun i => (walk i).2) where
  toFun t := (⟨t.val.1, fun i => (t.property i).1⟩, ⟨t.val.2, fun i => (t.property i).2⟩)
  invFun t := ⟨(t.1.val, t.2.val), fun i => ⟨t.1.property i, t.2.property i⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

def placements {k : ℕ} (n : ℕ) (walk : Fin (k+1) → Point) :
    Offsets n walk ≃ (Fin (n - span (fun i => (walk i).1)) ×
      Fin (n - span (fun i => (walk i).2))) :=
  (separate n walk).trans (Equiv.prodCongr (shifts n _) (shifts n _))

def walk {k : ℕ} (u : Fin k → Point) (i : Fin (k+1)) : Point :=
  ∑ j ∈ (Finset.univ : Finset (Fin k)).filter (fun j => j.val < i.val), u j

@[simp] theorem walk_zero {k : ℕ} (u : Fin k → Point) : walk u 0 = 0 := by
  simp [walk]

theorem walk_succ {k : ℕ} (u : Fin k → Point) (i : Fin k) :
    walk u i.succ = walk u i.castSucc + u i := by
  have split :
      (Finset.univ : Finset (Fin k)).filter (fun j => j.val < i.val+1) =
      insert i ((Finset.univ : Finset (Fin k)).filter (fun j => j.val < i.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  change (∑ j ∈ (Finset.univ : Finset (Fin k)).filter (fun j => j.val < i.val+1), u j) =
    (∑ j ∈ (Finset.univ : Finset (Fin k)).filter (fun j => j.val < i.val), u j) + u i
  rw [split, Finset.sum_insert (by simp), add_comm]

def coordinates {n : ℕ} (p : Fin n × Fin n) : Point :=
  ((p.1.val : ℤ), (p.2.val : ℤ))

theorem coordinates_injective {n : ℕ} : Function.Injective (@coordinates n) := fun p q h => by
  simpa [coordinates, Prod.ext_iff, Fin.ext_iff] using h

theorem coordinates_inside {n : ℕ} (p : Fin n × Fin n) : Inside n (coordinates p) := by
  simp [coordinates, Inside]

def board {n : ℕ} (p : Point) (h : Inside n p) : Fin n × Fin n :=
  (⟨p.1.toNat, by have := h.1; omega⟩, ⟨p.2.toNat, by have := h.2; omega⟩)

@[simp] theorem coordinates_board {n : ℕ} (p : Point) (h : Inside n p) :
    coordinates (board p h) = p :=
  Prod.ext (Int.toNat_of_nonneg h.1.1) (Int.toNat_of_nonneg h.2.1)

def IsTour (moves : Finset Point) (n k : ℕ) (p : Fin (k+1) → Fin n × Fin n) : Prop :=
  Function.Injective p ∧ ∀ i j, j.val = i.val+1 →
    coordinates (p j) - coordinates (p i) ∈ moves

instance (moves : Finset Point) (n k : ℕ) : DecidablePred (IsTour moves n k) := fun p => by
  unfold IsTour
  infer_instance

abbrev Tours (moves : Finset Point) (n k : ℕ) :=
  {p : Fin (k+1) → Fin n × Fin n // IsTour moves n k p}

abbrev MoveWord (moves : Finset Point) (k : ℕ) :=
  Fin k → {s : Point // s ∈ moves}

def relative {moves : Finset Point} {k : ℕ} (u : MoveWord moves k) : Fin (k+1) → Point :=
  walk (fun j => (u j).val)

def Simple {moves : Finset Point} {k : ℕ} (u : MoveWord moves k) : Prop :=
  Function.Injective (relative u)

instance (moves : Finset Point) (k : ℕ) : DecidablePred (@Simple moves k) := fun u => by
  unfold Simple
  infer_instance

abbrev SimpleWord (moves : Finset Point) (k : ℕ) :=
  {u : MoveWord moves k // Simple u}

def steps {moves : Finset Point} {n k : ℕ} (p : Tours moves n k) : MoveWord moves k :=
  fun j =>
    ⟨coordinates (p.val j.succ) - coordinates (p.val j.castSucc), p.property.2 _ _ rfl⟩

theorem relative_steps {moves : Finset Point} {n k : ℕ} (p : Tours moves n k)
    (i : Fin (k+1)) : relative (steps p) i = coordinates (p.val i) - coordinates (p.val 0) := by
  refine Fin.induction ?_ (fun j ih => ?_) i
  · simp [relative]
  · unfold relative at ih ⊢
    rw [walk_succ, ih]
    exact sub_add_sub_cancel' _ _ _

private theorem simple_steps {moves : Finset Point} {n k : ℕ} (p : Tours moves n k) :
    Simple (steps p) := by
  intro i j eq
  rw [relative_steps, relative_steps, sub_left_inj] at eq
  exact p.property.1 (coordinates_injective eq)

abbrev ShiftedWord (moves : Finset Point) (n k : ℕ) :=
  Σ u : SimpleWord moves k, Offsets n (relative u.val)

def extract {moves : Finset Point} {n k : ℕ} (p : Tours moves n k) :
    ShiftedWord moves n k := by
  refine ⟨⟨steps p, simple_steps p⟩, ⟨coordinates (p.val 0), fun i => ?_⟩⟩
  rw [relative_steps, add_sub_cancel]
  exact coordinates_inside (p.val i)

def reconstruct {moves : Finset Point} {n k : ℕ} (x : ShiftedWord moves n k) :
    Tours moves n k := by
  let p (i : Fin (k+1)) := board (x.2.val + relative x.1.val i) (x.2.property i)
  have geometry (i : Fin (k+1)) : coordinates (p i) = x.2.val+relative x.1.val i :=
    coordinates_board _ _
  refine ⟨p, ?_, ?_⟩
  · intro i j eq
    have eqZ := congrArg coordinates eq
    rw [geometry, geometry, add_right_inj] at eqZ
    exact x.1.property eqZ
  · intro i j step
    let edge : Fin k := ⟨i.val, by have h := j.isLt; omega⟩
    have earlier : edge.castSucc = i := Fin.ext rfl
    have later : edge.succ = j := Fin.ext step.symm
    rw [← earlier, ← later, geometry, geometry]
    unfold relative
    rw [walk_succ, add_sub_add_left_eq_sub, add_sub_cancel_left]
    exact (x.1.val edge).property

@[simp] theorem reconstruct_coord {moves : Finset Point} {n k : ℕ} (x : ShiftedWord moves n k)
    (i : Fin (k+1)) : coordinates ((reconstruct x).val i) = x.2.val + relative x.1.val i :=
  coordinates_board _ (x.2.property i)

theorem reconstruct_extract {moves : Finset Point} {n k : ℕ} (p : Tours moves n k) :
    reconstruct (extract p) = p := by
  refine Subtype.ext (funext fun i => coordinates_injective ?_)
  rw [reconstruct_coord]
  exact (congrArg _ (relative_steps p i)).trans (add_sub_cancel _ _)

private theorem offset_heq {k n : ℕ} {u v : Fin (k+1) → Point} (eq : u = v)
    {x : Offsets n u} {y : Offsets n v} (same : x.val = y.val) : HEq x y := by
  cases eq
  exact heq_of_eq (Subtype.ext same)

theorem extract_reconstruct {moves : Finset Point} {n k : ℕ} (x : ShiftedWord moves n k) :
    extract (reconstruct x) = x := by
  have word : (extract (reconstruct x)).1 = x.1 := by
    refine Subtype.ext (funext fun j => Subtype.ext ?_)
    change coordinates ((reconstruct x).val j.succ) -
      coordinates ((reconstruct x).val j.castSucc) = (x.1.val j).val
    rw [reconstruct_coord, reconstruct_coord]
    unfold relative
    rw [walk_succ]
    abel
  have shift : (extract (reconstruct x)).2.val = x.2.val := by
    change coordinates ((reconstruct x).val 0) = x.2.val
    rw [reconstruct_coord]
    simp [relative]
  exact Sigma.ext word (offset_heq (congrArg (fun u : SimpleWord moves k => relative u.val) word) shift)

def shiftedTours (moves : Finset Point) (n k : ℕ) :
    Tours moves n k ≃ ShiftedWord moves n k :=
  ⟨extract, reconstruct, reconstruct_extract, extract_reconstruct⟩

def width {moves : Finset Point} {k : ℕ} (u : MoveWord moves k) : ℕ :=
  span (fun i => (relative u i).1)

def height {moves : Finset Point} {k : ℕ} (u : MoveWord moves k) : ℕ :=
  span (fun i => (relative u i).2)

abbrev IndexedPlacement {moves : Finset Point} {k : ℕ} (n : ℕ) (u : MoveWord moves k) :=
  Fin (n - width u) × Fin (n - height u)

def tourEquiv (moves : Finset Point) (n k : ℕ) :
    Tours moves n k ≃ (Σ u : SimpleWord moves k, IndexedPlacement n u.val) :=
  (shiftedTours moves n k).trans (Equiv.sigmaCongrRight fun u => placements n (relative u.val))

theorem card_tours (moves : Finset Point) (n k : ℕ) :
    Fintype.card (Tours moves n k) =
      ∑ u : SimpleWord moves k, (n - width u.val) * (n - height u.val) := by
  rw [Fintype.card_congr (tourEquiv moves n k), Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_fin]

theorem count (moves : Finset Point) (n k : ℕ) :
    ((Finset.univ : Finset (Fin (k+1) → Fin n × Fin n)).filter (IsTour moves n k)).card =
      ∑ u : SimpleWord moves k, (n - width u.val) * (n - height u.val) := by
  simpa only [Fintype.card_subtype] using card_tours moves n k

theorem countList (moves : List Point) (n k : ℕ) :
    ((Finset.univ : Finset (Fin (k+1) → Fin n × Fin n)).filter
      (fun p => Function.Injective p ∧ ∀ i j, j.val = i.val+1 →
        coordinates (p j) - coordinates (p i) ∈ moves)).card =
      ∑ u : SimpleWord moves.toFinset k, (n - width u.val) * (n - height u.val) := by
  rw [← count moves.toFinset n k]
  congr 1
  ext p
  simp [IsTour]

end OMA.TourCount

namespace TourMoments

open scoped BigOperators

def placements {α : Type*} (walks : Finset α) (width height : α → ℕ) (n : ℕ) : ℕ :=
  ∑ w ∈ walks, (n-width w)*(n-height w)

def sums {α : Type*} (walks : Finset α) (width height : α → ℕ) : ℤ :=
  ∑ w ∈ walks, ((width w : ℤ) + height w)

def products {α : Type*} (walks : Finset α) (width height : α → ℕ) : ℤ :=
  ∑ w ∈ walks, ((width w : ℤ) * height w)

theorem quadratic {α : Type*} (walks : Finset α) (width height : α → ℕ) (n : ℕ)
    (hw : ∀ w ∈ walks, width w ≤ n) (hh : ∀ w ∈ walks, height w ≤ n) :
    (placements walks width height n : ℤ) =
      walks.card * (n : ℤ)^2 - sums walks width height * n + products walks width height := by
  rw [placements, sums, products, Finset.card_eq_sum_ones]
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun w hw' => by
    rw [Nat.cast_sub (hw w hw'), Nat.cast_sub (hh w hw')]; ring

end TourMoments

namespace OMA.TourExample187381

open OMA.TourCount
open OMA.S_oeis_a187381 (a moves)
open scoped BigOperators

private abbrev Words := SimpleWord moves.toFinset 6
private def allWords : Finset Words := Finset.univ
private def wide (w : Words) : ℕ := width w.val
private def tall (w : Words) : ℕ := height w.val

private theorem placements_eq (n : ℕ) :
    a n = TourMoments.placements allWords wide tall n := by
  unfold OMA.S_oeis_a187381.a OMA.S_oeis_a187381.IsTour
  exact countList moves n 6

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem width_bound : ∀ w : Words, wide w ≤ 6 ∧ tall w ≤ 6 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem moments : allWords.card = 487 ∧
    TourMoments.sums allWords wide tall = 3198 ∧
    TourMoments.products allWords wide tall = 5104 := by
  decide +kernel

private theorem tail (n : ℕ) (hn : 6 ≤ n) :
    (a n : ℤ) = 487 * (n : ℤ)^2 + (-3198) * n + 5104 := by
  rw [placements_eq]
  have out := TourMoments.quadratic allWords wide tall n
    (fun w _ => (width_bound w).1.trans hn) (fun w _ => (width_bound w).2.trans hn)
  rw [moments.1, moments.2.1, moments.2.2] at out
  exact out.trans (by push_cast; ring)

private def table (i : ℕ) : ℕ := ([0, 0, 0, 18, 324, 1418, 3448, 6581, 10688] : List ℕ)[i]!

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prefix_check : ∀ i : Fin 9,
    TourMoments.placements allWords wide tall i = table i := by
  decide +kernel

private theorem values (i : ℕ) (hi : i < 9) : (a i : ℤ) = table i := by
  have checked := prefix_check ⟨i, hi⟩
  change TourMoments.placements allWords wide tall i = table i at checked
  rw [placements_eq, checked]

open PowerSeries in
set_option maxHeartbeats 1800000 in
theorem main : type_of% @OMA.S_oeis_a187381.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    simpa only [sub_eq_add_neg, neg_mul] using tail n (by omega)
  · have v := values
    have t := tail
    generalize a = f at v t ⊢
    ext (_|_|_|_|_|_|_|_|_|n) <;>
      simp (disch := omega) [v,table,t,pow_succ,mul_sub,sub_mul,add_mul,mul_add,← mul_assoc,
        coeff_succ_mul_X,coeff_X,coeff_mul_C,← map_ofNat (C : ℤ →+* _),-eq_intCast] <;> first | decide | ring
  · intro n hn
    simp (disch := omega) [tail, Nat.cast_sub]
    ring

end OMA.TourExample187381

theorem OMA.solution : type_of% @OMA.S_oeis_a187381.main :=
  OMA.TourExample187381.main
