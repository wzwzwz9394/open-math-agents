import OMAReductions.R_Arxiv_2607_08366_min_modulus_R1_H1_R3_H3_R1_H4_R1
import Mathlib

/-
Farkas infeasibility certificates for 15 <= n <= 21.
Step Arxiv.2607.08366.min_modulus.R1.H1.R3.H3.R1.H4.R1.H3: proves ¬ Feasible n r u v
for every 15 ≤ n ≤ 21 using explicit integer Farkas dual multipliers on exchangeRows n
and lengthRows n, verified in the Lean kernel via a polymorphic linear-combination checker.
-/
-- Credit: @benfavre

private lemma min_zero_le_mul {c x : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : min c 0 ≤ c * x := by
  rcases le_total c 0 with hc | hc
  · rw [min_eq_left hc]
    nlinarith
  · rw [min_eq_right hc]
    exact mul_nonneg hc hx0

private def insertAdd {K : Type} [DecidableEq K] (k : K) (a : ℚ) : List (K × ℚ) → List (K × ℚ)
  | [] => if a = 0 then [] else [(k, a)]
  | (k', b) :: rest => if k = k' then (k', b + a) :: rest else (k', b) :: insertAdd k a rest

private def evalAssoc {K : Type} (f : K → ℚ) (xs : List (K × ℚ)) : ℚ :=
  (xs.map fun p => p.2 * f p.1).sum

private def lowerAssoc {K : Type} (xs : List (K × ℚ)) : ℚ :=
  (xs.map fun p => min p.2 0).sum

private lemma evalAssoc_insertAdd {K : Type} [DecidableEq K] (f : K → ℚ) (k : K) (a : ℚ)
    (xs : List (K × ℚ)) :
    evalAssoc f (insertAdd k a xs) = a * f k + evalAssoc f xs := by
  induction xs with
  | nil =>
    unfold insertAdd evalAssoc
    split_ifs with h
    · subst h; simp
    · simp
  | cons p rest ih =>
    rcases p with ⟨k', b⟩
    unfold insertAdd evalAssoc
    split_ifs with h
    · subst h
      simp only [List.map_cons, List.sum_cons]
      ring
    · simp only [List.map_cons, List.sum_cons]
      unfold evalAssoc at ih
      rw [ih]
      ring

private lemma lowerAssoc_le_evalAssoc {K : Type} (f : K → ℚ)
    (hf : ∀ k, 0 ≤ f k ∧ f k ≤ 1) (xs : List (K × ℚ)) :
    lowerAssoc xs ≤ evalAssoc f xs := by
  induction xs with
  | nil => simp [lowerAssoc, evalAssoc]
  | cons p rest ih =>
    simp only [lowerAssoc, evalAssoc, List.map_cons, List.sum_cons] at ih ⊢
    exact add_le_add (min_zero_le_mul (hf p.1).1 (hf p.1).2) ih

private def addTerms {α : Type} [DecidableEq α] (w : ℚ) :
    List (((ℕ × ℕ) ⊕ α) × ℚ) → List ((ℕ × ℕ) × ℚ) × List (α × ℚ) →
      List ((ℕ × ℕ) × ℚ) × List (α × ℚ)
  | [], acc => acc
  | (k, a) :: rest, (ar, au) =>
    if a = 0 then addTerms w rest (ar, au)
    else
      match k with
      | Sum.inl p => addTerms w rest (insertAdd p (w * a) ar, au)
      | Sum.inr e => addTerms w rest (ar, insertAdd e (w * a) au)

private lemma eval_addTerms {α : Type} [DecidableEq α]
    (r : ℕ × ℕ → ℚ) (u : α → ℚ) (w : ℚ)
    (ts : List (((ℕ × ℕ) ⊕ α) × ℚ))
    (acc : List ((ℕ × ℕ) × ℚ) × List (α × ℚ)) :
    evalAssoc r (addTerms w ts acc).1 + evalAssoc u (addTerms w ts acc).2 =
    w * (ts.map fun (k, a) => a * Sum.elim r u k).sum +
      (evalAssoc r acc.1 + evalAssoc u acc.2) := by
  induction ts generalizing acc with
  | nil => simp [addTerms]
  | cons p rest ih =>
    rcases p with ⟨k, a⟩
    rcases acc with ⟨ar, au⟩
    simp only [addTerms, List.map_cons, List.sum_cons]
    split_ifs with ha
    · subst ha
      rw [ih]
      ring
    · cases k with
      | inl q =>
        simp only [Sum.elim_inl]
        rw [ih, evalAssoc_insertAdd]
        ring
      | inr e =>
        simp only [Sum.elim_inr]
        rw [ih, evalAssoc_insertAdd]
        ring

private def insertRun {K U : Type} [DecidableEq K] (key : K × ℕ × ℕ) (wu : ℚ × U) :
    List ((K × ℕ × ℕ) × List (ℚ × U)) → List ((K × ℕ × ℕ) × List (ℚ × U))
  | [] => [(key, [wu])]
  | (key', wus) :: rest =>
      if key = key' then (key', wu :: wus) :: rest else (key', wus) :: insertRun key wu rest

private def evalRunGroup {K U : Type} (f : K → ℚ) (shift : K → ℕ → K) (rPoly : U → ℕ → ℚ)
    (g : (K × ℕ × ℕ) × List (ℚ × U)) : ℚ :=
  ((List.range' g.1.2.1 g.1.2.2).map fun y =>
    ((g.2.map fun p => p.1 * rPoly p.2 y).sum) * f (shift g.1.1 y)).sum

private def lowerRunGroup {K U : Type} (rPoly : U → ℕ → ℚ)
    (g : (K × ℕ × ℕ) × List (ℚ × U)) : ℚ :=
  ((List.range' g.1.2.1 g.1.2.2).map fun y =>
    min ((g.2.map fun p => p.1 * rPoly p.2 y).sum) 0).sum

private def evalRunGroups {K U : Type} (f : K → ℚ) (shift : K → ℕ → K) (rPoly : U → ℕ → ℚ)
    (gs : List ((K × ℕ × ℕ) × List (ℚ × U))) : ℚ :=
  (gs.map (evalRunGroup f shift rPoly)).sum

private def lowerRunGroups {K U : Type} (rPoly : U → ℕ → ℚ)
    (gs : List ((K × ℕ × ℕ) × List (ℚ × U))) : ℚ :=
  (gs.map (lowerRunGroup rPoly)).sum

private lemma list_sum_map_add {ι : Type} (l : List ι) (f g : ι → ℚ) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x rest ih => simp [ih]; ring

private lemma list_sum_map_mul_left {ι : Type} (l : List ι) (c : ℚ) (f : ι → ℚ) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x rest ih => simp [ih]; ring

private lemma evalRunGroups_insertRun {K U : Type} [DecidableEq K]
    (f : K → ℚ) (shift : K → ℕ → K) (rPoly : U → ℕ → ℚ)
    (base : K) (start count : ℕ) (w : ℚ) (run : U)
    (gs : List ((K × ℕ × ℕ) × List (ℚ × U))) :
    evalRunGroups f shift rPoly (insertRun (base, start, count) (w, run) gs) =
    w * ((List.range' start count).map fun y => rPoly run y * f (shift base y)).sum +
      evalRunGroups f shift rPoly gs := by
  induction gs with
  | nil =>
    simp only [insertRun, evalRunGroups, evalRunGroup, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    rw [← list_sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun y _ => ?_
    ring
  | cons g rest ih =>
    rcases g with ⟨key', wus⟩
    simp only [insertRun]
    split_ifs with h
    · subst h
      simp only [evalRunGroups, evalRunGroup, List.map_cons, List.sum_cons]
      have hsplit :
          ((List.range' start count).map fun y =>
            (w * rPoly run y + (wus.map fun p => p.1 * rPoly p.2 y).sum) * f (shift base y)).sum =
          w * ((List.range' start count).map fun y => rPoly run y * f (shift base y)).sum +
          ((List.range' start count).map fun y =>
            (wus.map fun p => p.1 * rPoly p.2 y).sum * f (shift base y)).sum := by
        rw [← list_sum_map_mul_left, ← list_sum_map_add]
        congr 1
        refine List.map_congr_left fun y _ => ?_
        ring
      rw [hsplit]
      ring
    · simp only [evalRunGroups, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      ring

private lemma lowerRunGroups_le_evalRunGroups {K U : Type}
    (f : K → ℚ) (hf : ∀ k, 0 ≤ f k ∧ f k ≤ 1) (shift : K → ℕ → K) (rPoly : U → ℕ → ℚ)
    (gs : List ((K × ℕ × ℕ) × List (ℚ × U))) :
    lowerRunGroups rPoly gs ≤ evalRunGroups f shift rPoly gs := by
  induction gs with
  | nil => simp [lowerRunGroups, evalRunGroups]
  | cons g rest ih =>
    simp only [lowerRunGroups, evalRunGroups, List.map_cons, List.sum_cons] at ih ⊢
    refine add_le_add ?_ ih
    unfold lowerRunGroup evalRunGroup
    clear ih rest
    induction (List.range' g.1.2.1 g.1.2.2) with
    | nil => simp
    | cons y ys ihy =>
      simp only [List.map_cons, List.sum_cons] at ihy ⊢
      exact add_le_add (min_zero_le_mul (hf _).1 (hf _).2) ihy

private def addRuns {K U : Type} [DecidableEq K]
    (rBase : U → K) (rStart rCount : U → ℕ) (w : ℚ) :
    List U → List ((K × ℕ × ℕ) × List (ℚ × U)) → List ((K × ℕ × ℕ) × List (ℚ × U))
  | [], gs => gs
  | run :: rest, gs =>
    addRuns rBase rStart rCount w rest (insertRun (rBase run, rStart run, rCount run) (w, run) gs)

private lemma eval_addRuns {K U : Type} [DecidableEq K]
    (f : K → ℚ) (shift : K → ℕ → K) (rBase : U → K) (rStart rCount : U → ℕ) (rPoly : U → ℕ → ℚ)
    (w : ℚ) (rs : List U) (gs : List ((K × ℕ × ℕ) × List (ℚ × U))) :
    evalRunGroups f shift rPoly (addRuns rBase rStart rCount w rs gs) =
    w * (rs.map fun run =>
      ((List.range' (rStart run) (rCount run)).map fun y =>
        rPoly run y * f (shift (rBase run) y)).sum).sum +
    evalRunGroups f shift rPoly gs := by
  induction rs generalizing gs with
  | nil => simp [addRuns]
  | cons run rest ih =>
    simp only [addRuns, List.map_cons, List.sum_cons]
    rw [ih, evalRunGroups_insertRun]
    ring

private def collectExchangeSorted {α R U : Type} [DecidableEq α]
    (terms : R → List (((ℕ × ℕ) ⊕ α) × ℚ)) (isEq : R → Bool) (rhs : R → ℚ)
    (runs : R → List U) :
    ℕ → List R → List (ℕ × ℤ) → Bool × ℚ × List ((ℕ × ℕ) × ℚ) × List (α × ℚ) →
      Bool × ℚ × List ((ℕ × ℕ) × ℚ) × List (α × ℚ)
  | _, [], _, acc => acc
  | _, _, [], acc => acc
  | i, row :: rows, (idx, wz) :: ws, (ok, rsum, ar, au) =>
    if i = idx then
      let w : ℚ := (wz : ℚ)
      let ok' := ok && (decide (0 ≤ wz) || isEq row) && (runs row).isEmpty
      let (ar', au') := addTerms w (terms row) (ar, au)
      collectExchangeSorted terms isEq rhs runs (i + 1) rows ws (ok', rsum + w * rhs row, ar', au')
    else
      collectExchangeSorted terms isEq rhs runs (i + 1) rows ((idx, wz) :: ws) (ok, rsum, ar, au)

private def collectLengthSorted {β R U : Type} [DecidableEq β]
    (terms : R → List (((ℕ × ℕ) ⊕ β) × ℚ)) (isEq : R → Bool) (rhs : R → ℚ)
    (runs : R → List U) (rBase : U → ((ℕ × ℕ) ⊕ β)) (rStart rCount : U → ℕ) :
    ℕ → List R → List (ℕ × ℤ) →
      Bool × ℚ × List ((ℕ × ℕ) × ℚ) × List (β × ℚ) ×
        List ((((ℕ × ℕ) ⊕ β) × ℕ × ℕ) × List (ℚ × U)) →
      Bool × ℚ × List ((ℕ × ℕ) × ℚ) × List (β × ℚ) ×
        List ((((ℕ × ℕ) ⊕ β) × ℕ × ℕ) × List (ℚ × U))
  | _, [], _, acc => acc
  | _, _, [], acc => acc
  | i, row :: rows, (idx, wz) :: ws, (ok, rsum, ar, av, gs) =>
    if i = idx then
      let w : ℚ := (wz : ℚ)
      let ok' := ok && (decide (0 ≤ wz) || isEq row)
      let (ar', av') := addTerms w (terms row) (ar, av)
      let gs' := addRuns rBase rStart rCount w (runs row) gs
      collectLengthSorted terms isEq rhs runs rBase rStart rCount (i + 1) rows ws
        (ok', rsum + w * rhs row, ar', av', gs')
    else
      collectLengthSorted terms isEq rhs runs rBase rStart rCount (i + 1) rows ((idx, wz) :: ws)
        (ok, rsum, ar, av, gs)

private lemma collectExchangeSorted_sound {α R U : Type} [DecidableEq α]
    (terms : R → List (((ℕ × ℕ) ⊕ α) × ℚ)) (isEq : R → Bool) (rhs : R → ℚ)
    (runs : R → List U) (evalRun : U → ℚ)
    (r : ℕ × ℕ → ℚ) (u : α → ℚ)
    (i : ℕ) (rows : List R) (ws : List (ℕ × ℤ))
    (h : ∀ row ∈ rows,
      if isEq row then
        ((terms row).map fun (k, a) => a * Sum.elim r u k).sum +
        ((runs row).map evalRun).sum = rhs row
      else
        ((terms row).map fun (k, a) => a * Sum.elim r u k).sum +
        ((runs row).map evalRun).sum ≤ rhs row)
    (init : Bool × ℚ × List ((ℕ × ℕ) × ℚ) × List (α × ℚ))
    (hinit : init.1 = true → evalAssoc r init.2.2.1 + evalAssoc u init.2.2.2 ≤ init.2.1) :
    let out := collectExchangeSorted terms isEq rhs runs i rows ws init
    out.1 = true → evalAssoc r out.2.2.1 + evalAssoc u out.2.2.2 ≤ out.2.1 := by
  induction rows generalizing i ws init with
  | nil => exact hinit
  | cons row rows ih =>
    cases ws with
    | nil => exact hinit
    | cons p ws =>
      rcases p with ⟨idx, wz⟩
      rcases init with ⟨ok, rsum, ar, au⟩
      dsimp only [collectExchangeSorted]
      have htail : ∀ row' ∈ rows,
          if isEq row' then
            ((terms row').map fun (k, a) => a * Sum.elim r u k).sum +
            ((runs row').map evalRun).sum = rhs row'
          else
            ((terms row').map fun (k, a) => a * Sum.elim r u k).sum +
            ((runs row').map evalRun).sum ≤ rhs row' :=
        fun row' hr' => h row' (List.mem_cons_of_mem _ hr')
      split_ifs with hi
      · apply ih (i + 1) ws htail
        intro hok'
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok'
        have hprev := hinit hok'.1.1
        have hempty : runs row = [] := List.isEmpty_iff.mp hok'.2
        have hrow := h row List.mem_cons_self
        rw [hempty] at hrow
        simp only [List.map_nil, List.sum_nil, add_zero] at hrow
        have hmul : (wz : ℚ) * ((terms row).map fun (k, a) => a * Sum.elim r u k).sum ≤
            (wz : ℚ) * rhs row := by
          cases heq : isEq row with
          | true =>
            simp only [heq, ↓reduceIte] at hrow
            rw [hrow]
          | false =>
            simp only [heq, Bool.false_eq_true, ↓reduceIte] at hrow
            have hwz : (0 : ℤ) ≤ wz := by simpa [heq] using hok'.1.2
            have hw : (0 : ℚ) ≤ (wz : ℚ) := by exact_mod_cast hwz
            exact mul_le_mul_of_nonneg_left hrow hw
        have hadd := eval_addTerms r u (wz : ℚ) (terms row) (ar, au)
        dsimp only at hadd ⊢
        linarith
      · exact ih (i + 1) ((idx, wz) :: ws) htail (ok, rsum, ar, au) hinit

private lemma collectLengthSorted_sound {β R U : Type} [DecidableEq β]
    (terms : R → List (((ℕ × ℕ) ⊕ β) × ℚ)) (isEq : R → Bool) (rhs : R → ℚ)
    (runs : R → List U) (rBase : U → ((ℕ × ℕ) ⊕ β)) (rStart rCount : U → ℕ)
    (rPoly : U → ℕ → ℚ) (shift : ((ℕ × ℕ) ⊕ β) → ℕ → ((ℕ × ℕ) ⊕ β))
    (r : ℕ × ℕ → ℚ) (v : β → ℚ)
    (ar0 : List ((ℕ × ℕ) × ℚ))
    (i : ℕ) (rows : List R) (ws : List (ℕ × ℤ))
    (h : ∀ row ∈ rows,
      if isEq row then
        ((terms row).map fun (k, a) => a * Sum.elim r v k).sum +
        ((runs row).map fun run =>
          ((List.range' (rStart run) (rCount run)).map fun (y : ℕ) =>
            rPoly run y * Sum.elim r v (shift (rBase run) y)).sum).sum = rhs row
      else
        ((terms row).map fun (k, a) => a * Sum.elim r v k).sum +
        ((runs row).map fun run =>
          ((List.range' (rStart run) (rCount run)).map fun (y : ℕ) =>
            rPoly run y * Sum.elim r v (shift (rBase run) y)).sum).sum ≤ rhs row)
    (init : Bool × ℚ × List ((ℕ × ℕ) × ℚ) × List (β × ℚ) ×
      List ((((ℕ × ℕ) ⊕ β) × ℕ × ℕ) × List (ℚ × U)))
    (hinit : init.1 = true →
      evalAssoc r init.2.2.1 + evalAssoc v init.2.2.2.1 +
        evalRunGroups (Sum.elim r v) shift rPoly init.2.2.2.2 ≤
      evalAssoc r ar0 + init.2.1) :
    let out := collectLengthSorted terms isEq rhs runs rBase rStart rCount i rows ws init
    out.1 = true →
    evalAssoc r out.2.2.1 + evalAssoc v out.2.2.2.1 +
      evalRunGroups (Sum.elim r v) shift rPoly out.2.2.2.2 ≤
    evalAssoc r ar0 + out.2.1 := by
  induction rows generalizing i ws init with
  | nil => exact hinit
  | cons row rows ih =>
    cases ws with
    | nil => exact hinit
    | cons p ws =>
      rcases p with ⟨idx, wz⟩
      rcases init with ⟨ok, rsum, ar, av, gs⟩
      dsimp only [collectLengthSorted]
      have htail : ∀ row' ∈ rows,
          if isEq row' then
            ((terms row').map fun (k, a) => a * Sum.elim r v k).sum +
            ((runs row').map fun run =>
              ((List.range' (rStart run) (rCount run)).map fun (y : ℕ) =>
                rPoly run y * Sum.elim r v (shift (rBase run) y)).sum).sum = rhs row'
          else
            ((terms row').map fun (k, a) => a * Sum.elim r v k).sum +
            ((runs row').map fun run =>
              ((List.range' (rStart run) (rCount run)).map fun (y : ℕ) =>
                rPoly run y * Sum.elim r v (shift (rBase run) y)).sum).sum ≤ rhs row' :=
        fun row' hr' => h row' (List.mem_cons_of_mem _ hr')
      split_ifs with hi
      · apply ih (i + 1) ws htail
        intro hok'
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok'
        have hprev := hinit hok'.1
        have hrow := h row List.mem_cons_self
        have hmul : (wz : ℚ) * (((terms row).map fun (k, a) => a * Sum.elim r v k).sum +
            ((runs row).map fun run =>
              ((List.range' (rStart run) (rCount run)).map fun (y : ℕ) =>
                rPoly run y * Sum.elim r v (shift (rBase run) y)).sum).sum) ≤
            (wz : ℚ) * rhs row := by
          cases heq : isEq row with
          | true =>
            simp only [heq, ↓reduceIte] at hrow
            rw [hrow]
          | false =>
            simp only [heq, Bool.false_eq_true, ↓reduceIte] at hrow
            have hwz : (0 : ℤ) ≤ wz := by simpa [heq] using hok'.2
            have hw : (0 : ℚ) ≤ (wz : ℚ) := by exact_mod_cast hwz
            exact mul_le_mul_of_nonneg_left hrow hw
        have hadd := eval_addTerms r v (wz : ℚ) (terms row) (ar, av)
        have hruns := eval_addRuns (Sum.elim r v) shift rBase rStart rCount rPoly (wz : ℚ) (runs row) gs
        dsimp only at hadd hruns ⊢
        linarith
      · exact ih (i + 1) ((idx, wz) :: ws) htail (ok, rsum, ar, av, gs) hinit

private lemma farkas_infeasible
    {α β Re Ue Rl Ul : Type} [DecidableEq α] [DecidableEq β]
    {rows_e : List Re} {terms_e : Re → List (((ℕ × ℕ) ⊕ α) × ℚ)}
    {isEq_e : Re → Bool} {rhs_e : Re → ℚ} {runs_e : Re → List Ue} {evalRun_e : Ue → ℚ}
    {rows_l : List Rl} {terms_l : Rl → List (((ℕ × ℕ) ⊕ β) × ℚ)}
    {isEq_l : Rl → Bool} {rhs_l : Rl → ℚ} {runs_l : Rl → List Ul}
    {rBase_l : Ul → ((ℕ × ℕ) ⊕ β)} {rStart_l rCount_l : Ul → ℕ}
    {rPoly_l : Ul → ℕ → ℚ} {shift_l : ((ℕ × ℕ) ⊕ β) → ℕ → ((ℕ × ℕ) ⊕ β)}
    {r : ℕ × ℕ → ℚ} {u : α → ℚ} {v : β → ℚ}
    (hr : ∀ k, 0 ≤ r k ∧ r k ≤ 1)
    (hu : ∀ k, 0 ≤ u k ∧ u k ≤ 1)
    (hv : ∀ k, 0 ≤ v k ∧ v k ≤ 1)
    (he : ∀ row ∈ rows_e,
      if isEq_e row then
        ((terms_e row).map fun (k, a) => a * Sum.elim r u k).sum +
        ((runs_e row).map evalRun_e).sum = rhs_e row
      else
        ((terms_e row).map fun (k, a) => a * Sum.elim r u k).sum +
        ((runs_e row).map evalRun_e).sum ≤ rhs_e row)
    (hl : ∀ row ∈ rows_l,
      if isEq_l row then
        ((terms_l row).map fun (k, a) => a * Sum.elim r v k).sum +
        ((runs_l row).map fun run =>
          ((List.range' (rStart_l run) (rCount_l run)).map fun (y : ℕ) =>
            rPoly_l run y * Sum.elim r v (shift_l (rBase_l run) y)).sum).sum = rhs_l row
      else
        ((terms_l row).map fun (k, a) => a * Sum.elim r v k).sum +
        ((runs_l row).map fun run =>
          ((List.range' (rStart_l run) (rCount_l run)).map fun (y : ℕ) =>
            rPoly_l run y * Sum.elim r v (shift_l (rBase_l run) y)).sum).sum ≤ rhs_l row)
    (ws_e ws_l : List (ℕ × ℤ))
    (hcert :
      let ex := collectExchangeSorted terms_e isEq_e rhs_e runs_e 0 rows_e ws_e (true, 0, [], [])
      let ln := collectLengthSorted terms_l isEq_l rhs_l runs_l rBase_l rStart_l rCount_l
        0 rows_l ws_l (true, 0, ex.2.2.1, [], [])
      (ex.1 && ln.1 &&
        decide (ex.2.1 + ln.2.1 <
          lowerAssoc ln.2.2.1 + lowerAssoc ex.2.2.2 + lowerAssoc ln.2.2.2.1 +
          lowerRunGroups rPoly_l ln.2.2.2.2)) = true) :
    False := by
  dsimp only at hcert
  set ex := collectExchangeSorted terms_e isEq_e rhs_e runs_e 0 rows_e ws_e (true, 0, [], [])
  set ln := collectLengthSorted terms_l isEq_l rhs_l runs_l rBase_l rStart_l rCount_l
    0 rows_l ws_l (true, 0, ex.2.2.1, [], [])
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  have h1 : evalAssoc r ex.2.2.1 + evalAssoc u ex.2.2.2 ≤ ex.2.1 :=
    collectExchangeSorted_sound terms_e isEq_e rhs_e runs_e evalRun_e r u 0 rows_e ws_e he
      (true, 0, [], []) (by intro _; simp [evalAssoc]) hcert.1.1
  have h2 : evalAssoc r ln.2.2.1 + evalAssoc v ln.2.2.2.1 +
      evalRunGroups (Sum.elim r v) shift_l rPoly_l ln.2.2.2.2 ≤
      evalAssoc r ex.2.2.1 + ln.2.1 :=
    collectLengthSorted_sound terms_l isEq_l rhs_l runs_l rBase_l rStart_l rCount_l
      rPoly_l shift_l r v ex.2.2.1 0 rows_l ws_l hl (true, 0, ex.2.2.1, [], [])
      (by intro _; simp [evalAssoc, evalRunGroups]) hcert.1.2
  have hhrv : ∀ k, 0 ≤ Sum.elim r v k ∧ Sum.elim r v k ≤ 1 := by
    rintro (k | k)
    · exact hr k
    · exact hv k
  have hlr := lowerAssoc_le_evalAssoc r hr ln.2.2.1
  have hlu := lowerAssoc_le_evalAssoc u hu ex.2.2.2
  have hlv := lowerAssoc_le_evalAssoc v hv ln.2.2.2.1
  have hlruns := lowerRunGroups_le_evalRunGroups (Sum.elim r v) hhrv shift_l rPoly_l ln.2.2.2.2
  linarith [hcert.2]

private def wsE15 : List (ℕ × ℤ) :=
  [
    (0, 216990), (1, -52255), (2, 72), (4, 6555), (5, 313856), (8, 3373),
    (10, 773123), (11, 40450), (12, 8929), (14, 54975), (15, 588707), (18, 6555),
    (19, 289944), (24, 23912), (26, 6555), (27, 313856), (30, 1124), (34, 6555),
    (38, 1644), (39, 121006), (40, 192850), (42, 6555), (46, 329), (47, 242238),
    (48, 71619), (50, 25670), (51, 1592), (53, 613707), (54, 7533), (56, 2393),
    (59, -1000000), (60, -899573), (61, -773123), (62, -613707), (63, -408990), (64, -88622),
    (65, -505047), (66, -418733), (67, -313856), (68, -192850), (69, -71619), (70, -71619),
    (71, -71619), (72, -480303), (73, -418733), (74, -291461), (75, -313856), (76, -313856),
    (78, -313856), (79, 6926), (80, 53932), (81, 34249), (83, 30053), (84, 12104),
    (87, 48487)
  ]

private def wsL15 : List (ℕ × ℤ) :=
  [
    (2, -1000000), (3, -1000000), (4, -1000000), (5, -1000000), (67, 517243), (68, -258622),
    (69, -258622), (70, 86207), (71, 86207), (72, 86207), (85, 480114), (86, 421881),
    (87, -221750), (88, -83406), (89, 87098), (90, 21827), (91, 17927), (92, 7671),
    (95, 11494), (96, 22989), (97, 34483), (98, 45977), (99, 57471), (100, 68966),
    (101, 517243), (102, -11494), (103, 21104), (104, -21104), (106, 21104), (111, 4221),
    (112, 15828), (113, 27435), (114, 39042), (115, 50649), (116, 62257), (117, 459010),
    (118, -11607), (141, 94805), (143, 16421), (145, 15889), (146, 11851)
  ]

private def wsE16 : List (ℕ × ℤ) :=
  [
    (0, 22741), (1, -4888), (2, 7), (3, 6200), (4, 964), (8, 70),
    (10, 84201), (11, 371), (12, 357), (14, 37300), (15, 45713), (17, 6200),
    (18, 964), (25, 6200), (26, 964), (30, 202), (34, 551), (38, 172),
    (39, 11462), (40, 28215), (42, 551), (46, 41), (47, 25570), (48, 14107),
    (50, 2231), (51, 188), (52, 72175), (54, 1102), (56, 563), (59, -100000),
    (60, -93217), (61, -84201), (62, -72175), (63, -56101), (64, -38104), (65, -32771),
    (66, -55162), (67, -48494), (68, -39677), (69, -28215), (70, -14107), (71, -14107),
    (73, -55162), (74, -48494), (75, -39677), (76, -39677), (77, -39677), (78, -39677),
    (79, -39677), (80, -39677), (81, 402), (82, 4107), (83, 4023), (85, 4023),
    (86, 1608), (89, 4427)
  ]

private def wsL16 : List (ℕ × ℤ) :=
  [
    (67, 75239), (68, -30096), (69, -30096), (70, 7524), (71, 7524), (72, 7524),
    (86, 16632), (87, -11580), (89, 6527), (92, 561), (94, 246), (95, 1895),
    (96, 3544), (97, 5194), (98, 6843), (99, 8493), (100, 10142), (101, 75239),
    (102, -1649), (126, 9069), (129, 1296), (130, 1134), (135, 45936)
  ]

private def wsE17 : List (ℕ × ℤ) :=
  [
    (0, 108755), (1, -26052), (2, 33), (3, 25657), (4, 4462), (8, 1536),
    (10, 389226), (11, 25657), (12, 4462), (15, 310481), (17, 25657), (18, 4462),
    (25, 25657), (26, 4462), (30, 2808), (34, 2751), (38, 785), (39, 51444),
    (40, 112763), (42, 2751), (46, 159), (47, 107047), (48, 57160), (50, 12711),
    (51, 720), (53, 313752), (54, 4405), (56, 1097), (59, -500000), (60, -450285),
    (61, -389226), (62, -313752), (63, -219536), (64, -96357), (65, 118203), (66, -244693),
    (67, -208223), (68, -164207), (69, -112763), (70, -57160), (71, -57160), (72, -57160),
    (74, -244693), (75, -208223), (76, -164207), (77, -164207), (78, -57160), (79, -164207),
    (80, -164207), (82, 3207), (83, 26593), (84, 19405), (86, 19405), (87, 3981),
    (90, 24110)
  ]

private def wsL17 : List (ℕ × ℤ) :=
  [
    (70, 383305), (71, -153322), (72, -153322), (73, 38330), (74, 38330), (75, 38330),
    (89, 237373), (90, 86876), (91, -57166), (92, -8838), (93, 34085), (94, 2210),
    (95, 2210), (96, 1828), (98, 2203), (99, 10453), (100, 18704), (101, 26954),
    (102, 35204), (103, 43454), (104, 51705), (105, 59955), (106, 383305), (107, -8250),
    (108, 4565), (109, -4565), (111, 4565), (117, 2739), (118, 6847), (119, 10956),
    (120, 15064), (121, 19172), (122, 23281), (123, 232808), (124, -4108), (148, 70276),
    (151, 2202), (152, 8785), (153, 7808)
  ]

private def wsE18 : List (ℕ × ℤ) :=
  [
    (0, 1141974), (1, -242865), (3, 334008), (4, 40895), (8, 1768), (10, 4247993),
    (11, 240930), (12, 31199), (14, 595705), (15, 2881313), (18, 18628), (24, 2137654),
    (26, 18628), (27, 2137654), (30, 32974), (33, 150642), (34, 28670), (35, 647108),
    (38, 9698), (39, 526439), (42, 18628), (46, 1627), (47, 888999), (48, 1248655),
    (50, 110284), (51, 8863), (52, 3680750), (54, 68318), (55, 27872), (56, 10628),
    (59, -5000000), (60, -4674531), (61, -4247993), (62, -3680750), (63, -2914389), (64, -1862202),
    (65, -383560), (66, 2449572), (67, -2663404), (68, -2435697), (69, -2137654), (70, -1748945),
    (71, -1248655), (72, -1248655), (73, -1248655), (74, -1248655), (75, -2076726), (76, -1876955),
    (77, -2137654), (78, -2137654), (79, -898563), (80, -2137654), (81, -2137654), (82, -2137654),
    (84, 17392), (85, 421594), (86, 270852), (87, 24581), (88, 139927)
  ]

private def wsL18 : List (ℕ × ℤ) :=
  [
    (49, 538822), (50, -215529), (51, -215529), (52, 53882), (53, 53882), (54, 53882),
    (70, 3695180), (71, -1533950), (72, -1059526), (73, 418411), (74, 264882), (75, 181199),
    (79, 9978), (80, 34924), (81, 153530), (82, 39913), (83, 49891), (84, 59869),
    (85, 69847), (86, 79825), (87, 538822), (88, -9978), (90, 450426), (91, -300284),
    (93, 150142), (96, 15014), (99, 25024), (100, 90085), (101, 155147), (102, 220208),
    (103, 285270), (104, 350331), (105, 415393), (106, 4234002), (107, -65062), (132, 481048),
    (133, 13325), (135, 60131), (136, 53450), (141, 2342214)
  ]

private def wsE19 : List (ℕ × ℤ) :=
  [
    (0, 112033), (1, -25001), (3, 30285), (4, 4274), (8, 620), (10, 411747),
    (11, 23314), (12, 3548), (14, 44613), (15, 292529), (18, 2255), (24, 193822),
    (26, 2255), (30, 936), (32, 193822), (34, 2255), (38, 790), (39, 43531),
    (40, 150291), (42, 2255), (46, 177), (47, 94317), (48, 99505), (50, 11195),
    (51, 926), (52, 352464), (54, 5871), (55, 1686), (56, 1072), (59, -500000),
    (60, -460261), (61, -411747), (62, -352464), (63, -280477), (64, -194825), (65, -96720),
    (66, 27296), (67, -259375), (68, -229902), (69, -193822), (70, -150291), (71, -99505),
    (72, -99505), (73, -99505), (74, -99505), (76, -229017), (77, -202074), (78, -193822),
    (79, -193822), (80, -85271), (81, -193822), (82, -193822), (83, -193822), (85, 2335),
    (86, 22876), (87, 14397), (89, 14397), (90, 4938), (93, 22817)
  ]

private def wsL19 : List (ℕ × ℤ) :=
  [
    (73, 390227), (74, -156091), (75, -134782), (76, 39023), (77, 33695), (78, 28368),
    (93, 229585), (94, 47923), (95, -31948), (97, 15974), (100, 1452), (103, 2282),
    (104, 7987), (105, 13692), (106, 19397), (107, 25102), (108, 30807), (109, 36512),
    (110, 42218), (111, 390227), (112, -5705), (113, 21020), (114, -14013), (116, 7007),
    (119, 701), (122, 1168), (123, 4204), (124, 7240), (125, 10276), (126, 13313),
    (127, 16349), (128, 19385), (129, 208565), (130, -3036), (155, 60262), (158, 1514),
    (159, 6696), (160, 6026)
  ]

private def wsE20 : List (ℕ × ℤ) :=
  [
    (0, 111543), (1, -25170), (2, 14), (4, 1037), (6, 191647), (8, 646),
    (10, 409614), (11, 26600), (12, 3808), (14, 21407), (15, 303087), (17, 29945),
    (18, 4156), (25, 29945), (26, 4156), (30, 2733), (34, 2160), (38, 783),
    (39, 39737), (40, 151910), (42, 2160), (46, 174), (47, 83928), (48, 107719),
    (50, 12175), (51, 376), (53, 352475), (54, 5934), (55, 1322), (56, 1016),
    (59, -500000), (60, -458359), (61, -409614), (62, -352475), (63, -285564), (64, -207309),
    (65, -186761), (66, -176701), (67, -171395), (68, -255748), (69, -226205), (70, -191647),
    (71, -151910), (72, -107719), (73, -61871), (74, -107719), (75, -107719), (76, -107719),
    (77, -255748), (78, -226205), (79, -191647), (80, -191647), (81, -107719), (82, -191647),
    (83, -191647), (84, -191647), (85, -191647), (86, -191647), (87, 2425), (88, 23565),
    (89, 24733), (91, 19612), (92, 4340), (95, 23028)
  ]

private def wsL20 : List (ℕ × ℤ) :=
  [
    (51, 255165), (52, -102066), (53, -102066), (54, 25517), (55, 25517), (56, 25517),
    (73, 143599), (74, -59579), (75, -36154), (76, 18943), (77, 7231), (78, 7231),
    (79, 1065), (82, 1464), (83, 5020), (84, 8575), (85, 12131), (86, 15686),
    (87, 19242), (88, 22798), (89, 26353), (90, 29909), (91, 255165), (92, -3556),
    (94, 46522), (95, -31015), (97, 15507), (103, 2215), (104, 7754), (105, 18609),
    (106, 38769), (107, 24369), (108, 29907), (109, 35446), (110, 40984), (111, 398764),
    (112, -5538), (139, 5126), (140, 64416), (141, 14315), (147, 222643)
  ]

private def wsE21 : List (ℕ × ℤ) :=
  [
    (0, 114115), (1, -24337), (2, 7), (4, 623), (6, 212607), (10, 426474),
    (11, 18907), (12, 2592), (14, 91601), (15, 274369), (18, 2499), (24, 212607),
    (25, 33220), (26, 4083), (30, 2383), (34, 1869), (38, 846), (39, 35777),
    (40, 176830), (42, 1869), (46, 201), (47, 77835), (48, 134772), (50, 11882),
    (51, 193), (53, 378600), (54, 6907), (55, 2801), (56, 1020), (59, -500000),
    (60, -466456), (61, -426474), (62, -378600), (63, -321141), (64, -252249), (65, -226143),
    (66, -68880), (67, -208380), (68, -267280), (69, -242505), (70, -212607), (71, -176830),
    (72, -134772), (73, -87214), (74, -134772), (75, -134772), (76, -134772), (77, -134772),
    (78, -267280), (79, -242505), (80, -212607), (81, -212607), (82, -134772), (83, -87214),
    (84, -38206), (85, -212607), (86, -212607), (88, 1705), (89, 20477), (90, 13367),
    (92, 13367), (93, 5239), (96, 21982)
  ]

private def wsL21 : List (ℕ × ℤ) :=
  [
    (53, 30495), (54, -12198), (55, -12198), (56, 3049), (57, 3049), (58, 3049),
    (76, 350400), (77, -117526), (78, -116437), (79, 24377), (80, 23287), (81, 23287),
    (85, 363), (86, 817), (87, 1556), (88, 1724), (89, 2178), (90, 2632),
    (91, 3086), (92, 3540), (93, 3993), (94, 4447), (95, 30495), (96, -454),
    (97, 217665), (98, 49953), (99, -33302), (101, 16651), (104, 1388), (107, 2081),
    (108, 7136), (109, 16651), (110, 17246), (111, 22301), (112, 27355), (113, 32410),
    (114, 37465), (115, 42520), (116, 380895), (117, -5055), (118, 4481), (119, -4481),
    (121, 4481), (126, 560), (127, 1554), (128, 4481), (129, 7407), (130, 16802),
    (131, 13260), (132, 16186), (133, 19113), (134, 22039), (135, 213184), (136, -2926),
    (160, 4579), (162, 63038), (165, 1497), (166, 6762), (167, 6147), (168, 382)
  ]

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R3_H3_R1_H4_R1.H3 := by
  intro n hn1 hn2 r u v ⟨hr, hu, hv, he, hl⟩
  interval_cases n
  · exact farkas_infeasible hr hu hv he hl wsE15 wsL15 (by decide +kernel)
  · exact farkas_infeasible hr hu hv he hl wsE16 wsL16 (by decide +kernel)
  · exact farkas_infeasible hr hu hv he hl wsE17 wsL17 (by decide +kernel)
  · exact farkas_infeasible hr hu hv he hl wsE18 wsL18 (by decide +kernel)
  · exact farkas_infeasible hr hu hv he hl wsE19 wsL19 (by decide +kernel)
  · exact farkas_infeasible hr hu hv he hl wsE20 wsL20 (by decide +kernel)
  · exact farkas_infeasible hr hu hv he hl wsE21 wsL21 (by decide +kernel)
