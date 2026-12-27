import OMAStatements.S_oeis_a187590

namespace OMA.S_oeis_a187590

open Finset

/-! ## Tours as a starting square and a displacement sequence -/

/-- Prefix sums of a displacement sequence. -/
def preN {m : ℕ} (D : Fin m → ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => 0
  | i + 1 => preN D i + (if h : i < m then D ⟨i, h⟩ else 0)

def pre {m : ℕ} (D : Fin m → ℤ × ℤ) (i : Fin (m + 1)) : ℤ × ℤ := preN D i.val

/-- The displacements of a walk. -/
def disp {n m : ℕ} (p : Fin (m + 1) → Fin n × Fin n) (j : Fin m) : ℤ × ℤ :=
  toZ (p j.succ) - toZ (p j.castSucc)

lemma toZ_inj {n : ℕ} {q q' : Fin n × Fin n} (h : toZ q = toZ q') : q = q' := by
  simpa [toZ, Prod.ext_iff, Fin.ext_iff] using h

lemma pre_succ {m : ℕ} (D : Fin m → ℤ × ℤ) (j : Fin m) : pre D j.succ = pre D j.castSucc + D j := by
  simp [pre, preN]

lemma pos_eq {n m : ℕ} (p : Fin (m + 1) → Fin n × Fin n) (i : Fin (m + 1)) :
    toZ (p i) = toZ (p 0) + pre (disp p) i := by
  induction i using Fin.induction with
  | zero => simp [pre, preN]
  | succ j ih => rw [pre_succ, ← add_assoc, ← ih, disp]; abel

/-- `z` lies on the n X n board. -/
def InB (n : ℕ) (z : ℤ × ℤ) : Prop := 0 ≤ z.1 ∧ z.1 < n ∧ 0 ≤ z.2 ∧ z.2 < n

instance (n : ℕ) (z : ℤ × ℤ) : Decidable (InB n z) := by unfold InB; infer_instance

lemma toZ_inB {n : ℕ} (q : Fin n × Fin n) : InB n (toZ q) := by simp [InB, toZ]

/-- The square with integer coordinates `z`, when `z` is on the board. -/
def sqOf {n : ℕ} (z : ℤ × ℤ) (h : InB n z) : Fin n × Fin n :=
  (⟨z.1.toNat, by cases h; omega⟩, ⟨z.2.toNat, by cases h; omega⟩)

lemma toZ_sqOf {n : ℕ} (z : ℤ × ℤ) (h : InB n z) : toZ (sqOf z h) = z :=
  Prod.ext (Int.toNat_of_nonneg h.1) (Int.toNat_of_nonneg h.2.2.1)

lemma isTour_iff {n m : ℕ} (p : Fin (m + 1) → Fin n × Fin n) :
    IsTour n (m + 1) p ↔ Function.Injective p ∧ ∀ j : Fin m, disp p j ∈ moves := by
  refine and_congr_right fun _ => ⟨fun hs j => hs j.castSucc j.succ (by simp), fun hs i j hij => ?_⟩
  have hi : (i : ℕ) < m := by have := j.isLt; omega
  rw [show j = (⟨i, hi⟩ : Fin m).succ from Fin.ext (by simp [hij])]
  exact hs _

/-- The starting squares of a walk with displacements `D` that stay on the board. -/
def starts (n : ℕ) {m : ℕ} (D : Fin m → ℤ × ℤ) : Finset (Fin n × Fin n) :=
  univ.filter (fun s => ∀ i : Fin (m + 1), InB n (toZ s + pre D i))

theorem count_eq (n m : ℕ) :
    ((univ : Finset (Fin (m + 1) → Fin n × Fin n)).filter (IsTour n (m + 1))).card =
      ∑ D ∈ Fintype.piFinset (fun _ : Fin m => moves.toFinset),
        if Function.Injective (pre D) then (starts n D).card else 0 := by
  rw [card_eq_sum_card_fiberwise (f := disp) (t := Fintype.piFinset fun _ : Fin m => moves.toFinset)]
  · refine sum_congr rfl fun D hD => ?_
    rw [Fintype.mem_piFinset] at hD
    split_ifs with hSA
    · refine card_bij' (fun p _ => p 0)
        (fun s hs i => sqOf (toZ s + pre D i) ((mem_filter.1 hs).2 i)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [mem_filter, mem_univ, true_and, starts] at hp ⊢
        exact fun i => hp.2 ▸ pos_eq p i ▸ toZ_inB _
      · intro s hs
        simp only [mem_filter, mem_univ, true_and]
        refine ⟨(isTour_iff _).2 ⟨fun i i' h => hSA (by simpa [toZ_sqOf] using congrArg toZ h), fun j => ?_⟩, funext fun j => ?_⟩
        · simpa [disp, toZ_sqOf, pre_succ, List.mem_toFinset] using hD j
        · simp [disp, toZ_sqOf, pre_succ]
      · intro p hp
        simp only [mem_filter, mem_univ, true_and] at hp
        funext i
        exact toZ_inj (by rw [toZ_sqOf, ← hp.2, ← pos_eq])
      · exact fun s _ => toZ_inj ((toZ_sqOf _ _).trans (add_zero _))
    · refine card_eq_zero.2 (filter_eq_empty_iff.2 fun p hp hd => hSA fun i i' h =>
        ((isTour_iff p).1 (mem_filter.1 hp).2).1 (toZ_inj ?_))
      rw [pos_eq p i, pos_eq p i', hd, h]
  · intro p hp
    simpa [List.mem_toFinset] using ((isTour_iff p).1 (mem_filter.1 hp).2).2

/-! ## Counting the starting squares -/

/-- The squares `x` of a line of length n with `0 ≤ x + c i < n` for every `i`. -/
def line (n : ℕ) {m : ℕ} (c : Fin (m + 1) → ℤ) : Finset (Fin n) :=
  univ.filter (fun x => ∀ i, 0 ≤ (x : ℤ) + c i ∧ (x : ℤ) + c i < n)

lemma starts_eq (n : ℕ) {m : ℕ} (D : Fin m → ℤ × ℤ) :
    (starts n D).card = (line n (fun i => (pre D i).1)).card * (line n (fun i => (pre D i).2)).card := by
  rw [← card_product]
  congr 1
  ext s
  simp [starts, line, InB, toZ, forall_and, and_assoc]

/-- The width of the offsets `c`: largest minus smallest. -/
def width {m : ℕ} (c : Fin (m + 1) → ℤ) : ℕ :=
  ((univ.sup' univ_nonempty c) - (univ.inf' univ_nonempty c)).toNat

lemma card_line (n : ℕ) {m : ℕ} (c : Fin (m + 1) → ℤ) (h0 : c 0 = 0) :
    (line n c).card = n - width c := by
  set S := univ.sup' univ_nonempty c with hS
  set I := univ.inf' univ_nonempty c with hI
  have hle : ∀ i, c i ≤ S := fun i => le_sup' c (mem_univ i)
  have hge : ∀ i, I ≤ c i := fun i => inf'_le c (mem_univ i)
  obtain ⟨iS, -, hiS⟩ := exists_mem_eq_sup' univ_nonempty c
  obtain ⟨iI, -, hiI⟩ := exists_mem_eq_inf' univ_nonempty c
  have := hle 0
  have := hge 0
  have e : (line n c).map Fin.valEmbedding = Ico (-I).toNat (n - S.toNat) := by
    ext x
    simp only [line, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
    refine ⟨fun ⟨y, h, hy⟩ => ?_, fun h => ⟨⟨x, by omega⟩, fun i => ?_, rfl⟩⟩
    · have := h iI
      have := h iS
      omega
    · have := hle i
      have := hge i
      dsimp only
      omega
  rw [← card_map Fin.valEmbedding, e, Nat.card_Ico, width, ← hS, ← hI]
  omega

/-- The width and height of the walk with displacements `D`. -/
def wX {m : ℕ} (D : Fin m → ℤ × ℤ) : ℕ := width (fun i => (pre D i).1)
def wY {m : ℕ} (D : Fin m → ℤ × ℤ) : ℕ := width (fun i => (pre D i).2)

theorem a_formula (n : ℕ) : a n = ∑ D ∈ Fintype.piFinset (fun _ : Fin 6 => moves.toFinset),
    if Function.Injective (pre D) then (n - wX D) * (n - wY D) else 0 := by
  unfold a
  rw [count_eq n 6]
  refine Finset.sum_congr rfl (fun D _ => ?_)
  split_ifs
  · rw [starts_eq, card_line _ _ (by simp [pre, preN]), card_line _ _ (by simp [pre, preN])]
    rfl
  · rfl

/-! ## The entry's formulas -/

/-- The self-avoiding displacement sequences. -/
def SA : Finset (Fin 6 → ℤ × ℤ) :=
  (Fintype.piFinset (fun _ : Fin 6 => moves.toFinset)).filter (fun D => Function.Injective (pre D))

theorem a_formula' (n : ℕ) : a n = ∑ D ∈ SA, (n - wX D) * (n - wY D) := by
  rw [a_formula, SA, Finset.sum_filter]

lemma sum_pi_succ {β : Type*} [AddCommMonoid β] {m : ℕ} (S : Finset (ℤ × ℤ))
    (F : (Fin (m + 1) → ℤ × ℤ) → β) :
    ∑ D ∈ Fintype.piFinset (fun _ : Fin (m + 1) => S), F D =
      ∑ v ∈ S, ∑ D ∈ Fintype.piFinset (fun _ : Fin m => S), F (Fin.cons v D) := by
  rw [← sum_product' (f := fun v D => F (Fin.cons v D))]
  refine sum_bij' (fun D _ => (D 0, Fin.tail D)) (fun p _ => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_ ?_ <;>
    simp [Fin.forall_fin_succ, Fin.tail]

lemma sum_pi_zero {β : Type*} [AddCommMonoid β] (S : Finset (ℤ × ℤ)) (F : (Fin 0 → ℤ × ℤ) → β) :
    ∑ D ∈ Fintype.piFinset (fun _ : Fin 0 => S), F D = F Fin.elim0 := by
  have e : Fintype.piFinset (fun _ : Fin 0 => S) = {Fin.elim0} := by
    ext D
    simp only [Fintype.mem_piFinset, Finset.mem_singleton]
    constructor
    · intro _; funext i; exact i.elim0
    · intro _ i; exact i.elim0
  rw [e, Finset.sum_singleton]

def lw (l : List ℤ) : ℕ := (l.foldr max 0 - l.foldr min 0).toNat

lemma foldr_max_le {l : List ℤ} {b M : ℤ} : l.foldr max b ≤ M ↔ b ≤ M ∧ ∀ x ∈ l, x ≤ M := by
  induction l <;> simp_all [and_left_comm]

lemma le_foldr_min {l : List ℤ} {b M : ℤ} : M ≤ l.foldr min b ↔ M ≤ b ∧ ∀ x ∈ l, M ≤ x := by
  induction l <;> simp_all [and_left_comm]

lemma width_eq {m : ℕ} (c : Fin (m + 1) → ℤ) (h0 : c 0 = 0) : width c = lw (List.ofFn c) := by
  rw [width, lw, le_antisymm ((sup'_le_iff _ _).2 fun i _ => (foldr_max_le.1 le_rfl).2 _ (List.mem_ofFn.2 ⟨i, rfl⟩))
      (foldr_max_le.2 ⟨h0 ▸ le_sup' c (mem_univ 0), List.forall_mem_ofFn_iff.2 fun i => le_sup' c (mem_univ i)⟩),
    le_antisymm (le_foldr_min.2 ⟨h0 ▸ inf'_le c (mem_univ 0), List.forall_mem_ofFn_iff.2 fun i => inf'_le c (mem_univ i)⟩)
      ((le_inf'_iff _ _).2 fun i _ => (le_foldr_min.1 le_rfl).2 _ (List.mem_ofFn.2 ⟨i, rfl⟩))]

abbrev Point := ℤ × ℤ
variable {M : Type} [AddCommMonoid M]

def each (f : Point → M) := f (1,0)+f (0,1)+f (-1,-1)+f (1,-1)
lemma each_eq (f : Point → M) : ∑ x ∈ moves.toFinset, f x = each f := by
  simp [moves,each]
  abel

def visit (φ : ℕ → ℕ → M) (v : List Point) :=
  if v.Nodup then φ (lw (v.map Prod.fst)) (lw (v.map Prod.snd)) else 0

-- Sum over extensions. A repeated square kills the entire branch.
def raw (φ : ℕ → ℕ → M) : ℕ → List Point → M
  | 0,v => visit φ v
  | n+1,v => each fun d => raw φ n ((v.headD 0+d)::v)

def dfs (φ : ℕ → ℕ → M) : ℕ → List Point → M
  | 0,v => φ (lw (v.map Prod.fst)) (lw (v.map Prod.snd))
  | n+1,v => (moves.map fun d =>
      if v.headD 0+d ∈ v then 0 else dfs φ n ((v.headD 0+d)::v)).sum

lemma eq_raw (φ : ℕ → ℕ → M) (n : ℕ) (v : List Point) :
    raw φ n v = if v.Nodup then dfs φ n v else 0 := by
  induction n generalizing v with
  | zero => simp [raw,visit,dfs]
  | succ n ih =>
    rw [raw,← each_eq,dfs]
    have next (f : Point → M) : (moves.map f).sum = ∑ d ∈ moves.toFinset, f d := by
      rw [each_eq]; simp [each,moves]; abel
    rw [next]
    by_cases h : v.Nodup
    · simp only [h,↓reduceIte]
      exact sum_congr rfl fun d _ => by rw [ih]; simp [h]
    · simp [ih,h]

lemma lw_map_reverse (f : ℤ × ℤ → ℤ) (l : List (ℤ × ℤ)) : lw (l.reverse.map f) = lw (l.map f) := by
  simp only [lw, List.map_reverse, (List.reverse_perm _).foldr_eq]

lemma flip_visit (φ : ℕ → ℕ → M) (v : List Point) :
    visit φ v.reverse = visit φ v := by
  simp only [visit,List.nodup_reverse,lw_map_reverse]

lemma eval (φ : ℕ → ℕ → M) :
    ∑ D ∈ SA, φ (wX D) (wY D) = dfs φ 6 [0] := by
  have v (D : Fin 6 → Point) :
      (if Function.Injective (pre D) then φ (wX D) (wY D) else 0) =
      visit φ (List.ofFn (pre D)) := by
    unfold visit wX wY
    rw [List.map_ofFn,List.map_ofFn, width_eq _ (by simp [pre,preN]),width_eq _ (by simp [pre,preN])]
    simp only [List.nodup_ofFn]
    rfl
  rw [SA,sum_filter]
  simp only [v,sum_pi_succ,sum_pi_zero,each_eq]
  have a := eq_raw φ 6 [0]
  rw [if_pos (List.nodup_singleton _)] at a
  rw [← a]
  simp only [raw,List.headD_cons]
  iterate 6
    apply congrArg each
    funext
  rw [← flip_visit]
  simp [pre,preN,List.ofFn_succ]
  rfl

def stat0 (w h : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  (1, w + h, w * h, if 6 < w ∨ 6 < h then 1 else 0, (1 - w) * (1 - h), 0)

lemma stats0 : ∑ D ∈ SA, stat0 (wX D) (wY D) =
    (2516, 15980, 24408, 0, 0, 0) := by
  rw [eval]
  decide +kernel

def stat1 (w h : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  ((2 - w) * (2 - h), (3 - w) * (3 - h), (4 - w) * (4 - h), (5 - w) * (5 - h), 0)

lemma stats1 : ∑ D ∈ SA, stat1 (wX D) (wY D) =
    (0, 78, 1708, 7666, 0) := by
  rw [eval]
  decide +kernel

lemma sa_card : SA.card = 2516 := by
  have h := congrArg (fun p => p.1) stats0
  simp only [Prod.fst_sum, stat0] at h
  rw [Finset.card_eq_sum_ones]
  exact h

lemma sa_sum : ∑ D ∈ SA, (wX D + wY D) = 15980 := by
  have h := congrArg (fun p => p.2.1) stats0
  simp only [Prod.fst_sum, Prod.snd_sum, stat0] at h
  exact h

lemma sa_prod : ∑ D ∈ SA, wX D * wY D = 24408 := by
  have h := congrArg (fun p => p.2.2.1) stats0
  simp only [Prod.fst_sum, Prod.snd_sum, stat0] at h
  exact h

lemma sa_max : ∀ D ∈ SA, wX D ≤ 6 ∧ wY D ≤ 6 := by
  have h : ∑ D ∈ SA, (if 6 < wX D ∨ 6 < wY D then 1 else 0) = 0 := by
    have h := congrArg (fun p => p.2.2.2.1) stats0
    simp only [Prod.fst_sum, Prod.snd_sum, stat0] at h
    exact h
  intro D hD
  have := (Finset.sum_eq_zero_iff.1 h) D hD
  by_cases hc : 6 < wX D ∨ 6 < wY D
  · rw [if_pos hc] at this; exact absurd this one_ne_zero
  · omega

/-- The quadratic, for n ≥ 6. -/
theorem quadratic (n : ℕ) (hn : 6 ≤ n) : (a n : ℤ) = 2516 * n ^ 2 - 15980 * n + 24408 := by
  rw [a_formula', Nat.cast_sum]
  have e : ∀ D ∈ SA, (((n - wX D) * (n - wY D) : ℕ) : ℤ) =
      (n : ℤ) ^ 2 - ((wX D + wY D : ℕ) : ℤ) * n + ((wX D * wY D : ℕ) : ℤ) := by
    intro D hD
    have := sa_max D hD
    push_cast [Nat.cast_sub (show wX D ≤ n by omega), Nat.cast_sub (show wY D ≤ n by omega)]
    ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    ← Finset.sum_mul, sa_card]
  have h1 : ∑ D ∈ SA, ((wX D + wY D : ℕ) : ℤ) = 15980 := by exact_mod_cast sa_sum
  have h2 : ∑ D ∈ SA, ((wX D * wY D : ℕ) : ℤ) = 24408 := by exact_mod_cast sa_prod
  rw [h1, h2]
  simp

lemma vals : a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 78 ∧ a 4 = 1708 ∧ a 5 = 7666 := by
  simp only [a_formula']
  refine ⟨by simp,?_,?_,?_,?_,?_⟩
  · simpa only [stat0,Prod.fst_sum,Prod.snd_sum] using congrArg (fun p => p.2.2.2.2.1) stats0
  · simpa only [stat1,Prod.fst_sum] using congrArg (fun p => p.1) stats1
  · simpa only [stat1,Prod.fst_sum,Prod.snd_sum] using congrArg (fun p => p.2.1) stats1
  · simpa only [stat1,Prod.fst_sum,Prod.snd_sum] using congrArg (fun p => p.2.2.1) stats1
  · simpa only [stat1,Prod.fst_sum,Prod.snd_sum] using congrArg (fun p => p.2.2.2.1) stats1

theorem recurrence (n : ℕ) (hn : 8 < n) :
    (a n : ℤ) = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3) := by
  simp (disch := omega) [quadratic, Nat.cast_sub]
  ring

open PowerSeries in
set_option maxHeartbeats 1500000 in
theorem gf : mk (fun n => (a n : ℤ)) * (1 - X) ^ 3 = 2 * X ^ 3 * (39 + 737 * X + 1388 * X ^ 2 + 576 * X ^ 3 - 95 * X ^ 4 - 129 * X ^ 5) := by
  have v := vals
  have t := quadratic
  generalize a = f at v t ⊢
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := v
  ext (_|_|_|_|_|_|_|_|_|n) <;>
    simp (disch := omega) [v0,v1,v2,v3,v4,v5,t,pow_succ,mul_sub,sub_mul,add_mul,mul_add,← mul_assoc,
        coeff_succ_mul_X,coeff_X,coeff_mul_C,← map_ofNat (C : ℤ →+* _),-eq_intCast]
  ring

end OMA.S_oeis_a187590

open OMA.S_oeis_a187590 in
theorem OMA.solution : type_of% @OMA.S_oeis_a187590.main :=
  ⟨quadratic, gf, recurrence⟩
