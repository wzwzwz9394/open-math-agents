import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib
 
-- Credit: @bigdegenenergy

/-! Bounded cubic incidence coloring by kernel-checked finite certificates. -/

open Finset
open scoped Classical

namespace CubicDiagrams

abbrev Row := List ℕ
abbrev Pending := List (ℕ × ℕ)

def maximum (d : ℕ) (v : ℕ × ℕ) (previous : Option (ℕ × ℕ)) : ℕ :=
  min d (min v.1 (match previous with
    | none => 3
    | some (key, weight) => if key = v.2 then weight else 3))

def choices (d : ℕ) (pending : Pending) (previous : Option (ℕ × ℕ)) : List Row :=
  match pending with
  | [] => if d = 0 then [[]] else []
  | v :: tail => ((List.range (maximum d v previous + 1)).reverse).flatMap fun x =>
      (choices (d - x) tail (some (v.2, x))).map (x :: ·)

def afterRow (row : Row) (pending : Pending) : Pending :=
  List.zipWith (fun x v => (v.1 - x, 4 * v.2 + x)) row pending

def diagrams (fuel : ℕ) (pending : Pending) : List (List Row) :=
  match fuel, pending with
  | _, [] => [[]]
  | 0, _ :: _ => []
  | fuel + 1, (d, _) :: tail => (choices d tail none).flatMap fun row =>
      (diagrams fuel (afterRow row tail)).map (row :: ·)

def edges (i : ℕ) (rs : List Row) : List (ℕ × ℕ) :=
  match rs with
  | [] => []
  | r :: rest =>
      ((List.range r.length).flatMap fun j => List.replicate r[j]! (i, i + 1 + j))
        ++ edges (i + 1) rest

def columns : List (List ℕ) :=
  [[10,11,12,13,14],[5,6,8,10,11],[7,8,9,10,11,14],[1,2,9,10,14],[0,2,3,6,10],[0,2,4,10,13,14]]

def cut (es : List (ℕ × ℕ)) (bits : ℕ) : Bool :=
  (es.countP fun (u,v) => bits.testBit u != bits.testBit v) == 1

def table : ℕ := 880405539861605884023243312

def mask (l : ℕ) : ℕ := Nat.mod (Nat.shiftRight table (Nat.mul 6 l)) 64

noncomputable def labelsValid (base : ℕ) (es : List (ℕ × ℕ)) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ acc => Nat.beq acc 0)
    (fun e _ ih code acc => ih (Nat.div code base)
      (Nat.xor acc (Nat.xor (Nat.mul (mask (Nat.mod code base)) (Nat.pow 2 (Nat.mul 6 e.1)))
        (Nat.mul (mask (Nat.mod code base)) (Nat.pow 2 (Nat.mul 6 e.2)))))) es

noncomputable def checks (_n : ℕ) (es : List (ℕ × ℕ)) (code : ℕ) : Bool :=
  match code % 3 with
  | 0 => cut es (code / 3)
  | 1 => labelsValid 3 es (code / 3) 0
  | _ => labelsValid 15 es (code / 3) 0

lemma canonical {n : ℕ} (a : Fin n → Fin n → ℕ) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i j k : Fin n, i < j → j < k →
      (∀ r < i, a (σ r) (σ j) = a (σ r) (σ k)) →
      a (σ i) (σ k) ≤ a (σ i) (σ j) := by
  let score (σ : Equiv.Perm (Fin n)) : Lex (Fin n → Lex (Fin n → ℕ)) :=
    toLex fun i => toLex fun j => a (σ i) (σ j)
  obtain ⟨σ, _, hσ⟩ := Finset.exists_max_image univ score univ_nonempty
  refine ⟨σ, fun i j k hij hjk hprefix => ?_⟩
  by_contra! hlt
  let τ := Equiv.swap j k
  apply (not_lt_of_ge (hσ (τ.trans σ) (mem_univ _)))
  refine ⟨i, ?_, ⟨j, ?_, ?_⟩⟩
  · intro r hri
    have hfix : τ r = r := Equiv.swap_apply_of_ne_of_ne
      ((hri.trans hij).ne) ((hri.trans (hij.trans hjk)).ne)
    funext s
    change a (σ r) (σ s) = a (σ (τ r)) (σ (τ s))
    rw [hfix]
    by_cases hsj : s = j
    · subst s
      simpa [τ] using hprefix r hri
    by_cases hsk : s = k
    · subst s
      simpa [τ] using (hprefix r hri).symm
    · rw [show τ s = s from Equiv.swap_apply_of_ne_of_ne hsj hsk]
  · intro s hsj
    change a (σ i) (σ s) = a (σ (τ i)) (σ (τ s))
    rw [show τ i = i from Equiv.swap_apply_of_ne_of_ne hij.ne (hij.trans hjk).ne,
      show τ s = s from Equiv.swap_apply_of_ne_of_ne hsj.ne (hsj.trans hjk).ne]
  · change a (σ i) (σ j) < a (σ (τ i)) (σ (τ j))
    rwa [show τ i = i from Equiv.swap_apply_of_ne_of_ne hij.ne (hij.trans hjk).ne,
      show τ j = k from Equiv.swap_apply_left j k]


lemma choice_ofFn {k : ℕ} (pending : Fin k → ℕ × ℕ) (row : Fin k → ℕ)
    (previous : Option (ℕ × ℕ))
    (hcap : ∀ j, row j ≤ (pending j).1)
    (hsmall : ∀ j, row j ≤ 3)
    (hfirst : ∀ (key weight) (j : Fin k), previous = some (key, weight) →
      j.val = 0 → (pending j).2 = key → row j ≤ weight)
    (hnext : ∀ (j t : Fin k), t.val = j.val + 1 →
      (pending j).2 = (pending t).2 → row t ≤ row j) :
    List.ofFn row ∈ choices (∑ j, row j) (List.ofFn pending) previous := by
  induction k generalizing previous with
  | zero => simp [choices]
  | succ k ih =>
    rw [List.ofFn_succ, List.ofFn_succ, Fin.sum_univ_succ]
    simp only [choices, List.mem_flatMap, List.mem_reverse, List.mem_range, List.mem_map]
    refine ⟨row 0, Nat.lt_succ_of_le ?_, List.ofFn (fun j : Fin k => row j.succ), ?_, rfl⟩
    · apply le_min (Nat.le_add_right _ _)
      apply le_min (hcap 0)
      cases previous with
      | none => exact hsmall 0
      | some entry =>
        rcases entry with ⟨key, weight⟩
        by_cases h : key = (pending 0).2
        · simpa [h] using hfirst key weight 0 rfl rfl h.symm
        · simpa [h] using hsmall 0
    · rw [Nat.add_sub_cancel_left]
      refine ih (fun j => pending j.succ) (fun j => row j.succ) (some ((pending 0).2, row 0))
        (fun j => hcap j.succ) (fun j => hsmall j.succ) ?_ ?_
      · intro key weight j he hj hk
        have he' := Option.some.inj he
        cases he'
        exact hnext 0 j.succ (by simp [hj]) hk.symm
      · intro j t hj hk
        exact hnext j.succ t.succ (by simp only [Fin.val_succ]; omega) hk

def key (a : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t+1, j => 4 * key a t j + a t j

lemma key_agrees {a : ℕ → ℕ → ℕ} (hsmall : ∀ r s, a r s ≤ 3)
    {i j t : ℕ} (h : key a i j = key a i t) :
    ∀ r < i, a r j = a r t := by
  induction i with
  | zero => simp
  | succ i ih =>
    simp only [key] at h
    have hj := hsmall i j
    have ht := hsmall i t
    intro r hr
    by_cases he : r = i
    · subst r
      omega
    · exact ih (by omega) r (by omega)

def state (a : ℕ → ℕ → ℕ) (i k : ℕ) : Pending :=
  List.ofFn fun j : Fin k => (3 - ∑ r ∈ range i, a r (i+j.val), key a i (i+j.val))

def rowOf (a : ℕ → ℕ → ℕ) (i k : ℕ) : Row :=
  List.ofFn fun j : Fin k => a i (i+1+j.val)

def allRows (a : ℕ → ℕ → ℕ) (i : ℕ) : ℕ → List Row
  | 0 => []
  | k+1 => rowOf a i k :: allRows a (i+1) k

lemma zip_ofFn {α β γ : Type} (f : α → β → γ) {k : ℕ} (p : Fin k → α) (q : Fin k → β) :
    List.zipWith f (List.ofFn p) (List.ofFn q) = List.ofFn (fun j => f (p j) (q j)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.ofFn_succ, List.zipWith_cons_cons]
    rw [ih]

lemma state_step (a : ℕ → ℕ → ℕ) (i k : ℕ) :
    state a i (k+1) =
      ((3 - ∑ r ∈ range i, a r i), key a i i) ::
        List.ofFn (fun j : Fin k => (3 - ∑ r ∈ range i, a r (i+1+j.val), key a i (i+1+j.val))) := by
  simp [state, List.ofFn_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

lemma state_after (a : ℕ → ℕ → ℕ) (i k : ℕ) :
    afterRow (rowOf a i k)
      (List.ofFn (fun j : Fin k => (3 - ∑ r ∈ range i, a r (i+1+j.val), key a i (i+1+j.val)))) =
      state a (i+1) k := by
  simp only [afterRow, rowOf, zip_ofFn, state, sum_range_succ, key, Nat.sub_sub]

lemma range_join (f : ℕ → ℕ) (i k : ℕ) :
    (∑ r ∈ range (i+k), f r) =
      (∑ r ∈ range i, f r) + ∑ j : Fin k, f (i+j.val) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.add_succ, sum_range_succ, ih, Fin.sum_univ_castSucc, Nat.add_assoc]; rfl

lemma diagrams_complete {a : ℕ → ℕ → ℕ} {n : ℕ}
    (hsmall : ∀ r s, a r s ≤ 3)
    (hsym : ∀ r s, a r s = a s r)
    (hdiag : ∀ r, a r r = 0)
    (hcubic : ∀ j < n, (∑ r ∈ range n, a r j) = 3)
    (hcanon : ∀ i j t, i < j → j < t → t < n →
      (∀ r < i, a r j = a r t) → a i t ≤ a i j)
    (i k : ℕ) (hn : i+k = n) :
    allRows a i k ∈ diagrams k (state a i k) := by
  induction k generalizing i with
  | zero => simp [allRows, state, diagrams]
  | succ k ih =>
    rw [allRows, state_step, diagrams]
    apply List.mem_flatMap.mpr
    refine ⟨rowOf a i k, ?_, List.mem_map.mpr ⟨allRows a (i+1) k, ?_, rfl⟩⟩
    · have hrow : (∑ j : Fin k, a i (i+1+j.val)) = 3 - ∑ r ∈ range i, a r i := by
        have hs := hcubic i (by omega)
        rw [← hn, show i + (k+1) = i+1+k by omega, range_join, sum_range_succ, hdiag, add_zero] at hs
        simp_rw [hsym i]
        omega
      rw [← hrow]
      refine choice_ofFn _ _ none ?_ (fun j => hsmall _ _) (by simp) ?_
      · intro j
        have hpart := hcubic (i+1+j.val) (by omega)
        rw [← hn, show i + (k+1) = i+1+k by omega, range_join, sum_range_succ] at hpart
        omega
      · intro j t ht hkey
        exact hcanon i (i+1+j.val) (i+1+t.val) (by omega) (by omega) (by omega)
          (key_agrees hsmall hkey)
    · rw [state_after]
      exact ih (i+1) (by omega)

lemma range_ofFn (k : ℕ) : List.range k = List.ofFn (fun j : Fin k => j.val) := by
  apply List.ext_getElem
  · simp
  · simp [List.getElem_ofFn]

lemma row_count (a : ℕ → ℕ → ℕ) (i k x y : ℕ) :
    (edges i [rowOf a i k]).count (x,y) =
      if x = i ∧ i < y ∧ y ≤ i+k then a i y else 0 := by
  simp only [edges, List.append_nil, rowOf, List.length_ofFn, List.count_flatMap]
  rw [range_ofFn, List.map_ofFn, List.sum_ofFn]
  have hs (j : Fin k) : (List.replicate (List.ofFn fun j : Fin k => a i (i+1+j.val))[j.val]!
      (i, i+1+j.val)).count (x,y) =
      if x = i ∧ y = i+1+j.val then a i (i+1+j.val) else 0 := by
    have hj : j.val < (List.ofFn fun j : Fin k => a i (i+1+j.val)).length := by simpa
    rw [getElem!_pos (List.ofFn fun j : Fin k => a i (i+1+j.val)) j.val hj, List.getElem_ofFn, List.count_replicate]
    simp only [beq_iff_eq, Prod.mk.injEq]
    simp only [show (i = x ∧ i+1+j.val = y) ↔ (x = i ∧ y = i+1+j.val) from ⟨
      fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩]
  simp only [Function.comp_apply, hs]
  by_cases h : x = i ∧ i < y ∧ y ≤ i+k
  · rw [if_pos h]
    let j : Fin k := ⟨y-i-1, by omega⟩
    have hj : y = i+1+j.val := by dsimp [j]; omega
    rw [Finset.sum_eq_single j]
    · simp [h.1, ← hj]
    · intro t _ ht
      have hne : y ≠ i+1+t.val := by
        intro he
        apply ht
        apply Fin.ext
        omega
      simp [hne]
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro j _
    have hne : ¬ (x = i ∧ y = i+1+j.val) := by
      have := j.isLt
      omega
    simp [hne]

lemma allRows_count (a : ℕ → ℕ → ℕ) (i k x y : ℕ) :
    (edges i (allRows a i k)).count (x,y) =
      if i ≤ x ∧ x < y ∧ y < i+k then a x y else 0 := by
  induction k generalizing i with
  | zero => simp [allRows, edges]; omega
  | succ k ih =>
    have hsplit : edges i (allRows a i (k+1)) =
        edges i [rowOf a i k] ++ edges (i+1) (allRows a (i+1) k) := by
      simp [allRows, edges]
    rw [hsplit, List.count_append, row_count, ih]
    split_ifs <;> simp_all <;> omega

lemma perm_lift {α β : Type} (f : α → β) (as : List α) (bs : List β)
    (h : (as.map f).Perm bs) : ∃ ds, as.Perm ds ∧ ds.map f = bs := by
  induction bs generalizing as with
  | nil =>
    have ha : as = [] := List.length_eq_zero_iff.mp (by simpa using h.length_eq)
    subst as
    exact ⟨[], List.Perm.nil, rfl⟩
  | cons b bs ih =>
    have hm : b ∈ as.map f := h.mem_iff.mpr (by simp)
    obtain ⟨a, ha, hfa⟩ := List.mem_map.mp hm
    obtain ⟨front, back, rfl⟩ := List.mem_iff_append.mp ha
    have hp : (front ++ a :: back).Perm (a :: (front ++ back)) := List.perm_middle
    have htail : ((front ++ back).map f).Perm bs := by
      have h' := (hp.map f).symm.trans h
      simpa [hfa] using h'
    obtain ⟨ds, hd, hds⟩ := ih _ htail
    exact ⟨a :: ds, hp.trans (hd.cons a), by simp [hfa, hds]⟩

lemma count_ofFn {α : Type} (f : Fin k → α) (p : α → Bool) :
    (List.ofFn f).countP p = ∑ i : Fin k, if p (f i) then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.ofFn_succ, List.countP_cons, Fin.sum_univ_succ, ih, Nat.add_comm]



def endpoint (es : List (ℕ × ℕ)) (v : ℕ) (i : Fin es.length) : Bool :=
  es[i.val].1 == v || es[i.val].2 == v

lemma mask_bit (M u v c : ℕ) (hM : M < 64) (hc : c < 6) :
    (M * 2 ^ (6 * u)).testBit (6 * v + c) = (decide (u = v) && M.testBit c) := by
  rw [Nat.testBit_mul_two_pow]
  rcases lt_trichotomy u v with h | h | h
  · have h1 : M.testBit (6 * v + c - 6 * u) = false := by
      apply Nat.testBit_lt_two_pow
      calc M < 2 ^ 6 := hM
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    simp [h1, h.ne]
  · subst h
    simp
  · have h1 : ¬ 6 * u ≤ 6 * v + c := by omega
    simp [h1, h.ne']

lemma mask_lt (l : ℕ) : mask l < 64 := Nat.mod_lt _ (by decide)

lemma labels_parity {base : ℕ} (hb : 0 < base) (hb' : base ≤ 15) (es : List (ℕ × ℕ))
    (hne : ∀ e ∈ es, e.1 ≠ e.2) (code acc : ℕ) (hc : labelsValid base es code acc = true) :
    ∃ φ : Fin es.length → Fin 15, ∀ v c, c < 6 →
      (∑ i : Fin es.length, if endpoint es v i && (mask (φ i).val).testBit c then 1 else 0) % 2 =
        if acc.testBit (6 * v + c) then 1 else 0 := by
  induction es generalizing code acc with
  | nil =>
    have h0 : acc = 0 := Nat.eq_of_beq_eq_true hc
    subst h0
    exact ⟨fun i => i.elim0, fun v c _ => by simp⟩
  | cons e es ih =>
    obtain ⟨φ, hφ⟩ := ih (fun f hf => hne f (List.mem_cons_of_mem _ hf)) _ _ hc
    have hd : code % base < 15 := (Nat.mod_lt _ hb).trans_le hb'
    refine ⟨Fin.cons ⟨code % base, hd⟩ φ, fun v c hc6 => ?_⟩
    have hrec := hφ v c hc6
    have he := hne e (by simp)
    have hx : (Nat.xor acc (Nat.xor (Nat.mul (mask (Nat.mod code base)) (Nat.pow 2 (Nat.mul 6 e.1)))
        (Nat.mul (mask (Nat.mod code base)) (Nat.pow 2 (Nat.mul 6 e.2))))).testBit (6 * v + c) =
        (acc.testBit (6 * v + c) ^^ ((decide (e.1 = v) && (mask (code % base)).testBit c) ^^
          (decide (e.2 = v) && (mask (code % base)).testBit c))) := by
      rw [← mask_bit _ e.1 v c (mask_lt _) hc6, ← mask_bit _ e.2 v c (mask_lt _) hc6,
        ← Nat.testBit_xor, ← Nat.testBit_xor]
      rfl
    rw [hx] at hrec
    change (∑ i : Fin (es.length + 1), _) % 2 = _
    rw [Fin.sum_univ_succ]
    have h0 : endpoint (e :: es) v (0 : Fin (es.length + 1)) = (decide (e.1 = v) || decide (e.2 = v)) := by
      simp only [endpoint, Fin.val_zero, List.getElem_cons_zero]
      rfl
    have hs (i : Fin es.length) : endpoint (e :: es) v i.succ = endpoint es v i := by
      simp [endpoint]
    simp only [Fin.cons_zero, Fin.cons_succ]
    simp only [show ∀ i : Fin es.length, endpoint (e :: es) v i.succ = endpoint es v i from hs]
    rw [show endpoint (e :: es) v (0 : Fin (es.length + 1)) = _ from h0, Nat.add_mod, hrec]
    by_cases h1 : e.1 = v
    · have h2 : e.2 ≠ v := fun h => he (h1.trans h.symm)
      simp only [h1, h2]
      cases acc.testBit (6 * v + c) <;> cases (mask (code % base)).testBit c <;> simp
    · by_cases h2 : e.2 = v
      · simp only [h1, h2]
        cases acc.testBit (6 * v + c) <;> cases (mask (code % base)).testBit c <;> simp
      · simp only [h1, h2]
        cases acc.testBit (6 * v + c) <;> cases (mask (code % base)).testBit c <;> simp

lemma column_bit : ∀ b ∈ columns, ∃ c < 6, ∀ l : Fin 15, b.contains l.val = (mask l.val).testBit c := by
  decide +kernel

lemma label_sound {base : ℕ} (hb : 0 < base) (hb' : base ≤ 15) {es : List (ℕ × ℕ)}
    (hne : ∀ e ∈ es, e.1 ≠ e.2) {code : ℕ} (hc : labelsValid base es code 0 = true) :
    ∃ φ : Fin es.length → Fin 15, ∀ b ∈ columns, ∀ v,
      Even (∑ i : Fin es.length, if endpoint es v i && b.contains (φ i).val then 1 else 0) := by
  obtain ⟨φ, hφ⟩ := labels_parity hb hb' es hne code 0 hc
  refine ⟨φ, fun b hm v => ?_⟩
  obtain ⟨c, hc6, hcol⟩ := column_bit b hm
  simp only [hcol]
  exact Nat.even_iff.mpr (by simpa using hφ v c hc6)

lemma cut_sound {es : List (ℕ × ℕ)} {bits : ℕ} (hc : cut es bits = true) :
    ∃ i : Fin es.length, (bits.testBit es[i.val].1 != bits.testBit es[i.val].2) = true ∧
      ∀ j : Fin es.length, j ≠ i →
        (bits.testBit es[j.val].1 != bits.testBit es[j.val].2) = false := by
  let outside (e : ℕ × ℕ) := bits.testBit e.1 != bits.testBit e.2
  have hsum : (∑ i : Fin es.length, if outside es[i.val] then 1 else 0) = 1 := by
    have hcount : es.countP outside = 1 := beq_iff_eq.mp hc
    rw [← List.ofFn_getElem (xs := es), count_ofFn] at hcount
    simpa only [List.length_ofFn] using hcount
  have hex : ∃ i : Fin es.length, outside es[i.val] = true := by
    by_contra! hf
    simp [hf] at hsum
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, hi, fun j hj => ?_⟩
  by_contra! h
  have hji : ({i,j} : Finset (Fin es.length)) ⊆ univ := subset_univ _
  have hle := sum_le_sum_of_subset (f := fun k : Fin es.length => if outside es[k.val] then 1 else 0) hji
  have hj' : outside es[j.val] = true := by simpa [outside] using h
  rw [sum_insert (by simpa [hj.symm]), sum_singleton, hsum, hi, if_pos rfl, if_pos hj'] at hle
  omega
def Verified (n fuel : ℕ) (pending : Pending) (i : ℕ) (prior : List (ℕ × ℕ)) : Prop :=
  ∀ rs ∈ diagrams fuel pending, ∃ code, checks n (prior ++ edges i rs) code = true


end CubicDiagrams

open Finset
open scoped Classical

namespace IncidenceMatrix

variable {W E : Type} [Fintype W] [Fintype E] (m : W → E → ℕ)

lemma entries_le_one (hrow : ∀ v, (∑ e, m v e) = 3)
    (hcol : ∀ e, (∑ v, m v e) = 0 ∨ (∑ v, m v e) = 2)
    (hcover : ∀ e, ∃ S : Finset E, e ∈ S ∧ ∀ v, Even (∑ f ∈ S, m v f))
    (v : W) (e : E) : m v e ≤ 1 := by
  have hme : m v e ≤ ∑ u, m u e :=
    single_le_sum (f := fun u => m u e) (fun _ _ => Nat.zero_le _) (mem_univ v)
  rcases hcol e with he | he
  · omega
  by_contra! hlo
  have htwo : m v e = 2 := by omega
  have hsum := sum_erase_add (s := (univ : Finset E)) (m v) (mem_univ e)
  rw [hrow, htwo] at hsum
  have hsum' : (∑ f ∈ univ.erase e, m v f) = 1 := by omega
  have hex : ∃ f ∈ univ.erase e, 0 < m v f := by
    by_contra! hall
    have hz : (∑ f ∈ univ.erase e, m v f) = 0 :=
      sum_eq_zero (fun f hf => Nat.eq_zero_of_le_zero (hall f hf))
    omega
  obtain ⟨f, hf, hpos⟩ := hex
  obtain ⟨S, hfS, hS⟩ := hcover f
  have hs_le : (∑ g ∈ S, m v g) ≤ 3 :=
    (sum_le_sum_of_subset (subset_univ S)).trans (le_of_eq (hrow v))
  have hs_pos : m v f ≤ ∑ g ∈ S, m v g := single_le_sum (fun _ _ => Nat.zero_le _) hfS
  have hS2 : (∑ g ∈ S, m v g) = 2 := by
    obtain ⟨k, hk⟩ := hS v
    omega
  by_cases heS : e ∈ S
  · have hform := sum_erase_add (s := S) (m v) heS
    have hpos' : m v f ≤ ∑ g ∈ S.erase e, m v g :=
      single_le_sum (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨(mem_erase.mp hf).1, hfS⟩)
    omega
  · have hle : (∑ g ∈ S, m v g) ≤ ∑ g ∈ univ.erase e, m v g := by
      apply sum_le_sum_of_subset
      intro g hg
      exact mem_erase.mpr ⟨fun h => heS (h ▸ hg), mem_univ _⟩
    omega

lemma zero_column (e : E) (h : (∑ v, m v e) = 0) (v : W) : m v e = 0 := by
  have hme : m v e ≤ ∑ u, m u e :=
    single_le_sum (f := fun u => m u e) (fun _ _ => Nat.zero_le _) (mem_univ v)
  omega

lemma two_column (hone : ∀ v e, m v e ≤ 1) (e : E) (h : (∑ v, m v e) = 2) :
    ∃ a b : W, a ≠ b ∧ ∀ v, m v e = if v = a ∨ v = b then 1 else 0 := by
  have hsum : (∑ v, m v e) = (univ.filter (fun v => m v e = 1)).card := by
    rw [card_eq_sum_ones, sum_filter]
    apply sum_congr rfl
    intro v _
    split_ifs with hv
    · exact hv
    · have := hone v e
      omega
  obtain ⟨a, b, hab, hset⟩ := card_eq_two.mp (hsum.symm.trans h)
  refine ⟨a, b, hab, fun v => ?_⟩
  have hv : m v e = 1 ↔ v = a ∨ v = b := by
    have hv' := congrArg (fun S : Finset W => v ∈ S) hset
    exact (by simpa only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton] using hv'.to_iff)
  split_ifs with hs
  · exact hv.mpr hs
  · have := hone v e
    by_contra!
    exact hs (hv.mp (by omega))

lemma cut_not_one (hcover : ∀ e, ∃ S : Finset E, e ∈ S ∧ ∀ v, Even (∑ f ∈ S, m v f))
    {P : Finset W} {e : E}
    (hodd : Odd (∑ v ∈ P, m v e))
    (heven : ∀ f ≠ e, Even (∑ v ∈ P, m v f)) : False := by
  obtain ⟨S, he, hS⟩ := hcover e
  have h1 : Even (∑ v ∈ P, ∑ f ∈ S, m v f) := by
    exact Finset.even_sum (fun v => ∑ f ∈ S, m v f) (fun v _ => hS v)
  rw [sum_comm, ← sum_erase_add (s := S) (fun f => ∑ v ∈ P, m v f) he] at h1
  have h2 : Even (∑ f ∈ S.erase e, ∑ v ∈ P, m v f) :=
    Finset.even_sum (fun f => ∑ v ∈ P, m v f) (fun f hf => heven f (mem_erase.mp hf).1)
  exact (Nat.not_even_iff_odd.mpr (h2.add_odd hodd)) h1


def AdjCount {n : ℕ} (q : Fin n ≃ W) (i j : Fin n) : ℕ :=
  if i = j then 0 else ∑ e, m (q i) e * m (q j) e

def extend {n : ℕ} (a : Fin n → Fin n → ℕ) (i j : ℕ) : ℕ :=
  if hi : i < n then if hj : j < n then a ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0

lemma adj_sym {n : ℕ} (q : Fin n ≃ W) (i j : Fin n) :
    AdjCount m q i j = AdjCount m q j i := by
  by_cases h : i = j
  · simp [h]
  · simp [AdjCount, h, Ne.symm h, mul_comm]

lemma adj_le_three {n : ℕ} (q : Fin n ≃ W) (hrow : ∀ v, (∑ e, m v e) = 3)
    (hone : ∀ v e, m v e ≤ 1) (i j : Fin n) :
    AdjCount m q i j ≤ 3 := by
  unfold AdjCount
  split_ifs
  · decide
  · rw [← hrow (q i)]
    apply sum_le_sum
    intro e _
    have hm := hone (q j) e
    have h : m (q j) e = 0 ∨ m (q j) e = 1 := by omega
    rcases h with h | h <;> simp [h]

lemma adj_cubic {n : ℕ} (q : Fin n ≃ W) (hrow : ∀ v, (∑ e, m v e) = 3)
    (hone : ∀ v e, m v e ≤ 1) (hcol : ∀ e, (∑ v, m v e) = 0 ∨ (∑ v, m v e) = 2)
    (j : Fin n) : (∑ i, AdjCount m q i j) = 3 := by
  unfold AdjCount
  have hs := sum_erase_add (s := (univ : Finset (Fin n)))
    (fun i => if i = j then 0 else ∑ e, m (q i) e * m (q j) e) (mem_univ j)
  simp only [if_true, add_zero] at hs
  rw [← hs]
  calc
    _ = ∑ i ∈ univ.erase j, ∑ e, m (q i) e * m (q j) e := by
      apply sum_congr rfl
      intro i hi
      simp [(mem_erase.mp hi).1]
    _ = ∑ e, (∑ i ∈ univ.erase j, m (q i) e) * m (q j) e := by
      rw [sum_comm]
      simp only [sum_mul]
    _ = ∑ e, m (q j) e := by
      apply sum_congr rfl
      intro e _
      by_cases h0 : m (q j) e = 0
      · simp [h0]
      · have h1 : m (q j) e = 1 := by have := hone (q j) e; omega
        have hsum := sum_erase_add (s := (univ : Finset (Fin n))) (fun i => m (q i) e) (mem_univ j)
        rw [q.sum_comp (fun v => m v e), h1] at hsum
        have hcol' := hcol e
        have h2 : (∑ i ∈ univ.erase j, m (q i) e) = 1 := by omega
        simp [h1, h2]
    _ = 3 := hrow (q j)

lemma order_even (hrow : ∀ v, (∑ e, m v e) = 3)
    (hcol : ∀ e, (∑ v, m v e) = 0 ∨ (∑ v, m v e) = 2) : Even (Fintype.card W) := by
  have hev : Even (∑ e, ∑ v, m v e) := by
    apply Finset.even_sum
    intro e _
    rcases hcol e with h | h <;> simp only [h] <;> decide
  rw [sum_comm] at hev
  simp only [hrow, sum_const, card_univ, smul_eq_mul] at hev
  exact (Nat.even_mul.mp hev).resolve_right (by decide)



abbrev Active (m : W → E → ℕ) := {e : E // (∑ v, m v e) ≠ 0}

lemma endpoints_exist {n : ℕ} (q : Fin n ≃ W)
    (hone : ∀ v e, m v e ≤ 1)
    (hcol : ∀ e, (∑ v, m v e) = 0 ∨ (∑ v, m v e) = 2) :
    ∃ ep : Active m → Fin n × Fin n,
      (∀ e, (ep e).1 < (ep e).2) ∧
      ∀ e v, m (q v) e.val = if v = (ep e).1 ∨ v = (ep e).2 then 1 else 0 := by
  have hex (e : Active m) : ∃ a b : W, a ≠ b ∧
      ∀ v, m v e.val = if v = a ∨ v = b then 1 else 0 := by
    refine two_column m hone e.val ((hcol e.val).resolve_left e.property)
  choose a b hab hmem using hex
  let ep (e : Active m) : Fin n × Fin n :=
    (min (q.symm (a e)) (q.symm (b e)), max (q.symm (a e)) (q.symm (b e)))
  refine ⟨ep, ?_, ?_⟩
  · intro e
    exact min_lt_max.mpr (fun h => hab e (q.symm.injective h))
  · intro e v
    rw [hmem e]
    have heq : (q v = a e ∨ q v = b e) ↔ (v = q.symm (a e) ∨ v = q.symm (b e)) := by
      simp [Equiv.eq_symm_apply]
    simp only [heq]
    by_cases h : q.symm (a e) ≤ q.symm (b e)
    · simp [ep, min_eq_left h, max_eq_right h]
    · have h' := le_of_not_ge h
      simp [ep, min_eq_right h', max_eq_left h', or_comm]

lemma adj_card {n : ℕ} (q : Fin n ≃ W) (ep : Active m → Fin n × Fin n)
    (horder : ∀ e, (ep e).1 < (ep e).2)
    (hmem : ∀ e v, m (q v) e.val = if v = (ep e).1 ∨ v = (ep e).2 then 1 else 0)
    {i j : Fin n} (hij : i < j) :
    AdjCount m q i j = (univ.filter (fun e => ep e = (i,j))).card := by
  rw [AdjCount, if_neg hij.ne, card_eq_sum_ones, sum_filter]
  have hz (e : E) (he : ¬ (∑ v, m v e) ≠ 0) : m (q i) e * m (q j) e = 0 := by
    rw [zero_column m e (not_not.mp he), zero_mul]
  have hs := Fintype.sum_subtype_add_sum_subtype (fun e : E => (∑ v, m v e) ≠ 0)
    (fun e => m (q i) e * m (q j) e)
  have hs0 : (∑ e : {e : E // ¬ (∑ v, m v e) ≠ 0}, m (q i) e.val * m (q j) e.val) = 0 :=
    sum_eq_zero (fun e _ => hz e.val e.property)
  rw [hs0, add_zero] at hs
  rw [← hs]
  apply sum_congr rfl
  intro e _
  simp only [hmem e i, hmem e j, Prod.mk.injEq]
  have ho := horder e
  split_ifs <;> simp_all <;> grind

lemma range_count {α : Type} [DecidableEq α] [BEq α] [LawfulBEq α] {X : Type} [Fintype X] (ep : X → α) (e : α) :
    (List.ofFn (fun i => ep ((Fintype.equivFin X).symm i))).count e =
      (univ.filter (fun x => ep x = e)).card := by
  rw [List.count, CubicDiagrams.count_ofFn, card_eq_sum_ones, sum_filter]
  simp only [beq_iff_eq]
  exact (Fintype.equivFin X).symm.sum_comp (fun x => if ep x = e then 1 else 0)

lemma endpoints_word {n : ℕ} (q : Fin n ≃ W) (ep : Active m → Fin n × Fin n)
    (horder : ∀ e, (ep e).1 < (ep e).2)
    (hmem : ∀ e v, m (q v) e.val = if v = (ep e).1 ∨ v = (ep e).2 then 1 else 0) :
    let es := CubicDiagrams.edges 0 (CubicDiagrams.allRows (extend (AdjCount m q)) 0 n)
    ∃ ρ : Fin es.length ≃ Active m, ∀ i,
      es[i.val] = ((ep (ρ i)).1.val, (ep (ρ i)).2.val) := by
  let es := CubicDiagrams.edges 0 (CubicDiagrams.allRows (extend (AdjCount m q)) 0 n)
  let lift (e : Active m) : ℕ × ℕ := ((ep e).1.val, (ep e).2.val)
  let ls := List.ofFn (fun i => (Fintype.equivFin (Active m)).symm i)
  have hperm : (ls.map lift).Perm es := by
    apply List.perm_iff_count.mpr
    rintro ⟨x,y⟩
    unfold es
    rw [List.map_ofFn]
    change (List.ofFn fun i => lift ((Fintype.equivFin (Active m)).symm i)).count (x,y) = _
    rw [range_count (X := Active m) lift (x,y), CubicDiagrams.allRows_count]
    simp only [zero_le, true_and, zero_add]
    by_cases h : x < y ∧ y < n
    · have hx : x < n := h.1.trans h.2
      rw [if_pos h, extend, dif_pos hx, dif_pos h.2, adj_card m q ep horder hmem (i := ⟨x,hx⟩) (j := ⟨y,h.2⟩) h.1]
      apply congrArg Finset.card
      ext e
      simp only [mem_filter, mem_univ, true_and]
      change ((ep e).1.val, (ep e).2.val) = (x,y) ↔ ep e = (⟨x,hx⟩,⟨y,h.2⟩)
      constructor
      · intro he
        exact Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he))
      · intro he
        exact Prod.ext (congrArg (fun p : Fin n × Fin n => p.1.val) he)
          (congrArg (fun p : Fin n × Fin n => p.2.val) he)
    · rw [if_neg h]
      apply card_eq_zero.mpr
      apply filter_eq_empty_iff.mpr
      intro e _ he
      have he' : (ep e).1.val = x ∧ (ep e).2.val = y := Prod.mk.inj he
      have hxy : (ep e).1.val < (ep e).2.val := horder e
      rw [he'.1, he'.2] at hxy
      exact h ⟨hxy, he'.2 ▸ (ep e).2.isLt⟩
  obtain ⟨ds, hp, hm⟩ := CubicDiagrams.perm_lift lift ls es hperm
  have hl : ds.length = es.length := by rw [← hm, List.length_map]
  have hn : ds.Nodup := hp.nodup_iff.mp (List.nodup_ofFn.mpr (Fintype.equivFin (Active m)).symm.injective)
  have hall : ∀ e, e ∈ ds := by
    intro e
    apply hp.mem_iff.mp
    exact List.mem_ofFn.mpr ⟨Fintype.equivFin (Active m) e, Equiv.symm_apply_apply _ _⟩
  let eqv := Equiv.ofBijective ds.get
    ⟨List.nodup_iff_injective_get.mp hn, List.get_surjective_iff.mpr hall⟩
  refine ⟨(finCongr hl.symm).trans eqv, fun i => ?_⟩
  have he := congrArg (fun l : List (ℕ × ℕ) => l[i.val]!) hm
  rw [getElem!_pos (ds.map lift) i.val (by rw [List.length_map, hl]; exact i.isLt),
    getElem!_pos es i.val i.isLt, List.getElem_map] at he
  exact he.symm

lemma sum_active (f : E → ℕ) (hz : ∀ e, (∑ v, m v e) = 0 → f e = 0) :
    (∑ e : Active m, f e.val) = ∑ e, f e := by
  have hs := Fintype.sum_subtype_add_sum_subtype
    (fun e : E => (∑ v, m v e) ≠ 0) f
  have hz' : (∑ e : {e : E // ¬ (∑ v, m v e) ≠ 0}, f e.val) = 0 :=
    sum_eq_zero (fun e _ => hz e.val (not_not.mp e.property))
  rw [hz', add_zero] at hs
  exact hs

lemma give_labels {n : ℕ} (q : Fin n ≃ W) (ep : Active m → Fin n × Fin n)
    (hmem : ∀ e v, m (q v) e.val = if v = (ep e).1 ∨ v = (ep e).2 then 1 else 0)
    {es : List (ℕ × ℕ)} (ρ : Fin es.length ≃ Active m)
    (hrep : ∀ i, es[i.val] = ((ep (ρ i)).1.val, (ep (ρ i)).2.val))
    (φ : Fin es.length → Fin 15)
    (hφ : ∀ b ∈ CubicDiagrams.columns, ∀ v < n,
      Even (∑ i : Fin es.length, if CubicDiagrams.endpoint es v i && b.contains (φ i).val then 1 else 0)) :
    ∃ ψ : E → Fin 15, ∀ b : List (Fin 15),
      b ∈ ([[10,11,12,13,14],[5,6,8,10,11],[7,8,9,10,11,14],[1,2,9,10,14],[0,2,3,6,10],[0,2,4,10,13,14]] : List (List (Fin 15))) →
      ∀ v, Even (∑ e ∈ univ.filter (fun e => ψ e ∈ b), m v e) := by
  let ψ : E → Fin 15 := fun e =>
    if he : (∑ v, m v e) ≠ 0 then φ (ρ.symm ⟨e, he⟩) else 0
  refine ⟨ψ, fun b hb v => ?_⟩
  obtain ⟨w, rfl⟩ := q.surjective v
  have hb' : b.map Fin.val ∈ CubicDiagrams.columns := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [sum_filter, ← sum_active m (fun e => if ψ e ∈ b then m (q w) e else 0)
    (fun e he => by simp [zero_column m e he])]
  rw [← ρ.sum_comp (fun e : Active m => if ψ e.val ∈ b then m (q w) e.val else 0)]
  have hterm (i : Fin es.length) :
      (if ψ (ρ i).val ∈ b then m (q w) (ρ i).val else 0) =
        if CubicDiagrams.endpoint es w.val i && (b.map Fin.val).contains (φ i).val then 1 else 0 := by
    have hp : ψ (ρ i).val = φ i := by
      have ha : (∑ v, m v (ρ i).val) ≠ 0 := (ρ i).property
      simp only [ψ, dif_pos ha, Subtype.eta, Equiv.symm_apply_apply]
    have hm' : (φ i).val ∈ b.map Fin.val ↔ φ i ∈ b := by
      simp [List.mem_map, Fin.val_injective.eq_iff]
    simp only [hp, hmem, CubicDiagrams.endpoint, hrep, Bool.and_eq_true, Bool.or_eq_true,
      beq_iff_eq, List.contains_eq_mem, hm']
    have h1 : (ep (ρ i)).1.val = w.val ↔ w = (ep (ρ i)).1 :=
      ⟨fun h => Fin.ext h.symm, fun h => congrArg Fin.val h.symm⟩
    have h2 : (ep (ρ i)).2.val = w.val ↔ w = (ep (ρ i)).2 :=
      ⟨fun h => Fin.ext h.symm, fun h => congrArg Fin.val h.symm⟩
    simp only [h1, h2]
    split_ifs <;> simp_all
  simpa only [hterm] using hφ (b.map Fin.val) hb' w.val w.isLt

lemma exclude_cut {n : ℕ} (q : Fin n ≃ W) (ep : Active m → Fin n × Fin n)
    (horder : ∀ e, (ep e).1 < (ep e).2)
    (hmem : ∀ e v, m (q v) e.val = if v = (ep e).1 ∨ v = (ep e).2 then 1 else 0)
    {es : List (ℕ × ℕ)} (ρ : Fin es.length ≃ Active m)
    (hrep : ∀ i, es[i.val] = ((ep (ρ i)).1.val, (ep (ρ i)).2.val))
    (hcover : ∀ e, ∃ S : Finset E, e ∈ S ∧ ∀ v, Even (∑ f ∈ S, m v f))
    {bits : ℕ} (hc : CubicDiagrams.cut es bits = true) : False := by
  obtain ⟨i, hi, hrest⟩ := CubicDiagrams.cut_sound hc
  let P : Finset W := univ.filter (fun v => bits.testBit (q.symm v).val = true)
  have hsum (j : Fin es.length) :
      (∑ v ∈ P, m v (ρ j).val) =
        (if bits.testBit es[j.val].1 then 1 else 0) +
        (if bits.testBit es[j.val].2 then 1 else 0) := by
    let a := (ep (ρ j)).1
    let b := (ep (ρ j)).2
    have hab : q a ≠ q b := fun h => (horder (ρ j)).ne (q.injective h)
    calc
      _ = ∑ v ∈ P, ((if v = q a then 1 else 0) + (if v = q b then 1 else 0)) := by
        apply sum_congr rfl
        intro v _
        have hv : m v (ρ j).val = if v = q a ∨ v = q b then 1 else 0 := by
          simpa [a, b, Equiv.symm_apply_eq] using hmem (ρ j) (q.symm v)
        rw [hv]
        split_ifs <;> simp_all
      _ = _ := by simp [sum_add_distrib, P, hrep, a, b]
  apply cut_not_one m hcover (P := P) (e := (ρ i).val)
  · rw [hsum]
    cases hb1 : bits.testBit es[i.val].1 <;> cases hb2 : bits.testBit es[i.val].2 <;>
      simp_all <;> decide
  · intro e he
    by_cases ha : (∑ v, m v e) ≠ 0
    · obtain ⟨j, hj⟩ := ρ.surjective ⟨e, ha⟩
      have hej : (ρ j).val = e := congrArg Subtype.val hj
      have hji : j ≠ i := fun h => he (hej.symm.trans (congrArg (fun j => (ρ j).val) h))
      have hbits := hrest j hji
      rw [← hej, hsum]
      cases hb1 : bits.testBit es[j.val].1 <;> cases hb2 : bits.testBit es[j.val].2 <;>
        simp_all <;> decide
    · have hz : (∑ v, m v e) = 0 := not_not.mp ha
      simp [zero_column m e hz]

open CubicDiagrams in
lemma from_verified
    (verify : ∀ n, n ≤ 12 → Even n → Verified n n (List.replicate n (3,0)) 0 [])
    (hcard : Fintype.card W ≤ 12)
    (hrow : ∀ v, (∑ e, m v e) = 3)
    (hcol : ∀ e, (∑ v, m v e) = 0 ∨ (∑ v, m v e) = 2)
    (hcover : ∀ e, ∃ S : Finset E, e ∈ S ∧ ∀ v, Even (∑ f ∈ S, m v f)) :
    ∃ ψ : E → Fin 15, ∀ b : List (Fin 15),
      b ∈ ([[10,11,12,13,14],[5,6,8,10,11],[7,8,9,10,11,14],[1,2,9,10,14],[0,2,3,6,10],[0,2,4,10,13,14]] : List (List (Fin 15))) →
      ∀ v, Even (∑ e ∈ univ.filter (fun e => ψ e ∈ b), m v e) := by
  let n := Fintype.card W
  let q0 : Fin n ≃ W := (Fintype.equivFin W).symm
  obtain ⟨σ, hσ⟩ := canonical (AdjCount m q0)
  let q : Fin n ≃ W := σ.trans q0
  let a : ℕ → ℕ → ℕ := extend (AdjCount m q)
  have ha {i j : ℕ} (hi : i < n) (hj : j < n) :
      a i j = AdjCount m q ⟨i,hi⟩ ⟨j,hj⟩ := by simp [a, extend, hi, hj]
  have hA (i j : Fin n) : AdjCount m q i j = AdjCount m q0 (σ i) (σ j) := by
    simp [AdjCount, q, σ.injective.eq_iff, Equiv.trans_apply]
  have hone := entries_le_one m hrow hcol hcover
  have hsmall (i j : ℕ) : a i j ≤ 3 := by
    by_cases hi : i < n
    · by_cases hj : j < n
      · rw [ha hi hj]
        exact adj_le_three m q hrow hone _ _
      · simp [a, extend, hi, hj]
    · simp [a, extend, hi]
  have hsym (i j : ℕ) : a i j = a j i := by
    by_cases hi : i < n <;> by_cases hj : j < n <;> simp [a, extend, hi, hj, adj_sym]
  have hdiag (i : ℕ) : a i i = 0 := by by_cases hi : i < n <;> simp [a, extend, hi, AdjCount]
  have hcubic (j : ℕ) (hj : j < n) : (∑ i ∈ range n, a i j) = 3 := by
    rw [← Fin.sum_univ_eq_sum_range]
    simpa only [ha (Fin.isLt _) hj] using adj_cubic m q hrow hone hcol ⟨j,hj⟩
  have hcanon (i j t : ℕ) (hij : i < j) (hjt : j < t) (ht : t < n)
      (hp : ∀ r < i, a r j = a r t) : a i t ≤ a i j := by
    have hj := hjt.trans ht
    have hi := hij.trans hj
    rw [ha hi ht, ha hi hj, hA, hA]
    apply hσ ⟨i,hi⟩ ⟨j,hj⟩ ⟨t,ht⟩ hij hjt
    intro r hr
    simpa only [ha r.isLt hj, ha r.isLt ht, hA] using hp r.val hr
  have hrows : allRows a 0 n ∈ diagrams n (List.replicate n (3,0)) := by
    simpa [state, key] using diagrams_complete hsmall hsym hdiag hcubic hcanon 0 n (zero_add n)
  have hverify := verify n hcard (order_even m hrow hcol)
  obtain ⟨code, hc⟩ := hverify (allRows a 0 n) hrows
  obtain ⟨ep, hep, hmem⟩ := endpoints_exist m q hone hcol
  obtain ⟨ρ, hρ⟩ := endpoints_word m q ep hep hmem
  let es := edges 0 (allRows a 0 n)
  change checks n es code = true at hc
  have hloop : ∀ e ∈ es, e.1 ≠ e.2 := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    rw [hρ ⟨i, hi⟩]
    exact (Fin.val_fin_lt.mpr (hep (ρ ⟨i, hi⟩))).ne
  have hmod : code % 3 < 3 := Nat.mod_lt _ (by decide)
  have hor : code % 3 = 0 ∨ code % 3 = 1 ∨ code % 3 = 2 := by omega
  rcases hor with h | h | h
  · have hc' : cut es (code / 3) = true := by simpa [checks, h] using hc
    exact (exclude_cut m q ep hep hmem ρ hρ hcover hc').elim
  · have hc' : labelsValid 3 es (code / 3) 0 = true := by simpa [checks, h] using hc
    obtain ⟨φ, hφ⟩ := label_sound (by decide) (by decide) hloop hc'
    exact give_labels m q ep hmem ρ hρ φ (fun b hb v _ => hφ b hb v)
  · have hc' : labelsValid 15 es (code / 3) 0 = true := by simpa [checks, h] using hc
    obtain ⟨φ, hφ⟩ := label_sound (by decide) (by decide) hloop hc'
    exact give_labels m q ep hmem ρ hρ φ (fun b hb v _ => hφ b hb v)

end IncidenceMatrix

namespace CubicDiagrams

noncomputable def rowF (i : ℕ) (r : Row) : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) :=
  List.rec (motive := fun _ => ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)) (fun _ t => t)
    (fun x _ ih k t => Nat.rec (motive := fun _ => List (ℕ × ℕ)) (ih (Nat.add k 1) t)
      (fun _ s => (i, k) :: s) x) r

noncomputable def edgesF (rs : List Row) : ℕ → List (ℕ × ℕ) :=
  List.rec (motive := fun _ => ℕ → List (ℕ × ℕ)) (fun _ => [])
    (fun r _ ih i => rowF i r (Nat.add i 1) (ih (Nat.add i 1))) rs

lemma rec_replicate {α : Type} (x : ℕ) (e : α) (t : List α) :
    Nat.rec (motive := fun _ => List α) t (fun _ s => e :: s) x = List.replicate x e ++ t := by
  induction x with
  | zero => rfl
  | succ x ih => rw [List.replicate_succ, List.cons_append, ← ih]

lemma rowF_eq (i : ℕ) (r : Row) (k : ℕ) (t : List (ℕ × ℕ)) :
    rowF i r k t = ((List.range r.length).flatMap fun j => List.replicate r[j]! (i, k + j)) ++ t := by
  induction r generalizing k with
  | nil => rfl
  | cons x r ih =>
    change Nat.rec (motive := fun _ => List (ℕ × ℕ)) (rowF i r (k + 1) t)
      (fun _ s => (i, k) :: s) x = _
    rw [rec_replicate, ih, List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
      List.flatMap_map, List.append_assoc]
    simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

lemma edgesF_eq (rs : List Row) (i : ℕ) : edgesF rs i = edges i rs := by
  induction rs generalizing i with
  | nil => rfl
  | cons r rs ih =>
    change rowF i r (i + 1) (edgesF rs (i + 1)) = _
    rw [rowF_eq, ih]
    rfl

noncomputable def checkChunk (n : ℕ) (i : ℕ) (prior : List (ℕ × ℕ)) :
    List (List Row) → List ℕ → Bool
  | [], [] => true
  | rs :: rss, code :: codes => checks n (prior ++ edgesF rs i) code && checkChunk n i prior rss codes
  | _, _ => false

lemma checkChunk_sound {n i : ℕ} {prior : List (ℕ × ℕ)} {ds : List (List Row)}
    {codes : List ℕ} (h : checkChunk n i prior ds codes = true) :
    ∀ rs ∈ ds, ∃ code, checks n (prior ++ edges i rs) code = true := by
  induction ds generalizing codes with
  | nil => simp
  | cons d ds ih =>
      cases codes with
      | nil => simp [checkChunk] at h
      | cons code codes =>
        simp only [checkChunk, Bool.and_eq_true] at h
        intro rs hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨code, by rw [← edgesF_eq]; exact h.1⟩
        · exact ih h.2 rs hr

lemma certifyChunk {n fuel : ℕ} {pending : Pending} {i : ℕ} {prior : List (ℕ × ℕ)}
    (codes : List ℕ) (h : checkChunk n i prior (diagrams fuel pending) codes = true) :
    Verified n fuel pending i prior := checkChunk_sound h

lemma certifyStep {n fuel d key : ℕ} {tail : Pending} {i : ℕ} {prior : List (ℕ × ℕ)}
    (h : ∀ row ∈ choices d tail none, Verified n fuel (afterRow row tail) (i+1)
      (prior ++ edges i [row])) :
    Verified n (fuel+1) ((d,key)::tail) i prior := by
  intro rs hr
  simp only [diagrams, List.mem_flatMap, List.mem_map] at hr
  obtain ⟨row, hrow, rem, hrem, rfl⟩ := hr
  obtain ⟨code, hc⟩ := h row hrow rem hrem
  exact ⟨code, by simpa [edges, List.append_assoc] using hc⟩

structure Node where
  fuel : ℕ
  pending : Pending
  stage : ℕ
  prior : List (ℕ × ℕ)
  deriving Inhabited

def Node.children (node : Node) : List Node :=
  match node.fuel, node.pending with
  | fuel+1, (d, _) :: tail => (choices d tail none).map fun row =>
      ⟨fuel, afterRow row tail, node.stage+1, node.prior ++ edges node.stage [row]⟩
  | _, _ => []

def position (n : ℕ) (ps : List ℕ) : Node :=
  ps.foldl (fun node j => node.children[j]!)
    ⟨n, List.replicate n (3,0), 0, []⟩

def Claim (n : ℕ) (ps : List ℕ) : Prop :=
  let node := position n ps
  Verified n node.fuel node.pending node.stage node.prior

noncomputable def checkClaim (n : ℕ) (ps codes : List ℕ) : Bool :=
  let node := position n ps
  checkChunk n node.stage node.prior (diagrams node.fuel node.pending) codes

lemma claimChunk {n : ℕ} {ps : List ℕ} (codes : List ℕ)
    (h : checkClaim n ps codes = true) : Claim n ps := certifyChunk codes h

lemma node_split (n : ℕ) (node : Node) (hf : 0 < node.fuel) (hp : node.pending ≠ [])
    (h : ∀ child ∈ node.children, Verified n child.fuel child.pending child.stage child.prior) :
    Verified n node.fuel node.pending node.stage node.prior := by
  rcases node with ⟨fuel, pending, stage, prior⟩
  cases fuel with
  | zero => simp at hf
  | succ fuel =>
    cases pending with
    | nil => exact (hp rfl).elim
    | cons v tail =>
      obtain ⟨d, key⟩ := v
      apply certifyStep
      intro row hr
      refine h ⟨fuel, afterRow row tail, stage + 1, prior ++ edges stage [row]⟩ ?_
      exact List.mem_map.mpr ⟨row, hr, rfl⟩

lemma claimSplit {n : ℕ} {ps : List ℕ}
    (hf : 0 < (position n ps).fuel ∧ (position n ps).pending ≠ [])
    (h : ∀ j : Fin (position n ps).children.length, Claim n (ps ++ [j.val])) :
    Claim n ps := by
  apply node_split n (position n ps) hf.1 hf.2
  intro child hc
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hc
  have h' := h ⟨j, hj⟩
  unfold Claim position at h'
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at h'
  change Verified n ((position n ps).children[j]!).fuel
    ((position n ps).children[j]!).pending ((position n ps).children[j]!).stage
    ((position n ps).children[j]!).prior at h'
  rwa [getElem!_pos (position n ps).children j hj, he] at h'

def All (n : ℕ) (ps : List ℕ) : ℕ → Prop
  | 0 => True
  | k+1 => All n ps k ∧ Claim n (ps ++ [k])

lemma All.get {n : ℕ} {ps : List ℕ} {k : ℕ} (h : All n ps k) : ∀ j < k, Claim n (ps ++ [j]) := by
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact ih h.1 j hj
    · exact h.2

lemma split {n : ℕ} {ps : List ℕ} (k : ℕ)
    (hf : (Nat.blt 0 (position n ps).fuel && !(position n ps).pending.isEmpty &&
      Nat.beq (position n ps).children.length k) = true)
    (h : All n ps k) : Claim n ps := by
  simp only [Bool.and_eq_true] at hf
  obtain ⟨⟨h1, h2⟩, h3⟩ := hf
  apply claimSplit
  · refine ⟨by simpa using h1, fun hp => ?_⟩
    rw [hp] at h2
    exact absurd h2 (by decide)
  · intro j
    exact h.get j.val (j.isLt.trans_eq (Nat.eq_of_beq_eq_true h3))

private def c0_0 : Claim 0 [] := claimChunk [1] (by decide +kernel)
theorem verified0 : Verified 0 0 (List.replicate 0 (3,0)) 0 [] := c0_0
private def c2_0 : Claim 2 [] := claimChunk [64] (by decide +kernel)
theorem verified2 : Verified 2 2 (List.replicate 2 (3,0)) 0 [] := c2_0
private def c4_0 : Claim 4 [] := claimChunk [1765,955,469] (by decide +kernel)
theorem verified4 : Verified 4 4 (List.replicate 4 (3,0)) 0 [] := c4_0
private def c6_0 : Claim 6 [] := claimChunk [47692,25822,12700,21,46882,42508,46882,42508,21,46396,46396,42022,46396,46396,11566,24688,24688,39,11566,24688,21772] (by decide +kernel)
theorem verified6 : Verified 6 6 (List.replicate 6 (3,0)) 0 [] := c6_0
private def c8_0 : Claim 8 [0] := claimChunk [1287721,697231,342937,84,1265851,1147753,1265851,1147753,84,1252729,1252729,1134631,1252729,1252729,312319,666613,666613,156,312319,666613,587881] (by decide +kernel)
private def c8_1 : Claim 8 [1] := claimChunk [21,21,21,21,21,1286911,696421,342127,93,1282537,692047,928243,692047,93,1286911,696421,1168813,342127,93,1282537,692047,1282537,928243,692047,1168813,1168813,499591,609,1168813,1208179,499591] (by decide +kernel)
private def c8_2 : Claim 8 [2,0] := claimChunk [21,21,21,21,21] (by decide +kernel)
private def c8_3 : Claim 8 [2,1] := claimChunk [1286425,695935,341641,93,1286425,695935,459739,341641] (by decide +kernel)
private def c8_4 : Claim 8 [2,2] := claimChunk [93,1282051,691561,927757,691561,93,1286425,695935,1168327,341641,93,1286425,695935,1168327,459739,341641,141,1282051,927757,1006489,1286425,1286425,1010863,165,1282051,1360783,1286425] (by decide +kernel)
private def c8_5 : Claim 8 [2,3] := claimChunk [39,93,93,1251595,1251595,1133497,1251595,1251595,1264717,1146619,1264717,1146619,1264717,1146619,1251595,1264717,165,1251595,674227,438031,1261801,897301,1248679,897301,1261801,1261801,465] (by decide +kernel)
private def c8_6 : Claim 8 [2,4,0] := claimChunk [39,39,39,39] (by decide +kernel)
private def c8_7 : Claim 8 [2,4,1] := claimChunk [93,1251595,1251595,1133497,1251595,1251595] (by decide +kernel)
private def c8_8 : Claim 8 [2,4,2] := claimChunk [660943,897139,897139,306811,661105,661105,615,424747,306811,1133335,306811,661105] (by decide +kernel)
private def c8_9 : Claim 8 [2,4,3] := claimChunk [1264717,1146619,1264717,1146619] (by decide +kernel)
private def c8_10 : Claim 8 [2,4,4] := claimChunk [1261801,1143703,1261801,165,1248679] (by decide +kernel)
private def c8_11 : Claim 8 [2,4,5] := claimChunk [1261801,1261801,1143703,674227,319933,1248679,437869,319933,674227,1248679,1146457,319933,1261801,1146457,674227] (by decide +kernel)
private def c8_12 : Claim 8 [2,4,6] := claimChunk [910261,674227,674227,897139,1146457,319933,897301,615,1264555,910423] (by decide +kernel)
private def c8_13 : Claim 8 [2,4,7] := claimChunk [674065,177,674227,894223,674227,671311,907507,615,897301] (by decide +kernel)
private def c8_14 : Claim 8 [2,4] := split 8 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨trivial,c8_6⟩,c8_7⟩,c8_8⟩,c8_9⟩,c8_10⟩,c8_11⟩,c8_12⟩,c8_13⟩
private def c8_15 : Claim 8 [2] := split 5 (by decide +kernel) ⟨⟨⟨⟨⟨trivial,c8_2⟩,c8_3⟩,c8_4⟩,c8_5⟩,c8_14⟩
private def c8_16 : Claim 8 [] := split 3 (by decide +kernel) ⟨⟨⟨trivial,c8_0⟩,c8_1⟩,c8_15⟩
theorem verified8 : Verified 8 8 (List.replicate 8 (3,0)) 0 [] := c8_16
private def c10_0 : Claim 10 [0,0,0] := claimChunk [34768504,18825274,9259336,336,34178014,30989368,34178014,30989368,336,33823720,33823720,30635074,33823720,33823720,8432650,17998588,17998588,624,8432650,17998588,15872824] (by decide +kernel)
private def c10_1 : Claim 10 [0,0,1] := claimChunk [84,84,84,84,84,34746634,18803404,9237466,372,34628536,18685306,25062598,18685306,372,34746634,18803404,31557988,9237466,372,34628536,18685306,34628536,25062598,18685306,31557988,31557988,13488994,2436,31557988,32620870,13488994] (by decide +kernel)
private def c10_2 : Claim 10 [0,0,2,0] := claimChunk [84,84,84,84,84] (by decide +kernel)
private def c10_3 : Claim 10 [0,0,2,1] := claimChunk [34733512,18790282,9224344,372,34733512,18790282,12412990,9224344] (by decide +kernel)
private def c10_4 : Claim 10 [0,0,2,2] := claimChunk [372,34615414,18672184,25049476,18672184,372,34733512,18790282,31544866,9224344,372,34733512,18790282,31544866,12412990,9224344,564,34615414,25049476,27175240,34733512,34733512,27293338,660,34615414,36741178,34733512] (by decide +kernel)
private def c10_5 : Claim 10 [0,0,2,3] := claimChunk [156,372,372,33793102,33793102,30604456,33793102,33793102,34147396,30958750,34147396,30958750,34147396,30958750,33793102,34147396,660,33793102,18204166,11826874,34068664,24227164,33714370,24227164,34068664,34068664,1860] (by decide +kernel)
private def c10_6 : Claim 10 [0,0,2,4,0] := claimChunk [156,156,156,156] (by decide +kernel)
private def c10_7 : Claim 10 [0,0,2,4,1] := claimChunk [372,33793102,33793102,30604456,33793102,33793102] (by decide +kernel)
private def c10_8 : Claim 10 [0,0,2,4,2] := claimChunk [17845498,24222790,24222790,8283934,17849872,17849872,2460,11468206,8283934,30600082,8283934,17849872] (by decide +kernel)
private def c10_9 : Claim 10 [0,0,2,4,3] := claimChunk [34147396,30958750,34147396,30958750] (by decide +kernel)
private def c10_10 : Claim 10 [0,0,2,4,4] := claimChunk [34068664,30880018,34068664,660,33714370] (by decide +kernel)
private def c10_11 : Claim 10 [0,0,2,4,5] := claimChunk [34068664,34068664,30880018,18204166,8638228,33714370,11822500,8638228,18204166,33714370,30954376,8638228,34068664,30954376,18204166] (by decide +kernel)
private def c10_12 : Claim 10 [0,0,2,4,6] := claimChunk [24577084,18204166,18204166,24222790,30954376,8638228,24227164,2460,34143022,24581458] (by decide +kernel)
private def c10_13 : Claim 10 [0,0,2,4,7] := claimChunk [18199792,708,18204166,24144058,18204166,18125434,24502726,2460,24227164] (by decide +kernel)
private def c10_14 : Claim 10 [0,0,2,4] := split 8 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨trivial,c10_6⟩,c10_7⟩,c10_8⟩,c10_9⟩,c10_10⟩,c10_11⟩,c10_12⟩,c10_13⟩
private def c10_15 : Claim 10 [0,0,2] := split 5 (by decide +kernel) ⟨⟨⟨⟨⟨trivial,c10_2⟩,c10_3⟩,c10_4⟩,c10_5⟩,c10_14⟩
private def c10_16 : Claim 10 [0,0] := split 3 (by decide +kernel) ⟨⟨⟨trivial,c10_0⟩,c10_1⟩,c10_15⟩
private def c10_17 : Claim 10 [0] := split 1 (by decide +kernel) ⟨trivial,c10_16⟩
private def c10_18 : Claim 10 [1,0] := claimChunk [21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21] (by decide +kernel)
private def c10_19 : Claim 10 [1,1,0] := claimChunk [34767694,18824464,9258526,336,34177204,30988558,34177204,30988558,336,33822910,33822910,30634264,33822910,33822910,8431840,17997778,17997778,624,8431840,17997778,15872014] (by decide +kernel)
private def c10_20 : Claim 10 [1,1,1] := claimChunk [93,93,93,93,93,34763320,18820090,9254152,381,34172830,30984184,34172830,30984184,381,34409026,31220380,18465796,12088504,381,34172830,30984184,34172830,34172830,30984184,18465796,18465796,8899858,2445,18465796,18465796,7836976] (by decide +kernel)
private def c10_21 : Claim 10 [1,1,2] := claimChunk [93,93,93,93,93,34767694,18824464,9258526,381,34177204,30988558,34177204,30988558,381,34649596,18706366,25083658,18706366,321,33822910,33822910,30634264,33822910,33822910,573,17997778,17997778,17997778,8431840,17997778,17997778,669,8431840,17997778,15872014] (by decide +kernel)
private def c10_22 : Claim 10 [1,1,3,0] := claimChunk [93,93,93,93,93] (by decide +kernel)
private def c10_23 : Claim 10 [1,1,3,1] := claimChunk [34763320,18820090,9254152,381,34172830,30984184,34172830,30984184] (by decide +kernel)
private def c10_24 : Claim 10 [1,1,3,2] := claimChunk [381,34763320,18820090,12442798,9254152,381,34409026,31220380,18465796,12088504,381,34172830,30984184,34172830,34172830,30984184,573,18465796,8899858,8899858,18465796,18465796,8899858,669,18465796,18465796,7836976] (by decide +kernel)
private def c10_25 : Claim 10 [1,1,3,3] := claimChunk [2913,381,381,34649596,18706366,34649596,25083658,18706366,34649596,18706366,25083658,18706366,33980374,33980374,18745732,18745732,669,18745732,18037144,24414436,18745732,18037144,18745732,9140428,18037144,18745732,1869] (by decide +kernel)
private def c10_26 : Claim 10 [1,1,3,4,0] := claimChunk [609,2913,2913,2913] (by decide +kernel)
private def c10_27 : Claim 10 [1,1,3,4,1] := claimChunk [381,34649596,18706366,34649596,25083658,18706366] (by decide +kernel)
private def c10_28 : Claim 10 [1,1,3,4,2] := claimChunk [31456576,12324700,9136054,31460950,31460950,13391956,609,34645222,31460950,36770986,31460950,32523832] (by decide +kernel)
private def c10_29 : Claim 10 [1,1,3,4,3] := claimChunk [34688962,18745732,25123024,18745732] (by decide +kernel)
private def c10_30 : Claim 10 [1,1,3,4,4] := claimChunk [33980374,33980374,18745732,669,18745732] (by decide +kernel)
private def c10_31 : Claim 10 [1,1,3,4,5] := claimChunk [18037144,24414436,24414436,18745732,18037144,18745732,33936634,18037144,31460950,18745732,33936634,12329074,18745732,25079284,31460950] (by decide +kernel)
private def c10_32 : Claim 10 [1,1,3,4,6] := claimChunk [12364066,11659852,30791728,9175420,33976000,30791728,9179794,609,18741358,9179794] (by decide +kernel)
private def c10_33 : Claim 10 [1,1,3,4,7] := claimChunk [9175420,717,11620486,9175420,30752362,11659852,9179794,609,9140428] (by decide +kernel)
private def c10_34 : Claim 10 [1,1,3,4] := split 8 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨trivial,c10_26⟩,c10_27⟩,c10_28⟩,c10_29⟩,c10_30⟩,c10_31⟩,c10_32⟩,c10_33⟩
private def c10_35 : Claim 10 [1,1,3] := split 5 (by decide +kernel) ⟨⟨⟨⟨⟨trivial,c10_22⟩,c10_23⟩,c10_24⟩,c10_25⟩,c10_34⟩
private def c10_36 : Claim 10 [1,1] := split 4 (by decide +kernel) ⟨⟨⟨⟨trivial,c10_19⟩,c10_20⟩,c10_21⟩,c10_35⟩
private def c10_37 : Claim 10 [1] := split 2 (by decide +kernel) ⟨⟨trivial,c10_18⟩,c10_36⟩
private def c10_38 : Claim 10 [2,0] := claimChunk [21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21] (by decide +kernel)
private def c10_39 : Claim 10 [2,1] := claimChunk [34767208,18823978,9258040,336,34176718,30988072,34176718,30988072,336,33822424,33822424,30633778,33822424,33822424,8431354,17997292,17997292,624,8431354,17997292,15871528,93,93,93,93,93,34767208,18823978,9258040,381,34176718,30988072,34176718,30988072,381,33940522,33940522,17997292,24374584,381,33822424,33822424,30633778,33822424,33822424,8431354,17997292,17997292,2445,8431354,17997292,15871528] (by decide +kernel)
private def c10_40 : Claim 10 [2,2,0] := claimChunk [93,93,93,93,93,34762834,18819604,9253666,381,34172344,30983698,34172344,30983698,381,34408540,31219894,18465310,12088018,381,34172344,30983698,34172344,34172344,30983698,18465310,18465310,8899372,2445,18465310,18465310,7836490] (by decide +kernel)
private def c10_41 : Claim 10 [2,2,1] := claimChunk [93,93,93,93,93,34767208,18823978,9258040,381,34176718,30988072,34176718,30988072,381,34649110,18705880,25083172,18705880,2757,33822424,33822424,30633778,33822424,33822424,573,17997292,17997292,17997292,8431354,17997292,17997292,669,8431354,17997292,15871528] (by decide +kernel)
private def c10_42 : Claim 10 [2,2,2,0] := claimChunk [93,93,93,93,93] (by decide +kernel)
private def c10_43 : Claim 10 [2,2,2,1] := claimChunk [34767208,18823978,9258040,381,34176718,30988072,34176718,30988072] (by decide +kernel)
private def c10_44 : Claim 10 [2,2,2,2] := claimChunk [381,34649110,18705880,25083172,18705880,381,33940522,33940522,17997292,24374584,381,33822424,33822424,30633778,33822424,33822424,573,17997292,17997292,17997292,8431354,17997292,17997292,669,8431354,17997292,15871528] (by decide +kernel)
private def c10_45 : Claim 10 [2,2,2,3] := claimChunk [141,141,141,141,141] (by decide +kernel)
private def c10_46 : Claim 10 [2,2,2,4] := claimChunk [381,34762834,18819604,12442312,9253666,381,381,34408540,31219894,18465310,12088018,12088018,34487272,31298626,573,18544042,8978104,8978104,18544042,12166750,18544042,8978104,8978104,18544042,7915222,7915222,1869] (by decide +kernel)
private def c10_47 : Claim 10 [2,2,2,5] := claimChunk [165,381,381,34767208,18823978,31578562,12446686,9258040,34767208,18823978,12446686,9258040,34491646,31303000,18902710,9336772,669,9336772,18548416,12171124,18902710,8982478,18902710,18823978,8982478,9336772,1869] (by decide +kernel)
private def c10_48 : Claim 10 [2,2,2,6,0] := claimChunk [165,165,165,165] (by decide +kernel)
private def c10_49 : Claim 10 [2,2,2,6,1] := claimChunk [381,34762834,18819604,31574188,12442312,9253666] (by decide +kernel)
private def c10_50 : Claim 10 [2,2,2,6,2] := claimChunk [34767208,25201270,18823978,31578562,31578562,13509568,2469,31578562,34762834,32641444,13509568,36888598] (by decide +kernel)
private def c10_51 : Claim 10 [2,2,2,6,3] := claimChunk [34841566,18898336,12521044,9332398] (by decide +kernel)
private def c10_52 : Claim 10 [2,2,2,6,4] := claimChunk [34767208,18823978,12446686,669,12092392] (by decide +kernel)
private def c10_53 : Claim 10 [2,2,2,6,5] := claimChunk [34767208,25201270,18823978,18898336,31224268,18898336,31224268,8978104,31578562,9332398,31224268,12446686,9332398,12446686,34762834] (by decide +kernel)
private def c10_54 : Claim 10 [2,2,2,6,6] := claimChunk [25280002,18902710,31303000,18902710,31303000,34487272,9336772,2469,9336772,18898336] (by decide +kernel)
private def c10_55 : Claim 10 [2,2,2,6,7] := claimChunk [18902710,717,18902710,18902710,34408540,12171124,9336772,2469,8982478] (by decide +kernel)
private def c10_56 : Claim 10 [2,2,2,6] := split 8 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨trivial,c10_48⟩,c10_49⟩,c10_50⟩,c10_51⟩,c10_52⟩,c10_53⟩,c10_54⟩,c10_55⟩
private def c10_57 : Claim 10 [2,2,2] := split 7 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨trivial,c10_42⟩,c10_43⟩,c10_44⟩,c10_45⟩,c10_46⟩,c10_47⟩,c10_56⟩
private def c10_58 : Claim 10 [2,2] := split 3 (by decide +kernel) ⟨⟨⟨trivial,c10_40⟩,c10_41⟩,c10_57⟩
private def c10_59 : Claim 10 [2,3,0] := claimChunk [39,39,39,39,39] (by decide +kernel)
private def c10_60 : Claim 10 [2,3,1] := claimChunk [93,93,93,93,93] (by decide +kernel)
private def c10_61 : Claim 10 [2,3,2] := claimChunk [93,93,93,93,93,34732378,18789148,9223210,381,34732378,18789148,12411856,9223210,381,34614280,18671050,25048342,18671050,381,34732378,18789148,31543732,9223210,327,34732378,18789148,31543732,12411856,9223210,573,34614280,25048342,27174106,34732378,34732378,27292204,669,34614280,36740044,34732378] (by decide +kernel)
private def c10_62 : Claim 10 [2,3,3] := claimChunk [34745500,18802270,9236332,381,34627402,18684172,25061464,18684172,381,34745500,18802270,31556854,9236332,381,34627402,18684172,34627402,25061464,18684172,31556854,31556854,13487860,2469,31556854,32619736,13487860] (by decide +kernel)
private def c10_63 : Claim 10 [2,3,4] := claimChunk [34745500,18802270,9236332,381,34627402,18684172,25061464,18684172,381,34732378,18789148,12411856,9223210,165,273,327,34745500,18802270,31556854,12424978,9236332,165,165,165,165,381,34732378,18789148,31543732,12411856,9223210,34745500,25179562,18802270,31556854,31556854,13487860,2469,31556854,34732378,32619736,13487860,36858142] (by decide +kernel)
private def c10_64 : Claim 10 [2,3,5,0] := claimChunk [381,34155010,30966364,34155010,30966364] (by decide +kernel)
private def c10_65 : Claim 10 [2,3,5,1] := claimChunk [2769,33918814,33918814,17975584,24352876,24352876,573,30612070,30612070,30612070,11598292,30730168,30730168,669,11480194,30612070,11598292] (by decide +kernel)
private def c10_66 : Claim 10 [2,3,5,2] := claimChunk [381,34742584,18799354,12422062,9233416] (by decide +kernel)
private def c10_67 : Claim 10 [2,3,5,3] := claimChunk [381,327,34378084,31189438,18434854,12057562,12057562] (by decide +kernel)
private def c10_68 : Claim 10 [2,3,5,4] := claimChunk [34729462,18786232,12408940,9220294,381,34378084,31189438,18434854,12057562,12057562,34742584,18799354,573,31553938,12422062,13484944,34742584,25176646,18799354,34378084,34378084,35440966,24812146,34378084,35440966,37209520,31553938,24812146,32616820,24812146,35440966] (by decide +kernel)
private def c10_69 : Claim 10 [2,3,5,5] := claimChunk [34742584,18799354,573,31553938,12422062,13484944,465,465,465,465,2769,34745500,25179562,36868348,27302410,25179562,34391206,31202560,34745500,36868348,31202560,34745500,37222642,40411288,31556854] (by decide +kernel)
private def c10_70 : Claim 10 [2,3,5,6] := claimChunk [31553938,9233416,31553938,12422062,13484944,32616820,13484944,13484944,1893,2769,34732378,25166440,36855226,27289288,25166440,34378084,31189438,34732378,36855226,31189438,34732378,37209520,40398166,31543732,2769,34732378,34745500,27289288,25166440,1893,34745500,34378084,40056994,31202560,40398166,34745500,31556854] (by decide +kernel)
private def c10_71 : Claim 10 [2,3,5] := split 7 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨trivial,c10_64⟩,c10_65⟩,c10_66⟩,c10_67⟩,c10_68⟩,c10_69⟩,c10_70⟩
private def c10_72 : Claim 10 [2,3] := split 6 (by decide +kernel) ⟨⟨⟨⟨⟨⟨trivial,c10_59⟩,c10_60⟩,c10_61⟩,c10_62⟩,c10_63⟩,c10_71⟩
private def c10_73 : Claim 10 [2,4,0] := claimChunk [39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39] (by decide +kernel)
private def c10_74 : Claim 10 [2,4,1] := claimChunk [93,93,93,93,93,34732378,18789148,9223210,381,34732378,18789148,12411856,9223210,381,34614280,18671050,25048342,18671050,381,34732378,18789148,31543732,9223210,381,34732378,18789148,31543732,12411856,9223210,573,34614280,25048342,27174106,34732378,34732378,27292204,669,34614280,36740044,34732378] (by decide +kernel)
private def c10_75 : Claim 10 [2,4,2,0] := claimChunk [381,34141726,30953080,34141726,30953080,381,34377922,31189276,18434692,12057400,381,34377922,31189276,18434692,12057400,12057400,573,34141726,34141726,35204608,24811984,34377922,35440804,669,24575788,35204608,24811984] (by decide +kernel)
private def c10_76 : Claim 10 [2,4,2,1] := claimChunk [2919,381,381,33787594,33787594,30598948,33787594,33787594,34141888,30953242,34141888,30953242,34141888,30953242,33787594,34141888,669,33787594,18198658,11821366,34063156,24221656,33708862,24221656,34063156,34063156,1869] (by decide +kernel)
private def c10_77 : Claim 10 [2,4,2,2,0] := claimChunk [615,2919,2919,2919] (by decide +kernel)
private def c10_78 : Claim 10 [2,4,2,2,1] := claimChunk [381,33905530,33905530,17962300,24339592,24339592] (by decide +kernel)
private def c10_79 : Claim 10 [2,4,2,2,2] := claimChunk [33787594,33787594,573,30598948,30598948,30598948] (by decide +kernel)
private def c10_80 : Claim 10 [2,4,2,2,3] := claimChunk [17844364,24221656,24221656,30716884,30716884,30716884,11467072,30598948,30598948,615,11467072,11585008,30598948,29536066,30716884] (by decide +kernel)
private def c10_81 : Claim 10 [2,4,2,2,4] := claimChunk [34614118,18670888,25048180,18670888] (by decide +kernel)
private def c10_82 : Claim 10 [2,4,2,2,5] := claimChunk [33787594,33787594,30953242,30953242,669,30953242] (by decide +kernel)
private def c10_83 : Claim 10 [2,4,2,2,6] := claimChunk [17844364,24221656,24221656,31425472,11821366,33866164,11821366,12293596,30953242,24300226,30953242,30598948,25008814,30953242,31425472] (by decide +kernel)
private def c10_84 : Claim 10 [2,4,2,2,7] := claimChunk [34141888,30953242,34141888,30953242] (by decide +kernel)
private def c10_85 : Claim 10 [2,4,2,2,8] := claimChunk [18198658,33708862,11821366,33708862,11821366,12293596,34063156,30874510,34141888,33708862,30953242,34614118,34063156,34141888,34614118] (by decide +kernel)
private def c10_86 : Claim 10 [2,4,2,2,9] := claimChunk [24575950,24221656,30953242,24221656,30953242,12293596,34614118,34141888,33905530,30953242,34614118,33787594,615,34141888,34614118] (by decide +kernel)
private def c10_87 : Claim 10 [2,4,2,2,10] := claimChunk [18198658,717,24142924,24142924,31425472,11821366,31425472,33866164,34063156,34141888,34063156,615,34063156] (by decide +kernel)
private def c10_88 : Claim 10 [2,4,2,2] := split 11 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c10_77⟩,c10_78⟩,c10_79⟩,c10_80⟩,c10_81⟩,c10_82⟩,c10_83⟩,c10_84⟩,c10_85⟩,c10_86⟩,c10_87⟩
private def c10_89 : Claim 10 [2,4,2] := split 3 (by decide +kernel) ⟨⟨⟨trivial,c10_75⟩,c10_76⟩,c10_88⟩
private def c10_90 : Claim 10 [2,4,3] := claimChunk [34745500,18802270,9236332,381,34627402,18684172,25061464,18684172,381,34745500,18802270,31556854,9236332,381,34627402,18684172,34627402,25061464,18684172,31556854,31556854,13487860,2469,31556854,32619736,13487860] (by decide +kernel)
private def c10_91 : Claim 10 [2,4,4] := claimChunk [34742584,18799354,9233416,381,34624486,18681256,25058548,18681256,165,381,381,34742584,18799354,31553938,12422062,9233416,165,165,165,165,381,34729462,18786232,31540816,12408940,9220294,34742584,25176646,18799354,31553938,31553938,13484944,2469,31553938,34729462,32616820,13484944,36855226] (by decide +kernel)
private def c10_92 : Claim 10 [2,4,5,0] := claimChunk [381,34742584,18799354,12422062,9233416] (by decide +kernel)
private def c10_93 : Claim 10 [2,4,5,1] := claimChunk [381,34742584,18799354,31553938,9233416] (by decide +kernel)
private def c10_94 : Claim 10 [2,4,5,2] := claimChunk [381,34624486,18681256,34624486,25058548,18681256,573,31553938,12422062,13484944,31553938,31553938,13484944,669,31553938,32616820,13484944] (by decide +kernel)
private def c10_95 : Claim 10 [2,4,5,3] := claimChunk [381,34155010,30966364,34155010,30966364] (by decide +kernel)
private def c10_96 : Claim 10 [2,4,5,4] := claimChunk [381,381,381,33800716,33800716,30612070,33800716,33800716] (by decide +kernel)
private def c10_97 : Claim 10 [2,4,5,5] := claimChunk [34729462,18786232,12408940,9220294,381,33918652,33918652,17975422,24352714,24352714,33800716,33800716,573,30612070,30612070,30612070,17857486,24234778,24234778,30730006,30730006,30730006,11480194,30612070,30612070,37209520,11480194,27643582,30612070,29549188,37209520] (by decide +kernel)
private def c10_98 : Claim 10 [2,4,5,6] := claimChunk [381,34155010,30966364,34155010,30966364] (by decide +kernel)
private def c10_99 : Claim 10 [2,4,5,7] := claimChunk [381,34729462,18786232,31540816,12408940,9220294,34627240,18684010,25061302,18684010,33800716,33800716,30966364,30966364,669,30966364,17857486,24234778,24234778,31438594,11834488,36855226,11834488,27289288,30966364,36855226,30966364,30612070,37209520,30966364,37209520] (by decide +kernel)
private def c10_100 : Claim 10 [2,4,5,8] := claimChunk [34742584,18799354,573,31553938,12422062,13484944,34627240,18684010,33918652,25061302,669,24352714,34155010,30966364,34155010,30966364,18211780,31438594,11834488,36868348,11834488,27302410,33918652,33918652,34155010,36868348,30966364,40056994,37222642,34155010,40411288] (by decide +kernel)
private def c10_101 : Claim 10 [2,4,5,9] := claimChunk [31553938,9233416,31553938,12422062,13484944,32616820,13484944,13484944,1893,31438594,9118072,34614118,33918652,33905530,33918652,25048180,25048180,1893,30966364,30966364,33800716,30966364,33800716,27289288,33800716,33800716,34627240,30966364,36855226,40043872,30966364,40398166,40398166,8645842,36855226,27289288,11834488,11834488,1893,31425472,36868348,33800716,37209520,40398166,33800716,30966364] (by decide +kernel)
private def c10_102 : Claim 10 [2,4,5] := split 10 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c10_92⟩,c10_93⟩,c10_94⟩,c10_95⟩,c10_96⟩,c10_97⟩,c10_98⟩,c10_99⟩,c10_100⟩,c10_101⟩
private def c10_103 : Claim 10 [2,4,6,0] := claimChunk [381,34391044,31202398,18447814,12070522] (by decide +kernel)
private def c10_104 : Claim 10 [2,4,6,1] := claimChunk [177,381,381,34155010,30966364,34155010,34155010,30966364] (by decide +kernel)
private def c10_105 : Claim 10 [2,4,6,2] := claimChunk [381,34155010,30966364,34155010,30966364] (by decide +kernel)
private def c10_106 : Claim 10 [2,4,6,3] := claimChunk [381,34377922,31189276,18434692,12057400,12057400,34627240,18684010,25061302,18684010,33800716,33800716,30966364,30966364,669,30966364,17857486,24234778,24234778,31438594,11834488,35440804,11834488,12306718,30966364,25874866,30966364,30612070,26583454,30966364,31438594] (by decide +kernel)
private def c10_107 : Claim 10 [2,4,6,4] := claimChunk [2919,34378084,31189438,18434854,12057562,12057562,669,34141888,34141888,35204770,24812146,34378084,35440966,717,24575950,35204770,24812146] (by decide +kernel)
private def c10_108 : Claim 10 [2,4,6,5] := claimChunk [615,2919,34745338,18802108,34391206,31202560,18447976,31556692,12070684,615,12070684,12424816,669,34627240,25061302,27187066,34155010,34155010,35217892,24825268,34745338,34391206,615,35454088,36871102,717,24589072,34627240,35217892,615,35217892] (by decide +kernel)
private def c10_109 : Claim 10 [2,4,6,6] := claimChunk [2919,2919,31556692,9236170,31202560,31202560,31189438,31202560,31189438,12424816,8882038,31556692,31543570,12070684,12070684,1893,34614118,25048180,27173944,36739882,34627240,27173944,1893,34378084,34378084,35440966,34155010,34155010,35217892,36753004,34141888,34155010,24812146,34155010,35204770,36753004,35217892,34732216,34378084,35440966,24812146,1893,36857980,34745338,34391206,35440966] (by decide +kernel)
private def c10_110 : Claim 10 [2,4,6] := split 7 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨trivial,c10_103⟩,c10_104⟩,c10_105⟩,c10_106⟩,c10_107⟩,c10_108⟩,c10_109⟩
private def c10_111 : Claim 10 [2,4,7,0] := claimChunk [381,34154848,30966202,34154848,34154848,30966202,18447814,18447814,8881876,2481,18447814,18447814,7818994] (by decide +kernel)
private def c10_112 : Claim 10 [2,4,7,1] := claimChunk [177,177,177,177,381,34155010,30966364,34155010,34155010,30966364,18208864,11831572,11831572,18211780,18211780,8645842,2481,24586156,18211780,35214976,18211780,18211780] (by decide +kernel)
private def c10_113 : Claim 10 [2,4,7,2] := claimChunk [381,34375006,31186360,18431776,12054484,12054484,34155010,30966364,34155010,30966364,34152094,30963448,33797800,34152094,669,33797800,18208864,11831572,11831572,18211780,8645842,35437888,24231862,8645842,18211780,25871950,33797800,8645842,26580538,34152094,18211780] (by decide +kernel)
private def c10_114 : Claim 10 [2,4,7,3] := claimChunk [34377922,34377922,31189276,18434692,18434692,8868754,2481,18434692,24809068,18434692,7805872,35437888,30612070,33800716,33800716,30966364,30612070,30966364,9118072,30612070,18684010,30966364,18684010,17975422,30966364,18684010,36146476,11831572,8291548,17857486,11831572,33797800,17857486,11834488,2481,30963448,11834488,8642926,30730006,8291548,11831572,30730006,17857486,24231862,11831572,17857486,36146476,12306718,2481,11834488,30963448,11834488] (by decide +kernel)
private def c10_115 : Claim 10 [2,4,7,4] := claimChunk [2919,34388290,31199644,18445060,12067768,12067768,669,34152094,34152094,35214976,24822352,34388290,35451172,717,24586156,35214976,24822352] (by decide +kernel)
private def c10_116 : Claim 10 [2,4,7,5] := claimChunk [615,2919,34378084,31189438,18445060,8868916,615,12067768,8868916,669,34141888,34141888,35204770,24822352,24812146,615,35451172,25875028,717,24586156,25638832,615,24812146] (by decide +kernel)
private def c10_117 : Claim 10 [2,4,7,6,0] := claimChunk [2919,2919,2919] (by decide +kernel)
private def c10_118 : Claim 10 [2,4,7,6,1] := claimChunk [34378084,34378084,31189438] (by decide +kernel)
private def c10_119 : Claim 10 [2,4,7,6,2] := claimChunk [31199644,31199644,34375168,31199644,18788986,34375168] (by decide +kernel)
private def c10_120 : Claim 10 [2,4,7,6,3] := claimChunk [12067768,18434854,18434854,12067768,18788986,8868916] (by decide +kernel)
private def c10_121 : Claim 10 [2,4,7,6,4] := claimChunk [8879122,31553776,18434854,12067768,12421900,18434854,24809230,12067768,8868916,34375168] (by decide +kernel)
private def c10_122 : Claim 10 [2,4,7,6,5] := claimChunk [34141888,34141888,35204770] (by decide +kernel)
private def c10_123 : Claim 10 [2,4,7,6,6] := claimChunk [24809230,34375168,35438050] (by decide +kernel)
private def c10_124 : Claim 10 [2,4,7,6,7] := claimChunk [35204770,35204770,35204770,36750088,24809230,35438050] (by decide +kernel)
private def c10_125 : Claim 10 [2,4,7,6,8] := claimChunk [34732216,25166278,27292042] (by decide +kernel)
private def c10_126 : Claim 10 [2,4,7,6,9] := claimChunk [34152094,24812146,24812146,35214976,27292042,25875028] (by decide +kernel)
private def c10_127 : Claim 10 [2,4,7,6,10] := claimChunk [35201854,34152094,35201854,34152094,24812146,36750088,35214976,24812146,25166278,25875028] (by decide +kernel)
private def c10_128 : Claim 10 [2,4,7,6,11] := claimChunk [34388290,34388290,35451172] (by decide +kernel)
private def c10_129 : Claim 10 [2,4,7,6,12] := claimChunk [25635916,34152094,24822352,25638832,25638832,34742422,27173944,25638832,35214976,35451172] (by decide +kernel)
private def c10_130 : Claim 10 [2,4,7,6,13] := claimChunk [25872112,24822352,35438050,25875028,34742422,25875028,34388290,25875028,36868186,35451172] (by decide +kernel)
private def c10_131 : Claim 10 [2,4,7,6] := split 14 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c10_117⟩,c10_118⟩,c10_119⟩,c10_120⟩,c10_121⟩,c10_122⟩,c10_123⟩,c10_124⟩,c10_125⟩,c10_126⟩,c10_127⟩,c10_128⟩,c10_129⟩,c10_130⟩
private def c10_132 : Claim 10 [2,4,7,7] := claimChunk [2919,2919,2919,34391206,31202560,18802108,31202560,18802108,25176484,18447976,12070684,31556692,18447976,24822352,12424816,2481,12070684,31199644,34742422,34742422,27302248,34155010,25061302,35217892,27187066,36868186,34388290,34388290,35451172,34155010,36750088,24822352,35217892,27187066,35217892,27187066,34388290,34742422,35451172,35214976,24589072,35214976,2481,25885234,34745338,24825268,35451172,36868186,35451172,2481] (by decide +kernel)
private def c10_133 : Claim 10 [2,4,7,8] := claimChunk [2919,2919,2919,2919,31202560,741,31202560,31202560,34729300,9236170,31556692,34375168,8882038,12070684,2481,31186522,12057562,741,34729300,36855064,34742422,741,34141888,27173944,34155010,27173944,34141888,34375168,34388290,35204770,34375168,35204770,34388290,784857939390750647,34388290,36868186,35438050,24812146,35438050,2481,35214976,34627240,24812146,35214976,2481] (by decide +kernel)
private def c10_134 : Claim 10 [2,4,7] := split 9 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c10_111⟩,c10_112⟩,c10_113⟩,c10_114⟩,c10_115⟩,c10_116⟩,c10_131⟩,c10_132⟩,c10_133⟩
private def c10_135 : Claim 10 [2,4] := split 8 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨trivial,c10_73⟩,c10_74⟩,c10_89⟩,c10_90⟩,c10_91⟩,c10_102⟩,c10_110⟩,c10_134⟩
private def c10_136 : Claim 10 [2] := split 5 (by decide +kernel) ⟨⟨⟨⟨⟨trivial,c10_38⟩,c10_39⟩,c10_58⟩,c10_72⟩,c10_135⟩
private def c10_137 : Claim 10 [] := split 3 (by decide +kernel) ⟨⟨⟨trivial,c10_17⟩,c10_37⟩,c10_136⟩
theorem verified10 : Verified 10 10 (List.replicate 10 (3,0)) 0 [] := c10_137
private def c12_0 : Claim 12 [0,0,0,0,0] := claimChunk [938749645,508282435,250002109,1344,922806415,836712973,922806415,836712973,1344,913240477,913240477,827147035,913240477,913240477,227681587,485961913,485961913,2496,227681587,485961913,428566285] (by decide +kernel)
private def c12_1 : Claim 12 [0,0,0,0,1] := claimChunk [336,336,336,336,336,938159155,507691945,249411619,1488,934970509,504503299,676690183,504503299,1488,938159155,507691945,852065713,249411619,1488,934970509,504503299,934970509,676690183,504503299,852065713,852065713,364202875,9744,852065713,880763527,364202875] (by decide +kernel)
private def c12_2 : Claim 12 [0,0,0,0,2,0] := claimChunk [336,336,336,336,336] (by decide +kernel)
private def c12_3 : Claim 12 [0,0,0,0,2,1] := claimChunk [937804861,507337651,249057325,1488,937804861,507337651,335150767,249057325] (by decide +kernel)
private def c12_4 : Claim 12 [0,0,0,0,2,2] := claimChunk [1488,934616215,504149005,676335889,504149005,1488,937804861,507337651,851711419,249057325,1488,937804861,507337651,851711419,335150767,249057325,2256,934616215,676335889,733731517,937804861,937804861,736920163,2640,934616215,992011843,937804861] (by decide +kernel)
private def c12_5 : Claim 12 [0,0,0,0,2,3] := claimChunk [624,1488,1488,912413791,912413791,826320349,912413791,912413791,921979729,835886287,921979729,835886287,921979729,835886287,912413791,921979729,2640,912413791,491512519,319325635,919853965,654133465,910288027,654133465,919853965,919853965,7440] (by decide +kernel)
private def c12_6 : Claim 12 [0,0,0,0,2,4,0] := claimChunk [624,624,624,624] (by decide +kernel)
private def c12_7 : Claim 12 [0,0,0,0,2,4,1] := claimChunk [1488,912413791,912413791,826320349,912413791,912413791] (by decide +kernel)
private def c12_8 : Claim 12 [0,0,0,0,2,4,2] := claimChunk [481828483,654015367,654015367,223666255,481946581,481946581,9840,309641599,223666255,826202251,223666255,481946581] (by decide +kernel)
private def c12_9 : Claim 12 [0,0,0,0,2,4,3] := claimChunk [921979729,835886287,921979729,835886287] (by decide +kernel)
private def c12_10 : Claim 12 [0,0,0,0,2,4,4] := claimChunk [919853965,833760523,919853965,2640,910288027] (by decide +kernel)
private def c12_11 : Claim 12 [0,0,0,0,2,4,5] := claimChunk [919853965,919853965,833760523,491512519,233232193,910288027,319207537,233232193,491512519,910288027,835768189,233232193,919853965,835768189,491512519] (by decide +kernel)
private def c12_12 : Claim 12 [0,0,0,0,2,4,6] := claimChunk [663581305,491512519,491512519,654015367,835768189,233232193,654133465,9840,921861631,663699403] (by decide +kernel)
private def c12_13 : Claim 12 [0,0,0,0,2,4,7] := claimChunk [491394421,2832,491512519,651889603,491512519,489386755,661573639,9840,654133465] (by decide +kernel)
private def c12_14 : Claim 12 [0,0,0,0,2,4] := split 8 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_6⟩,c12_7⟩,c12_8⟩,c12_9⟩,c12_10⟩,c12_11⟩,c12_12⟩,c12_13⟩
private def c12_15 : Claim 12 [0,0,0,0,2] := split 5 (by decide +kernel) ⟨⟨⟨⟨⟨trivial,c12_2⟩,c12_3⟩,c12_4⟩,c12_5⟩,c12_14⟩
private def c12_16 : Claim 12 [0,0,0,0] := split 3 (by decide +kernel) ⟨⟨⟨trivial,c12_0⟩,c12_1⟩,c12_15⟩
private def c12_17 : Claim 12 [0,0,0] := split 1 (by decide +kernel) ⟨trivial,c12_16⟩
private def c12_18 : Claim 12 [0,0,1,0] := claimChunk [84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84] (by decide +kernel)
private def c12_19 : Claim 12 [0,0,1,1,0] := claimChunk [938727775,508260565,249980239,1344,922784545,836691103,922784545,836691103,1344,913218607,913218607,827125165,913218607,913218607,227659717,485940043,485940043,2496,227659717,485940043,428544415] (by decide +kernel)
private def c12_20 : Claim 12 [0,0,1,1,1] := claimChunk [372,372,372,372,372,938609677,508142467,249862141,1524,922666447,836573005,922666447,836573005,1524,929043739,842950297,498576529,326389645,1524,922666447,836573005,922666447,922666447,836573005,498576529,498576529,240296203,9780,498576529,498576529,211598389] (by decide +kernel)
private def c12_21 : Claim 12 [0,0,1,1,2] := claimChunk [372,372,372,372,372,938727775,508260565,249980239,1524,922784545,836691103,922784545,836691103,1524,935539129,505071919,677258803,505071919,1284,913218607,913218607,827125165,913218607,913218607,2292,485940043,485940043,485940043,227659717,485940043,485940043,2676,227659717,485940043,428544415] (by decide +kernel)
private def c12_22 : Claim 12 [0,0,1,1,3,0] := claimChunk [372,372,372,372,372] (by decide +kernel)
private def c12_23 : Claim 12 [0,0,1,1,3,1] := claimChunk [938609677,508142467,249862141,1524,922666447,836573005,922666447,836573005] (by decide +kernel)
private def c12_24 : Claim 12 [0,0,1,1,3,2] := claimChunk [1524,938609677,508142467,335955583,249862141,1524,929043739,842950297,498576529,326389645,1524,922666447,836573005,922666447,922666447,836573005,2292,498576529,240296203,240296203,498576529,498576529,240296203,2676,498576529,498576529,211598389] (by decide +kernel)
private def c12_25 : Claim 12 [0,0,1,1,3,3] := claimChunk [11652,1524,1524,935539129,505071919,935539129,677258803,505071919,935539129,505071919,677258803,505071919,917470135,917470135,506134801,506134801,2676,506134801,487002925,659189809,506134801,487002925,506134801,246791593,487002925,506134801,7476] (by decide +kernel)
private def c12_26 : Claim 12 [0,0,1,1,3,4,0] := claimChunk [2436,11652,11652,11652] (by decide +kernel)
private def c12_27 : Claim 12 [0,0,1,1,3,4,1] := claimChunk [1524,935539129,505071919,935539129,677258803,505071919] (by decide +kernel)
private def c12_28 : Claim 12 [0,0,1,1,3,4,2] := claimChunk [849327589,332766937,246673495,849445687,849445687,361582849,2436,935421031,849445687,992816659,849445687,878143501] (by decide +kernel)
private def c12_29 : Claim 12 [0,0,1,1,3,4,3] := claimChunk [936602011,506134801,678321685,506134801] (by decide +kernel)
private def c12_30 : Claim 12 [0,0,1,1,3,4,4] := claimChunk [917470135,917470135,506134801,2676,506134801] (by decide +kernel)
private def c12_31 : Claim 12 [0,0,1,1,3,4,5] := claimChunk [487002925,659189809,659189809,506134801,487002925,506134801,916289155,487002925,849445687,506134801,916289155,332885035,506134801,677140705,849445687] (by decide +kernel)
private def c12_32 : Claim 12 [0,0,1,1,3,4,6] := claimChunk [333829819,314816041,831376693,247736377,917352037,831376693,247854475,2436,506016703,247854475] (by decide +kernel)
private def c12_33 : Claim 12 [0,0,1,1,3,4,7] := claimChunk [247736377,2868,313753159,247736377,830313811,314816041,247854475,2436,246791593] (by decide +kernel)
private def c12_34 : Claim 12 [0,0,1,1,3,4] := split 8 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_26⟩,c12_27⟩,c12_28⟩,c12_29⟩,c12_30⟩,c12_31⟩,c12_32⟩,c12_33⟩
private def c12_35 : Claim 12 [0,0,1,1,3] := split 5 (by decide +kernel) ⟨⟨⟨⟨⟨trivial,c12_22⟩,c12_23⟩,c12_24⟩,c12_25⟩,c12_34⟩
private def c12_36 : Claim 12 [0,0,1,1] := split 4 (by decide +kernel) ⟨⟨⟨⟨trivial,c12_19⟩,c12_20⟩,c12_21⟩,c12_35⟩
private def c12_37 : Claim 12 [0,0,1] := split 2 (by decide +kernel) ⟨⟨trivial,c12_18⟩,c12_36⟩
private def c12_38 : Claim 12 [0,0,2,0] := claimChunk [84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84] (by decide +kernel)
private def c12_39 : Claim 12 [0,0,2,1] := claimChunk [938714653,508247443,249967117,1344,922771423,836677981,922771423,836677981,1344,913205485,913205485,827112043,913205485,913205485,227646595,485926921,485926921,2496,227646595,485926921,428531293,372,372,372,372,372,938714653,508247443,249967117,1524,922771423,836677981,922771423,836677981,1524,916394131,916394131,485926921,658113805,1524,913205485,913205485,827112043,913205485,913205485,227646595,485926921,485926921,9780,227646595,485926921,428531293] (by decide +kernel)
private def c12_40 : Claim 12 [0,0,2,2,0] := claimChunk [372,372,372,372,372,938596555,508129345,249849019,1524,922653325,836559883,922653325,836559883,1524,929030617,842937175,498563407,326376523,1524,922653325,836559883,922653325,922653325,836559883,498563407,498563407,240283081,9780,498563407,498563407,211585267] (by decide +kernel)
private def c12_41 : Claim 12 [0,0,2,2,1] := claimChunk [372,372,372,372,372,938714653,508247443,249967117,1524,922771423,836677981,922771423,836677981,1524,935526007,505058797,677245681,505058797,11028,913205485,913205485,827112043,913205485,913205485,2292,485926921,485926921,485926921,227646595,485926921,485926921,2676,227646595,485926921,428531293] (by decide +kernel)
private def c12_42 : Claim 12 [0,0,2,2,2,0] := claimChunk [372,372,372,372,372] (by decide +kernel)
private def c12_43 : Claim 12 [0,0,2,2,2,1] := claimChunk [938714653,508247443,249967117,1524,922771423,836677981,922771423,836677981] (by decide +kernel)
private def c12_44 : Claim 12 [0,0,2,2,2,2] := claimChunk [1524,935526007,505058797,677245681,505058797,1524,916394131,916394131,485926921,658113805,1524,913205485,913205485,827112043,913205485,913205485,2292,485926921,485926921,485926921,227646595,485926921,485926921,2676,227646595,485926921,428531293] (by decide +kernel)
private def c12_45 : Claim 12 [0,0,2,2,2,3] := claimChunk [564,564,564,564,564] (by decide +kernel)
private def c12_46 : Claim 12 [0,0,2,2,2,4] := claimChunk [1524,938596555,508129345,335942461,249849019,1524,1524,929030617,842937175,498563407,326376523,326376523,931156381,845062939,2292,500689171,242408845,242408845,500689171,328502287,500689171,242408845,242408845,500689171,213711031,213711031,7476] (by decide +kernel)
private def c12_47 : Claim 12 [0,0,2,2,2,5] := claimChunk [660,1524,1524,938714653,508247443,852621211,336060559,249967117,938714653,508247443,336060559,249967117,931274479,845181037,510373207,252092881,2676,252092881,500807269,328620385,510373207,242526943,510373207,508247443,242526943,252092881,7476] (by decide +kernel)
private def c12_48 : Claim 12 [0,0,2,2,2,6,0] := claimChunk [660,660,660,660] (by decide +kernel)
private def c12_49 : Claim 12 [0,0,2,2,2,6,1] := claimChunk [1524,938596555,508129345,852503113,335942461,249849019] (by decide +kernel)
private def c12_50 : Claim 12 [0,0,2,2,2,6,2] := claimChunk [938714653,680434327,508247443,852621211,852621211,364758373,9876,852621211,938596555,881319025,364758373,995992183] (by decide +kernel)
private def c12_51 : Claim 12 [0,0,2,2,2,6,3] := claimChunk [940722319,510255109,338068225,251974783] (by decide +kernel)
private def c12_52 : Claim 12 [0,0,2,2,2,6,4] := claimChunk [938714653,508247443,336060559,2676,326494621] (by decide +kernel)
private def c12_53 : Claim 12 [0,0,2,2,2,6,5] := claimChunk [938714653,680434327,508247443,510255109,843055273,510255109,843055273,242408845,852621211,251974783,843055273,336060559,251974783,336060559,938596555] (by decide +kernel)
private def c12_54 : Claim 12 [0,0,2,2,2,6,6] := claimChunk [682560091,510373207,845181037,510373207,845181037,931156381,252092881,9876,252092881,510255109] (by decide +kernel)
private def c12_55 : Claim 12 [0,0,2,2,2,6,7] := claimChunk [510373207,2868,510373207,510373207,929030617,328620385,252092881,9876,242526943] (by decide +kernel)
private def c12_56 : Claim 12 [0,0,2,2,2,6] := split 8 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_48⟩,c12_49⟩,c12_50⟩,c12_51⟩,c12_52⟩,c12_53⟩,c12_54⟩,c12_55⟩
private def c12_57 : Claim 12 [0,0,2,2,2] := split 7 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨trivial,c12_42⟩,c12_43⟩,c12_44⟩,c12_45⟩,c12_46⟩,c12_47⟩,c12_56⟩
private def c12_58 : Claim 12 [0,0,2,2] := split 3 (by decide +kernel) ⟨⟨⟨trivial,c12_40⟩,c12_41⟩,c12_57⟩
private def c12_59 : Claim 12 [0,0,2,3,0] := claimChunk [156,156,156,156,156] (by decide +kernel)
private def c12_60 : Claim 12 [0,0,2,3,1] := claimChunk [372,372,372,372,372] (by decide +kernel)
private def c12_61 : Claim 12 [0,0,2,3,2] := claimChunk [372,372,372,372,372,937774243,507307033,249026707,1524,937774243,507307033,335120149,249026707,1524,934585597,504118387,676305271,504118387,1524,937774243,507307033,851680801,249026707,1308,937774243,507307033,851680801,335120149,249026707,2292,934585597,676305271,733700899,937774243,937774243,736889545,2676,934585597,991981225,937774243] (by decide +kernel)
private def c12_62 : Claim 12 [0,0,2,3,3] := claimChunk [938128537,507661327,249381001,1524,934939891,504472681,676659565,504472681,1524,938128537,507661327,852035095,249381001,1524,934939891,504472681,934939891,676659565,504472681,852035095,852035095,364172257,9876,852035095,880732909,364172257] (by decide +kernel)
private def c12_63 : Claim 12 [0,0,2,3,4] := claimChunk [938128537,507661327,249381001,1524,934939891,504472681,676659565,504472681,1524,937774243,507307033,335120149,249026707,660,1092,1308,938128537,507661327,852035095,335474443,249381001,660,660,660,660,1524,937774243,507307033,851680801,335120149,249026707,938128537,679848211,507661327,852035095,852035095,364172257,9876,852035095,937774243,880732909,364172257,995169871] (by decide +kernel)
private def c12_64 : Claim 12 [0,0,2,3,5,0] := claimChunk [1524,922185307,836091865,922185307,836091865] (by decide +kernel)
private def c12_65 : Claim 12 [0,0,2,3,5,1] := claimChunk [11076,915808015,915808015,485340805,657527689,657527689,2292,826525927,826525927,826525927,313153921,829714573,829714573,2676,309965275,826525927,313153921] (by decide +kernel)
private def c12_66 : Claim 12 [0,0,2,3,5,2] := claimChunk [1524,938049805,507582595,335395711,249302269] (by decide +kernel)
private def c12_67 : Claim 12 [0,0,2,3,5,3] := claimChunk [1524,1308,928208305,842114863,497741095,325554211,325554211] (by decide +kernel)
private def c12_68 : Claim 12 [0,0,2,3,5,4] := claimChunk [937695511,507228301,335041417,248947975,1524,928208305,842114863,497741095,325554211,325554211,938049805,507582595,2292,851956363,335395711,364093525,938049805,679769479,507582595,928208305,928208305,956906119,669927979,928208305,956906119,1004657077,851956363,669927979,880654177,669927979,956906119] (by decide +kernel)
private def c12_69 : Claim 12 [0,0,2,3,5,5] := claimChunk [938049805,507582595,2292,851956363,335395711,364093525,1860,1860,1860,1860,11076,938128537,679848211,995445433,737165107,679848211,928562599,842469157,938128537,995445433,842469157,938128537,1005011371,1091104813,852035095] (by decide +kernel)
private def c12_70 : Claim 12 [0,0,2,3,5,6] := claimChunk [851956363,249302269,851956363,335395711,364093525,880654177,364093525,364093525,7572,11076,937774243,679493917,995091139,736810813,679493917,928208305,842114863,937774243,995091139,842114863,937774243,1004657077,1090750519,851680801,11076,937774243,938128537,736810813,679493917,7572,938128537,928208305,1081538875,842469157,1090750519,938128537,852035095] (by decide +kernel)
private def c12_71 : Claim 12 [0,0,2,3,5] := split 7 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨trivial,c12_64⟩,c12_65⟩,c12_66⟩,c12_67⟩,c12_68⟩,c12_69⟩,c12_70⟩
private def c12_72 : Claim 12 [0,0,2,3] := split 6 (by decide +kernel) ⟨⟨⟨⟨⟨⟨trivial,c12_59⟩,c12_60⟩,c12_61⟩,c12_62⟩,c12_63⟩,c12_71⟩
private def c12_73 : Claim 12 [0,0,2,4,0] := claimChunk [156,156,156,156,156,156,156,156,156,156,156,156,156,156,156,156,156,156,156,156,156,156,156,156,156,156] (by decide +kernel)
private def c12_74 : Claim 12 [0,0,2,4,1] := claimChunk [372,372,372,372,372,937774243,507307033,249026707,1524,937774243,507307033,335120149,249026707,1524,934585597,504118387,676305271,504118387,1524,937774243,507307033,851680801,249026707,1524,937774243,507307033,851680801,335120149,249026707,2292,934585597,676305271,733700899,937774243,937774243,736889545,2676,934585597,991981225,937774243] (by decide +kernel)
private def c12_75 : Claim 12 [0,0,2,4,2,0] := claimChunk [1524,921826639,835733197,921826639,835733197,1524,928203931,842110489,497736721,325549837,1524,928203931,842110489,497736721,325549837,325549837,2292,921826639,921826639,950524453,669923605,928203931,956901745,2676,663546313,950524453,669923605] (by decide +kernel)
private def c12_76 : Claim 12 [0,0,2,4,2,1] := claimChunk [11676,1524,1524,912265075,912265075,826171633,912265075,912265075,921831013,835737571,921831013,835737571,921831013,835737571,912265075,921831013,2676,912265075,491363803,319176919,919705249,653984749,910139311,653984749,919705249,919705249,7476] (by decide +kernel)
private def c12_77 : Claim 12 [0,0,2,4,2,2,0] := claimChunk [2460,11676,11676,11676] (by decide +kernel)
private def c12_78 : Claim 12 [0,0,2,4,2,2,1] := claimChunk [1524,915449347,915449347,484982137,657169021,657169021] (by decide +kernel)
private def c12_79 : Claim 12 [0,0,2,4,2,2,2] := claimChunk [912265075,912265075,2292,826171633,826171633,826171633] (by decide +kernel)
private def c12_80 : Claim 12 [0,0,2,4,2,2,3] := claimChunk [481797865,653984749,653984749,829355905,829355905,829355905,309610981,826171633,826171633,2460,309610981,312795253,826171633,797473819,829355905] (by decide +kernel)
private def c12_81 : Claim 12 [0,0,2,4,2,2,4] := claimChunk [934581223,504114013,676300897,504114013] (by decide +kernel)
private def c12_82 : Claim 12 [0,0,2,4,2,2,5] := claimChunk [912265075,912265075,835737571,835737571,2676,835737571] (by decide +kernel)
private def c12_83 : Claim 12 [0,0,2,4,2,2,6] := claimChunk [481797865,653984749,653984749,848487781,319176919,914386465,319176919,331927129,835737571,656106139,835737571,826171633,675238015,835737571,848487781] (by decide +kernel)
private def c12_84 : Claim 12 [0,0,2,4,2,2,7] := claimChunk [921831013,835737571,921831013,835737571] (by decide +kernel)
private def c12_85 : Claim 12 [0,0,2,4,2,2,8] := claimChunk [491363803,910139311,319176919,910139311,319176919,331927129,919705249,833611807,921831013,910139311,835737571,934581223,919705249,921831013,934581223] (by decide +kernel)
private def c12_86 : Claim 12 [0,0,2,4,2,2,9] := claimChunk [663550687,653984749,835737571,653984749,835737571,331927129,934581223,921831013,915449347,835737571,934581223,912265075,2460,921831013,934581223] (by decide +kernel)
private def c12_87 : Claim 12 [0,0,2,4,2,2,10] := claimChunk [491363803,2868,651858985,651858985,848487781,319176919,848487781,914386465,919705249,921831013,919705249,2460,919705249] (by decide +kernel)
private def c12_88 : Claim 12 [0,0,2,4,2,2] := split 11 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_77⟩,c12_78⟩,c12_79⟩,c12_80⟩,c12_81⟩,c12_82⟩,c12_83⟩,c12_84⟩,c12_85⟩,c12_86⟩,c12_87⟩
private def c12_89 : Claim 12 [0,0,2,4,2] := split 3 (by decide +kernel) ⟨⟨⟨trivial,c12_75⟩,c12_76⟩,c12_88⟩
private def c12_90 : Claim 12 [0,0,2,4,3] := claimChunk [938128537,507661327,249381001,1524,934939891,504472681,676659565,504472681,1524,938128537,507661327,852035095,249381001,1524,934939891,504472681,934939891,676659565,504472681,852035095,852035095,364172257,9876,852035095,880732909,364172257] (by decide +kernel)
private def c12_91 : Claim 12 [0,0,2,4,4] := claimChunk [938049805,507582595,249302269,1524,934861159,504393949,676580833,504393949,660,1524,1524,938049805,507582595,851956363,335395711,249302269,660,660,660,660,1524,937695511,507228301,851602069,335041417,248947975,938049805,679769479,507582595,851956363,851956363,364093525,9876,851956363,937695511,880654177,364093525,995091139] (by decide +kernel)
private def c12_92 : Claim 12 [0,0,2,4,5,0] := claimChunk [1524,938049805,507582595,335395711,249302269] (by decide +kernel)
private def c12_93 : Claim 12 [0,0,2,4,5,1] := claimChunk [1524,938049805,507582595,851956363,249302269] (by decide +kernel)
private def c12_94 : Claim 12 [0,0,2,4,5,2] := claimChunk [1524,934861159,504393949,934861159,676580833,504393949,2292,851956363,335395711,364093525,851956363,851956363,364093525,2676,851956363,880654177,364093525] (by decide +kernel)
private def c12_95 : Claim 12 [0,0,2,4,5,3] := claimChunk [1524,922185307,836091865,922185307,836091865] (by decide +kernel)
private def c12_96 : Claim 12 [0,0,2,4,5,4] := claimChunk [1524,1524,1524,912619369,912619369,826525927,912619369,912619369] (by decide +kernel)
private def c12_97 : Claim 12 [0,0,2,4,5,5] := claimChunk [937695511,507228301,335041417,248947975,1524,915803641,915803641,485336431,657523315,657523315,912619369,912619369,2292,826525927,826525927,826525927,482152159,654339043,654339043,829710199,829710199,829710199,309965275,826525927,826525927,1004657077,309965275,746376751,826525927,797828113,1004657077] (by decide +kernel)
private def c12_98 : Claim 12 [0,0,2,4,5,6] := claimChunk [1524,922185307,836091865,922185307,836091865] (by decide +kernel)
private def c12_99 : Claim 12 [0,0,2,4,5,7] := claimChunk [1524,937695511,507228301,851602069,335041417,248947975,934935517,504468307,676655191,504468307,912619369,912619369,836091865,836091865,2676,836091865,482152159,654339043,654339043,848842075,319531213,995091139,319531213,736810813,836091865,995091139,836091865,826525927,1004657077,836091865,1004657077] (by decide +kernel)
private def c12_100 : Claim 12 [0,0,2,4,5,8] := claimChunk [938049805,507582595,2292,851956363,335395711,364093525,934935517,504468307,915803641,676655191,2676,657523315,922185307,836091865,922185307,836091865,491718097,848842075,319531213,995445433,319531213,737165107,915803641,915803641,922185307,995445433,836091865,1081538875,1005011371,922185307,1091104813] (by decide +kernel)
private def c12_101 : Claim 12 [0,0,2,4,5,9] := claimChunk [851956363,249302269,851956363,335395711,364093525,880654177,364093525,364093525,7572,848842075,246187981,934581223,915803641,915449347,915803641,676300897,676300897,7572,836091865,836091865,912619369,836091865,912619369,736810813,912619369,912619369,934935517,836091865,995091139,1081184581,836091865,1090750519,1090750519,233437771,995091139,736810813,319531213,319531213,7572,848487781,995445433,912619369,1004657077,1090750519,912619369,836091865] (by decide +kernel)
private def c12_102 : Claim 12 [0,0,2,4,5] := split 10 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_92⟩,c12_93⟩,c12_94⟩,c12_95⟩,c12_96⟩,c12_97⟩,c12_98⟩,c12_99⟩,c12_100⟩,c12_101⟩
private def c12_103 : Claim 12 [0,0,2,4,6,0] := claimChunk [1524,928558225,842464783,498091015,325904131] (by decide +kernel)
private def c12_104 : Claim 12 [0,0,2,4,6,1] := claimChunk [708,1524,1524,922185307,836091865,922185307,922185307,836091865] (by decide +kernel)
private def c12_105 : Claim 12 [0,0,2,4,6,2] := claimChunk [1524,922185307,836091865,922185307,836091865] (by decide +kernel)
private def c12_106 : Claim 12 [0,0,2,4,6,3] := claimChunk [1524,928203931,842110489,497736721,325549837,325549837,934935517,504468307,676655191,504468307,912619369,912619369,836091865,836091865,2676,836091865,482152159,654339043,654339043,848842075,319531213,956901745,319531213,332281423,836091865,698621419,836091865,826525927,717753295,836091865,848842075] (by decide +kernel)
private def c12_107 : Claim 12 [0,0,2,4,6,4] := claimChunk [11676,928208305,842114863,497741095,325554211,325554211,2676,921831013,921831013,950528827,669927979,928208305,956906119,2868,663550687,950528827,669927979] (by decide +kernel)
private def c12_108 : Claim 12 [0,0,2,4,6,5] := claimChunk [2460,11676,938124163,507656953,928562599,842469157,498095389,852030721,325908505,2460,325908505,335470069,2676,934935517,676655191,734050819,922185307,922185307,950883121,670282273,938124163,928562599,2460,957260413,995519791,2868,663904981,934935517,950883121,2460,950883121] (by decide +kernel)
private def c12_109 : Claim 12 [0,0,2,4,6,6] := claimChunk [11676,11676,852030721,249376627,842469157,842469157,842114863,842469157,842114863,335470069,239815063,852030721,851676427,325908505,325908505,7572,934581223,676300897,733696525,991976851,934935517,733696525,7572,928208305,928208305,956906119,922185307,922185307,950883121,992331145,921831013,922185307,669927979,922185307,950528827,992331145,950883121,937769869,928208305,956906119,669927979,7572,995165497,938124163,928562599,956906119] (by decide +kernel)
private def c12_110 : Claim 12 [0,0,2,4,6] := split 7 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨trivial,c12_103⟩,c12_104⟩,c12_105⟩,c12_106⟩,c12_107⟩,c12_108⟩,c12_109⟩
private def c12_111 : Claim 12 [0,0,2,4,7,0] := claimChunk [1524,922180933,836087491,922180933,922180933,836087491,498091015,498091015,239810689,9924,498091015,498091015,211112875] (by decide +kernel)
private def c12_112 : Claim 12 [0,0,2,4,7,1] := claimChunk [708,708,708,708,1524,922185307,836091865,922185307,922185307,836091865,491639365,319452481,319452481,491718097,491718097,233437771,9924,663826249,491718097,950804389,491718097,491718097] (by decide +kernel)
private def c12_113 : Claim 12 [0,0,2,4,7,2] := claimChunk [1524,928125199,842031757,497657989,325471105,325471105,922185307,836091865,922185307,836091865,922106575,836013133,912540637,922106575,2676,912540637,491639365,319452481,319452481,491718097,233437771,956823013,654260311,233437771,491718097,698542687,912540637,233437771,717674563,922106575,491718097] (by decide +kernel)
private def c12_114 : Claim 12 [0,0,2,4,7,3] := claimChunk [928203931,928203931,842110489,497736721,497736721,239456395,9924,497736721,669844873,497736721,210758581,956823013,826525927,912619369,912619369,836091865,826525927,836091865,246187981,826525927,504468307,836091865,504468307,485336431,836091865,504468307,975954889,319452481,223871833,482152159,319452481,912540637,482152159,319531213,9924,836013133,319531213,233359039,829710199,223871833,319452481,829710199,482152159,654260311,319452481,482152159,975954889,332281423,9924,319531213,836013133,319531213] (by decide +kernel)
private def c12_115 : Claim 12 [0,0,2,4,7,4] := claimChunk [11676,928483867,842390425,498016657,325829773,325829773,2676,922106575,922106575,950804389,670203541,928483867,957181681,2868,663826249,950804389,670203541] (by decide +kernel)
private def c12_116 : Claim 12 [0,0,2,4,7,5] := claimChunk [2460,11676,928208305,842114863,498016657,239460769,2460,325829773,239460769,2676,921831013,921831013,950528827,670203541,669927979,2460,957181681,698625793,2868,663826249,692248501,2460,669927979] (by decide +kernel)
private def c12_117 : Claim 12 [0,0,2,4,7,6,0] := claimChunk [11676,11676,11676] (by decide +kernel)
private def c12_118 : Claim 12 [0,0,2,4,7,6,1] := claimChunk [928208305,928208305,842114863] (by decide +kernel)
private def c12_119 : Claim 12 [0,0,2,4,7,6,2] := claimChunk [842390425,842390425,928129573,842390425,507302659,928129573] (by decide +kernel)
private def c12_120 : Claim 12 [0,0,2,4,7,6,3] := claimChunk [325829773,497741095,497741095,325829773,507302659,239460769] (by decide +kernel)
private def c12_121 : Claim 12 [0,0,2,4,7,6,4] := claimChunk [239736331,851951989,497741095,325829773,335391337,497741095,669849247,325829773,239460769,928129573] (by decide +kernel)
private def c12_122 : Claim 12 [0,0,2,4,7,6,5] := claimChunk [921831013,921831013,950528827] (by decide +kernel)
private def c12_123 : Claim 12 [0,0,2,4,7,6,6] := claimChunk [669849247,928129573,956827387] (by decide +kernel)
private def c12_124 : Claim 12 [0,0,2,4,7,6,7] := claimChunk [950528827,950528827,950528827,992252413,669849247,956827387] (by decide +kernel)
private def c12_125 : Claim 12 [0,0,2,4,7,6,8] := claimChunk [937769869,679489543,736885171] (by decide +kernel)
private def c12_126 : Claim 12 [0,0,2,4,7,6,9] := claimChunk [922106575,669927979,669927979,950804389,736885171,698625793] (by decide +kernel)
private def c12_127 : Claim 12 [0,0,2,4,7,6,10] := claimChunk [950450095,922106575,950450095,922106575,669927979,992252413,950804389,669927979,679489543,698625793] (by decide +kernel)
private def c12_128 : Claim 12 [0,0,2,4,7,6,11] := claimChunk [928483867,928483867,957181681] (by decide +kernel)
private def c12_129 : Claim 12 [0,0,2,4,7,6,12] := claimChunk [692169769,922106575,670203541,692248501,692248501,938045431,733696525,692248501,950804389,957181681] (by decide +kernel)
private def c12_130 : Claim 12 [0,0,2,4,7,6,13] := claimChunk [698547061,670203541,956827387,698625793,938045431,698625793,928483867,698625793,995441059,957181681] (by decide +kernel)
private def c12_131 : Claim 12 [0,0,2,4,7,6] := split 14 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_117⟩,c12_118⟩,c12_119⟩,c12_120⟩,c12_121⟩,c12_122⟩,c12_123⟩,c12_124⟩,c12_125⟩,c12_126⟩,c12_127⟩,c12_128⟩,c12_129⟩,c12_130⟩
private def c12_132 : Claim 12 [0,0,2,4,7,7] := claimChunk [11676,11676,11676,928562599,842469157,507656953,842469157,507656953,679765105,498095389,325908505,852030721,498095389,670203541,335470069,9924,325908505,842390425,938045431,938045431,737160733,922185307,676655191,950883121,734050819,995441059,928483867,928483867,957181681,922185307,992252413,670203541,950883121,734050819,950883121,734050819,928483867,938045431,957181681,950804389,663904981,950804389,9924,698901355,938124163,670282273,957181681,995441059,957181681,9924] (by decide +kernel)
private def c12_133 : Claim 12 [0,0,2,4,7,8] := claimChunk [11676,11676,11676,11676,842469157,2964,842469157,842469157,937691137,249376627,852030721,928129573,239815063,325908505,9924,842036131,325554211,2964,937691137,995086765,938045431,2964,921831013,733696525,922185307,733696525,921831013,928129573,928483867,950528827,928129573,950528827,928483867,1081542621745356893939,928483867,995441059,956827387,669927979,956827387,9924,950804389,934935517,669927979,950804389,9924] (by decide +kernel)
private def c12_134 : Claim 12 [0,0,2,4,7] := split 9 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_111⟩,c12_112⟩,c12_113⟩,c12_114⟩,c12_115⟩,c12_116⟩,c12_131⟩,c12_132⟩,c12_133⟩
private def c12_135 : Claim 12 [0,0,2,4] := split 8 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_73⟩,c12_74⟩,c12_89⟩,c12_90⟩,c12_91⟩,c12_102⟩,c12_110⟩,c12_134⟩
private def c12_136 : Claim 12 [0,0,2] := split 5 (by decide +kernel) ⟨⟨⟨⟨⟨trivial,c12_38⟩,c12_39⟩,c12_58⟩,c12_72⟩,c12_135⟩
private def c12_137 : Claim 12 [0,0] := split 3 (by decide +kernel) ⟨⟨⟨trivial,c12_17⟩,c12_37⟩,c12_136⟩
private def c12_138 : Claim 12 [0] := split 1 (by decide +kernel) ⟨trivial,c12_137⟩
private def c12_139 : Claim 12 [1,0,0,0] := claimChunk [21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21] (by decide +kernel)
private def c12_140 : Claim 12 [1,0,0,1,0] := claimChunk [21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21] (by decide +kernel)
private def c12_141 : Claim 12 [1,0,0,1,1] := claimChunk [21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21] (by decide +kernel)
private def c12_142 : Claim 12 [1,0,0,1,2] := claimChunk [21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21] (by decide +kernel)
private def c12_143 : Claim 12 [1,0,0,1,3,0] := claimChunk [21,21,21,21,21] (by decide +kernel)
private def c12_144 : Claim 12 [1,0,0,1,3,1] := claimChunk [21,21,21,21,21,21,21,21] (by decide +kernel)
private def c12_145 : Claim 12 [1,0,0,1,3,2] := claimChunk [21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21] (by decide +kernel)
private def c12_146 : Claim 12 [1,0,0,1,3,3] := claimChunk [21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21] (by decide +kernel)
private def c12_147 : Claim 12 [1,0,0,1,3,4,0] := claimChunk [21,21,21,21] (by decide +kernel)
private def c12_148 : Claim 12 [1,0,0,1,3,4,1] := claimChunk [21,21,21,21,21,21] (by decide +kernel)
private def c12_149 : Claim 12 [1,0,0,1,3,4,2] := claimChunk [21,21,21,21,21,21,21,21,21,21,21,21] (by decide +kernel)
private def c12_150 : Claim 12 [1,0,0,1,3,4,3] := claimChunk [21,21,21,21] (by decide +kernel)
private def c12_151 : Claim 12 [1,0,0,1,3,4,4] := claimChunk [21,21,21,21,21] (by decide +kernel)
private def c12_152 : Claim 12 [1,0,0,1,3,4,5] := claimChunk [21,21,21,21,21,21,21,21,21,21,21,21,21,21,21] (by decide +kernel)
private def c12_153 : Claim 12 [1,0,0,1,3,4,6] := claimChunk [21,21,21,21,21,21,21,21,21,21] (by decide +kernel)
private def c12_154 : Claim 12 [1,0,0,1,3,4,7] := claimChunk [21,21,21,21,21,21,21,21,21] (by decide +kernel)
private def c12_155 : Claim 12 [1,0,0,1,3,4] := split 8 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_147⟩,c12_148⟩,c12_149⟩,c12_150⟩,c12_151⟩,c12_152⟩,c12_153⟩,c12_154⟩
private def c12_156 : Claim 12 [1,0,0,1,3] := split 5 (by decide +kernel) ⟨⟨⟨⟨⟨trivial,c12_143⟩,c12_144⟩,c12_145⟩,c12_146⟩,c12_155⟩
private def c12_157 : Claim 12 [1,0,0,1] := split 4 (by decide +kernel) ⟨⟨⟨⟨trivial,c12_140⟩,c12_141⟩,c12_142⟩,c12_156⟩
private def c12_158 : Claim 12 [1,0,0] := split 2 (by decide +kernel) ⟨⟨trivial,c12_139⟩,c12_157⟩
private def c12_159 : Claim 12 [1,0] := split 1 (by decide +kernel) ⟨trivial,c12_158⟩
private def c12_160 : Claim 12 [1,1,0,0,0] := claimChunk [938748835,508281625,250001299,1344,922805605,836712163,922805605,836712163,1344,913239667,913239667,827146225,913239667,913239667,227680777,485961103,485961103,2496,227680777,485961103,428565475] (by decide +kernel)
private def c12_161 : Claim 12 [1,1,0,0,1] := claimChunk [336,336,336,336,336,938158345,507691135,249410809,1488,934969699,504502489,676689373,504502489,1488,938158345,507691135,852064903,249410809,1488,934969699,504502489,934969699,676689373,504502489,852064903,852064903,364202065,9744,852064903,880762717,364202065] (by decide +kernel)
private def c12_162 : Claim 12 [1,1,0,0,2,0] := claimChunk [336,336,336,336,336] (by decide +kernel)
private def c12_163 : Claim 12 [1,1,0,0,2,1] := claimChunk [937804051,507336841,249056515,1488,937804051,507336841,335149957,249056515] (by decide +kernel)
private def c12_164 : Claim 12 [1,1,0,0,2,2] := claimChunk [1488,934615405,504148195,676335079,504148195,1488,937804051,507336841,851710609,249056515,1488,937804051,507336841,851710609,335149957,249056515,2256,934615405,676335079,733730707,937804051,937804051,736919353,2640,934615405,992011033,937804051] (by decide +kernel)
private def c12_165 : Claim 12 [1,1,0,0,2,3] := claimChunk [624,1488,1488,912412981,912412981,826319539,912412981,912412981,921978919,835885477,921978919,835885477,921978919,835885477,912412981,921978919,2640,912412981,491511709,319324825,919853155,654132655,910287217,654132655,919853155,919853155,7440] (by decide +kernel)
private def c12_166 : Claim 12 [1,1,0,0,2,4,0] := claimChunk [624,624,624,624] (by decide +kernel)
private def c12_167 : Claim 12 [1,1,0,0,2,4,1] := claimChunk [1488,912412981,912412981,826319539,912412981,912412981] (by decide +kernel)
private def c12_168 : Claim 12 [1,1,0,0,2,4,2] := claimChunk [481827673,654014557,654014557,223665445,481945771,481945771,9840,309640789,223665445,826201441,223665445,481945771] (by decide +kernel)
private def c12_169 : Claim 12 [1,1,0,0,2,4,3] := claimChunk [921978919,835885477,921978919,835885477] (by decide +kernel)
private def c12_170 : Claim 12 [1,1,0,0,2,4,4] := claimChunk [919853155,833759713,919853155,2640,910287217] (by decide +kernel)
private def c12_171 : Claim 12 [1,1,0,0,2,4,5] := claimChunk [919853155,919853155,833759713,491511709,233231383,910287217,319206727,233231383,491511709,910287217,835767379,233231383,919853155,835767379,491511709] (by decide +kernel)
private def c12_172 : Claim 12 [1,1,0,0,2,4,6] := claimChunk [663580495,491511709,491511709,654014557,835767379,233231383,654132655,9840,921860821,663698593] (by decide +kernel)
private def c12_173 : Claim 12 [1,1,0,0,2,4,7] := claimChunk [491393611,2832,491511709,651888793,491511709,489385945,661572829,9840,654132655] (by decide +kernel)
private def c12_174 : Claim 12 [1,1,0,0,2,4] := split 8 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_166⟩,c12_167⟩,c12_168⟩,c12_169⟩,c12_170⟩,c12_171⟩,c12_172⟩,c12_173⟩
private def c12_175 : Claim 12 [1,1,0,0,2] := split 5 (by decide +kernel) ⟨⟨⟨⟨⟨trivial,c12_162⟩,c12_163⟩,c12_164⟩,c12_165⟩,c12_174⟩
private def c12_176 : Claim 12 [1,1,0,0] := split 3 (by decide +kernel) ⟨⟨⟨trivial,c12_160⟩,c12_161⟩,c12_175⟩
private def c12_177 : Claim 12 [1,1,0] := split 1 (by decide +kernel) ⟨trivial,c12_176⟩
private def c12_178 : Claim 12 [1,1,1,0] := claimChunk [93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93] (by decide +kernel)
private def c12_179 : Claim 12 [1,1,1,1,0] := claimChunk [938744461,508277251,249996925,1344,922801231,836707789,922801231,836707789,1344,913235293,913235293,827141851,913235293,913235293,227676403,485956729,485956729,2496,227676403,485956729,428561101] (by decide +kernel)
private def c12_180 : Claim 12 [1,1,1,1,1] := claimChunk [381,381,381,381,381,938153971,507686761,249406435,1533,934965325,504498115,676684999,504498115,1533,938153971,507686761,852060529,249406435,1533,934965325,504498115,934965325,676684999,504498115,852060529,852060529,364197691,9789,852060529,880758343,364197691] (by decide +kernel)
private def c12_181 : Claim 12 [1,1,1,1,2] := claimChunk [381,381,381,381,381,938390167,507922957,249642631,1533,935201521,504734311,676921195,504734311,1533,922446937,836353495,922446937,836353495,1293,916069645,916069645,485602435,657789319,657789319,2301,826787557,826787557,826787557,313415551,829976203,829976203,2685,310226905,826787557,313415551] (by decide +kernel)
private def c12_182 : Claim 12 [1,1,1,1,3,0] := claimChunk [381,381,381,381,381] (by decide +kernel)
private def c12_183 : Claim 12 [1,1,1,1,3,1] := claimChunk [938153971,507686761,249406435,1533,934965325,504498115,676684999,504498115] (by decide +kernel)
private def c12_184 : Claim 12 [1,1,1,1,3,2] := claimChunk [1533,938153971,507686761,335499877,249406435,1533,938153971,507686761,852060529,249406435,1533,934965325,504498115,934965325,676684999,504498115,2301,852060529,335499877,364197691,852060529,852060529,364197691,2685,852060529,880758343,364197691] (by decide +kernel)
private def c12_185 : Claim 12 [1,1,1,1,3,3] := claimChunk [11661,1533,1533,922446937,836353495,922446937,922446937,836353495,922446937,836353495,922446937,836353495,912880999,912880999,836353495,836353495,2685,836353495,482413789,654600673,835290613,319792843,835290613,319792843,825724675,835290613,7485] (by decide +kernel)
private def c12_186 : Claim 12 [1,1,1,1,3,4,0] := claimChunk [2445,11661,11661,11661] (by decide +kernel)
private def c12_187 : Claim 12 [1,1,1,1,3,4,1] := claimChunk [1533,922446937,836353495,922446937,922446937,836353495] (by decide +kernel)
private def c12_188 : Claim 12 [1,1,1,1,3,4,2] := claimChunk [491743531,319556647,319556647,491979727,491979727,233699401,2445,663930415,491979727,950908555,491979727,491979727] (by decide +kernel)
private def c12_189 : Claim 12 [1,1,1,1,3,4,3] := claimChunk [922446937,836353495,922446937,836353495] (by decide +kernel)
private def c12_190 : Claim 12 [1,1,1,1,3,4,4] := claimChunk [911818117,911818117,835290613,2685,835290613] (by decide +kernel)
private def c12_191 : Claim 12 [1,1,1,1,3,4,5] := claimChunk [825724675,911818117,911818117,491979727,233699401,835290613,654364477,233699401,491979727,835290613,912644803,233699401,835290613,922210741,491979727] (by decide +kernel)
private def c12_192 : Claim 12 [1,1,1,1,3,4,6] := claimChunk [319556647,224133463,482413789,319556647,912644803,482413789,319792843,2445,836117299,319792843] (by decide +kernel)
private def c12_193 : Claim 12 [1,1,1,1,3,4,7] := claimChunk [233463205,2877,224133463,318493765,482413789,223070581,318729961,2445,319792843] (by decide +kernel)
private def c12_194 : Claim 12 [1,1,1,1,3,4] := split 8 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_186⟩,c12_187⟩,c12_188⟩,c12_189⟩,c12_190⟩,c12_191⟩,c12_192⟩,c12_193⟩
private def c12_195 : Claim 12 [1,1,1,1,3] := split 5 (by decide +kernel) ⟨⟨⟨⟨⟨trivial,c12_182⟩,c12_183⟩,c12_184⟩,c12_185⟩,c12_194⟩
private def c12_196 : Claim 12 [1,1,1,1] := split 4 (by decide +kernel) ⟨⟨⟨⟨trivial,c12_179⟩,c12_180⟩,c12_181⟩,c12_195⟩
private def c12_197 : Claim 12 [1,1,1] := split 2 (by decide +kernel) ⟨⟨trivial,c12_178⟩,c12_196⟩
private def c12_198 : Claim 12 [1,1,2,0] := claimChunk [93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93] (by decide +kernel)
private def c12_199 : Claim 12 [1,1,2,1] := claimChunk [938748835,508281625,250001299,1344,922805605,836712163,922805605,836712163,1344,913239667,913239667,827146225,913239667,913239667,227680777,485961103,485961103,2496,227680777,485961103,428565475,381,381,381,381,381,938158345,507691135,249410809,1533,934969699,504502489,676689373,504502489,1533,938158345,507691135,852064903,249410809,1533,934969699,504502489,934969699,676689373,504502489,852064903,852064903,364202065,9729,852064903,880762717,364202065] (by decide +kernel)
private def c12_200 : Claim 12 [1,1,2,2,0] := claimChunk [381,381,381,381,381,938630737,508163527,249883201,1533,922687507,836594065,922687507,836594065,1533,929064799,842971357,498597589,326410705,1533,922687507,836594065,922687507,922687507,836594065,498597589,498597589,240317263,9789,498597589,498597589,211619449] (by decide +kernel)
private def c12_201 : Claim 12 [1,1,2,2,1,0] := claimChunk [321,321,321,321,321] (by decide +kernel)
private def c12_202 : Claim 12 [1,1,2,2,1,1] := claimChunk [937804051,507336841,249056515,1533,937804051,507336841,335149957,249056515] (by decide +kernel)
private def c12_203 : Claim 12 [1,1,2,2,1,2] := claimChunk [1533,934615405,504148195,676335079,504148195,1533,937804051,507336841,851710609,249056515,1533,937804051,507336841,851710609,335149957,249056515,2301,934615405,676335079,733730707,937804051,937804051,736919353,2625,934615405,992011033,937804051] (by decide +kernel)
private def c12_204 : Claim 12 [1,1,2,2,1,3] := claimChunk [573,573,573,573,573] (by decide +kernel)
private def c12_205 : Claim 12 [1,1,2,2,1,4] := claimChunk [1533,921978919,835885477,921978919,835885477,1533,1533,921978919,835885477,921978919,921978919,835885477,921978919,835885477,2301,921978919,921978919,950676733,491511709,319324825,919853155,919853155,948550969,948550969,663698593,948550969,7485] (by decide +kernel)
private def c12_206 : Claim 12 [1,1,2,2,1,5] := claimChunk [669,1533,1533,912412981,912412981,826319539,912412981,912412981,921978919,835885477,921978919,835885477,921978919,835885477,912412981,921978919,2625,912412981,491511709,319324825,919853155,654132655,910287217,654132655,919853155,919853155,7485] (by decide +kernel)
private def c12_207 : Claim 12 [1,1,2,2,1,6,0] := claimChunk [669,669,669,669] (by decide +kernel)
private def c12_208 : Claim 12 [1,1,2,2,1,6,1] := claimChunk [1533,912412981,912412981,826319539,912412981,912412981] (by decide +kernel)
private def c12_209 : Claim 12 [1,1,2,2,1,6,2] := claimChunk [481827673,654014557,654014557,223665445,481945771,481945771,9885,309640789,223665445,826201441,223665445,481945771] (by decide +kernel)
private def c12_210 : Claim 12 [1,1,2,2,1,6,3] := claimChunk [921978919,835885477,921978919,835885477] (by decide +kernel)
private def c12_211 : Claim 12 [1,1,2,2,1,6,4] := claimChunk [919853155,833759713,919853155,2625,910287217] (by decide +kernel)
private def c12_212 : Claim 12 [1,1,2,2,1,6,5] := claimChunk [919853155,919853155,833759713,491511709,233231383,910287217,319206727,233231383,491511709,910287217,835767379,233231383,919853155,835767379,491511709] (by decide +kernel)
private def c12_213 : Claim 12 [1,1,2,2,1,6,6] := claimChunk [663580495,491511709,491511709,654014557,835767379,233231383,654132655,9885,921860821,663698593] (by decide +kernel)
private def c12_214 : Claim 12 [1,1,2,2,1,6,7] := claimChunk [491393611,2877,491511709,651888793,491511709,489385945,661572829,9885,654132655] (by decide +kernel)
private def c12_215 : Claim 12 [1,1,2,2,1,6] := split 8 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_207⟩,c12_208⟩,c12_209⟩,c12_210⟩,c12_211⟩,c12_212⟩,c12_213⟩,c12_214⟩
private def c12_216 : Claim 12 [1,1,2,2,1] := split 7 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨trivial,c12_201⟩,c12_202⟩,c12_203⟩,c12_204⟩,c12_205⟩,c12_206⟩,c12_215⟩
private def c12_217 : Claim 12 [1,1,2,2] := split 2 (by decide +kernel) ⟨⟨trivial,c12_200⟩,c12_216⟩
private def c12_218 : Claim 12 [1,1,2] := split 3 (by decide +kernel) ⟨⟨⟨trivial,c12_198⟩,c12_199⟩,c12_217⟩
private def c12_219 : Claim 12 [1,1,3,0] := claimChunk [93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93] (by decide +kernel)
private def c12_220 : Claim 12 [1,1,3,1] := claimChunk [938744461,508277251,249996925,1344,922801231,836707789,922801231,836707789,1344,913235293,913235293,827141851,913235293,913235293,227676403,485956729,485956729,2496,227676403,485956729,428561101,381,381,381,381,381,938153971,507686761,249406435,1533,934965325,504498115,676684999,504498115,1533,938153971,507686761,852060529,249406435,1533,934965325,504498115,934965325,676684999,504498115,852060529,852060529,364197691,9789,852060529,880758343,364197691] (by decide +kernel)
private def c12_221 : Claim 12 [1,1,3,2,0] := claimChunk [381,381,381,381,381,938744461,508277251,249996925,1533,922801231,836707789,922801231,836707789,1533,916423939,916423939,485956729,658143613,1533,913235293,913235293,827141851,913235293,913235293,227676403,485956729,485956729,9789,227676403,485956729,428561101] (by decide +kernel)
private def c12_222 : Claim 12 [1,1,3,2,1] := claimChunk [381,381,381,381,381,938390167,507922957,249642631,1533,935201521,504734311,676921195,504734311,1533,922446937,836353495,922446937,836353495,11037,916069645,916069645,485602435,657789319,657789319,2301,826787557,826787557,826787557,313415551,829976203,829976203,2685,310226905,826787557,313415551] (by decide +kernel)
private def c12_223 : Claim 12 [1,1,3,2,2,0] := claimChunk [381,381,381,381,381] (by decide +kernel)
private def c12_224 : Claim 12 [1,1,3,2,2,1] := claimChunk [938153971,507686761,249406435,1533,934965325,504498115,676684999,504498115] (by decide +kernel)
private def c12_225 : Claim 12 [1,1,3,2,2,2] := claimChunk [1533,938153971,507686761,335499877,249406435,1533,938153971,507686761,852060529,249406435,1533,934965325,504498115,934965325,676684999,504498115,2301,852060529,335499877,364197691,852060529,852060529,364197691,2685,852060529,880758343,364197691] (by decide +kernel)
private def c12_226 : Claim 12 [1,1,3,2,2,3] := claimChunk [573,573,573,573,573] (by decide +kernel)
private def c12_227 : Claim 12 [1,1,3,2,2,4] := claimChunk [1533,922446937,836353495,922446937,836353495,1533,1533,912880999,912880999,826787557,912880999,912880999,912880999,912880999,2301,826787557,826787557,826787557,482413789,654600673,825724675,825724675,825724675,825724675,310226905,797026861,7485] (by decide +kernel)
private def c12_228 : Claim 12 [1,1,3,2,2,5] := claimChunk [669,1533,1533,922446937,836353495,922446937,922446937,836353495,922446937,836353495,922446937,836353495,912880999,912880999,836353495,836353495,2685,836353495,482413789,654600673,835290613,319792843,835290613,319792843,825724675,835290613,7485] (by decide +kernel)
private def c12_229 : Claim 12 [1,1,3,2,2,6,0] := claimChunk [669,669,669,669] (by decide +kernel)
private def c12_230 : Claim 12 [1,1,3,2,2,6,1] := claimChunk [1533,922446937,836353495,922446937,922446937,836353495] (by decide +kernel)
private def c12_231 : Claim 12 [1,1,3,2,2,6,2] := claimChunk [491743531,319556647,319556647,491979727,491979727,233699401,9885,663930415,491979727,950908555,491979727,491979727] (by decide +kernel)
private def c12_232 : Claim 12 [1,1,3,2,2,6,3] := claimChunk [922446937,836353495,922446937,836353495] (by decide +kernel)
private def c12_233 : Claim 12 [1,1,3,2,2,6,4] := claimChunk [911818117,911818117,835290613,2685,835290613] (by decide +kernel)
private def c12_234 : Claim 12 [1,1,3,2,2,6,5] := claimChunk [825724675,911818117,911818117,491979727,233699401,835290613,654364477,233699401,491979727,835290613,912644803,233699401,835290613,922210741,491979727] (by decide +kernel)
private def c12_235 : Claim 12 [1,1,3,2,2,6,6] := claimChunk [319556647,224133463,482413789,319556647,912644803,482413789,319792843,9885,836117299,319792843] (by decide +kernel)
private def c12_236 : Claim 12 [1,1,3,2,2,6,7] := claimChunk [233463205,2877,224133463,318493765,482413789,223070581,318729961,9885,319792843] (by decide +kernel)
private def c12_237 : Claim 12 [1,1,3,2,2,6] := split 8 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_229⟩,c12_230⟩,c12_231⟩,c12_232⟩,c12_233⟩,c12_234⟩,c12_235⟩,c12_236⟩
private def c12_238 : Claim 12 [1,1,3,2,2] := split 7 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨trivial,c12_223⟩,c12_224⟩,c12_225⟩,c12_226⟩,c12_227⟩,c12_228⟩,c12_237⟩
private def c12_239 : Claim 12 [1,1,3,2] := split 3 (by decide +kernel) ⟨⟨⟨trivial,c12_221⟩,c12_222⟩,c12_238⟩
private def c12_240 : Claim 12 [1,1,3,3,0] := claimChunk [12129,2913,12129,12129,12129] (by decide +kernel)
private def c12_241 : Claim 12 [1,1,3,3,1] := claimChunk [381,381,381,381,381] (by decide +kernel)
private def c12_242 : Claim 12 [1,1,3,3,2] := claimChunk [381,381,381,381,381,938630737,508163527,249883201,1533,922687507,836594065,922687507,836594065,1533,938630737,508163527,335976643,249883201,1533,929064799,842971357,498597589,326410705,10977,922687507,836594065,922687507,922687507,836594065,2301,498597589,240317263,240317263,498597589,498597589,240317263,2685,498597589,498597589,211619449] (by decide +kernel)
private def c12_243 : Claim 12 [1,1,3,3,3] := claimChunk [938630737,508163527,249883201,1533,922687507,836594065,922687507,836594065,1533,929064799,842971357,498597589,326410705,1533,922687507,836594065,922687507,922687507,836594065,498597589,498597589,240317263,9885,498597589,498597589,211619449] (by decide +kernel)
private def c12_244 : Claim 12 [1,1,3,3,4] := claimChunk [937961515,507494305,249213979,1533,937961515,507494305,335307421,249213979,1533,922726873,836633431,922726873,836633431,669,1101,10977,922726873,836633431,922726873,922726873,836633431,669,669,669,669,1533,922726873,836633431,922726873,922726873,836633431,491551075,319364191,319364191,492259663,492259663,233979337,9885,663737959,492259663,950716099,492259663,492259663] (by decide +kernel)
private def c12_245 : Claim 12 [1,1,3,3,5,0] := claimChunk [1533,922018285,835924843,922018285,835924843] (by decide +kernel)
private def c12_246 : Claim 12 [1,1,3,3,5,1] := claimChunk [11085,928395577,842302135,497928367,325741483,325741483,2301,922018285,922018285,950716099,670115251,928395577,957093391,2685,663737959,950716099,670115251] (by decide +kernel)
private def c12_247 : Claim 12 [1,1,3,3,5,2] := claimChunk [1533,922726873,836633431,922726873,836633431] (by decide +kernel)
private def c12_248 : Claim 12 [1,1,3,3,5,3] := claimChunk [1533,10977,922018285,835924843,922018285,922018285,835924843] (by decide +kernel)
private def c12_249 : Claim 12 [1,1,3,3,5,4] := claimChunk [922726873,836633431,922726873,836633431,1533,913121569,913121569,827028127,913121569,913121569,922018285,835924843,2301,922018285,922018285,950716099,491551075,319364191,319364191,482654359,482654359,482654359,663737959,922018285,950716099,444429973,186149647,186149647,444429973,186149647,444429973] (by decide +kernel)
private def c12_250 : Claim 12 [1,1,3,3,5,5] := claimChunk [922726873,836633431,2301,922726873,922726873,951424687,1869,1869,1869,1869,11085,492220297,233939971,463561849,205281523,205281523,654841243,654841243,664407181,463561849,463561849,549655291,463561849,549655291,549655291] (by decide +kernel)
private def c12_251 : Claim 12 [1,1,3,3,5,6] := claimChunk [492259663,320072779,922018285,922018285,950716099,950716099,664446547,950716099,7581,11085,492220297,233939971,463561849,205281523,205281523,654841243,654841243,664407181,463561849,463561849,549655291,463561849,549655291,549655291,11085,463561849,205281523,205281523,233939971,7581,491511709,444429973,530523415,444429973,530523415,530523415,492220297] (by decide +kernel)
private def c12_252 : Claim 12 [1,1,3,3,5] := split 7 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨trivial,c12_245⟩,c12_246⟩,c12_247⟩,c12_248⟩,c12_249⟩,c12_250⟩,c12_251⟩
private def c12_253 : Claim 12 [1,1,3,3] := split 6 (by decide +kernel) ⟨⟨⟨⟨⟨⟨trivial,c12_240⟩,c12_241⟩,c12_242⟩,c12_243⟩,c12_244⟩,c12_252⟩
private def c12_254 : Claim 12 [1,1,3,4,0] := claimChunk [609,609,609,12129,2913,12129,12129,12129,12129,2913,12129,12129,12129,12129,2913,12129,12129,12129,12129,12129,12129,12129,12129,12129,12129,12129] (by decide +kernel)
private def c12_255 : Claim 12 [1,1,3,4,1] := claimChunk [381,381,381,381,381,938630737,508163527,249883201,1533,922687507,836594065,922687507,836594065,1533,938630737,508163527,335976643,249883201,1533,929064799,842971357,498597589,326410705,1533,922687507,836594065,922687507,922687507,836594065,2301,498597589,240317263,240317263,498597589,498597589,240317263,2685,498597589,498597589,211619449] (by decide +kernel)
private def c12_256 : Claim 12 [1,1,3,4,2,0] := claimChunk [1533,935437717,504970507,677157391,504970507,1533,916305841,916305841,485838631,658025515,1533,913117195,913117195,827023753,913117195,913117195,2301,485838631,485838631,485838631,227558305,485838631,485838631,2685,227558305,485838631,428443003] (by decide +kernel)
private def c12_257 : Claim 12 [1,1,3,4,2,1] := claimChunk [609,1533,1533,935442091,504974881,935442091,677161765,504974881,935442091,504974881,677161765,504974881,917373097,917373097,506037763,506037763,2685,506037763,486905887,659092771,506037763,486905887,506037763,246694555,486905887,506037763,7485] (by decide +kernel)
private def c12_258 : Claim 12 [1,1,3,4,2,2,0] := claimChunk [609,609,609,609] (by decide +kernel)
private def c12_259 : Claim 12 [1,1,3,4,2,2,1] := claimChunk [1533,938626363,508159153,852532921,335972269,249878827] (by decide +kernel)
private def c12_260 : Claim 12 [1,1,3,4,2,2,2] := claimChunk [935442091,504974881,2301,935442091,677161765,734557393] (by decide +kernel)
private def c12_261 : Claim 12 [1,1,3,4,2,2,3] := claimChunk [849348649,332787997,246694555,938626363,680346037,737741665,935442091,935442091,734557393,9825,935442091,938626363,992837719,734557393,996021991] (by decide +kernel)
private def c12_262 : Claim 12 [1,1,3,4,2,2,4] := claimChunk [940752127,510284917,338098033,252004591] (by decide +kernel)
private def c12_263 : Claim 12 [1,1,3,4,2,2,5] := claimChunk [935442091,504974881,916310215,677161765,2685,658029889] (by decide +kernel)
private def c12_264 : Claim 12 [1,1,3,4,2,2,6] := claimChunk [849348649,332787997,246694555,510284917,916310215,510284917,916310215,242438653,935442091,252004591,916310215,677161765,252004591,677161765,938626363] (by decide +kernel)
private def c12_265 : Claim 12 [1,1,3,4,2,2,7] := claimChunk [936504973,506037763,678224647,506037763] (by decide +kernel)
private def c12_266 : Claim 12 [1,1,3,4,2,2,8] := claimChunk [506037763,506037763,659092771,506037763,659092771,929060425,659092771,659092771,677161765,506037763,504974881,670780099,506037763,677161765,508159153] (by decide +kernel)
private def c12_267 : Claim 12 [1,1,3,4,2,2,9] := claimChunk [333850879,247757437,917373097,247757437,917373097,931186189,682471801,659092771,510284917,659092771,672905863,506037763,9825,506037763,510284917] (by decide +kernel)
private def c12_268 : Claim 12 [1,1,3,4,2,2,10] := claimChunk [247757437,2877,247757437,247757437,929060425,659092771,510284917,510284917,486905887,658029889,506037763,9825,486905887] (by decide +kernel)
private def c12_269 : Claim 12 [1,1,3,4,2,2] := split 11 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_258⟩,c12_259⟩,c12_260⟩,c12_261⟩,c12_262⟩,c12_263⟩,c12_264⟩,c12_265⟩,c12_266⟩,c12_267⟩,c12_268⟩
private def c12_270 : Claim 12 [1,1,3,4,2] := split 3 (by decide +kernel) ⟨⟨⟨trivial,c12_256⟩,c12_257⟩,c12_269⟩
private def c12_271 : Claim 12 [1,1,3,4,3] := claimChunk [938670103,508202893,249922567,1533,922726873,836633431,922726873,836633431,1533,929104165,843010723,498636955,326450071,1533,922726873,836633431,922726873,922726873,836633431,498636955,498636955,240356629,9885,498636955,498636955,211658815] (by decide +kernel)
private def c12_272 : Claim 12 [1,1,3,4,4] := claimChunk [937961515,507494305,249213979,1533,937961515,507494305,335307421,249213979,669,1533,1533,922726873,836633431,922726873,922726873,836633431,669,669,669,669,1533,922726873,836633431,922726873,922726873,836633431,491551075,319364191,319364191,492259663,492259663,233979337,9885,663737959,492259663,950716099,492259663,492259663] (by decide +kernel)
private def c12_273 : Claim 12 [1,1,3,4,5,0] := claimChunk [1533,922018285,835924843,922018285,835924843] (by decide +kernel)
private def c12_274 : Claim 12 [1,1,3,4,5,1] := claimChunk [1533,928395577,842302135,497928367,325741483] (by decide +kernel)
private def c12_275 : Claim 12 [1,1,3,4,5,2] := claimChunk [1533,928395577,842302135,497928367,325741483,325741483,2301,922018285,922018285,950716099,670115251,928395577,957093391,2685,663737959,950716099,670115251] (by decide +kernel)
private def c12_276 : Claim 12 [1,1,3,4,5,3] := claimChunk [1533,922726873,836633431,922726873,836633431] (by decide +kernel)
private def c12_277 : Claim 12 [1,1,3,4,5,4] := claimChunk [1533,1533,1533,922018285,835924843,922018285,922018285,835924843] (by decide +kernel)
private def c12_278 : Claim 12 [1,1,3,4,5,5] := claimChunk [922726873,836633431,922726873,836633431,1533,937917775,507450565,851824333,335263681,249170239,922018285,835924843,2301,922018285,922018285,950716099,491551075,319364191,319364191,937917775,679637449,737033077,663737959,922018285,950716099,444429973,186149647,186149647,444429973,186149647,444429973] (by decide +kernel)
private def c12_279 : Claim 12 [1,1,3,4,5,6] := claimChunk [1533,935442091,504974881,677161765,504974881] (by decide +kernel)
private def c12_280 : Claim 12 [1,1,3,4,5,7] := claimChunk [1533,922726873,836633431,922726873,922726873,836633431,937917775,507450565,335263681,249170239,916310215,916310215,504974881,504974881,2685,504974881,830216773,916310215,916310215,937917775,246694555,463561849,205281523,205281523,504974881,463561849,463561849,205281523,463561849,463561849,463561849] (by decide +kernel)
private def c12_281 : Claim 12 [1,1,3,4,5,8] := claimChunk [922726873,836633431,2301,922726873,922726873,951424687,929060425,842966983,508159153,249878827,2685,249878827,935442091,504974881,677161765,504974881,849348649,929060425,246694555,463561849,205281523,205281523,680346037,508159153,677161765,463561849,463561849,549655291,463561849,549655291,549655291] (by decide +kernel)
private def c12_282 : Claim 12 [1,1,3,4,5,9] := claimChunk [492259663,320072779,922018285,922018285,950716099,950716099,664446547,950716099,7581,498593215,326406331,508159153,240312889,508159153,507450565,240312889,249878827,7581,504974881,504974881,658029889,463561849,205281523,205281523,658029889,658029889,679637449,463561849,463561849,549655291,463561849,549655291,549655291,332787997,463561849,205281523,205281523,246694555,7581,680346037,444429973,530523415,444429973,530523415,530523415,504974881] (by decide +kernel)
private def c12_283 : Claim 12 [1,1,3,4,5] := split 10 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_273⟩,c12_274⟩,c12_275⟩,c12_276⟩,c12_277⟩,c12_278⟩,c12_279⟩,c12_280⟩,c12_281⟩,c12_282⟩
private def c12_284 : Claim 12 [1,1,3,4,6,0] := claimChunk [1533,916345207,916345207,485877997,658064881] (by decide +kernel)
private def c12_285 : Claim 12 [1,1,3,4,6,1] := claimChunk [717,1533,1533,915640993,915640993,485173783,657360667,657360667] (by decide +kernel)
private def c12_286 : Claim 12 [1,1,3,4,6,2] := claimChunk [1533,934772869,504305659,676492543,504305659] (by decide +kernel)
private def c12_287 : Claim 12 [1,1,3,4,6,3] := claimChunk [1533,913156561,913156561,827063119,913156561,913156561,937957141,507489931,335303047,249209605,934772869,504305659,915640993,676492543,2685,657360667,848679427,332118775,246025333,937957141,915640993,425293723,915640993,425293723,934772869,167013397,915640993,676492543,167013397,676492543,425293723] (by decide +kernel)
private def c12_288 : Claim 12 [1,1,3,4,6,4] := claimChunk [609,913160935,913160935,827067493,913160935,913160935,2685,485882371,485882371,485882371,227602045,485882371,485882371,2877,227602045,485882371,428486743] (by decide +kernel)
private def c12_289 : Claim 12 [1,1,3,4,6,5] := claimChunk [609,609,922722499,836629057,913160935,913160935,827067493,922722499,913160935,9825,913160935,922722499,2685,498632581,240352255,240352255,485882371,485882371,485882371,227602045,498632581,485882371,9825,485882371,498632581,2877,227602045,498632581,485882371,9825,428486743] (by decide +kernel)
private def c12_290 : Claim 12 [1,1,3,4,6,6] := claimChunk [609,609,492255289,320068405,482693725,912452347,654880609,912452347,654880609,922013911,310506841,922013911,664442173,912452347,912452347,7581,498632581,240352255,240352255,498632581,211654441,211654441,7581,485882371,485882371,485882371,224413399,485173783,485173783,492255289,485882371,485173783,224413399,428486743,428486743,497923993,427778155,492255289,482693725,482693725,227602045,7581,498632581,497923993,428486743,428486743] (by decide +kernel)
private def c12_291 : Claim 12 [1,1,3,4,6] := split 7 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨trivial,c12_284⟩,c12_285⟩,c12_286⟩,c12_287⟩,c12_288⟩,c12_289⟩,c12_290⟩
private def c12_292 : Claim 12 [1,1,3,4,7,0] := claimChunk [1533,913156561,913156561,827063119,913156561,913156561,227597671,485877997,485877997,9933,227597671,485877997,428482369] (by decide +kernel)
private def c12_293 : Claim 12 [1,1,3,4,7,1] := claimChunk [717,717,717,717,1533,915601627,915601627,485134417,657321301,657321301,829547551,915640993,915640993,226893457,485173783,485173783,9933,226893457,312947533,485173783,427778155,829508185] (by decide +kernel)
private def c12_294 : Claim 12 [1,1,3,4,7,2] := claimChunk [1533,913156561,913156561,827063119,913156561,913156561,934733503,504266293,676453177,504266293,915640993,915640993,504305659,504305659,2685,504305659,829547551,915640993,915640993,848640061,246025333,425293723,246025333,332079409,504305659,167013397,504305659,485173783,167013397,504305659,848640061] (by decide +kernel)
private def c12_295 : Claim 12 [1,1,3,4,7,3] := claimChunk [482649985,654836869,654836869,224409025,482689351,482689351,9933,310463101,224409025,827023753,224409025,482689351,934733503,676453177,504266293,934733503,676453177,915601627,425293723,676453177,507489931,657321301,425293723,425293723,676453177,167013397,425293723,934772869,915640993,504305659,915640993,504305659,332079409,657360667,9933,676492543,934733503,848679427,415727785,848640061,915640993,157447459,848640061,246025333,915640993,246025333,415727785,679676815,9933,915601627,657360667,676492543] (by decide +kernel)
private def c12_296 : Claim 12 [1,1,3,4,7,4] := claimChunk [609,913160935,913160935,827067493,913160935,913160935,2685,485882371,485882371,485882371,227602045,485882371,485882371,2877,227602045,485882371,428486743] (by decide +kernel)
private def c12_297 : Claim 12 [1,1,3,4,7,5] := claimChunk [609,609,913121569,913121569,826358905,912452347,9825,912452347,827028127,2685,485843005,485843005,485843005,226893457,485173783,9825,485173783,227562679,2877,226893457,485173783,9825,427778155] (by decide +kernel)
private def c12_298 : Claim 12 [1,1,3,4,7,6,0] := claimChunk [609,609,609] (by decide +kernel)
private def c12_299 : Claim 12 [1,1,3,4,7,6,1] := claimChunk [482654359,654841243,654841243] (by decide +kernel)
private def c12_300 : Claim 12 [1,1,3,4,7,6,2] := claimChunk [912452347,482693725,482693725,912452347,320029039,482693725] (by decide +kernel)
private def c12_301 : Claim 12 [1,1,3,4,7,6,3] := claimChunk [912452347,224413399,482693725,912452347,836589691,482693725] (by decide +kernel)
private def c12_302 : Claim 12 [1,1,3,4,7,6,4] := claimChunk [826358905,922013911,310467475,224413399,922013911,827028127,224413399,912452347,827028127,482693725] (by decide +kernel)
private def c12_303 : Claim 12 [1,1,3,4,7,6,5] := claimChunk [482693725,482693725,482693725] (by decide +kernel)
private def c12_304 : Claim 12 [1,1,3,4,7,6,6] := claimChunk [224413399,482693725,482693725] (by decide +kernel)
private def c12_305 : Claim 12 [1,1,3,4,7,6,7] := claimChunk [485843005,428447377,224413399,497923993,224413399,482693725] (by decide +kernel)
private def c12_306 : Claim 12 [1,1,3,4,7,6,8] := claimChunk [498593215,240312889,240312889] (by decide +kernel)
private def c12_307 : Claim 12 [1,1,3,4,7,6,9] := claimChunk [485173783,485173783,224374033,485173783,233935597,224374033] (by decide +kernel)
private def c12_308 : Claim 12 [1,1,3,4,7,6,10] := claimChunk [428486743,428486743,428486743,485173783,224374033,497923993,427778155,224374033,469226179,224374033] (by decide +kernel)
private def c12_309 : Claim 12 [1,1,3,4,7,6,11] := claimChunk [485173783,485173783,485173783] (by decide +kernel)
private def c12_310 : Claim 12 [1,1,3,4,7,6,12] := claimChunk [170206417,428486743,428486743,227562679,485173783,491546701,211615075,481985137,427778155,481985137] (by decide +kernel)
private def c12_311 : Claim 12 [1,1,3,4,7,6,13] := claimChunk [170206417,170206417,428486743,227562679,497923993,170167051,485173783,170167051,497923993,427778155] (by decide +kernel)
private def c12_312 : Claim 12 [1,1,3,4,7,6] := split 14 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_298⟩,c12_299⟩,c12_300⟩,c12_301⟩,c12_302⟩,c12_303⟩,c12_304⟩,c12_305⟩,c12_306⟩,c12_307⟩,c12_308⟩,c12_309⟩,c12_310⟩,c12_311⟩
private def c12_313 : Claim 12 [1,1,3,4,7,7] := claimChunk [609,609,609,654841243,654841243,492255289,654841243,836589691,233974963,482693725,654880609,664402807,827028127,224413399,664442173,9933,913121569,654880609,498632581,498632581,240352255,482693725,492255289,482693725,240312889,492255289,482693725,482693725,482693725,485843005,469934767,224413399,485843005,211615075,428447377,211615075,482693725,492255289,482693725,485882371,428486743,428486743,9933,227602045,469934767,227562679,428486743,469934767,428486743,9933] (by decide +kernel)
private def c12_314 : Claim 12 [1,1,3,4,7,8] := claimChunk [609,609,609,609,482654359,2973,654132655,654132655,492255289,491546701,663694219,482693725,481985137,654172021,9933,654880609,913121569,2973,498632581,498632581,211654441,2973,482693725,492255289,425298097,491546701,485843005,482693725,481985137,485843005,482693725,428447377,481985137,1081542621745356891866,425298097,491546701,485882371,428486743,428486743,9933,224413399,463557475,427778155,427778155,9933] (by decide +kernel)
private def c12_315 : Claim 12 [1,1,3,4,7] := split 9 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_292⟩,c12_293⟩,c12_294⟩,c12_295⟩,c12_296⟩,c12_297⟩,c12_312⟩,c12_313⟩,c12_314⟩
private def c12_316 : Claim 12 [1,1,3,4] := split 8 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_254⟩,c12_255⟩,c12_270⟩,c12_271⟩,c12_272⟩,c12_283⟩,c12_291⟩,c12_315⟩
private def c12_317 : Claim 12 [1,1,3] := split 5 (by decide +kernel) ⟨⟨⟨⟨⟨trivial,c12_219⟩,c12_220⟩,c12_239⟩,c12_253⟩,c12_316⟩
private def c12_318 : Claim 12 [1,1] := split 4 (by decide +kernel) ⟨⟨⟨⟨trivial,c12_177⟩,c12_197⟩,c12_218⟩,c12_317⟩
private def c12_319 : Claim 12 [1] := split 2 (by decide +kernel) ⟨⟨trivial,c12_159⟩,c12_318⟩
private def c12_320 : Claim 12 [2,0,0,0] := claimChunk [21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21] (by decide +kernel)
private def c12_321 : Claim 12 [2,0,0,1,0] := claimChunk [21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21] (by decide +kernel)
private def c12_322 : Claim 12 [2,0,0,1,1] := claimChunk [21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21] (by decide +kernel)
private def c12_323 : Claim 12 [2,0,0,1,2] := claimChunk [21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21] (by decide +kernel)
private def c12_324 : Claim 12 [2,0,0,1,3,0] := claimChunk [21,21,21,21,21] (by decide +kernel)
private def c12_325 : Claim 12 [2,0,0,1,3,1] := claimChunk [21,21,21,21,21,21,21,21] (by decide +kernel)
private def c12_326 : Claim 12 [2,0,0,1,3,2] := claimChunk [21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21] (by decide +kernel)
private def c12_327 : Claim 12 [2,0,0,1,3,3] := claimChunk [21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21] (by decide +kernel)
private def c12_328 : Claim 12 [2,0,0,1,3,4,0] := claimChunk [21,21,21,21] (by decide +kernel)
private def c12_329 : Claim 12 [2,0,0,1,3,4,1] := claimChunk [21,21,21,21,21,21] (by decide +kernel)
private def c12_330 : Claim 12 [2,0,0,1,3,4,2] := claimChunk [21,21,21,21,21,21,21,21,21,21,21,21] (by decide +kernel)
private def c12_331 : Claim 12 [2,0,0,1,3,4,3] := claimChunk [21,21,21,21] (by decide +kernel)
private def c12_332 : Claim 12 [2,0,0,1,3,4,4] := claimChunk [21,21,21,21,21] (by decide +kernel)
private def c12_333 : Claim 12 [2,0,0,1,3,4,5] := claimChunk [21,21,21,21,21,21,21,21,21,21,21,21,21,21,21] (by decide +kernel)
private def c12_334 : Claim 12 [2,0,0,1,3,4,6] := claimChunk [21,21,21,21,21,21,21,21,21,21] (by decide +kernel)
private def c12_335 : Claim 12 [2,0,0,1,3,4,7] := claimChunk [21,21,21,21,21,21,21,21,21] (by decide +kernel)
private def c12_336 : Claim 12 [2,0,0,1,3,4] := split 8 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_328⟩,c12_329⟩,c12_330⟩,c12_331⟩,c12_332⟩,c12_333⟩,c12_334⟩,c12_335⟩
private def c12_337 : Claim 12 [2,0,0,1,3] := split 5 (by decide +kernel) ⟨⟨⟨⟨⟨trivial,c12_324⟩,c12_325⟩,c12_326⟩,c12_327⟩,c12_336⟩
private def c12_338 : Claim 12 [2,0,0,1] := split 4 (by decide +kernel) ⟨⟨⟨⟨trivial,c12_321⟩,c12_322⟩,c12_323⟩,c12_337⟩
private def c12_339 : Claim 12 [2,0,0] := split 2 (by decide +kernel) ⟨⟨trivial,c12_320⟩,c12_338⟩
private def c12_340 : Claim 12 [2,0] := split 1 (by decide +kernel) ⟨trivial,c12_339⟩
private def c12_341 : Claim 12 [2,1,0,0,0] := claimChunk [938748349,508281139,250000813,1344,922805119,836711677,922805119,836711677,1344,913239181,913239181,827145739,913239181,913239181,227680291,485960617,485960617,2496,227680291,485960617,428564989] (by decide +kernel)
private def c12_342 : Claim 12 [2,1,0,0,1] := claimChunk [336,336,336,336,336,938157859,507690649,249410323,1488,934969213,504502003,676688887,504502003,1488,938157859,507690649,852064417,249410323,1488,934969213,504502003,934969213,676688887,504502003,852064417,852064417,364201579,9744,852064417,880762231,364201579] (by decide +kernel)
private def c12_343 : Claim 12 [2,1,0,0,2,0] := claimChunk [336,336,336,336,336] (by decide +kernel)
private def c12_344 : Claim 12 [2,1,0,0,2,1] := claimChunk [937803565,507336355,249056029,1488,937803565,507336355,335149471,249056029] (by decide +kernel)
private def c12_345 : Claim 12 [2,1,0,0,2,2] := claimChunk [1488,934614919,504147709,676334593,504147709,1488,937803565,507336355,851710123,249056029,1488,937803565,507336355,851710123,335149471,249056029,2256,934614919,676334593,733730221,937803565,937803565,736918867,2640,934614919,992010547,937803565] (by decide +kernel)
private def c12_346 : Claim 12 [2,1,0,0,2,3] := claimChunk [624,1488,1488,912412495,912412495,826319053,912412495,912412495,921978433,835884991,921978433,835884991,921978433,835884991,912412495,921978433,2640,912412495,491511223,319324339,919852669,654132169,910286731,654132169,919852669,919852669,7440] (by decide +kernel)
private def c12_347 : Claim 12 [2,1,0,0,2,4,0] := claimChunk [624,624,624,624] (by decide +kernel)
private def c12_348 : Claim 12 [2,1,0,0,2,4,1] := claimChunk [1488,912412495,912412495,826319053,912412495,912412495] (by decide +kernel)
private def c12_349 : Claim 12 [2,1,0,0,2,4,2] := claimChunk [481827187,654014071,654014071,223664959,481945285,481945285,9840,309640303,223664959,826200955,223664959,481945285] (by decide +kernel)
private def c12_350 : Claim 12 [2,1,0,0,2,4,3] := claimChunk [921978433,835884991,921978433,835884991] (by decide +kernel)
private def c12_351 : Claim 12 [2,1,0,0,2,4,4] := claimChunk [919852669,833759227,919852669,2640,910286731] (by decide +kernel)
private def c12_352 : Claim 12 [2,1,0,0,2,4,5] := claimChunk [919852669,919852669,833759227,491511223,233230897,910286731,319206241,233230897,491511223,910286731,835766893,233230897,919852669,835766893,491511223] (by decide +kernel)
private def c12_353 : Claim 12 [2,1,0,0,2,4,6] := claimChunk [663580009,491511223,491511223,654014071,835766893,233230897,654132169,9840,921860335,663698107] (by decide +kernel)
private def c12_354 : Claim 12 [2,1,0,0,2,4,7] := claimChunk [491393125,2832,491511223,651888307,491511223,489385459,661572343,9840,654132169] (by decide +kernel)
private def c12_355 : Claim 12 [2,1,0,0,2,4] := split 8 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_347⟩,c12_348⟩,c12_349⟩,c12_350⟩,c12_351⟩,c12_352⟩,c12_353⟩,c12_354⟩
private def c12_356 : Claim 12 [2,1,0,0,2] := split 5 (by decide +kernel) ⟨⟨⟨⟨⟨trivial,c12_343⟩,c12_344⟩,c12_345⟩,c12_346⟩,c12_355⟩
private def c12_357 : Claim 12 [2,1,0,0] := split 3 (by decide +kernel) ⟨⟨⟨trivial,c12_341⟩,c12_342⟩,c12_356⟩
private def c12_358 : Claim 12 [2,1,0] := split 1 (by decide +kernel) ⟨trivial,c12_357⟩
private def c12_359 : Claim 12 [2,1,1,0] := claimChunk [93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93] (by decide +kernel)
private def c12_360 : Claim 12 [2,1,1,1,0] := claimChunk [938748349,508281139,250000813,1344,922805119,836711677,922805119,836711677,1344,913239181,913239181,827145739,913239181,913239181,227680291,485960617,485960617,2496,227680291,485960617,428564989] (by decide +kernel)
private def c12_361 : Claim 12 [2,1,1,1,1] := claimChunk [381,381,381,381,381,938157859,507690649,249410323,1533,934969213,504502003,676688887,504502003,1533,938157859,507690649,852064417,249410323,1533,934969213,504502003,934969213,676688887,504502003,852064417,852064417,364201579,9789,852064417,880762231,364201579] (by decide +kernel)
private def c12_362 : Claim 12 [2,1,1,1,2] := claimChunk [381,381,381,381,381,937921663,507454453,249174127,1533,937921663,507454453,335267569,249174127,1533,921978433,835884991,921978433,835884991,1293,928355725,842262283,497888515,325701631,325701631,2301,921978433,921978433,950676247,670075399,928355725,957053539,2685,663698107,950676247,670075399] (by decide +kernel)
private def c12_363 : Claim 12 [2,1,1,1,3,0] := claimChunk [381,381,381,381,381] (by decide +kernel)
private def c12_364 : Claim 12 [2,1,1,1,3,1] := claimChunk [937803565,507336355,249056029,1533,937803565,507336355,335149471,249056029] (by decide +kernel)
private def c12_365 : Claim 12 [2,1,1,1,3,2] := claimChunk [1533,934614919,504147709,676334593,504147709,1533,937803565,507336355,851710123,249056029,1533,937803565,507336355,851710123,335149471,249056029,2301,934614919,676334593,733730221,937803565,937803565,736918867,2685,934614919,992010547,937803565] (by decide +kernel)
private def c12_366 : Claim 12 [2,1,1,1,3,3] := claimChunk [11661,1533,1533,912412495,912412495,826319053,912412495,912412495,921978433,835884991,921978433,835884991,921978433,835884991,912412495,921978433,2685,912412495,491511223,319324339,919852669,654132169,910286731,654132169,919852669,919852669,7485] (by decide +kernel)
private def c12_367 : Claim 12 [2,1,1,1,3,4,0] := claimChunk [2445,11661,11661,11661] (by decide +kernel)
private def c12_368 : Claim 12 [2,1,1,1,3,4,1] := claimChunk [1533,912412495,912412495,826319053,912412495,912412495] (by decide +kernel)
private def c12_369 : Claim 12 [2,1,1,1,3,4,2] := claimChunk [481827187,654014071,654014071,223664959,481945285,481945285,2445,309640303,223664959,826200955,223664959,481945285] (by decide +kernel)
private def c12_370 : Claim 12 [2,1,1,1,3,4,3] := claimChunk [921978433,835884991,921978433,835884991] (by decide +kernel)
private def c12_371 : Claim 12 [2,1,1,1,3,4,4] := claimChunk [919852669,833759227,919852669,2685,910286731] (by decide +kernel)
private def c12_372 : Claim 12 [2,1,1,1,3,4,5] := claimChunk [919852669,919852669,833759227,491511223,233230897,910286731,319206241,233230897,491511223,910286731,835766893,233230897,919852669,835766893,491511223] (by decide +kernel)
private def c12_373 : Claim 12 [2,1,1,1,3,4,6] := claimChunk [663580009,491511223,491511223,654014071,835766893,233230897,654132169,2445,921860335,663698107] (by decide +kernel)
private def c12_374 : Claim 12 [2,1,1,1,3,4,7] := claimChunk [491393125,2877,491511223,651888307,491511223,489385459,661572343,2445,654132169] (by decide +kernel)
private def c12_375 : Claim 12 [2,1,1,1,3,4] := split 8 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_367⟩,c12_368⟩,c12_369⟩,c12_370⟩,c12_371⟩,c12_372⟩,c12_373⟩,c12_374⟩
private def c12_376 : Claim 12 [2,1,1,1,3] := split 5 (by decide +kernel) ⟨⟨⟨⟨⟨trivial,c12_363⟩,c12_364⟩,c12_365⟩,c12_366⟩,c12_375⟩
private def c12_377 : Claim 12 [2,1,1,1] := split 4 (by decide +kernel) ⟨⟨⟨⟨trivial,c12_360⟩,c12_361⟩,c12_362⟩,c12_376⟩
private def c12_378 : Claim 12 [2,1,1] := split 2 (by decide +kernel) ⟨⟨trivial,c12_359⟩,c12_377⟩
private def c12_379 : Claim 12 [2,1] := split 2 (by decide +kernel) ⟨⟨trivial,c12_358⟩,c12_378⟩
private def c12_380 : Claim 12 [2,2,0,0] := claimChunk [93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93] (by decide +kernel)
private def c12_381 : Claim 12 [2,2,0,1,0] := claimChunk [938743975,508276765,249996439,1344,922800745,836707303,922800745,836707303,1344,913234807,913234807,827141365,913234807,913234807,227675917,485956243,485956243,2496,227675917,485956243,428560615] (by decide +kernel)
private def c12_382 : Claim 12 [2,2,0,1,1] := claimChunk [381,381,381,381,381,938153485,507686275,249405949,1533,934964839,504497629,676684513,504497629,1533,938153485,507686275,852060043,249405949,1533,934964839,504497629,934964839,676684513,504497629,852060043,852060043,364197205,9789,852060043,880757857,364197205] (by decide +kernel)
private def c12_383 : Claim 12 [2,2,0,1,2] := claimChunk [381,381,381,381,381,938389681,507922471,249642145,1533,935201035,504733825,676920709,504733825,1533,922446451,836353009,922446451,836353009,1293,916069159,916069159,485601949,657788833,657788833,2301,826787071,826787071,826787071,313415065,829975717,829975717,2685,310226419,826787071,313415065] (by decide +kernel)
private def c12_384 : Claim 12 [2,2,0,1,3,0] := claimChunk [381,381,381,381,381] (by decide +kernel)
private def c12_385 : Claim 12 [2,2,0,1,3,1] := claimChunk [938153485,507686275,249405949,1533,934964839,504497629,676684513,504497629] (by decide +kernel)
private def c12_386 : Claim 12 [2,2,0,1,3,2] := claimChunk [1533,938153485,507686275,335499391,249405949,1533,938153485,507686275,852060043,249405949,1533,934964839,504497629,934964839,676684513,504497629,2301,852060043,335499391,364197205,852060043,852060043,364197205,2685,852060043,880757857,364197205] (by decide +kernel)
private def c12_387 : Claim 12 [2,2,0,1,3,3] := claimChunk [11661,1533,1533,922446451,836353009,922446451,922446451,836353009,922446451,836353009,922446451,836353009,912880513,912880513,836353009,836353009,2685,836353009,482413303,654600187,835290127,319792357,835290127,319792357,825724189,835290127,7485] (by decide +kernel)
private def c12_388 : Claim 12 [2,2,0,1,3,4,0] := claimChunk [2445,11661,11661,11661] (by decide +kernel)
private def c12_389 : Claim 12 [2,2,0,1,3,4,1] := claimChunk [1533,922446451,836353009,922446451,922446451,836353009] (by decide +kernel)
private def c12_390 : Claim 12 [2,2,0,1,3,4,2] := claimChunk [491743045,319556161,319556161,491979241,491979241,233698915,2445,663929929,491979241,950908069,491979241,491979241] (by decide +kernel)
private def c12_391 : Claim 12 [2,2,0,1,3,4,3] := claimChunk [922446451,836353009,922446451,836353009] (by decide +kernel)
private def c12_392 : Claim 12 [2,2,0,1,3,4,4] := claimChunk [911817631,911817631,835290127,2685,835290127] (by decide +kernel)
private def c12_393 : Claim 12 [2,2,0,1,3,4,5] := claimChunk [825724189,911817631,911817631,491979241,233698915,835290127,654363991,233698915,491979241,835290127,912644317,233698915,835290127,922210255,491979241] (by decide +kernel)
private def c12_394 : Claim 12 [2,2,0,1,3,4,6] := claimChunk [319556161,224132977,482413303,319556161,912644317,482413303,319792357,2445,836116813,319792357] (by decide +kernel)
private def c12_395 : Claim 12 [2,2,0,1,3,4,7] := claimChunk [233462719,2877,224132977,318493279,482413303,223070095,318729475,2445,319792357] (by decide +kernel)
private def c12_396 : Claim 12 [2,2,0,1,3,4] := split 8 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_388⟩,c12_389⟩,c12_390⟩,c12_391⟩,c12_392⟩,c12_393⟩,c12_394⟩,c12_395⟩
private def c12_397 : Claim 12 [2,2,0,1,3] := split 5 (by decide +kernel) ⟨⟨⟨⟨⟨trivial,c12_384⟩,c12_385⟩,c12_386⟩,c12_387⟩,c12_396⟩
private def c12_398 : Claim 12 [2,2,0,1] := split 4 (by decide +kernel) ⟨⟨⟨⟨trivial,c12_381⟩,c12_382⟩,c12_383⟩,c12_397⟩
private def c12_399 : Claim 12 [2,2,0] := split 2 (by decide +kernel) ⟨⟨trivial,c12_380⟩,c12_398⟩
private def c12_400 : Claim 12 [2,2,1,0] := claimChunk [93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93] (by decide +kernel)
private def c12_401 : Claim 12 [2,2,1,1] := claimChunk [938748349,508281139,250000813,1344,922805119,836711677,922805119,836711677,1344,913239181,913239181,827145739,913239181,913239181,227680291,485960617,485960617,2496,227680291,485960617,428564989,381,381,381,381,381,938157859,507690649,249410323,1533,934969213,504502003,676688887,504502003,1533,938157859,507690649,852064417,249410323,1533,934969213,504502003,934969213,676688887,504502003,852064417,852064417,364201579,2565,852064417,880762231,364201579] (by decide +kernel)
private def c12_402 : Claim 12 [2,2,1,2,0] := claimChunk [381,381,381,381,381,938630251,508163041,249882715,1533,922687021,836593579,922687021,836593579,1533,929064313,842970871,498597103,326410219,1533,922687021,836593579,922687021,922687021,836593579,498597103,498597103,240316777,9789,498597103,498597103,211618963] (by decide +kernel)
private def c12_403 : Claim 12 [2,2,1,2,1,0] := claimChunk [11973,2757,11973,11973,11973] (by decide +kernel)
private def c12_404 : Claim 12 [2,2,1,2,1,1] := claimChunk [937803565,507336355,249056029,1533,937803565,507336355,335149471,249056029] (by decide +kernel)
private def c12_405 : Claim 12 [2,2,1,2,1,2] := claimChunk [1533,934614919,504147709,676334593,504147709,1533,937803565,507336355,851710123,249056029,1533,937803565,507336355,851710123,335149471,249056029,2301,934614919,676334593,733730221,937803565,937803565,736918867,9669,934614919,992010547,937803565] (by decide +kernel)
private def c12_406 : Claim 12 [2,2,1,2,1,3] := claimChunk [573,573,573,573,573] (by decide +kernel)
private def c12_407 : Claim 12 [2,2,1,2,1,4] := claimChunk [1533,921978433,835884991,921978433,835884991,1533,1533,921978433,835884991,921978433,921978433,835884991,921978433,835884991,2301,921978433,921978433,950676247,491511223,319324339,919852669,919852669,948550483,948550483,663698107,948550483,7485] (by decide +kernel)
private def c12_408 : Claim 12 [2,2,1,2,1,5] := claimChunk [669,1533,1533,912412495,912412495,826319053,912412495,912412495,921978433,835884991,921978433,835884991,921978433,835884991,912412495,921978433,9669,912412495,491511223,319324339,919852669,654132169,910286731,654132169,919852669,919852669,7485] (by decide +kernel)
private def c12_409 : Claim 12 [2,2,1,2,1,6,0] := claimChunk [669,669,669,669] (by decide +kernel)
private def c12_410 : Claim 12 [2,2,1,2,1,6,1] := claimChunk [1533,912412495,912412495,826319053,912412495,912412495] (by decide +kernel)
private def c12_411 : Claim 12 [2,2,1,2,1,6,2] := claimChunk [481827187,654014071,654014071,223664959,481945285,481945285,9885,309640303,223664959,826200955,223664959,481945285] (by decide +kernel)
private def c12_412 : Claim 12 [2,2,1,2,1,6,3] := claimChunk [921978433,835884991,921978433,835884991] (by decide +kernel)
private def c12_413 : Claim 12 [2,2,1,2,1,6,4] := claimChunk [919852669,833759227,919852669,9669,910286731] (by decide +kernel)
private def c12_414 : Claim 12 [2,2,1,2,1,6,5] := claimChunk [919852669,919852669,833759227,491511223,233230897,910286731,319206241,233230897,491511223,910286731,835766893,233230897,919852669,835766893,491511223] (by decide +kernel)
private def c12_415 : Claim 12 [2,2,1,2,1,6,6] := claimChunk [663580009,491511223,491511223,654014071,835766893,233230897,654132169,9885,921860335,663698107] (by decide +kernel)
private def c12_416 : Claim 12 [2,2,1,2,1,6,7] := claimChunk [491393125,2877,491511223,651888307,491511223,489385459,661572343,9885,654132169] (by decide +kernel)
private def c12_417 : Claim 12 [2,2,1,2,1,6] := split 8 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_409⟩,c12_410⟩,c12_411⟩,c12_412⟩,c12_413⟩,c12_414⟩,c12_415⟩,c12_416⟩
private def c12_418 : Claim 12 [2,2,1,2,1] := split 7 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨trivial,c12_403⟩,c12_404⟩,c12_405⟩,c12_406⟩,c12_407⟩,c12_408⟩,c12_417⟩
private def c12_419 : Claim 12 [2,2,1,2] := split 2 (by decide +kernel) ⟨⟨trivial,c12_402⟩,c12_418⟩
private def c12_420 : Claim 12 [2,2,1] := split 3 (by decide +kernel) ⟨⟨⟨trivial,c12_400⟩,c12_401⟩,c12_419⟩
private def c12_421 : Claim 12 [2,2,2,0] := claimChunk [93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93] (by decide +kernel)
private def c12_422 : Claim 12 [2,2,2,1] := claimChunk [938748349,508281139,250000813,1344,922805119,836711677,922805119,836711677,1344,913239181,913239181,827145739,913239181,913239181,227680291,485960617,485960617,2496,227680291,485960617,428564989,381,381,381,381,381,938157859,507690649,249410323,1533,934969213,504502003,676688887,504502003,1533,938157859,507690649,852064417,249410323,1533,934969213,504502003,934969213,676688887,504502003,852064417,852064417,364201579,9789,852064417,880762231,364201579] (by decide +kernel)
private def c12_423 : Claim 12 [2,2,2,2,0] := claimChunk [381,381,381,381,381,938630251,508163041,249882715,1533,922687021,836593579,922687021,836593579,1533,929064313,842970871,498597103,326410219,1533,922687021,836593579,922687021,922687021,836593579,498597103,498597103,240316777,9789,498597103,498597103,211618963] (by decide +kernel)
private def c12_424 : Claim 12 [2,2,2,2,1] := claimChunk [381,381,381,381,381,937921663,507454453,249174127,1533,937921663,507454453,335267569,249174127,1533,921978433,835884991,921978433,835884991,11037,928355725,842262283,497888515,325701631,325701631,2301,921978433,921978433,950676247,670075399,928355725,957053539,2685,663698107,950676247,670075399] (by decide +kernel)
private def c12_425 : Claim 12 [2,2,2,2,2,0] := claimChunk [381,381,381,381,381] (by decide +kernel)
private def c12_426 : Claim 12 [2,2,2,2,2,1] := claimChunk [937803565,507336355,249056029,1533,937803565,507336355,335149471,249056029] (by decide +kernel)
private def c12_427 : Claim 12 [2,2,2,2,2,2] := claimChunk [1533,934614919,504147709,676334593,504147709,1533,937803565,507336355,851710123,249056029,1533,937803565,507336355,851710123,335149471,249056029,2301,934614919,676334593,733730221,937803565,937803565,736918867,2685,934614919,992010547,937803565] (by decide +kernel)
private def c12_428 : Claim 12 [2,2,2,2,2,3] := claimChunk [573,573,573,573,573] (by decide +kernel)
private def c12_429 : Claim 12 [2,2,2,2,2,4] := claimChunk [1533,921978433,835884991,921978433,835884991,1533,1533,921978433,835884991,921978433,921978433,835884991,921978433,835884991,2301,921978433,921978433,950676247,491511223,319324339,919852669,919852669,948550483,948550483,663698107,948550483,7485] (by decide +kernel)
private def c12_430 : Claim 12 [2,2,2,2,2,5] := claimChunk [669,1533,1533,912412495,912412495,826319053,912412495,912412495,921978433,835884991,921978433,835884991,921978433,835884991,912412495,921978433,2685,912412495,491511223,319324339,919852669,654132169,910286731,654132169,919852669,919852669,7485] (by decide +kernel)
private def c12_431 : Claim 12 [2,2,2,2,2,6,0] := claimChunk [669,669,669,669] (by decide +kernel)
private def c12_432 : Claim 12 [2,2,2,2,2,6,1] := claimChunk [1533,912412495,912412495,826319053,912412495,912412495] (by decide +kernel)
private def c12_433 : Claim 12 [2,2,2,2,2,6,2] := claimChunk [481827187,654014071,654014071,223664959,481945285,481945285,9885,309640303,223664959,826200955,223664959,481945285] (by decide +kernel)
private def c12_434 : Claim 12 [2,2,2,2,2,6,3] := claimChunk [921978433,835884991,921978433,835884991] (by decide +kernel)
private def c12_435 : Claim 12 [2,2,2,2,2,6,4] := claimChunk [919852669,833759227,919852669,2685,910286731] (by decide +kernel)
private def c12_436 : Claim 12 [2,2,2,2,2,6,5] := claimChunk [919852669,919852669,833759227,491511223,233230897,910286731,319206241,233230897,491511223,910286731,835766893,233230897,919852669,835766893,491511223] (by decide +kernel)
private def c12_437 : Claim 12 [2,2,2,2,2,6,6] := claimChunk [663580009,491511223,491511223,654014071,835766893,233230897,654132169,9885,921860335,663698107] (by decide +kernel)
private def c12_438 : Claim 12 [2,2,2,2,2,6,7] := claimChunk [491393125,2877,491511223,651888307,491511223,489385459,661572343,9885,654132169] (by decide +kernel)
private def c12_439 : Claim 12 [2,2,2,2,2,6] := split 8 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_431⟩,c12_432⟩,c12_433⟩,c12_434⟩,c12_435⟩,c12_436⟩,c12_437⟩,c12_438⟩
private def c12_440 : Claim 12 [2,2,2,2,2] := split 7 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨trivial,c12_425⟩,c12_426⟩,c12_427⟩,c12_428⟩,c12_429⟩,c12_430⟩,c12_439⟩
private def c12_441 : Claim 12 [2,2,2,2] := split 3 (by decide +kernel) ⟨⟨⟨trivial,c12_423⟩,c12_424⟩,c12_440⟩
private def c12_442 : Claim 12 [2,2,2,3] := claimChunk [141,141,141,141,141,141,141,141,141,141,141,141,141,141,141,141,141,141,141,141,141,141,141,141,141,141,141,141,141,141,141] (by decide +kernel)
private def c12_443 : Claim 12 [2,2,2,4,0] := claimChunk [381,381,381,381,381] (by decide +kernel)
private def c12_444 : Claim 12 [2,2,2,4,1] := claimChunk [938743975,508276765,249996439,1533,922800745,836707303,922800745,836707303,1533,916423453,916423453,485956243,658143127,1533,913234807,913234807,827141365,913234807,913234807,227675917,485956243,485956243,9789,227675917,485956243,428560615] (by decide +kernel)
private def c12_445 : Claim 12 [2,2,2,4,2] := claimChunk [381,381,381,381,381] (by decide +kernel)
private def c12_446 : Claim 12 [2,2,2,4,3] := claimChunk [381,381,381,381,381,938389681,507922471,249642145,1533,935201035,504733825,676920709,504733825,1533,922446451,836353009,922446451,836353009,1533,916069159,916069159,485601949,657788833,1533,916069159,916069159,485601949,657788833,657788833,2301,826787071,826787071,826787071,313415065,829975717,829975717,2685,310226419,826787071,313415065] (by decide +kernel)
private def c12_447 : Claim 12 [2,2,2,4,4] := claimChunk [938468413,508001203,249720877,1533,935279767,504812557,676999441,504812557,573,573,573,573,573,1533,922525183,836431741,922525183,836431741,1101,1533,912959245,912959245,826865803,912959245,912959245,912959245,912959245,2301,826865803,826865803,826865803,482492035,654678919,825802921,825802921,825802921,825802921,310305151,797105107,7485] (by decide +kernel)
private def c12_448 : Claim 12 [2,2,2,4,5,0] := claimChunk [1533,922525183,836431741,922525183,836431741,11085,916147891,916147891,485680681,657867565,657867565,2301,826865803,826865803,826865803,313493797,830054449,830054449,2685,310305151,826865803,313493797] (by decide +kernel)
private def c12_449 : Claim 12 [2,2,2,4,5,1] := claimChunk [1533,922525183,836431741,922525183,836431741,1533,1533,912959245,912959245,826865803,912959245,912959245,912959245,912959245,2301,826865803,826865803,826865803,482492035,654678919,825802921,825802921,825802921,825802921,310305151,797105107,7485] (by decide +kernel)
private def c12_450 : Claim 12 [2,2,2,4,5,2,0] := claimChunk [922525183,836431741,922525183,836431741] (by decide +kernel)
private def c12_451 : Claim 12 [2,2,2,4,5,2,1] := claimChunk [1533,911896363,911896363,825802921,911896363,911896363] (by decide +kernel)
private def c12_452 : Claim 12 [2,2,2,4,5,2,2] := claimChunk [911896363,911896363,2301,825802921,825802921,825802921] (by decide +kernel)
private def c12_453 : Claim 12 [2,2,2,4,5,2,3] := claimChunk [825802921,911896363,911896363,825802921,825802921,825802921,491979241,491979241,233698915,444228283,185947957,185947957,444228283,185947957,444228283] (by decide +kernel)
private def c12_454 : Claim 12 [2,2,2,4,5,2,4] := claimChunk [1869,1869,1869,1869] (by decide +kernel)
private def c12_455 : Claim 12 [2,2,2,4,5,2,5] := claimChunk [11085,482413303,482413303,425096407,425096407,425096407,319792357,319792357,319792357,166816081,166816081,166816081,166816081,166816081,80722639] (by decide +kernel)
private def c12_456 : Claim 12 [2,2,2,4,5,2,6] := claimChunk [11085,224132977,482413303,166816081,425096407,425096407,319792357,310226419,166816081,166816081,166816081,319792357,166816081,80722639,80722639] (by decide +kernel)
private def c12_457 : Claim 12 [2,2,2,4,5,2,7] := claimChunk [11085,2877,224132977,166816081,425096407,425096407,233698915,166816081,166816081,166816081,318729475,157250143,71156701] (by decide +kernel)
private def c12_458 : Claim 12 [2,2,2,4,5,2] := split 8 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_450⟩,c12_451⟩,c12_452⟩,c12_453⟩,c12_454⟩,c12_455⟩,c12_456⟩,c12_457⟩
private def c12_459 : Claim 12 [2,2,2,4,5] := split 3 (by decide +kernel) ⟨⟨⟨trivial,c12_448⟩,c12_449⟩,c12_458⟩
private def c12_460 : Claim 12 [2,2,2,4] := split 6 (by decide +kernel) ⟨⟨⟨⟨⟨⟨trivial,c12_443⟩,c12_444⟩,c12_445⟩,c12_446⟩,c12_447⟩,c12_459⟩
private def c12_461 : Claim 12 [2,2,2,5,0] := claimChunk [165,165,165,165,165] (by decide +kernel)
private def c12_462 : Claim 12 [2,2,2,5,1] := claimChunk [381,381,381,381,381] (by decide +kernel)
private def c12_463 : Claim 12 [2,2,2,5,2] := claimChunk [381,381,381,381,381,938748349,508281139,250000813,1533,922805119,836711677,922805119,836711677,1533,935559703,505092493,677279377,505092493,1533,916427827,916427827,485960617,658147501,1317,913239181,913239181,827145739,913239181,913239181,2301,485960617,485960617,485960617,227680291,485960617,485960617,2685,227680291,485960617,428564989] (by decide +kernel)
private def c12_464 : Claim 12 [2,2,2,5,3] := claimChunk [938748349,508281139,250000813,1533,922805119,836711677,922805119,836711677,1533,916427827,916427827,485960617,658147501,1533,913239181,913239181,827145739,913239181,913239181,227680291,485960617,485960617,9885,227680291,485960617,428564989] (by decide +kernel)
private def c12_465 : Claim 12 [2,2,2,5,4] := claimChunk [938472787,508005577,249725251,1533,935284141,504816931,677003815,504816931,1533,922883851,836790409,922883851,836790409,669,1101,1317,913317913,913317913,827224471,913317913,913317913,669,669,669,669,1533,913317913,913317913,827224471,913317913,913317913,482496409,654683293,654683293,224570377,482850703,482850703,9885,310309525,224570377,826870177,224570377,482850703] (by decide +kernel)
private def c12_466 : Claim 12 [2,2,2,5,5,0] := claimChunk [1533,922529557,836436115,922529557,836436115] (by decide +kernel)
private def c12_467 : Claim 12 [2,2,2,5,5,1] := claimChunk [11085,916152265,916152265,485685055,657871939,657871939,2301,826870177,826870177,826870177,313498171,830058823,830058823,2685,310309525,826870177,313498171] (by decide +kernel)
private def c12_468 : Claim 12 [2,2,2,5,5,2] := claimChunk [1533,922883851,836790409,922883851,836790409] (by decide +kernel)
private def c12_469 : Claim 12 [2,2,2,5,5,3] := claimChunk [1533,1317,912963619,912963619,826870177,912963619,912963619] (by decide +kernel)
private def c12_470 : Claim 12 [2,2,2,5,5,4] := claimChunk [922883851,836790409,922883851,836790409,1533,922805119,836711677,922805119,922805119,836711677,912963619,912963619,2301,826870177,826870177,826870177,482496409,654683293,654683293,492337909,234057583,234057583,310309525,826870177,826870177,444586951,186306625,186306625,444586951,186306625,444586951] (by decide +kernel)
private def c12_471 : Claim 12 [2,2,2,5,5,5] := claimChunk [913317913,913317913,2301,827224471,827224471,827224471,1869,1869,1869,1869,11085,482771971,482771971,425455075,425455075,425455075,320151025,320151025,320151025,167174749,167174749,167174749,167174749,167174749,81081307] (by decide +kernel)
private def c12_472 : Claim 12 [2,2,2,5,5,6] := claimChunk [482850703,655037587,826870177,826870177,826870177,826870177,310663819,798172363,7581,11085,482771971,482771971,425455075,425455075,425455075,320151025,320151025,320151025,167174749,167174749,167174749,167174749,167174749,81081307,11085,425455075,425455075,425455075,482771971,7581,233703289,157608811,157608811,157608811,157608811,71515369,234057583] (by decide +kernel)
private def c12_473 : Claim 12 [2,2,2,5,5] := split 7 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨trivial,c12_466⟩,c12_467⟩,c12_468⟩,c12_469⟩,c12_470⟩,c12_471⟩,c12_472⟩
private def c12_474 : Claim 12 [2,2,2,5] := split 6 (by decide +kernel) ⟨⟨⟨⟨⟨⟨trivial,c12_461⟩,c12_462⟩,c12_463⟩,c12_464⟩,c12_465⟩,c12_473⟩
private def c12_475 : Claim 12 [2,2,2,6,0] := claimChunk [165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165] (by decide +kernel)
private def c12_476 : Claim 12 [2,2,2,6,1] := claimChunk [381,381,381,381,381,938743975,508276765,249996439,1533,922800745,836707303,922800745,836707303,1533,935555329,505088119,677275003,505088119,1533,916423453,916423453,485956243,658143127,1533,913234807,913234807,827141365,913234807,913234807,2301,485956243,485956243,485956243,227675917,485956243,485956243,2685,227675917,485956243,428560615] (by decide +kernel)
private def c12_477 : Claim 12 [2,2,2,6,2,0] := claimChunk [1533,938748349,508281139,336094255,250000813,1533,929182411,843088969,498715201,326528317,1533,922805119,836711677,922805119,922805119,836711677,2301,498715201,240434875,240434875,498715201,498715201,240434875,2685,498715201,498715201,211737061] (by decide +kernel)
private def c12_478 : Claim 12 [2,2,2,6,2,1] := claimChunk [11685,1533,1533,935559703,505092493,935559703,677279377,505092493,935559703,505092493,677279377,505092493,917490709,917490709,506155375,506155375,2685,506155375,487023499,659210383,506155375,487023499,506155375,246812167,487023499,506155375,7485] (by decide +kernel)
private def c12_479 : Claim 12 [2,2,2,6,2,2,0] := claimChunk [2469,11685,11685,11685] (by decide +kernel)
private def c12_480 : Claim 12 [2,2,2,6,2,2,1] := claimChunk [1533,935559703,505092493,935559703,677279377,505092493] (by decide +kernel)
private def c12_481 : Claim 12 [2,2,2,6,2,2,2] := claimChunk [938743975,508276765,2301,852650533,336089881,364787695] (by decide +kernel)
private def c12_482 : Claim 12 [2,2,2,6,2,2,3] := claimChunk [938743975,680463649,508276765,849466261,332905609,361603423,849466261,849466261,361603423,2469,852650533,849466261,881348347,849466261,878164075] (by decide +kernel)
private def c12_483 : Claim 12 [2,2,2,6,2,2,4] := claimChunk [936622585,506155375,678342259,506155375] (by decide +kernel)
private def c12_484 : Claim 12 [2,2,2,6,2,2,5] := claimChunk [917490709,917490709,506155375,506155375,2685,506155375] (by decide +kernel)
private def c12_485 : Claim 12 [2,2,2,6,2,2,6] := claimChunk [487023499,659210383,659210383,506155375,487023499,506155375,843084595,487023499,849466261,506155375,843084595,332905609,506155375,336089881,849466261] (by decide +kernel)
private def c12_486 : Claim 12 [2,2,2,6,2,2,7] := claimChunk [940869739,510402529,338215645,252122203] (by decide +kernel)
private def c12_487 : Claim 12 [2,2,2,6,2,2,8] := claimChunk [510402529,830334385,830334385,510402529,328649707,830334385,332905609,246812167,332905609,252122203,246812167,313773733,252122203,336089881,246812167] (by decide +kernel)
private def c12_488 : Claim 12 [2,2,2,6,2,2,9] := claimChunk [682589413,314836615,831397267,510402529,845210359,831397267,333968491,314836615,247875049,328649707,314836615,247875049,2469,252122203,247875049] (by decide +kernel)
private def c12_489 : Claim 12 [2,2,2,6,2,2,10] := claimChunk [510402529,2877,313773733,510402529,830334385,314836615,247875049,247875049,228743173,326523943,247875049,2469,246812167] (by decide +kernel)
private def c12_490 : Claim 12 [2,2,2,6,2,2] := split 11 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_479⟩,c12_480⟩,c12_481⟩,c12_482⟩,c12_483⟩,c12_484⟩,c12_485⟩,c12_486⟩,c12_487⟩,c12_488⟩,c12_489⟩
private def c12_491 : Claim 12 [2,2,2,6,2] := split 3 (by decide +kernel) ⟨⟨⟨trivial,c12_477⟩,c12_478⟩,c12_490⟩
private def c12_492 : Claim 12 [2,2,2,6,3] := claimChunk [938822707,508355497,250075171,1533,922879477,836786035,922879477,836786035,1533,916502185,916502185,486034975,658221859,1533,913313539,913313539,827220097,913313539,913313539,227754649,486034975,486034975,9885,227754649,486034975,428639347] (by decide +kernel)
private def c12_493 : Claim 12 [2,2,2,6,4] := claimChunk [938748349,508281139,250000813,1533,922805119,836711677,922805119,836711677,669,1533,1533,916427827,916427827,485960617,658147501,658147501,669,669,669,669,1533,916073533,916073533,485606323,657793207,657793207,830334385,916427827,916427827,227680291,485960617,485960617,9885,227680291,313419439,485960617,428564989,829980091] (by decide +kernel)
private def c12_494 : Claim 12 [2,2,2,6,5,0] := claimChunk [1533,938748349,508281139,336094255,250000813] (by decide +kernel)
private def c12_495 : Claim 12 [2,2,2,6,5,1] := claimChunk [1533,929182411,843088969,498715201,326528317] (by decide +kernel)
private def c12_496 : Claim 12 [2,2,2,6,5,2] := claimChunk [1533,922805119,836711677,922805119,922805119,836711677,2301,498715201,240434875,240434875,498715201,498715201,240434875,2685,498715201,498715201,211737061] (by decide +kernel)
private def c12_497 : Claim 12 [2,2,2,6,5,3] := claimChunk [1533,922879477,836786035,922879477,836786035] (by decide +kernel)
private def c12_498 : Claim 12 [2,2,2,6,5,4] := claimChunk [1533,1533,1533,935205409,504738199,935205409,676925083,504738199] (by decide +kernel)
private def c12_499 : Claim 12 [2,2,2,6,5,5] := claimChunk [922879477,836786035,922879477,836786035,1533,935205409,504738199,935205409,676925083,504738199,912959245,912959245,2301,826865803,826865803,826865803,482492035,654678919,654678919,849111967,332551315,361249129,849111967,849111967,361249129,444582577,186302251,849111967,444582577,849111967,877809781] (by decide +kernel)
private def c12_500 : Claim 12 [2,2,2,6,5,6] := claimChunk [1533,935559703,505092493,677279377,505092493] (by decide +kernel)
private def c12_501 : Claim 12 [2,2,2,6,5,7] := claimChunk [1533,913313539,913313539,827220097,913313539,913313539,935205409,504738199,676925083,504738199,916427827,916427827,505092493,505092493,2685,505092493,830334385,916427827,916427827,849111967,246812167,425450701,246812167,332551315,505092493,167170375,505092493,485960617,167170375,505092493,849111967] (by decide +kernel)
private def c12_502 : Claim 12 [2,2,2,6,5,8] := claimChunk [913313539,913313539,2301,827220097,827220097,827220097,916427827,916427827,505092493,505092493,2685,505092493,938743975,508276765,336089881,249996439,938743975,830334385,830334385,425450701,425450701,830334385,332905609,246812167,332905609,167170375,246812167,313773733,167170375,167170375,246812167] (by decide +kernel)
private def c12_503 : Claim 12 [2,2,2,6,5,9] := claimChunk [482846329,655033213,826865803,826865803,826865803,826865803,310659445,798167989,7581,485960617,658147501,505092493,485960617,505092493,246457873,485960617,505092493,7581,508276765,829980091,829980091,425450701,425450701,829980091,332551315,246457873,332551315,167170375,246457873,313419439,167170375,167170375,246457873,680463649,829980091,313773733,425450701,829980091,7581,332905609,332551315,157604437,246812167,157604437,313773733,246812167] (by decide +kernel)
private def c12_504 : Claim 12 [2,2,2,6,5] := split 10 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_494⟩,c12_495⟩,c12_496⟩,c12_497⟩,c12_498⟩,c12_499⟩,c12_500⟩,c12_501⟩,c12_502⟩,c12_503⟩
private def c12_505 : Claim 12 [2,2,2,6,6,0] := claimChunk [1533,929261143,843167701,498793933,326607049] (by decide +kernel)
private def c12_506 : Claim 12 [2,2,2,6,6,1] := claimChunk [717,1533,1533,922883851,836790409,922883851,922883851,836790409] (by decide +kernel)
private def c12_507 : Claim 12 [2,2,2,6,6,2] := claimChunk [1533,935284141,504816931,677003815,504816931] (by decide +kernel)
private def c12_508 : Claim 12 [2,2,2,6,6,3] := claimChunk [1533,922883851,836790409,922883851,922883851,836790409,935284141,504816931,677003815,504816931,938468413,508001203,842809033,335814319,2685,326248381,938468413,680188087,508001203,849190699,332630047,463718827,205438501,205438501,849190699,463718827,463718827,205438501,463718827,463718827,463718827] (by decide +kernel)
private def c12_509 : Claim 12 [2,2,2,6,6,4] := claimChunk [11685,913317913,913317913,827224471,913317913,913317913,2685,486039349,486039349,486039349,227759023,486039349,486039349,2877,227759023,486039349,428643721] (by decide +kernel)
private def c12_510 : Claim 12 [2,2,2,6,6,5] := claimChunk [2469,11685,913317913,913317913,922879477,836786035,922879477,827224471,827224471,2469,836786035,827224471,2685,486039349,486039349,486039349,498789559,240509233,240509233,498789559,227759023,227759023,2469,240509233,227759023,2877,498789559,227759023,227759023,2469,224570377] (by decide +kernel)
private def c12_511 : Claim 12 [2,2,2,6,6,6] := claimChunk [11685,11685,482850703,655037587,492412267,826870177,826870177,836431741,320225383,826870177,664599151,826870177,310663819,836431741,826870177,7581,486039349,486039349,486039349,486039349,428643721,428643721,7581,498789559,240509233,240509233,492412267,224570377,240154939,224570377,498789559,240154939,492412267,227404729,224570377,227404729,211457125,224570377,170009101,224570377,498789559,7581,227759023,227404729,211811419,170363395] (by decide +kernel)
private def c12_512 : Claim 12 [2,2,2,6,6] := split 7 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨trivial,c12_505⟩,c12_506⟩,c12_507⟩,c12_508⟩,c12_509⟩,c12_510⟩,c12_511⟩
private def c12_513 : Claim 12 [2,2,2,6,7,0] := claimChunk [1533,922883851,836790409,922883851,922883851,836790409,498793933,498793933,240513607,9933,498793933,498793933,211815793] (by decide +kernel)
private def c12_514 : Claim 12 [2,2,2,6,7,1] := claimChunk [717,717,717,717,1533,922883851,836790409,922883851,922883851,836790409,492337909,320151025,320151025,492416641,492416641,234136315,9933,664524793,492416641,951502933,492416641,492416641] (by decide +kernel)
private def c12_515 : Claim 12 [2,2,2,6,7,2] := claimChunk [1533,922883851,836790409,922883851,922883851,836790409,938389681,507922471,335735587,249642145,916152265,916152265,504816931,504816931,2685,504816931,830058823,916152265,916152265,938389681,246536605,463718827,205438501,205438501,504816931,463718827,463718827,205438501,463718827,463718827,463718827] (by decide +kernel)
private def c12_516 : Claim 12 [2,2,2,6,7,3] := claimChunk [492337909,320151025,320151025,492416641,492416641,234136315,9933,664524793,492416641,951502933,492416641,492416641,830058823,916152265,916152265,852296239,246536605,463718827,205438501,205438501,504816931,463718827,463718827,205438501,463718827,463718827,463718827,938468413,842809033,508001203,842809033,508001203,680109355,326248381,9933,335814319,852296239,938468413,444586951,186306625,186306625,444586951,444586951,186306625,444586951,444586951,444586951,332630047,9933,332630047,313498171,332630047] (by decide +kernel)
private def c12_517 : Claim 12 [2,2,2,6,7,4] := claimChunk [11685,913317913,913317913,827224471,913317913,913317913,2685,486039349,486039349,486039349,227759023,486039349,486039349,2877,227759023,486039349,428643721] (by decide +kernel)
private def c12_518 : Claim 12 [2,2,2,6,7,5] := claimChunk [2469,11685,912963619,912963619,827145739,826870177,2469,913239181,826870177,2685,485685055,485685055,485685055,227680291,227404729,2469,485960617,227404729,2877,227680291,227404729,2469,224216083] (by decide +kernel)
private def c12_519 : Claim 12 [2,2,2,6,7,6,0] := claimChunk [11685,11685,11685] (by decide +kernel)
private def c12_520 : Claim 12 [2,2,2,6,7,6,1] := claimChunk [826870177,912963619,912963619] (by decide +kernel)
private def c12_521 : Claim 12 [2,2,2,6,7,6,2] := claimChunk [482771971,482850703,482850703,836431741,654958855,482850703] (by decide +kernel)
private def c12_522 : Claim 12 [2,2,2,6,7,6,3] := claimChunk [310585087,224570377,482850703,836431741,913239181,482850703] (by decide +kernel)
private def c12_523 : Claim 12 [2,2,2,6,7,6,4] := claimChunk [310585087,826870177,664520419,224570377,826870177,922800745,224570377,826870177,913239181,482850703] (by decide +kernel)
private def c12_524 : Claim 12 [2,2,2,6,7,6,5] := claimChunk [482850703,482850703,482850703] (by decide +kernel)
private def c12_525 : Claim 12 [2,2,2,6,7,6,6] := claimChunk [224570377,482850703,482850703] (by decide +kernel)
private def c12_526 : Claim 12 [2,2,2,6,7,6,7] := claimChunk [498710827,227404729,224570377,485685055,224570377,482850703] (by decide +kernel)
private def c12_527 : Claim 12 [2,2,2,6,7,6,8] := claimChunk [485960617,485960617,485960617] (by decide +kernel)
private def c12_528 : Claim 12 [2,2,2,6,7,6,9] := claimChunk [224491645,227404729,227404729,240154939,482771971,227404729] (by decide +kernel)
private def c12_529 : Claim 12 [2,2,2,6,7,6,10] := claimChunk [428643721,428643721,428643721,227404729,428564989,227404729,211457125,492333535,170009101,482771971] (by decide +kernel)
private def c12_530 : Claim 12 [2,2,2,6,7,6,11] := claimChunk [498435265,240154939,240154939] (by decide +kernel)
private def c12_531 : Claim 12 [2,2,2,6,7,6,12] := claimChunk [170363395,428643721,428643721,498710827,428564989,224216083,428564989,233777647,224216083,224216083] (by decide +kernel)
private def c12_532 : Claim 12 [2,2,2,6,7,6,13] := claimChunk [170363395,170363395,428643721,498710827,227404729,470013013,428564989,428564989,227404729,170009101] (by decide +kernel)
private def c12_533 : Claim 12 [2,2,2,6,7,6] := split 14 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_519⟩,c12_520⟩,c12_521⟩,c12_522⟩,c12_523⟩,c12_524⟩,c12_525⟩,c12_526⟩,c12_527⟩,c12_528⟩,c12_529⟩,c12_530⟩,c12_531⟩,c12_532⟩
private def c12_534 : Claim 12 [2,2,2,6,7,7] := claimChunk [11685,11685,11685,310585087,224570377,482850703,320146651,913239181,482850703,492412267,320225383,310585087,922800745,492412267,310663819,9933,827145739,310663819,227759023,486039349,486039349,227680291,224570377,234131941,485960617,224570377,492412267,234131941,234131941,170363395,428643721,428643721,240430501,428564989,224570377,428564989,234131941,224570377,224570377,498789559,211811419,211811419,9933,498789559,170363395,498710827,211811419,170363395,170363395,9933] (by decide +kernel)
private def c12_535 : Claim 12 [2,2,2,6,7,8] := claimChunk [11685,11685,11685,11685,224491645,2973,224570377,319792357,482850703,224216083,310230793,492412267,233777647,310309525,9933,826791445,310309525,2973,227759023,486039349,428643721,2973,227680291,224570377,205434127,224216083,170363395,428643721,428643721,240430501,428564989,224216083,428564989,1746515439791584317752,224216083,224216083,498789559,211811419,211811419,9933,492412267,167174749,211457125,167174749,9933] (by decide +kernel)
private def c12_536 : Claim 12 [2,2,2,6,7] := split 9 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_513⟩,c12_514⟩,c12_515⟩,c12_516⟩,c12_517⟩,c12_518⟩,c12_533⟩,c12_534⟩,c12_535⟩
private def c12_537 : Claim 12 [2,2,2,6] := split 8 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_475⟩,c12_476⟩,c12_491⟩,c12_492⟩,c12_493⟩,c12_504⟩,c12_512⟩,c12_536⟩
private def c12_538 : Claim 12 [2,2,2] := split 7 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨trivial,c12_421⟩,c12_422⟩,c12_441⟩,c12_442⟩,c12_460⟩,c12_474⟩,c12_537⟩
private def c12_539 : Claim 12 [2,2] := split 3 (by decide +kernel) ⟨⟨⟨trivial,c12_399⟩,c12_420⟩,c12_538⟩
private def c12_540 : Claim 12 [2,3,0] := claimChunk [39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39] (by decide +kernel)
private def c12_541 : Claim 12 [2,3,1] := claimChunk [93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93] (by decide +kernel)
private def c12_542 : Claim 12 [2,3,2,0] := claimChunk [93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93] (by decide +kernel)
private def c12_543 : Claim 12 [2,3,2,1] := claimChunk [938713519,508246309,249965983,1344,922770289,836676847,922770289,836676847,1344,913204351,913204351,827110909,913204351,913204351,227645461,485925787,485925787,2496,227645461,485925787,428530159,381,381,381,381,381,938713519,508246309,249965983,1533,922770289,836676847,922770289,836676847,1533,916392997,916392997,485925787,658112671,1533,913204351,913204351,827110909,913204351,913204351,227645461,485925787,485925787,9735,227645461,485925787,428530159] (by decide +kernel)
private def c12_544 : Claim 12 [2,3,2,2,0] := claimChunk [381,381,381,381,381,938595421,508128211,249847885,1533,922652191,836558749,922652191,836558749,1533,929029483,842936041,498562273,326375389,1533,922652191,836558749,922652191,922652191,836558749,498562273,498562273,240281947,9789,498562273,498562273,211584133] (by decide +kernel)
private def c12_545 : Claim 12 [2,3,2,2,1] := claimChunk [381,381,381,381,381,938713519,508246309,249965983,1533,922770289,836676847,922770289,836676847,1533,935524873,505057663,677244547,505057663,11037,913204351,913204351,827110909,913204351,913204351,2301,485925787,485925787,485925787,227645461,485925787,485925787,2685,227645461,485925787,428530159] (by decide +kernel)
private def c12_546 : Claim 12 [2,3,2,2,2,0] := claimChunk [327,327,327,327,327] (by decide +kernel)
private def c12_547 : Claim 12 [2,3,2,2,2,1] := claimChunk [938713519,508246309,249965983,1533,922770289,836676847,922770289,836676847] (by decide +kernel)
private def c12_548 : Claim 12 [2,3,2,2,2,2] := claimChunk [1533,935524873,505057663,677244547,505057663,1533,916392997,916392997,485925787,658112671,1533,913204351,913204351,827110909,913204351,913204351,2301,485925787,485925787,485925787,227645461,485925787,485925787,2631,227645461,485925787,428530159] (by decide +kernel)
private def c12_549 : Claim 12 [2,3,2,2,2,3] := claimChunk [573,573,573,573,573] (by decide +kernel)
private def c12_550 : Claim 12 [2,3,2,2,2,4] := claimChunk [1533,938595421,508128211,335941327,249847885,1533,1533,929029483,842936041,498562273,326375389,326375389,931155247,845061805,2301,500688037,242407711,242407711,500688037,328501153,500688037,242407711,242407711,500688037,213709897,213709897,7485] (by decide +kernel)
private def c12_551 : Claim 12 [2,3,2,2,2,5] := claimChunk [669,1533,1533,938713519,508246309,852620077,336059425,249965983,938713519,508246309,336059425,249965983,931273345,845179903,510372073,252091747,2631,252091747,500806135,328619251,510372073,242525809,510372073,508246309,242525809,252091747,7485] (by decide +kernel)
private def c12_552 : Claim 12 [2,3,2,2,2,6,0] := claimChunk [669,669,669,669] (by decide +kernel)
private def c12_553 : Claim 12 [2,3,2,2,2,6,1] := claimChunk [1533,938595421,508128211,852501979,335941327,249847885] (by decide +kernel)
private def c12_554 : Claim 12 [2,3,2,2,2,6,2] := claimChunk [938713519,680433193,508246309,852620077,852620077,364757239,9885,852620077,938595421,881317891,364757239,995991049] (by decide +kernel)
private def c12_555 : Claim 12 [2,3,2,2,2,6,3] := claimChunk [940721185,510253975,338067091,251973649] (by decide +kernel)
private def c12_556 : Claim 12 [2,3,2,2,2,6,4] := claimChunk [938713519,508246309,336059425,2631,326493487] (by decide +kernel)
private def c12_557 : Claim 12 [2,3,2,2,2,6,5] := claimChunk [938713519,680433193,508246309,510253975,843054139,510253975,843054139,242407711,852620077,251973649,843054139,336059425,251973649,336059425,938595421] (by decide +kernel)
private def c12_558 : Claim 12 [2,3,2,2,2,6,6] := claimChunk [682558957,510372073,845179903,510372073,845179903,931155247,252091747,9885,252091747,510253975] (by decide +kernel)
private def c12_559 : Claim 12 [2,3,2,2,2,6,7] := claimChunk [510372073,2877,510372073,510372073,929029483,328619251,252091747,9885,242525809] (by decide +kernel)
private def c12_560 : Claim 12 [2,3,2,2,2,6] := split 8 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_552⟩,c12_553⟩,c12_554⟩,c12_555⟩,c12_556⟩,c12_557⟩,c12_558⟩,c12_559⟩
private def c12_561 : Claim 12 [2,3,2,2,2] := split 7 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨trivial,c12_546⟩,c12_547⟩,c12_548⟩,c12_549⟩,c12_550⟩,c12_551⟩,c12_560⟩
private def c12_562 : Claim 12 [2,3,2,2] := split 3 (by decide +kernel) ⟨⟨⟨trivial,c12_544⟩,c12_545⟩,c12_561⟩
private def c12_563 : Claim 12 [2,3,2] := split 3 (by decide +kernel) ⟨⟨⟨trivial,c12_542⟩,c12_543⟩,c12_562⟩
private def c12_564 : Claim 12 [2,3,3,0] := claimChunk [938726641,508259431,249979105,1344,922783411,836689969,922783411,836689969,1344,913217473,913217473,827124031,913217473,913217473,227658583,485938909,485938909,2496,227658583,485938909,428543281] (by decide +kernel)
private def c12_565 : Claim 12 [2,3,3,1] := claimChunk [381,381,381,381,381,938608543,508141333,249861007,1533,922665313,836571871,922665313,836571871,1533,929042605,842949163,498575395,326388511,1533,922665313,836571871,922665313,922665313,836571871,498575395,498575395,240295069,9789,498575395,498575395,211597255] (by decide +kernel)
private def c12_566 : Claim 12 [2,3,3,2] := claimChunk [381,381,381,381,381,938726641,508259431,249979105,1533,922783411,836689969,922783411,836689969,1533,935537995,505070785,677257669,505070785,1317,913217473,913217473,827124031,913217473,913217473,2301,485938909,485938909,485938909,227658583,485938909,485938909,2685,227658583,485938909,428543281] (by decide +kernel)
private def c12_567 : Claim 12 [2,3,3,3,0,0] := claimChunk [381,381,381,381,381] (by decide +kernel)
private def c12_568 : Claim 12 [2,3,3,3,0,1] := claimChunk [938608543,508141333,249861007,1533,922665313,836571871,922665313,836571871] (by decide +kernel)
private def c12_569 : Claim 12 [2,3,3,3,0,2] := claimChunk [1533,938608543,508141333,335954449,249861007,1533,929042605,842949163,498575395,326388511,1533,922665313,836571871,922665313,922665313,836571871,2301,498575395,240295069,240295069,498575395,498575395,240295069,2685,498575395,498575395,211597255] (by decide +kernel)
private def c12_570 : Claim 12 [2,3,3,3,0,3] := claimChunk [11685,1533,1533,935537995,505070785,935537995,677257669,505070785,935537995,505070785,677257669,505070785,917469001,917469001,506133667,506133667,2685,506133667,487001791,659188675,506133667,487001791,506133667,246790459,487001791,506133667,7485] (by decide +kernel)
private def c12_571 : Claim 12 [2,3,3,3,0,4,0] := claimChunk [2469,11685,11685,11685] (by decide +kernel)
private def c12_572 : Claim 12 [2,3,3,3,0,4,1] := claimChunk [1533,935537995,505070785,935537995,677257669,505070785] (by decide +kernel)
private def c12_573 : Claim 12 [2,3,3,3,0,4,2] := claimChunk [849326455,332765803,246672361,849444553,849444553,361581715,2469,935419897,849444553,992815525,849444553,878142367] (by decide +kernel)
private def c12_574 : Claim 12 [2,3,3,3,0,4,3] := claimChunk [936600877,506133667,678320551,506133667] (by decide +kernel)
private def c12_575 : Claim 12 [2,3,3,3,0,4,4] := claimChunk [917469001,917469001,506133667,2685,506133667] (by decide +kernel)
private def c12_576 : Claim 12 [2,3,3,3,0,4,5] := claimChunk [487001791,659188675,659188675,506133667,487001791,506133667,916288021,487001791,849444553,506133667,916288021,332883901,506133667,677139571,849444553] (by decide +kernel)
private def c12_577 : Claim 12 [2,3,3,3,0,4,6] := claimChunk [333828685,314814907,831375559,247735243,917350903,831375559,247853341,2469,506015569,247853341] (by decide +kernel)
private def c12_578 : Claim 12 [2,3,3,3,0,4,7] := claimChunk [247735243,2877,313752025,247735243,830312677,314814907,247853341,2469,246790459] (by decide +kernel)
private def c12_579 : Claim 12 [2,3,3,3,0,4] := split 8 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_571⟩,c12_572⟩,c12_573⟩,c12_574⟩,c12_575⟩,c12_576⟩,c12_577⟩,c12_578⟩
private def c12_580 : Claim 12 [2,3,3,3,0] := split 5 (by decide +kernel) ⟨⟨⟨⟨⟨trivial,c12_567⟩,c12_568⟩,c12_569⟩,c12_570⟩,c12_579⟩
private def c12_581 : Claim 12 [2,3,3,3] := split 1 (by decide +kernel) ⟨trivial,c12_580⟩
private def c12_582 : Claim 12 [2,3,3] := split 4 (by decide +kernel) ⟨⟨⟨⟨trivial,c12_564⟩,c12_565⟩,c12_566⟩,c12_581⟩
private def c12_583 : Claim 12 [2,3,4,0] := claimChunk [938726641,508259431,249979105,1344,922783411,836689969,922783411,836689969,1344,913217473,913217473,827124031,913217473,913217473,227658583,485938909,485938909,2496,227658583,485938909,428543281] (by decide +kernel)
private def c12_584 : Claim 12 [2,3,4,1] := claimChunk [381,381,381,381,381,938608543,508141333,249861007,1533,922665313,836571871,922665313,836571871,1533,929042605,842949163,498575395,326388511,1533,922665313,836571871,922665313,922665313,836571871,498575395,498575395,240295069,2577,498575395,498575395,211597255] (by decide +kernel)
private def c12_585 : Claim 12 [2,3,4,2] := claimChunk [381,381,381,381,381,938713519,508246309,249965983,1533,922770289,836676847,922770289,836676847,1533,916392997,916392997,485925787,658112671,1533,913204351,913204351,827110909,913204351,913204351,227645461,485925787,485925787,2631,227645461,485925787,428530159] (by decide +kernel)
private def c12_586 : Claim 12 [2,3,4,3] := claimChunk [165,165,165,165,165,273,273,273,273,273,327,327,327,327,327,938726641,508259431,249979105,1533,922783411,836689969,922783411,836689969,1533,935537995,505070785,677257669,505070785,1533,916406119,916406119,485938909,658125793,1317,913217473,913217473,827124031,913217473,913217473,2193,485938909,485938909,485938909,227658583,485938909,485938909,2631,227658583,485938909,428543281] (by decide +kernel)
private def c12_587 : Claim 12 [2,3,4,4,0] := claimChunk [165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165] (by decide +kernel)
private def c12_588 : Claim 12 [2,3,4,4,1] := claimChunk [381,381,381,381,381,938713519,508246309,249965983,1533,922770289,836676847,922770289,836676847,1533,935524873,505057663,677244547,505057663,1533,916392997,916392997,485925787,658112671,1533,913204351,913204351,827110909,913204351,913204351,2193,485925787,485925787,485925787,227645461,485925787,485925787,2685,227645461,485925787,428530159] (by decide +kernel)
private def c12_589 : Claim 12 [2,3,4,4,2,0] := claimChunk [1533,938726641,508259431,336072547,249979105,1533,929160703,843067261,498693493,326506609,1533,922783411,836689969,922783411,922783411,836689969,2247,498693493,240413167,240413167,498693493,498693493,240413167,2685,498693493,498693493,211715353] (by decide +kernel)
private def c12_590 : Claim 12 [2,3,4,4,2,1] := claimChunk [11685,1533,1533,935537995,505070785,935537995,677257669,505070785,935537995,505070785,677257669,505070785,917469001,917469001,506133667,506133667,2685,506133667,487001791,659188675,506133667,487001791,506133667,246790459,487001791,506133667,7485] (by decide +kernel)
private def c12_591 : Claim 12 [2,3,4,4,2,2,0] := claimChunk [2469,11685,11685,11685] (by decide +kernel)
private def c12_592 : Claim 12 [2,3,4,4,2,2,1] := claimChunk [1425,935537995,505070785,935537995,677257669,505070785] (by decide +kernel)
private def c12_593 : Claim 12 [2,3,4,4,2,2,2] := claimChunk [938713519,508246309,2247,852620077,336059425,364757239] (by decide +kernel)
private def c12_594 : Claim 12 [2,3,4,4,2,2,3] := claimChunk [938713519,680433193,508246309,849444553,332883901,361581715,849444553,849444553,361581715,2469,852620077,849444553,881317891,849444553,878142367] (by decide +kernel)
private def c12_595 : Claim 12 [2,3,4,4,2,2,4] := claimChunk [936600877,506133667,678320551,506133667] (by decide +kernel)
private def c12_596 : Claim 12 [2,3,4,4,2,2,5] := claimChunk [917469001,917469001,506133667,506133667,2685,506133667] (by decide +kernel)
private def c12_597 : Claim 12 [2,3,4,4,2,2,6] := claimChunk [487001791,659188675,659188675,506133667,487001791,506133667,843054139,487001791,849444553,506133667,843054139,332883901,506133667,336059425,849444553] (by decide +kernel)
private def c12_598 : Claim 12 [2,3,4,4,2,2,7] := claimChunk [940839283,510372073,338185189,252091747] (by decide +kernel)
private def c12_599 : Claim 12 [2,3,4,4,2,2,8] := claimChunk [510372073,830312677,830312677,510372073,328619251,830312677,332883901,246790459,332883901,252091747,246790459,313752025,252091747,336059425,246790459] (by decide +kernel)
private def c12_600 : Claim 12 [2,3,4,4,2,2,9] := claimChunk [682558957,314814907,831375559,510372073,845179903,831375559,333946783,314814907,247853341,328619251,314814907,247853341,2469,252091747,247853341] (by decide +kernel)
private def c12_601 : Claim 12 [2,3,4,4,2,2,10] := claimChunk [510372073,2877,313752025,510372073,830312677,314814907,247853341,247853341,228721465,326493487,247853341,2469,246790459] (by decide +kernel)
private def c12_602 : Claim 12 [2,3,4,4,2,2] := split 11 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_591⟩,c12_592⟩,c12_593⟩,c12_594⟩,c12_595⟩,c12_596⟩,c12_597⟩,c12_598⟩,c12_599⟩,c12_600⟩,c12_601⟩
private def c12_603 : Claim 12 [2,3,4,4,2] := split 3 (by decide +kernel) ⟨⟨⟨trivial,c12_589⟩,c12_590⟩,c12_602⟩
private def c12_604 : Claim 12 [2,3,4,4] := split 3 (by decide +kernel) ⟨⟨⟨trivial,c12_587⟩,c12_588⟩,c12_603⟩
private def c12_605 : Claim 12 [2,3,4] := split 5 (by decide +kernel) ⟨⟨⟨⟨⟨trivial,c12_583⟩,c12_584⟩,c12_585⟩,c12_586⟩,c12_604⟩
private def c12_606 : Claim 12 [2,3,5,0] := claimChunk [381,381,381,381,381,938136151,507668941,249388615,1533,934947505,504480295,676667179,504480295,1533,938136151,507668941,852042709,249388615,1533,934947505,504480295,934947505,676667179,504480295,852042709,852042709,364179871,9789,852042709,880740523,364179871] (by decide +kernel)
private def c12_607 : Claim 12 [2,3,5,1,0,0] := claimChunk [11985,2769,11985,11985,11985] (by decide +kernel)
private def c12_608 : Claim 12 [2,3,5,1,0,1] := claimChunk [937899955,507432745,249152419,1533,937899955,507432745,335245861,249152419] (by decide +kernel)
private def c12_609 : Claim 12 [2,3,5,1,0,2] := claimChunk [1533,921956725,835863283,921956725,835863283,1533,928334017,842240575,497866807,325679923,1533,928334017,842240575,497866807,325679923,325679923,2301,921956725,921956725,950654539,670053691,928334017,957031831,9681,663676399,950654539,670053691] (by decide +kernel)
private def c12_610 : Claim 12 [2,3,5,1,0,3] := claimChunk [573,573,573,573,573] (by decide +kernel)
private def c12_611 : Claim 12 [2,3,5,1,0,4] := claimChunk [1533,934593211,504126001,676312885,504126001,1533,1533,934593211,504126001,934593211,676312885,504126001,934593211,504126001,2301,934593211,676312885,733708513,848499769,245845675,933530329,675250003,732645631,990925957,934593211,732645631,7485] (by decide +kernel)
private def c12_612 : Claim 12 [2,3,5,1,0,5] := claimChunk [669,1533,1533,915579433,915579433,485112223,657299107,657299107,934711309,504244099,676430983,504244099,934711309,504244099,915579433,676430983,9681,657299107,848617867,245963773,933648427,915579433,914516551,915579433,675368101,675368101,7485] (by decide +kernel)
private def c12_613 : Claim 12 [2,3,5,1,0,6,0] := claimChunk [669,669,669,669] (by decide +kernel)
private def c12_614 : Claim 12 [2,3,5,1,0,6,1] := claimChunk [1533,915461335,915461335,484994125,657181009,657181009] (by decide +kernel)
private def c12_615 : Claim 12 [2,3,5,1,0,6,2] := claimChunk [829485991,915579433,915579433,226831897,485112223,485112223,9885,226831897,312807241,485112223,427716595,829367893] (by decide +kernel)
private def c12_616 : Claim 12 [2,3,5,1,0,6,3] := claimChunk [934593211,504126001,676312885,504126001] (by decide +kernel)
private def c12_617 : Claim 12 [2,3,5,1,0,6,4] := claimChunk [915579433,915579433,504244099,9681,504244099] (by decide +kernel)
private def c12_618 : Claim 12 [2,3,5,1,0,6,5] := claimChunk [829485991,915579433,915579433,848499769,245963773,914398453,245963773,331939117,504244099,656118127,504244099,485112223,675250003,504244099,848499769] (by decide +kernel)
private def c12_619 : Claim 12 [2,3,5,1,0,6,6] := claimChunk [934711309,915579433,504244099,915579433,504244099,331939117,657299107,9885,676430983,934593211] (by decide +kernel)
private def c12_620 : Claim 12 [2,3,5,1,0,6,7] := claimChunk [848617867,2877,914516551,914516551,848499769,245963773,675368101,9885,675368101] (by decide +kernel)
private def c12_621 : Claim 12 [2,3,5,1,0,6] := split 8 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_613⟩,c12_614⟩,c12_615⟩,c12_616⟩,c12_617⟩,c12_618⟩,c12_619⟩,c12_620⟩
private def c12_622 : Claim 12 [2,3,5,1,0] := split 7 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨trivial,c12_607⟩,c12_608⟩,c12_609⟩,c12_610⟩,c12_611⟩,c12_612⟩,c12_621⟩
private def c12_623 : Claim 12 [2,3,5,1] := split 1 (by decide +kernel) ⟨trivial,c12_622⟩
private def c12_624 : Claim 12 [2,3,5,2] := claimChunk [381,381,381,381,381,938723725,508256515,249976189,1533,922780495,836687053,922780495,836687053,1533,916403203,916403203,485935993,658122877,1533,913214557,913214557,827121115,913214557,913214557,227655667,485935993,485935993,2631,227655667,485935993,428540365] (by decide +kernel)
private def c12_625 : Claim 12 [2,3,5,3] := claimChunk [381,381,381,381,381,327,327,327,327,327,938359225,507892015,249611689,1533,935170579,504703369,676890253,504703369,1533,922415995,836322553,922415995,836322553,1533,916038703,916038703,485571493,657758377,1533,916038703,916038703,485571493,657758377,657758377,2301,826756615,826756615,826756615,313384609,829945261,829945261,2631,310195963,826756615,313384609] (by decide +kernel)
private def c12_626 : Claim 12 [2,3,5,4,0] := claimChunk [938710603,508243393,249963067,1533,922767373,836673931,922767373,836673931,1533,916390081,916390081,485922871,658109755,1533,913201435,913201435,827107993,913201435,913201435,227642545,485922871,485922871,9789,227642545,485922871,428527243] (by decide +kernel)
private def c12_627 : Claim 12 [2,3,5,4,1] := claimChunk [381,381,381,381,381,938359225,507892015,249611689,1533,935170579,504703369,676890253,504703369,1533,922415995,836322553,922415995,836322553,1533,916038703,916038703,485571493,657758377,1533,916038703,916038703,485571493,657758377,657758377,2301,826756615,826756615,826756615,313384609,829945261,829945261,2685,310195963,826756615,313384609] (by decide +kernel)
private def c12_628 : Claim 12 [2,3,5,4,2] := claimChunk [938723725,508256515,249976189,1533,922780495,836687053,922780495,836687053,573,573,573,573,573,1533,935535079,505067869,677254753,505067869,1533,1533,916403203,916403203,485935993,658122877,658122877,917466085,917466085,2301,486998875,486998875,486998875,486998875,659185759,486998875,486998875,486998875,486998875,429603247,429603247,7485] (by decide +kernel)
private def c12_629 : Claim 12 [2,3,5,4,3,0] := claimChunk [1533,938723725,508256515,336069631,249976189,1533,929157787,843064345,498690577,326503693,1533,922780495,836687053,922780495,922780495,836687053,2247,498690577,240410251,240410251,498690577,498690577,240410251,2685,498690577,498690577,211712437] (by decide +kernel)
private def c12_630 : Claim 12 [2,3,5,4,3,1] := claimChunk [1533,938359225,507892015,335705131,249611689,1533,1533,938359225,507892015,852265783,335705131,249611689,939422107,508954897,2247,853328665,336768013,365465827,853328665,250674571,853328665,336768013,365465827,882026479,365465827,365465827,7485] (by decide +kernel)
private def c12_631 : Claim 12 [2,3,5,4,3,2] := claimChunk [1533,1533,1533,928793287,842699845,498326077,326139193,326139193,938359225,507892015,335705131,249611689,939422107,508954897,843762727,336768013,2685,327202075,853328665,250674571,853328665,336768013,843762727,842699845,336768013,336768013,7485] (by decide +kernel)
private def c12_632 : Claim 12 [2,3,5,4,3,3,0] := claimChunk [941190661,510723451,338536567,252443125] (by decide +kernel)
private def c12_633 : Claim 12 [2,3,5,4,3,3,1] := claimChunk [1533,935535079,505067869,935535079,677254753,505067869] (by decide +kernel)
private def c12_634 : Claim 12 [2,3,5,4,3,3,2] := claimChunk [928793287,842699845,2247,498326077,240045751,240045751] (by decide +kernel)
private def c12_635 : Claim 12 [2,3,5,4,3,3,3] := claimChunk [928793287,928793287,842699845,849441637,332880985,361578799,498326077,498326077,240045751,501157513,498326077,849441637,498326077,211347937,878139451] (by decide +kernel)
private def c12_636 : Claim 12 [2,3,5,4,3,3,4] := claimChunk [936597961,506130751,678317635,506130751] (by decide +kernel)
private def c12_637 : Claim 12 [2,3,5,4,3,3,5] := claimChunk [928793287,842699845,507892015,249611689,2685,249611689] (by decide +kernel)
private def c12_638 : Claim 12 [2,3,5,4,3,3,6] := claimChunk [928793287,928793287,842699845,506130751,507892015,506130751,507892015,486998875,507892015,506130751,507892015,240045751,506130751,249611689,849441637] (by decide +kernel)
private def c12_639 : Claim 12 [2,3,5,4,3,3,7] := claimChunk [939422107,508954897,336768013,250674571] (by decide +kernel)
private def c12_640 : Claim 12 [2,3,5,4,3,3,8] := claimChunk [853328665,843762727,250674571,843762727,250674571,830309761,336768013,250674571,335705131,327202075,249611689,313749109,336768013,335705131,246787543] (by decide +kernel)
private def c12_641 : Claim 12 [2,3,5,4,3,3,9] := claimChunk [939422107,843762727,508954897,843762727,508954897,831372643,333943867,336768013,247850425,250674571,314811991,327202075,338536567,336768013,247850425] (by decide +kernel)
private def c12_642 : Claim 12 [2,3,5,4,3,3,10] := claimChunk [853328665,2877,843762727,843762727,830309761,250674571,247850425,247850425,336768013,335705131,336768013,328970629,336768013] (by decide +kernel)
private def c12_643 : Claim 12 [2,3,5,4,3,3] := split 11 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_632⟩,c12_633⟩,c12_634⟩,c12_635⟩,c12_636⟩,c12_637⟩,c12_638⟩,c12_639⟩,c12_640⟩,c12_641⟩,c12_642⟩
private def c12_644 : Claim 12 [2,3,5,4,3] := split 4 (by decide +kernel) ⟨⟨⟨⟨trivial,c12_629⟩,c12_630⟩,c12_631⟩,c12_643⟩
private def c12_645 : Claim 12 [2,3,5,4] := split 4 (by decide +kernel) ⟨⟨⟨⟨trivial,c12_626⟩,c12_627⟩,c12_628⟩,c12_644⟩
private def c12_646 : Claim 12 [2,3,5,5,0] := claimChunk [938723725,508256515,249976189,1533,922780495,836687053,922780495,836687053,573,573,573,573,573,1533,935535079,505067869,677254753,505067869,1125,1533,916403203,916403203,485935993,658122877,658122877,917466085,917466085,2301,486998875,486998875,486998875,486998875,659185759,486998875,486998875,486998875,486998875,429603247,429603247,7485] (by decide +kernel)
private def c12_647 : Claim 12 [2,3,5,5,1] := claimChunk [465,465,465,465,465,465,465,465,465,465,465,465,465,465,465,465,465,465,465,465,465,465,465,465,465,465] (by decide +kernel)
private def c12_648 : Claim 12 [2,3,5,5,2,0] := claimChunk [11985,2769,11985,11985,11985] (by decide +kernel)
private def c12_649 : Claim 12 [2,3,5,5,2,1] := claimChunk [1533,938726641,508259431,336072547,249979105] (by decide +kernel)
private def c12_650 : Claim 12 [2,3,5,5,2,2] := claimChunk [1533,1125,1533,929160703,843067261,498693493,326506609,326506609] (by decide +kernel)
private def c12_651 : Claim 12 [2,3,5,5,2,3] := claimChunk [940849489,510382279,338195395,252101953,1533,931283551,845190109,500816341,328629457,328629457,929160703,843067261,2247,498693493,240413167,240413167,929160703,929160703,843067261,500816341,242536015,242536015,498693493,498693493,240413167,500816341,498693493,213838201,498693493,211715353,7377] (by decide +kernel)
private def c12_652 : Claim 12 [2,3,5,5,2,4] := claimChunk [1533,938372347,507905137,852278905,249624811] (by decide +kernel)
private def c12_653 : Claim 12 [2,3,5,5,2,5] := claimChunk [1533,935183701,504716491,935183701,676903375,504716491,2247,852278905,335718253,364416067,852278905,852278905,364416067,2877,852278905,880976719,364416067] (by decide +kernel)
private def c12_654 : Claim 12 [2,3,5,5,2,6] := claimChunk [1533,938726641,508259431,852633199,249979105] (by decide +kernel)
private def c12_655 : Claim 12 [2,3,5,5,2,7] := claimChunk [1533,940849489,510382279,854756047,338195395,252101953,935183701,504716491,935183701,676903375,504716491,938726641,508259431,852633199,852278905,249979105,513570925,249979105,335718253,938726641,852278905,508259431,255290599,508259431,335718253,852633199,2877,852278905,255290599,852278905,249979105] (by decide +kernel)
private def c12_656 : Claim 12 [2,3,5,5,2,8] := claimChunk [941203783,510736573,2247,855110341,338549689,367247503,944392429,513925219,935537995,505070785,935537995,513925219,505070785,513925219,505070785,338549689,852633199,336072547,249979105,852633199,341738335,336072547,255644893,249979105,7377,2877,852633199,255644893,255644893,336072547,332883901] (by decide +kernel)
private def c12_657 : Claim 12 [2,3,5,5,2,9] := claimChunk [855110341,252456247,855110341,338549689,367247503,883808155,367247503,367247503,7581,858298987,255644893,505070785,505070785,246436165,505070785,246436165,338549689,677257669,855110341,255644893,505070785,505070785,7581,852278905,335718253,249624811,336072547,336072547,249979105,7377,852278905,336072547,849090259,336072547,335718253,338195395,332529607,249979105,338195395,246436165,852278905,7581,341738335,341384041,336072547,249979105] (by decide +kernel)
private def c12_658 : Claim 12 [2,3,5,5,2] := split 10 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_648⟩,c12_649⟩,c12_650⟩,c12_651⟩,c12_652⟩,c12_653⟩,c12_654⟩,c12_655⟩,c12_656⟩,c12_657⟩
private def c12_659 : Claim 12 [2,3,5,5] := split 3 (by decide +kernel) ⟨⟨⟨trivial,c12_646⟩,c12_647⟩,c12_658⟩
private def c12_660 : Claim 12 [2,3,5,6,0,0] := claimChunk [1533,935535079,505067869,677254753,505067869,11109,913214557,913214557,827121115,913214557,913214557,2301,485935993,485935993,485935993,227655667,485935993,485935993,2685,227655667,485935993,428540365] (by decide +kernel)
private def c12_661 : Claim 12 [2,3,5,6,0,1] := claimChunk [1533,935535079,505067869,677254753,505067869,1533,1533,916403203,916403203,485935993,658122877,658122877,917466085,917466085,2301,486998875,486998875,486998875,486998875,659185759,486998875,486998875,486998875,486998875,429603247,429603247,7485] (by decide +kernel)
private def c12_662 : Claim 12 [2,3,5,6,0,2,0] := claimChunk [936597961,506130751,678317635,506130751] (by decide +kernel)
private def c12_663 : Claim 12 [2,3,5,6,0,2,1] := claimChunk [1533,917466085,917466085,486998875,659185759,659185759] (by decide +kernel)
private def c12_664 : Claim 12 [2,3,5,6,0,2,2] := claimChunk [917466085,917466085,2301,486998875,486998875,486998875] (by decide +kernel)
private def c12_665 : Claim 12 [2,3,5,6,0,2,3] := claimChunk [486998875,659185759,659185759,486998875,486998875,486998875,849428515,849428515,361565677,486998875,429603247,429603247,868573513,352012861,868573513] (by decide +kernel)
private def c12_666 : Claim 12 [2,3,5,6,0,2,4] := claimChunk [1893,1893,1893,1893] (by decide +kernel)
private def c12_667 : Claim 12 [2,3,5,6,0,2,5] := claimChunk [11109,830296639,830296639,801611947,801611947,801611947,332867863,246774421,332867863,285051295,285051295,285051295,294617233,294617233,122430349] (by decide +kernel)
private def c12_668 : Claim 12 [2,3,5,6,0,2,6] := claimChunk [11109,314798869,831359521,286114177,802674829,802674829,333930745,314798869,286114177,286114177,286114177,247837303,295680115,123493231,123493231] (by decide +kernel)
private def c12_669 : Claim 12 [2,3,5,6,0,2,7] := claimChunk [11109,2877,313735987,285051295,801611947,801611947,247837303,285051295,285051295,285051295,247837303,286114177,113927293] (by decide +kernel)
private def c12_670 : Claim 12 [2,3,5,6,0,2] := split 8 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_662⟩,c12_663⟩,c12_664⟩,c12_665⟩,c12_666⟩,c12_667⟩,c12_668⟩,c12_669⟩
private def c12_671 : Claim 12 [2,3,5,6,0] := split 3 (by decide +kernel) ⟨⟨⟨trivial,c12_660⟩,c12_661⟩,c12_670⟩
private def c12_672 : Claim 12 [2,3,5,6,1,0] := claimChunk [11985,2769,11985,11985,11985] (by decide +kernel)
private def c12_673 : Claim 12 [2,3,5,6,1,1] := claimChunk [1533,938713519,508246309,336059425,249965983] (by decide +kernel)
private def c12_674 : Claim 12 [2,3,5,6,1,2] := claimChunk [1533,1533,1533,929147581,843054139,498680371,326493487,326493487] (by decide +kernel)
private def c12_675 : Claim 12 [2,3,5,6,1,3] := claimChunk [940836367,510369157,338182273,252088831,1533,931270429,845176987,500803219,328616335,328616335,929147581,843054139,2301,498680371,240400045,240400045,929147581,929147581,843054139,500803219,242522893,242522893,498680371,498680371,240400045,500803219,498680371,213825079,498680371,211702231,7377] (by decide +kernel)
private def c12_676 : Claim 12 [2,3,5,6,1,4] := claimChunk [1533,938359225,507892015,852265783,249611689] (by decide +kernel)
private def c12_677 : Claim 12 [2,3,5,6,1,5] := claimChunk [1533,935170579,504703369,935170579,676890253,504703369,2301,852265783,335705131,364402945,852265783,852265783,364402945,2877,852265783,880963597,364402945] (by decide +kernel)
private def c12_678 : Claim 12 [2,3,5,6,1,6] := claimChunk [1533,938713519,508246309,852620077,249965983] (by decide +kernel)
private def c12_679 : Claim 12 [2,3,5,6,1,7] := claimChunk [1533,940836367,510369157,854742925,338182273,252088831,935170579,504703369,935170579,676890253,504703369,938713519,508246309,852620077,852265783,249965983,513557803,249965983,335705131,938713519,852265783,508246309,255277477,508246309,335705131,852620077,2877,852265783,255277477,852265783,249965983] (by decide +kernel)
private def c12_680 : Claim 12 [2,3,5,6,1,8] := claimChunk [941190661,510723451,2301,855097219,338536567,367234381,944379307,513912097,935524873,505057663,935524873,513912097,505057663,513912097,505057663,338536567,852620077,336059425,249965983,852620077,341725213,336059425,255631771,249965983,7377,2877,852620077,255631771,255631771,336059425,332870779] (by decide +kernel)
private def c12_681 : Claim 12 [2,3,5,6,1,9] := claimChunk [855097219,252443125,855097219,338536567,367234381,883795033,367234381,367234381,7581,858285865,255631771,505057663,505057663,246423043,505057663,246423043,338536567,677244547,855097219,255631771,505057663,505057663,7581,852265783,335705131,249611689,336059425,336059425,249965983,7377,852265783,336059425,849077137,336059425,335705131,338182273,332516485,249965983,338182273,246423043,852265783,7581,341725213,341370919,336059425,249965983] (by decide +kernel)
private def c12_682 : Claim 12 [2,3,5,6,1] := split 10 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_672⟩,c12_673⟩,c12_674⟩,c12_675⟩,c12_676⟩,c12_677⟩,c12_678⟩,c12_679⟩,c12_680⟩,c12_681⟩
private def c12_683 : Claim 12 [2,3,5,6,2,0] := claimChunk [1479,2769,11985,11985,11985,11985,11985,11985,11985,11985,11985,11985,11985,11985,11985,11985,11985] (by decide +kernel)
private def c12_684 : Claim 12 [2,3,5,6,2,1] := claimChunk [938713519,508246309,336059425,249965983,1479,938726641,508259431,852633199,336072547,249979105,931270429,845176987,2301,500803219,242522893,242522893,500803219,328616335,328616335,938726641,680446315,737841943,938726641,938726641,737841943,1005675085,747394759,938726641,1005675085,938726641,996122269] (by decide +kernel)
private def c12_685 : Claim 12 [2,3,5,6,2,2] := claimChunk [929147581,843054139,2301,498680371,240400045,240400045,1893,1893,1893,1893,11109,929160703,929160703,957845395,957845395,929160703,680446315,508259431,680446315,699565069,508259431,670880377,718696945,718696945,508259431] (by decide +kernel)
private def c12_686 : Claim 12 [2,3,5,6,2,3,0] := claimChunk [498680371,326493487,326493487,498680371,240400045,240400045,940849489,940849489,739964791,498680371,211702231,211702231,1007797933,940849489,998245117] (by decide +kernel)
private def c12_687 : Claim 12 [2,3,5,6,2,3,1] := claimChunk [11109,931283551,931283551,959968243,959968243,931283551,682569163,510382279,682569163,701687917,510382279,673003225,720819793,720819793,510382279] (by decide +kernel)
private def c12_688 : Claim 12 [2,3,5,6,2,3,2] := claimChunk [11109,670880377,929160703,699565069,957845395,929160703,680446315,670880377,508259431,699565069,670880377,508259431,718696945,632603503,508259431] (by decide +kernel)
private def c12_689 : Claim 12 [2,3,5,6,2,3,3] := claimChunk [11109,2769,670880377,673003225,699565069,929160703,957845395,701687917,929160703,931283551,680446315,699565069,670880377,699565069,508259431,701687917,670880377,510382279,718696945,508259431,632603503,508259431] (by decide +kernel)
private def c12_690 : Claim 12 [2,3,5,6,2,3] := split 4 (by decide +kernel) ⟨⟨⟨⟨trivial,c12_686⟩,c12_687⟩,c12_688⟩,c12_689⟩
private def c12_691 : Claim 12 [2,3,5,6,2,4] := claimChunk [1479,938726641,508259431,852633199,336072547,249979105,2301,935537995,677257669,734653297,938726641,938726641,737841943,2877,935537995,992933623,938726641] (by decide +kernel)
private def c12_692 : Claim 12 [2,3,5,6,2,5] := claimChunk [1479,938359225,507892015,852265783,335705131,249611689,944038135,513570925,513570925,935537995,677257669,992566207,734285881,677257669,341384041,938726641,938726641,995754853,995754853,680446315,255290599,2877,935537995,992566207,935537995,938726641] (by decide +kernel)
private def c12_693 : Claim 12 [2,3,5,6,2,6] := claimChunk [935183701,504716491,2301,935183701,676903375,734299003,944379307,513912097,938726641,508259431,852633199,513912097,249979105,880976719,249979105,364416067,935537995,677257669,505070785,938726641,341725213,680446315,880976719,508259431,1053163603,2877,935537995,255631771,880976719,677257669,680446315] (by decide +kernel)
private def c12_694 : Claim 12 [2,3,5,6,2,7,0] := claimChunk [849090259,332529607,246436165] (by decide +kernel)
private def c12_695 : Claim 12 [2,3,5,6,2,7,1] := claimChunk [852265783,335705131,364402945] (by decide +kernel)
private def c12_696 : Claim 12 [2,3,5,6,2,7,2] := claimChunk [935183701,935183701,734299003] (by decide +kernel)
private def c12_697 : Claim 12 [2,3,5,6,2,7,3] := claimChunk [880963597,935183701,364402945,992579329,734299003,998245117] (by decide +kernel)
private def c12_698 : Claim 12 [2,3,5,6,2,7,4] := claimChunk [858285865,341725213,255631771] (by decide +kernel)
private def c12_699 : Claim 12 [2,3,5,6,2,7,5] := claimChunk [508259431,508259431,682569163,508259431,364416067,364416067] (by decide +kernel)
private def c12_700 : Claim 12 [2,3,5,6,2,7,6] := claimChunk [336072547,249979105,940849489,249979105,992566207,734285881] (by decide +kernel)
private def c12_701 : Claim 12 [2,3,5,6,2,7,7] := claimChunk [336072547,880976719,364416067,249979105,992566207,992566207,734285881,249979105,2265519717932382002480,940849489] (by decide +kernel)
private def c12_702 : Claim 12 [2,3,5,6,2,7,8] := claimChunk [944038135,685757809,513570925] (by decide +kernel)
private def c12_703 : Claim 12 [2,3,5,6,2,7,9] := claimChunk [677257669,677257669,682569163,505070785,877788073,1049974957] (by decide +kernel)
private def c12_704 : Claim 12 [2,3,5,6,2,7,10] := claimChunk [855097219,677257669,685757809,677257669,992566207,992566207,1078659649,505070785,1049974957,1049974957] (by decide +kernel)
private def c12_705 : Claim 12 [2,3,5,6,2,7,11] := claimChunk [938726641,680446315,508259431] (by decide +kernel)
private def c12_706 : Claim 12 [2,3,5,6,2,7,12] := claimChunk [338536567,935537995,938726641,880976719,677257669,680446315,513570925,1081848295,505070785,508259431] (by decide +kernel)
private def c12_707 : Claim 12 [2,3,5,6,2,7,13] := claimChunk [341725213,938726641,944038135,880976719,1053163603,680446315,1081848295,1081848295,1081848295,508259431] (by decide +kernel)
private def c12_708 : Claim 12 [2,3,5,6,2,7] := split 14 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_694⟩,c12_695⟩,c12_696⟩,c12_697⟩,c12_698⟩,c12_699⟩,c12_700⟩,c12_701⟩,c12_702⟩,c12_703⟩,c12_704⟩,c12_705⟩,c12_706⟩,c12_707⟩
private def c12_709 : Claim 12 [2,3,5,6,2,8] := claimChunk [2301,935537995,505070785,935537995,677257669,505070785,852633199,852633199,364770361,11109,852633199,881331013,364770361] (by decide +kernel)
private def c12_710 : Claim 12 [2,3,5,6,2,9] := claimChunk [944038135,685757809,743153437,505070785,505070785,246436165,505070785,246436165,685757809,852265783,335705131,249611689,677257669,677257669,676903375,505070785,504716491,1055640745,852265783,677257669,685757809,677257669,335705131,676903375,1055640745,505070785,676903375,1084325437,849090259,849090259,361227421,11109,935170579,849090259,992566207,849090259,877788073,852633199,852633199,364770361,11109,852278905,852633199,938359225,849444553,857944693,852633199,849444553,364770361,361581715,11109,852278905,938359225,852633199,857944693,944025013,852633199,880976719,995754853,364770361] (by decide +kernel)
private def c12_711 : Claim 12 [2,3,5,6,2,10] := claimChunk [944392429,944392429,743507731,332883901,246790459,944392429,246790459,998586289,686112103,336059425,336059425,686112103,249965983,513925219,1055995039,935537995,677257669,505070785,336059425,935537995,686112103,336059425,677257669,1055995039,513925219,336059425,505070785,1084679731,858298987,858298987,370436149,849444553,849444553,361581715,11109,855110341,935524873,941190661,849444553,858298987,935524873,849444553,734640175,361581715,11109,852633199,938713519,881331013,364770361,996109147,11109,2769,852633199,858298987,938713519,944379307,881331013,938713519,364770361,996109147] (by decide +kernel)
private def c12_712 : Claim 12 [2,3,5,6,2,11] := claimChunk [2973,944038135,1001433763,944392429,246790459,2973,246790459,246790459,944038135,944392429,2973,335705131,249965983,249965983,883808155,686112103,335705131,944038135,677257669,335705131,505070785,676903375,505070785,335705131,513570925,504716491,11109,858298987,886996801,370436149,11109,855110341,849090259,941190661,935170579,849444553,849090259,332883901,332883901,734285881,11109,852278905,938359225,880976719,364416067,995754853,11109,2769,849090259,935170579,364770361,364770361,938713519] (by decide +kernel)
private def c12_713 : Claim 12 [2,3,5,6,2] := split 12 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_683⟩,c12_684⟩,c12_685⟩,c12_690⟩,c12_691⟩,c12_692⟩,c12_693⟩,c12_708⟩,c12_709⟩,c12_710⟩,c12_711⟩,c12_712⟩
private def c12_714 : Claim 12 [2,3,5,6] := split 3 (by decide +kernel) ⟨⟨⟨trivial,c12_671⟩,c12_682⟩,c12_713⟩
private def c12_715 : Claim 12 [2,3,5] := split 7 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨trivial,c12_606⟩,c12_623⟩,c12_624⟩,c12_625⟩,c12_645⟩,c12_659⟩,c12_714⟩
private def c12_716 : Claim 12 [2,3] := split 6 (by decide +kernel) ⟨⟨⟨⟨⟨⟨trivial,c12_540⟩,c12_541⟩,c12_563⟩,c12_582⟩,c12_605⟩,c12_715⟩
private def c12_717 : Claim 12 [2,4,0,0,0] := claimChunk [39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39] (by decide +kernel)
private def c12_718 : Claim 12 [2,4,0,0,1] := claimChunk [39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39] (by decide +kernel)
private def c12_719 : Claim 12 [2,4,0,0,2] := claimChunk [39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39] (by decide +kernel)
private def c12_720 : Claim 12 [2,4,0,0,3,0] := claimChunk [39,39,39,39,39] (by decide +kernel)
private def c12_721 : Claim 12 [2,4,0,0,3,1] := claimChunk [39,39,39,39,39,39,39,39] (by decide +kernel)
private def c12_722 : Claim 12 [2,4,0,0,3,2] := claimChunk [39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39] (by decide +kernel)
private def c12_723 : Claim 12 [2,4,0,0,3,3] := claimChunk [39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39] (by decide +kernel)
private def c12_724 : Claim 12 [2,4,0,0,3,4,0] := claimChunk [39,39,39,39] (by decide +kernel)
private def c12_725 : Claim 12 [2,4,0,0,3,4,1] := claimChunk [39,39,39,39,39,39] (by decide +kernel)
private def c12_726 : Claim 12 [2,4,0,0,3,4,2] := claimChunk [39,39,39,39,39,39,39,39,39,39,39,39] (by decide +kernel)
private def c12_727 : Claim 12 [2,4,0,0,3,4,3] := claimChunk [39,39,39,39] (by decide +kernel)
private def c12_728 : Claim 12 [2,4,0,0,3,4,4] := claimChunk [39,39,39,39,39] (by decide +kernel)
private def c12_729 : Claim 12 [2,4,0,0,3,4,5] := claimChunk [39,39,39,39,39,39,39,39,39,39,39,39,39,39,39] (by decide +kernel)
private def c12_730 : Claim 12 [2,4,0,0,3,4,6] := claimChunk [39,39,39,39,39,39,39,39,39,39] (by decide +kernel)
private def c12_731 : Claim 12 [2,4,0,0,3,4,7] := claimChunk [39,39,39,39,39,39,39,39,39] (by decide +kernel)
private def c12_732 : Claim 12 [2,4,0,0,3,4] := split 8 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_724⟩,c12_725⟩,c12_726⟩,c12_727⟩,c12_728⟩,c12_729⟩,c12_730⟩,c12_731⟩
private def c12_733 : Claim 12 [2,4,0,0,3] := split 5 (by decide +kernel) ⟨⟨⟨⟨⟨trivial,c12_720⟩,c12_721⟩,c12_722⟩,c12_723⟩,c12_732⟩
private def c12_734 : Claim 12 [2,4,0,0] := split 4 (by decide +kernel) ⟨⟨⟨⟨trivial,c12_717⟩,c12_718⟩,c12_719⟩,c12_733⟩
private def c12_735 : Claim 12 [2,4,0] := split 1 (by decide +kernel) ⟨trivial,c12_734⟩
private def c12_736 : Claim 12 [2,4,1,0] := claimChunk [93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93,93] (by decide +kernel)
private def c12_737 : Claim 12 [2,4,1,1] := claimChunk [938713519,508246309,249965983,1344,922770289,836676847,922770289,836676847,1344,913204351,913204351,827110909,913204351,913204351,227645461,485925787,485925787,2496,227645461,485925787,428530159,381,381,381,381,381,938713519,508246309,249965983,1533,922770289,836676847,922770289,836676847,1533,916392997,916392997,485925787,658112671,1533,913204351,913204351,827110909,913204351,913204351,227645461,485925787,485925787,9789,227645461,485925787,428530159] (by decide +kernel)
private def c12_738 : Claim 12 [2,4,1,2,0] := claimChunk [381,381,381,381,381,938595421,508128211,249847885,1533,922652191,836558749,922652191,836558749,1533,929029483,842936041,498562273,326375389,1533,922652191,836558749,922652191,922652191,836558749,498562273,498562273,240281947,9789,498562273,498562273,211584133] (by decide +kernel)
private def c12_739 : Claim 12 [2,4,1,2,1] := claimChunk [381,381,381,381,381,938713519,508246309,249965983,1533,922770289,836676847,922770289,836676847,1533,935524873,505057663,677244547,505057663,11037,913204351,913204351,827110909,913204351,913204351,2301,485925787,485925787,485925787,227645461,485925787,485925787,2685,227645461,485925787,428530159] (by decide +kernel)
private def c12_740 : Claim 12 [2,4,1,2,2,0] := claimChunk [381,381,381,381,381] (by decide +kernel)
private def c12_741 : Claim 12 [2,4,1,2,2,1] := claimChunk [938713519,508246309,249965983,1533,922770289,836676847,922770289,836676847] (by decide +kernel)
private def c12_742 : Claim 12 [2,4,1,2,2,2] := claimChunk [1533,935524873,505057663,677244547,505057663,1533,916392997,916392997,485925787,658112671,1533,913204351,913204351,827110909,913204351,913204351,2301,485925787,485925787,485925787,227645461,485925787,485925787,2685,227645461,485925787,428530159] (by decide +kernel)
private def c12_743 : Claim 12 [2,4,1,2,2,3] := claimChunk [573,573,573,573,573] (by decide +kernel)
private def c12_744 : Claim 12 [2,4,1,2,2,4] := claimChunk [1533,938595421,508128211,335941327,249847885,1533,1533,929029483,842936041,498562273,326375389,326375389,931155247,845061805,2301,500688037,242407711,242407711,500688037,328501153,500688037,242407711,242407711,500688037,213709897,213709897,7485] (by decide +kernel)
private def c12_745 : Claim 12 [2,4,1,2,2,5] := claimChunk [669,1533,1533,938713519,508246309,852620077,336059425,249965983,938713519,508246309,336059425,249965983,931273345,845179903,510372073,252091747,2685,252091747,500806135,328619251,510372073,242525809,510372073,508246309,242525809,252091747,7485] (by decide +kernel)
private def c12_746 : Claim 12 [2,4,1,2,2,6,0] := claimChunk [669,669,669,669] (by decide +kernel)
private def c12_747 : Claim 12 [2,4,1,2,2,6,1] := claimChunk [1533,938595421,508128211,852501979,335941327,249847885] (by decide +kernel)
private def c12_748 : Claim 12 [2,4,1,2,2,6,2] := claimChunk [938713519,680433193,508246309,852620077,852620077,364757239,9885,852620077,938595421,881317891,364757239,995991049] (by decide +kernel)
private def c12_749 : Claim 12 [2,4,1,2,2,6,3] := claimChunk [940721185,510253975,338067091,251973649] (by decide +kernel)
private def c12_750 : Claim 12 [2,4,1,2,2,6,4] := claimChunk [938713519,508246309,336059425,2685,326493487] (by decide +kernel)
private def c12_751 : Claim 12 [2,4,1,2,2,6,5] := claimChunk [938713519,680433193,508246309,510253975,843054139,510253975,843054139,242407711,852620077,251973649,843054139,336059425,251973649,336059425,938595421] (by decide +kernel)
private def c12_752 : Claim 12 [2,4,1,2,2,6,6] := claimChunk [682558957,510372073,845179903,510372073,845179903,931155247,252091747,9885,252091747,510253975] (by decide +kernel)
private def c12_753 : Claim 12 [2,4,1,2,2,6,7] := claimChunk [510372073,2877,510372073,510372073,929029483,328619251,252091747,9885,242525809] (by decide +kernel)
private def c12_754 : Claim 12 [2,4,1,2,2,6] := split 8 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_746⟩,c12_747⟩,c12_748⟩,c12_749⟩,c12_750⟩,c12_751⟩,c12_752⟩,c12_753⟩
private def c12_755 : Claim 12 [2,4,1,2,2] := split 7 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨trivial,c12_740⟩,c12_741⟩,c12_742⟩,c12_743⟩,c12_744⟩,c12_745⟩,c12_754⟩
private def c12_756 : Claim 12 [2,4,1,2] := split 3 (by decide +kernel) ⟨⟨⟨trivial,c12_738⟩,c12_739⟩,c12_755⟩
private def c12_757 : Claim 12 [2,4,1] := split 3 (by decide +kernel) ⟨⟨⟨trivial,c12_736⟩,c12_737⟩,c12_756⟩
private def c12_758 : Claim 12 [2,4,2,0,0] := claimChunk [381,381,381,381,381,938122867,507655657,249375331,1533,934934221,504467011,676653895,504467011,1533,938122867,507655657,852029425,249375331,1533,934934221,504467011,934934221,676653895,504467011,852029425,852029425,364166587,9789,852029425,880727239,364166587] (by decide +kernel)
private def c12_759 : Claim 12 [2,4,2,0,1] := claimChunk [381,381,381,381,381,938359063,507891853,249611527,1533,935170417,504703207,676890091,504703207,1533,922415833,836322391,922415833,836322391,11037,916038541,916038541,485571331,657758215,657758215,2301,826756453,826756453,826756453,313384447,829945099,829945099,2685,310195801,826756453,313384447] (by decide +kernel)
private def c12_760 : Claim 12 [2,4,2,0,2,0] := claimChunk [381,381,381,381,381] (by decide +kernel)
private def c12_761 : Claim 12 [2,4,2,0,2,1] := claimChunk [938359063,507891853,249611527,1533,935170417,504703207,676890091,504703207] (by decide +kernel)
private def c12_762 : Claim 12 [2,4,2,0,2,2] := claimChunk [1533,922415833,836322391,922415833,836322391,1533,916038541,916038541,485571331,657758215,1533,916038541,916038541,485571331,657758215,657758215,2301,826756453,826756453,826756453,313384447,829945099,829945099,2685,310195801,826756453,313384447] (by decide +kernel)
private def c12_763 : Claim 12 [2,4,2,0,2,3] := claimChunk [573,573,573,573,573] (by decide +kernel)
private def c12_764 : Claim 12 [2,4,2,0,2,4] := claimChunk [1533,938122867,507655657,335468773,249375331,1533,1533,938122867,507655657,852029425,335468773,249375331,939185749,508718539,2301,853092307,336531655,365229469,853092307,250438213,853092307,336531655,365229469,881790121,365229469,365229469,7485] (by decide +kernel)
private def c12_765 : Claim 12 [2,4,2,0,2,5] := claimChunk [669,1533,1533,928793125,842699683,498325915,326139031,326139031,938359063,507891853,335704969,249611527,939421945,508954735,843762565,336767851,2685,327201913,853328503,250674409,853328503,336767851,843762565,842699683,336767851,336767851,7485] (by decide +kernel)
private def c12_766 : Claim 12 [2,4,2,0,2,6,0] := claimChunk [669,669,669,669] (by decide +kernel)
private def c12_767 : Claim 12 [2,4,2,0,2,6,1] := claimChunk [1533,928556929,842463487,498089719,325902835,325902835] (by decide +kernel)
private def c12_768 : Claim 12 [2,4,2,0,2,6,2] := claimChunk [928793125,928793125,842699683,498325915,498325915,240045589,9885,498325915,670276603,498325915,211347775,957254743] (by decide +kernel)
private def c12_769 : Claim 12 [2,4,2,0,2,6,3] := claimChunk [939185749,508718539,336531655,250438213] (by decide +kernel)
private def c12_770 : Claim 12 [2,4,2,0,2,6,4] := claimChunk [928793125,842699683,249611527,2685,249611527] (by decide +kernel)
private def c12_771 : Claim 12 [2,4,2,0,2,6,5] := claimChunk [928793125,928793125,842699683,853092307,507891853,843526369,507891853,336531655,507891853,326965717,507891853,240045589,336531655,249611527,938122867] (by decide +kernel)
private def c12_772 : Claim 12 [2,4,2,0,2,6,6] := claimChunk [939421945,843762565,508954735,843762565,508954735,680905423,327201913,9885,336767851,853092307] (by decide +kernel)
private def c12_773 : Claim 12 [2,4,2,0,2,6,7] := claimChunk [853328503,2877,843762565,843762565,938122867,250674409,336767851,9885,336767851] (by decide +kernel)
private def c12_774 : Claim 12 [2,4,2,0,2,6] := split 8 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_766⟩,c12_767⟩,c12_768⟩,c12_769⟩,c12_770⟩,c12_771⟩,c12_772⟩,c12_773⟩
private def c12_775 : Claim 12 [2,4,2,0,2] := split 7 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨trivial,c12_760⟩,c12_761⟩,c12_762⟩,c12_763⟩,c12_764⟩,c12_765⟩,c12_774⟩
private def c12_776 : Claim 12 [2,4,2,0] := split 3 (by decide +kernel) ⟨⟨⟨trivial,c12_758⟩,c12_759⟩,c12_775⟩
private def c12_777 : Claim 12 [2,4,2,1,0] := claimChunk [12135,2919,12135,12135,12135] (by decide +kernel)
private def c12_778 : Claim 12 [2,4,2,1,1] := claimChunk [381,381,381,381,381] (by decide +kernel)
private def c12_779 : Claim 12 [2,4,2,1,2] := claimChunk [381,381,381,381,381,937768735,507301525,249021199,1533,937768735,507301525,335114641,249021199,1533,934580089,504112879,676299763,504112879,1533,937768735,507301525,851675293,249021199,10983,937768735,507301525,851675293,335114641,249021199,2301,934580089,676299763,733695391,937768735,937768735,736884037,2685,934580089,991975717,937768735] (by decide +kernel)
private def c12_780 : Claim 12 [2,4,2,1,3] := claimChunk [938123029,507655819,249375493,1533,934934383,504467173,676654057,504467173,1533,938123029,507655819,852029587,249375493,1533,934934383,504467173,934934383,676654057,504467173,852029587,852029587,364166749,9885,852029587,880727401,364166749] (by decide +kernel)
private def c12_781 : Claim 12 [2,4,2,1,4] := claimChunk [938123029,507655819,249375493,1533,934934383,504467173,676654057,504467173,1533,937768735,507301525,335114641,249021199,669,1101,10983,938123029,507655819,852029587,335468935,249375493,669,669,669,669,1533,937768735,507301525,851675293,335114641,249021199,938123029,679842703,507655819,852029587,852029587,364166749,9885,852029587,937768735,880727401,364166749,995164363] (by decide +kernel)
private def c12_782 : Claim 12 [2,4,2,1,5,0] := claimChunk [1533,922179799,836086357,922179799,836086357] (by decide +kernel)
private def c12_783 : Claim 12 [2,4,2,1,5,1] := claimChunk [11085,915802507,915802507,485335297,657522181,657522181,2301,826520419,826520419,826520419,313148413,829709065,829709065,2685,309959767,826520419,313148413] (by decide +kernel)
private def c12_784 : Claim 12 [2,4,2,1,5,2] := claimChunk [1533,938044297,507577087,335390203,249296761] (by decide +kernel)
private def c12_785 : Claim 12 [2,4,2,1,5,3] := claimChunk [1533,10983,928202797,842109355,497735587,325548703,325548703] (by decide +kernel)
private def c12_786 : Claim 12 [2,4,2,1,5,4] := claimChunk [937690003,507222793,335035909,248942467,1533,928202797,842109355,497735587,325548703,325548703,938044297,507577087,2301,851950855,335390203,364088017,938044297,679763971,507577087,928202797,928202797,956900611,669922471,928202797,956900611,1004651569,851950855,669922471,880648669,669922471,956900611] (by decide +kernel)
private def c12_787 : Claim 12 [2,4,2,1,5,5] := claimChunk [938044297,507577087,2301,851950855,335390203,364088017,1869,1869,1869,1869,11085,938123029,679842703,995439925,737159599,679842703,928557091,842463649,938123029,995439925,842463649,938123029,1005005863,1091099305,852029587] (by decide +kernel)
private def c12_788 : Claim 12 [2,4,2,1,5,6] := claimChunk [851950855,249296761,851950855,335390203,364088017,880648669,364088017,364088017,7581,11085,937768735,679488409,995085631,736805305,679488409,928202797,842109355,937768735,995085631,842109355,937768735,1004651569,1090745011,851675293,11085,937768735,938123029,736805305,679488409,7581,938123029,928202797,1081533367,842463649,1090745011,938123029,852029587] (by decide +kernel)
private def c12_789 : Claim 12 [2,4,2,1,5] := split 7 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨trivial,c12_782⟩,c12_783⟩,c12_784⟩,c12_785⟩,c12_786⟩,c12_787⟩,c12_788⟩
private def c12_790 : Claim 12 [2,4,2,1] := split 6 (by decide +kernel) ⟨⟨⟨⟨⟨⟨trivial,c12_777⟩,c12_778⟩,c12_779⟩,c12_780⟩,c12_781⟩,c12_789⟩
private def c12_791 : Claim 12 [2,4,2,2,0] := claimChunk [615,615,615,12135,2919,12135,12135,12135,12135,2919,12135,12135,12135,12135,2919,12135,12135,12135,12135,12135,12135,12135,12135,12135,12135,12135] (by decide +kernel)
private def c12_792 : Claim 12 [2,4,2,2,1] := claimChunk [381,381,381,381,381,937886671,507419461,249139135,1533,937886671,507419461,335232577,249139135,1533,921943441,835849999,921943441,835849999,1533,928320733,842227291,497853523,325666639,1533,928320733,842227291,497853523,325666639,325666639,2301,921943441,921943441,950641255,670040407,928320733,957018547,2685,663663115,950641255,670040407] (by decide +kernel)
private def c12_793 : Claim 12 [2,4,2,2,2] := claimChunk [937768735,507301525,249021199,1533,937768735,507301525,335114641,249021199,573,573,573,573,573,1533,934580089,504112879,676299763,504112879,1533,1533,934580089,504112879,934580089,676299763,504112879,934580089,504112879,2301,934580089,676299763,733695391,848486647,245832553,933517207,675236881,732632509,990912835,934580089,732632509,7485] (by decide +kernel)
private def c12_794 : Claim 12 [2,4,2,2,3,0] := claimChunk [1533,921825505,835732063,921825505,835732063,1533,928202797,842109355,497735587,325548703,1533,928202797,842109355,497735587,325548703,325548703,2301,921825505,921825505,950523319,669922471,928202797,956900611,2685,663545179,950523319,669922471] (by decide +kernel)
private def c12_795 : Claim 12 [2,4,2,2,3,1] := claimChunk [1533,934698025,504230815,676417699,504230815,1533,1533,934698025,504230815,934698025,676417699,504230815,934698025,504230815,2301,934698025,676417699,733813327,848604583,245950489,933635143,675354817,732750445,991030771,934698025,732750445,7485] (by decide +kernel)
private def c12_796 : Claim 12 [2,4,2,2,3,2] := claimChunk [615,1533,1533,915448213,915448213,484981003,657167887,657167887,934580089,504112879,676299763,504112879,934580089,504112879,915448213,676299763,2685,657167887,848486647,245832553,933517207,915448213,914385331,915448213,675236881,675236881,7485] (by decide +kernel)
private def c12_797 : Claim 12 [2,4,2,2,3,3,0] := claimChunk [615,615,615,615] (by decide +kernel)
private def c12_798 : Claim 12 [2,4,2,2,3,3,1] := claimChunk [1533,915448213,915448213,484981003,657167887,657167887] (by decide +kernel)
private def c12_799 : Claim 12 [2,4,2,2,3,3,2] := claimChunk [915566149,915566149,2301,485098939,485098939,485098939] (by decide +kernel)
private def c12_800 : Claim 12 [2,4,2,2,3,3,3] := claimChunk [829472707,915566149,915566149,829354771,829354771,829354771,312794119,829354771,829354771,9831,226818613,312794119,485098939,312794119,829354771] (by decide +kernel)
private def c12_801 : Claim 12 [2,4,2,2,3,3,4] := claimChunk [934580089,504112879,676299763,504112879] (by decide +kernel)
private def c12_802 : Claim 12 [2,4,2,2,3,3,5] := claimChunk [933517207,503049997,914385331,675236881,2685,656105005] (by decide +kernel)
private def c12_803 : Claim 12 [2,4,2,2,3,3,6] := claimChunk [933517207,675236881,503049997,848486647,331925995,914385331,245950489,331925995,848486647,656105005,504230815,331925995,675236881,504230815,848486647] (by decide +kernel)
private def c12_804 : Claim 12 [2,4,2,2,3,3,7] := claimChunk [934698025,504230815,676417699,504230815] (by decide +kernel)
private def c12_805 : Claim 12 [2,4,2,2,3,3,8] := claimChunk [848604583,848486647,331925995,914503267,245950489,331925995,915448213,915448213,934580089,656222941,915448213,934580089,675354817,676417699,934580089] (by decide +kernel)
private def c12_806 : Claim 12 [2,4,2,2,3,3,9] := claimChunk [934698025,848486647,848486647,915566149,504230815,331925995,934580089,934580089,915448213,504230815,934580089,915448213,9831,676417699,934580089] (by decide +kernel)
private def c12_807 : Claim 12 [2,4,2,2,3,3,10] := claimChunk [848604583,2877,848486647,914503267,848486647,847423765,848486647,914385331,848486647,676417699,933517207,9831,915448213] (by decide +kernel)
private def c12_808 : Claim 12 [2,4,2,2,3,3] := split 11 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_797⟩,c12_798⟩,c12_799⟩,c12_800⟩,c12_801⟩,c12_802⟩,c12_803⟩,c12_804⟩,c12_805⟩,c12_806⟩,c12_807⟩
private def c12_809 : Claim 12 [2,4,2,2,3] := split 4 (by decide +kernel) ⟨⟨⟨⟨trivial,c12_794⟩,c12_795⟩,c12_796⟩,c12_808⟩
private def c12_810 : Claim 12 [2,4,2,2,4] := claimChunk [938595259,508128049,249847723,1533,922652029,836558587,922652029,836558587,1533,929029321,842935879,498562111,326375227,1533,922652029,836558587,922652029,922652029,836558587,498562111,498562111,240281785,9885,498562111,498562111,211583971] (by decide +kernel)
private def c12_811 : Claim 12 [2,4,2,2,5] := claimChunk [937768735,507301525,249021199,1533,937768735,507301525,335114641,249021199,1533,934934383,504467173,676654057,504467173,669,1533,1533,934934383,504467173,934934383,676654057,504467173,669,669,669,669,1533,934934383,504467173,934934383,676654057,504467173,848486647,331925995,245832553,848840941,848840941,360978103,9885,934580089,848840941,991975717,848840941,877538755] (by decide +kernel)
private def c12_812 : Claim 12 [2,4,2,2,6,0] := claimChunk [1533,921825505,835732063,921825505,835732063] (by decide +kernel)
private def c12_813 : Claim 12 [2,4,2,2,6,1] := claimChunk [1533,928202797,842109355,497735587,325548703] (by decide +kernel)
private def c12_814 : Claim 12 [2,4,2,2,6,2] := claimChunk [1533,928202797,842109355,497735587,325548703,325548703,2301,921825505,921825505,950523319,669922471,928202797,956900611,2685,663545179,950523319,669922471] (by decide +kernel)
private def c12_815 : Claim 12 [2,4,2,2,6,3] := claimChunk [1533,935406613,504939403,677126287,504939403] (by decide +kernel)
private def c12_816 : Claim 12 [2,4,2,2,6,4] := claimChunk [1533,1533,1533,915802507,915802507,485335297,657522181,657522181] (by decide +kernel)
private def c12_817 : Claim 12 [2,4,2,2,6,5] := claimChunk [937847305,507380095,335193211,249099769,1533,915802507,915802507,485335297,657522181,657522181,916274737,916274737,2301,485807527,485807527,485807527,830181295,916274737,916274737,829709065,829709065,829709065,313148413,829709065,829709065,1004808871,227527201,313148413,485807527,313148413,829709065] (by decide +kernel)
private def c12_818 : Claim 12 [2,4,2,2,6,6] := claimChunk [1533,934934383,504467173,676654057,504467173] (by decide +kernel)
private def c12_819 : Claim 12 [2,4,2,2,6,7] := claimChunk [1533,928281367,842187925,497814157,325627273,325627273,934934383,504467173,676654057,504467173,934580089,504112879,915448213,676299763,2685,657167887,848486647,331925995,245832553,848840941,332280289,956979181,915448213,332280289,848840941,698698855,915448213,332280289,717830731,676299763,848840941] (by decide +kernel)
private def c12_820 : Claim 12 [2,4,2,2,6,8] := claimChunk [928989955,842896513,2301,498522745,240242419,240242419,934934383,504467173,915802507,676654057,2685,657522181,935406613,504939403,677126287,504939403,849313171,848840941,332280289,957687769,246659077,332280289,915802507,915802507,934934383,699407443,915802507,934934383,718539319,677126287,934934383] (by decide +kernel)
private def c12_821 : Claim 12 [2,4,2,2,6,9] := claimChunk [498522745,326335861,498522745,240242419,240242419,498522745,211544605,211544605,7581,848840941,246186847,934580089,915802507,915448213,915802507,676299763,676299763,7581,504939403,848840941,332280289,504939403,657994411,332280289,915802507,915802507,934934383,504939403,915802507,934934383,504939403,717830731,934934383,332752519,848840941,848486647,246659077,332280289,7581,848486647,829709065,657994411,829709065,717830731,848486647,848840941] (by decide +kernel)
private def c12_822 : Claim 12 [2,4,2,2,6] := split 10 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_812⟩,c12_813⟩,c12_814⟩,c12_815⟩,c12_816⟩,c12_817⟩,c12_818⟩,c12_819⟩,c12_820⟩,c12_821⟩
private def c12_823 : Claim 12 [2,4,2,2,7] := claimChunk [938123029,507655819,249375493,1533,934934383,504467173,676654057,504467173,1533,938123029,507655819,852029587,249375493,1533,934934383,504467173,934934383,676654057,504467173,852029587,852029587,364166749,9885,852029587,880727401,364166749] (by decide +kernel)
private def c12_824 : Claim 12 [2,4,2,2,8,0] := claimChunk [1533,922179799,836086357,922179799,836086357] (by decide +kernel)
private def c12_825 : Claim 12 [2,4,2,2,8,1] := claimChunk [1533,937690003,507222793,335035909,248942467] (by decide +kernel)
private def c12_826 : Claim 12 [2,4,2,2,8,2] := claimChunk [1533,1533,1533,915802507,915802507,485335297,657522181,657522181] (by decide +kernel)
private def c12_827 : Claim 12 [2,4,2,2,8,3] := claimChunk [937690003,507222793,335035909,248942467,1533,915802507,915802507,485335297,657522181,657522181,916274737,916274737,2301,485807527,485807527,485807527,830181295,916274737,916274737,829709065,829709065,829709065,313148413,829709065,829709065,1004651569,746371243,313148413,1004651569,313148413,829709065] (by decide +kernel)
private def c12_828 : Claim 12 [2,4,2,2,8,4] := claimChunk [1533,938044297,507577087,851950855,249296761] (by decide +kernel)
private def c12_829 : Claim 12 [2,4,2,2,8,5] := claimChunk [1533,934855651,504388441,934855651,676575325,504388441,2301,851950855,335390203,364088017,851950855,851950855,364088017,2877,851950855,880648669,364088017] (by decide +kernel)
private def c12_830 : Claim 12 [2,4,2,2,8,6] := claimChunk [1533,938123029,507655819,852029587,249375493] (by decide +kernel)
private def c12_831 : Claim 12 [2,4,2,2,8,7] := claimChunk [1533,937690003,507222793,851596561,335035909,248942467,934934383,504467173,934934383,676654057,504467173,938595259,508128049,852501817,852029587,335468935,991896985,733616659,335468935,938595259,852029587,852029587,995085631,995085631,335468935,852501817,2877,852029587,991896985,852029587,848840941] (by decide +kernel)
private def c12_832 : Claim 12 [2,4,2,2,8,8] := claimChunk [938044297,507577087,2301,851950855,335390203,364088017,938123029,507655819,938595259,508128049,852501817,852029587,335468935,992251279,733970953,335468935,935406613,677126287,504939403,938595259,938123029,938123029,995439925,995439925,938123029,2877,935406613,852029587,992251279,852029587,1078344721] (by decide +kernel)
private def c12_833 : Claim 12 [2,4,2,2,8,9] := claimChunk [851950855,249296761,851950855,335390203,364088017,880648669,364088017,364088017,7581,852029587,249375493,508128049,852029587,335468935,991896985,733616659,335468935,335941165,852029587,934934383,733616659,335468935,7581,937886671,679606345,507419461,677126287,934934383,992251279,934934383,934698025,677126287,937886671,934934383,992251279,934934383,1078344721,995085631,1081179073,934934383,937886671,7581,852029587,1081179073,1081179073,852029587] (by decide +kernel)
private def c12_834 : Claim 12 [2,4,2,2,8] := split 10 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_824⟩,c12_825⟩,c12_826⟩,c12_827⟩,c12_828⟩,c12_829⟩,c12_830⟩,c12_831⟩,c12_832⟩,c12_833⟩
private def c12_835 : Claim 12 [2,4,2,2,9,0] := claimChunk [1533,928557091,842463649,498089881,325902997] (by decide +kernel)
private def c12_836 : Claim 12 [2,4,2,2,9,1] := claimChunk [717,1533,1533,928202797,842109355,497735587,325548703,325548703] (by decide +kernel)
private def c12_837 : Claim 12 [2,4,2,2,9,2] := claimChunk [1533,934934383,504467173,676654057,504467173] (by decide +kernel)
private def c12_838 : Claim 12 [2,4,2,2,9,3] := claimChunk [1533,928202797,842109355,497735587,325548703,325548703,934934383,504467173,676654057,504467173,916274737,916274737,504939403,504939403,2685,504939403,830181295,916274737,916274737,848840941,332280289,956900611,956900611,332280289,848840941,698620285,956900611,332280289,717752161,717752161,848840941] (by decide +kernel)
private def c12_839 : Claim 12 [2,4,2,2,9,4] := claimChunk [1533,938595259,508128049,852501817,249847723] (by decide +kernel)
private def c12_840 : Claim 12 [2,4,2,2,9,5] := claimChunk [1533,938123029,507655819,852029587,249375493] (by decide +kernel)
private def c12_841 : Claim 12 [2,4,2,2,9,6] := claimChunk [1533,937886671,507419461,851793229,335232577,249139135,934934383,504467173,934934383,676654057,504467173,938595259,508128049,852501817,852029587,335468935,992093653,249847723,335468935,938595259,852029587,852029587,995282299,508128049,335468935,852501817,2877,852029587,992093653,852029587,848840941] (by decide +kernel)
private def c12_842 : Claim 12 [2,4,2,2,9,7] := claimChunk [615,937768735,507301525,851675293,335114641,249021199,2685,934580089,676299763,733695391,937768735,937768735,736884037,2877,934580089,991975717,937768735] (by decide +kernel)
private def c12_843 : Claim 12 [2,4,2,2,9,8] := claimChunk [615,615,938123029,507655819,938595259,508128049,852501817,852029587,335468935,9831,249847723,335468935,2685,934934383,676654057,734049685,935406613,677126287,734521915,938595259,938123029,938123029,9831,737710561,995518657,2877,935406613,934934383,992330011,9831,938123029] (by decide +kernel)
private def c12_844 : Claim 12 [2,4,2,2,9,9] := claimChunk [615,615,852029587,249375493,508128049,852029587,335468935,508128049,507419461,335468935,335941165,852029587,851675293,249847723,335468935,7581,934580089,676299763,733695391,991975717,934934383,733695391,7581,937886671,679606345,737001973,677126287,934934383,734521915,992330011,934698025,677126287,937886671,934934383,937768735,992330011,734521915,937768735,992330011,995164363,937886671,7581,995164363,938123029,680314933,995164363] (by decide +kernel)
private def c12_845 : Claim 12 [2,4,2,2,9] := split 10 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_835⟩,c12_836⟩,c12_837⟩,c12_838⟩,c12_839⟩,c12_840⟩,c12_841⟩,c12_842⟩,c12_843⟩,c12_844⟩
private def c12_846 : Claim 12 [2,4,2,2,10,0] := claimChunk [1533,922179799,836086357,922179799,922179799,836086357,498089881,498089881,239809555,9933,498089881,498089881,211111741] (by decide +kernel)
private def c12_847 : Claim 12 [2,4,2,2,10,1] := claimChunk [717,717,717,717,1533,928124065,842030623,497656855,325469971,325469971,928202797,928202797,842109355,497735587,497735587,239455261,9933,497735587,669843739,497735587,210757447,956821879] (by decide +kernel)
private def c12_848 : Claim 12 [2,4,2,2,10,2] := claimChunk [1533,928124065,842030623,497656855,325469971,325469971,935406613,504939403,677126287,504939403,915802507,915802507,504467173,504467173,2685,504467173,829709065,915802507,915802507,849313171,246186847,956821879,246186847,956821879,504467173,698541553,504467173,485335297,717673429,504467173,975953755] (by decide +kernel)
private def c12_849 : Claim 12 [2,4,2,2,10,3] := claimChunk [928202797,928202797,842109355,497735587,497735587,239455261,9933,497735587,669843739,497735587,210757447,956821879,829709065,915802507,915802507,504939403,246186847,956821879,246186847,956821879,504467173,698541553,504467173,485335297,717673429,504467173,975953755,332713153,313620643,830181295,246619711,916235371,830181295,246659077,9933,504900037,246659077,332713153,829709065,956900611,956900611,829709065,975953755,975953755,829709065,717673429,975953755,332280289,9933,332280289,313148413,332280289] (by decide +kernel)
private def c12_850 : Claim 12 [2,4,2,2,10,4] := claimChunk [1533,935406613,504939403,935406613,677126287,504939403,852501817,852501817,364638979,9933,852501817,881199631,364638979] (by decide +kernel)
private def c12_851 : Claim 12 [2,4,2,2,10,5] := claimChunk [1533,937847305,507380095,851753863,335193211,249099769,938044297,507577087,851950855,335390203,249296761,938123029,507655819,852029587,934855651,249375493,992054287,249375493,676575325,938123029,938044297,507655819,995242933,507655819,679763971,852029587,2877,934855651,992054287,934855651,249375493] (by decide +kernel)
private def c12_852 : Claim 12 [2,4,2,2,10,6] := claimChunk [937886671,679606345,507419461,851793229,851793229,363930391,9933,851793229,937847305,880491043,363930391,995242933,851950855,335390203,249296761,848840941,246186847,504939403,246186847,335390203,934934383,934855651,504467173,504939403,504467173,676575325,934934383,851950855,934855651,504939403,335390203,934855651,504467173,335390203,504467173,995242933,852501817,249847723,852029587,852501817,849313171,335468935,9933,335468935,851950855,852029587,852501817,995242933,9933,851950855,335468935,335468935] (by decide +kernel)
private def c12_853 : Claim 12 [2,4,2,2,10,7] := claimChunk [615,938044297,507577087,851950855,335390203,249296761,2685,934855651,676575325,733970953,938044297,938044297,737159599,2877,934855651,992251279,938044297] (by decide +kernel)
private def c12_854 : Claim 12 [2,4,2,2,10,8] := claimChunk [615,615,938044297,507577087,851675293,249021199,9831,249021199,335390203,2685,934855651,676575325,733970953,937768735,679488409,9831,736884037,995439925,2877,934580089,733695391,9831,733695391] (by decide +kernel)
private def c12_855 : Claim 12 [2,4,2,2,10,9,0] := claimChunk [615,615,615] (by decide +kernel)
private def c12_856 : Claim 12 [2,4,2,2,10,9,1] := claimChunk [851950855,335390203,249296761] (by decide +kernel)
private def c12_857 : Claim 12 [2,4,2,2,10,9,2] := claimChunk [937768735,851950855,507301525,508088683,507301525,335390203] (by decide +kernel)
private def c12_858 : Claim 12 [2,4,2,2,10,9,3] := claimChunk [937768735,937690003,507301525,249808357,507301525,679409677] (by decide +kernel)
private def c12_859 : Claim 12 [2,4,2,2,10,9,4] := claimChunk [851675293,851950855,851793229,937690003,335390203,851793229,249021199,335390203,249021199,937690003] (by decide +kernel)
private def c12_860 : Claim 12 [2,4,2,2,10,9,5] := claimChunk [937690003,679409677,736805305] (by decide +kernel)
private def c12_861 : Claim 12 [2,4,2,2,10,9,6] := claimChunk [934855651,934855651,733970953] (by decide +kernel)
private def c12_862 : Claim 12 [2,4,2,2,10,9,7] := claimChunk [992093653,934855651,937690003,992251279,733970953,995085631] (by decide +kernel)
private def c12_863 : Claim 12 [2,4,2,2,10,9,8] := claimChunk [937768735,679488409,736884037] (by decide +kernel)
private def c12_864 : Claim 12 [2,4,2,2,10,9,9] := claimChunk [937768735,934855651,679488409,734482549,736884037,992251279] (by decide +kernel)
private def c12_865 : Claim 12 [2,4,2,2,10,9,10] := claimChunk [934580089,733616659,937768735,733695391,733695391,992251279,734482549,937886671,679488409,736884037] (by decide +kernel)
private def c12_866 : Claim 12 [2,4,2,2,10,9,11] := claimChunk [938555893,680275567,737671195] (by decide +kernel)
private def c12_867 : Claim 12 [2,4,2,2,10,9,12] := claimChunk [934580089,991896985,733616659,992093653,733695391,938044297,733695391,992093653,938044297,995439925] (by decide +kernel)
private def c12_868 : Claim 12 [2,4,2,2,10,9,13] := claimChunk [937768735,995085631,995085631,995282299,938044297,995282299,736884037,736884037,995439925,995439925] (by decide +kernel)
private def c12_869 : Claim 12 [2,4,2,2,10,9] := split 14 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_855⟩,c12_856⟩,c12_857⟩,c12_858⟩,c12_859⟩,c12_860⟩,c12_861⟩,c12_862⟩,c12_863⟩,c12_864⟩,c12_865⟩,c12_866⟩,c12_867⟩,c12_868⟩
private def c12_870 : Claim 12 [2,4,2,2,10,10] := claimChunk [615,615,615,938123029,938044297,507655819,508128049,507655819,679763971,852501817,249847723,852029587,852501817,938555893,335468935,9933,335468935,851950855,938044297,938044297,737159599,934934383,676654057,734521915,734049685,995439925,938555893,680275567,737671195,934934383,992251279,733970953,734521915,734049685,938044297,734049685,680275567,938044297,995439925,992762875,935406613,734482549,9933,995951521,938123029,938595259,737671195,995439925,995439925,9933] (by decide +kernel)
private def c12_871 : Claim 12 [2,4,2,2,10,11] := claimChunk [615,615,615,615,852029587,2973,937690003,508128049,937690003,249375493,852029587,937847305,335941165,335468935,9933,335468935,851950855,2973,937690003,995085631,938044297,2973,934580089,733695391,677126287,733695391,934580089,991896985,733616659,733813327,733695391,938044297,733695391,1119646239093585773939,938044297,995439925,995242933,937886671,736962607,9933,734482549,934934383,937886671,992251279,9933] (by decide +kernel)
private def c12_872 : Claim 12 [2,4,2,2,10] := split 12 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_846⟩,c12_847⟩,c12_848⟩,c12_849⟩,c12_850⟩,c12_851⟩,c12_852⟩,c12_853⟩,c12_854⟩,c12_869⟩,c12_870⟩,c12_871⟩
private def c12_873 : Claim 12 [2,4,2,2] := split 11 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_791⟩,c12_792⟩,c12_793⟩,c12_809⟩,c12_810⟩,c12_811⟩,c12_822⟩,c12_823⟩,c12_834⟩,c12_845⟩,c12_872⟩
private def c12_874 : Claim 12 [2,4,2] := split 3 (by decide +kernel) ⟨⟨⟨trivial,c12_776⟩,c12_790⟩,c12_873⟩
private def c12_875 : Claim 12 [2,4,3,0] := claimChunk [938726641,508259431,249979105,1344,922783411,836689969,922783411,836689969,1344,913217473,913217473,827124031,913217473,913217473,227658583,485938909,485938909,2496,227658583,485938909,428543281] (by decide +kernel)
private def c12_876 : Claim 12 [2,4,3,1] := claimChunk [381,381,381,381,381,938608543,508141333,249861007,1533,922665313,836571871,922665313,836571871,1533,929042605,842949163,498575395,326388511,1533,922665313,836571871,922665313,922665313,836571871,498575395,498575395,240295069,9789,498575395,498575395,211597255] (by decide +kernel)
private def c12_877 : Claim 12 [2,4,3,2] := claimChunk [381,381,381,381,381,938726641,508259431,249979105,1533,922783411,836689969,922783411,836689969,1533,935537995,505070785,677257669,505070785,1317,913217473,913217473,827124031,913217473,913217473,2301,485938909,485938909,485938909,227658583,485938909,485938909,2685,227658583,485938909,428543281] (by decide +kernel)
private def c12_878 : Claim 12 [2,4,3,3,0,0] := claimChunk [381,381,381,381,381] (by decide +kernel)
private def c12_879 : Claim 12 [2,4,3,3,0,1] := claimChunk [938608543,508141333,249861007,1533,922665313,836571871,922665313,836571871] (by decide +kernel)
private def c12_880 : Claim 12 [2,4,3,3,0,2] := claimChunk [1533,938608543,508141333,335954449,249861007,1533,929042605,842949163,498575395,326388511,1533,922665313,836571871,922665313,922665313,836571871,2301,498575395,240295069,240295069,498575395,498575395,240295069,2685,498575395,498575395,211597255] (by decide +kernel)
private def c12_881 : Claim 12 [2,4,3,3,0,3] := claimChunk [11685,1533,1533,935537995,505070785,935537995,677257669,505070785,935537995,505070785,677257669,505070785,917469001,917469001,506133667,506133667,2685,506133667,487001791,659188675,506133667,487001791,506133667,246790459,487001791,506133667,7485] (by decide +kernel)
private def c12_882 : Claim 12 [2,4,3,3,0,4,0] := claimChunk [2469,11685,11685,11685] (by decide +kernel)
private def c12_883 : Claim 12 [2,4,3,3,0,4,1] := claimChunk [1533,935537995,505070785,935537995,677257669,505070785] (by decide +kernel)
private def c12_884 : Claim 12 [2,4,3,3,0,4,2] := claimChunk [849326455,332765803,246672361,849444553,849444553,361581715,2469,935419897,849444553,992815525,849444553,878142367] (by decide +kernel)
private def c12_885 : Claim 12 [2,4,3,3,0,4,3] := claimChunk [936600877,506133667,678320551,506133667] (by decide +kernel)
private def c12_886 : Claim 12 [2,4,3,3,0,4,4] := claimChunk [917469001,917469001,506133667,2685,506133667] (by decide +kernel)
private def c12_887 : Claim 12 [2,4,3,3,0,4,5] := claimChunk [487001791,659188675,659188675,506133667,487001791,506133667,916288021,487001791,849444553,506133667,916288021,332883901,506133667,677139571,849444553] (by decide +kernel)
private def c12_888 : Claim 12 [2,4,3,3,0,4,6] := claimChunk [333828685,314814907,831375559,247735243,917350903,831375559,247853341,2469,506015569,247853341] (by decide +kernel)
private def c12_889 : Claim 12 [2,4,3,3,0,4,7] := claimChunk [247735243,2877,313752025,247735243,830312677,314814907,247853341,2469,246790459] (by decide +kernel)
private def c12_890 : Claim 12 [2,4,3,3,0,4] := split 8 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_882⟩,c12_883⟩,c12_884⟩,c12_885⟩,c12_886⟩,c12_887⟩,c12_888⟩,c12_889⟩
private def c12_891 : Claim 12 [2,4,3,3,0] := split 5 (by decide +kernel) ⟨⟨⟨⟨⟨trivial,c12_878⟩,c12_879⟩,c12_880⟩,c12_881⟩,c12_890⟩
private def c12_892 : Claim 12 [2,4,3,3] := split 1 (by decide +kernel) ⟨trivial,c12_891⟩
private def c12_893 : Claim 12 [2,4,3] := split 4 (by decide +kernel) ⟨⟨⟨⟨trivial,c12_875⟩,c12_876⟩,c12_877⟩,c12_892⟩
private def c12_894 : Claim 12 [2,4,4,0] := claimChunk [938723725,508256515,249976189,1344,922780495,836687053,922780495,836687053,1344,913214557,913214557,827121115,913214557,913214557,227655667,485935993,485935993,2496,227655667,485935993,428540365] (by decide +kernel)
private def c12_895 : Claim 12 [2,4,4,1] := claimChunk [381,381,381,381,381,938605627,508138417,249858091,1533,922662397,836568955,922662397,836568955,1533,929039689,842946247,498572479,326385595,1533,922662397,836568955,922662397,922662397,836568955,498572479,498572479,240292153,9789,498572479,498572479,211594339] (by decide +kernel)
private def c12_896 : Claim 12 [2,4,4,2] := claimChunk [165,165,165,165,165,381,381,381,381,381,381,381,381,381,381,938723725,508256515,249976189,1533,922780495,836687053,922780495,836687053,1533,935535079,505067869,677254753,505067869,1533,916403203,916403203,485935993,658122877,1317,913214557,913214557,827121115,913214557,913214557,2301,485935993,485935993,485935993,227655667,485935993,485935993,2685,227655667,485935993,428540365] (by decide +kernel)
private def c12_897 : Claim 12 [2,4,4,3,0] := claimChunk [165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165] (by decide +kernel)
private def c12_898 : Claim 12 [2,4,4,3,1] := claimChunk [381,381,381,381,381,938710603,508243393,249963067,1533,922767373,836673931,922767373,836673931,1533,935521957,505054747,677241631,505054747,1533,916390081,916390081,485922871,658109755,1533,913201435,913201435,827107993,913201435,913201435,2301,485922871,485922871,485922871,227642545,485922871,485922871,2685,227642545,485922871,428527243] (by decide +kernel)
private def c12_899 : Claim 12 [2,4,4,3,2,0] := claimChunk [1533,938723725,508256515,336069631,249976189,1533,929157787,843064345,498690577,326503693,1533,922780495,836687053,922780495,922780495,836687053,2301,498690577,240410251,240410251,498690577,498690577,240410251,2685,498690577,498690577,211712437] (by decide +kernel)
private def c12_900 : Claim 12 [2,4,4,3,2,1] := claimChunk [11685,1533,1533,935535079,505067869,935535079,677254753,505067869,935535079,505067869,677254753,505067869,917466085,917466085,506130751,506130751,2685,506130751,486998875,659185759,506130751,486998875,506130751,246787543,486998875,506130751,7485] (by decide +kernel)
private def c12_901 : Claim 12 [2,4,4,3,2,2,0] := claimChunk [2469,11685,11685,11685] (by decide +kernel)
private def c12_902 : Claim 12 [2,4,4,3,2,2,1] := claimChunk [1533,935535079,505067869,935535079,677254753,505067869] (by decide +kernel)
private def c12_903 : Claim 12 [2,4,4,3,2,2,2] := claimChunk [938710603,508243393,2301,852617161,336056509,364754323] (by decide +kernel)
private def c12_904 : Claim 12 [2,4,4,3,2,2,3] := claimChunk [938710603,680430277,508243393,849441637,332880985,361578799,849441637,849441637,361578799,2469,852617161,849441637,881314975,849441637,878139451] (by decide +kernel)
private def c12_905 : Claim 12 [2,4,4,3,2,2,4] := claimChunk [936597961,506130751,678317635,506130751] (by decide +kernel)
private def c12_906 : Claim 12 [2,4,4,3,2,2,5] := claimChunk [917466085,917466085,506130751,506130751,2685,506130751] (by decide +kernel)
private def c12_907 : Claim 12 [2,4,4,3,2,2,6] := claimChunk [486998875,659185759,659185759,506130751,486998875,506130751,843051223,486998875,849441637,506130751,843051223,332880985,506130751,336056509,849441637] (by decide +kernel)
private def c12_908 : Claim 12 [2,4,4,3,2,2,7] := claimChunk [940836367,510369157,338182273,252088831] (by decide +kernel)
private def c12_909 : Claim 12 [2,4,4,3,2,2,8] := claimChunk [510369157,830309761,830309761,510369157,328616335,830309761,332880985,246787543,332880985,252088831,246787543,313749109,252088831,336056509,246787543] (by decide +kernel)
private def c12_910 : Claim 12 [2,4,4,3,2,2,9] := claimChunk [682556041,314811991,831372643,510369157,845176987,831372643,333943867,314811991,247850425,328616335,314811991,247850425,2469,252088831,247850425] (by decide +kernel)
private def c12_911 : Claim 12 [2,4,4,3,2,2,10] := claimChunk [510369157,2877,313749109,510369157,830309761,314811991,247850425,247850425,228718549,326490571,247850425,2469,246787543] (by decide +kernel)
private def c12_912 : Claim 12 [2,4,4,3,2,2] := split 11 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_901⟩,c12_902⟩,c12_903⟩,c12_904⟩,c12_905⟩,c12_906⟩,c12_907⟩,c12_908⟩,c12_909⟩,c12_910⟩,c12_911⟩
private def c12_913 : Claim 12 [2,4,4,3,2] := split 3 (by decide +kernel) ⟨⟨⟨trivial,c12_899⟩,c12_900⟩,c12_912⟩
private def c12_914 : Claim 12 [2,4,4,3] := split 3 (by decide +kernel) ⟨⟨⟨trivial,c12_897⟩,c12_898⟩,c12_913⟩
private def c12_915 : Claim 12 [2,4,4] := split 4 (by decide +kernel) ⟨⟨⟨⟨trivial,c12_894⟩,c12_895⟩,c12_896⟩,c12_914⟩
private def c12_916 : Claim 12 [2,4,5,0] := claimChunk [381,381,381,381,381,938723725,508256515,249976189,1533,922780495,836687053,922780495,836687053,1533,916403203,916403203,485935993,658122877,1533,913214557,913214557,827121115,913214557,913214557,227655667,485935993,485935993,9789,227655667,485935993,428540365] (by decide +kernel)
private def c12_917 : Claim 12 [2,4,5,1] := claimChunk [381,381,381,381,381,938723725,508256515,249976189,1533,922780495,836687053,922780495,836687053,1533,935535079,505067869,677254753,505067869,11037,913214557,913214557,827121115,913214557,913214557,2301,485935993,485935993,485935993,227655667,485935993,485935993,2685,227655667,485935993,428540365] (by decide +kernel)
private def c12_918 : Claim 12 [2,4,5,2,0,0] := claimChunk [381,381,381,381,381] (by decide +kernel)
private def c12_919 : Claim 12 [2,4,5,2,0,1] := claimChunk [938605627,508138417,249858091,1533,922662397,836568955,922662397,836568955] (by decide +kernel)
private def c12_920 : Claim 12 [2,4,5,2,0,2] := claimChunk [1533,938605627,508138417,335951533,249858091,1533,929039689,842946247,498572479,326385595,1533,922662397,836568955,922662397,922662397,836568955,2301,498572479,240292153,240292153,498572479,498572479,240292153,2685,498572479,498572479,211594339] (by decide +kernel)
private def c12_921 : Claim 12 [2,4,5,2,0,3] := claimChunk [573,573,573,573,573] (by decide +kernel)
private def c12_922 : Claim 12 [2,4,5,2,0,4] := claimChunk [1533,935535079,505067869,677254753,505067869,1533,1533,916403203,916403203,485935993,658122877,658122877,917466085,917466085,2301,486998875,486998875,486998875,486998875,659185759,486998875,486998875,486998875,486998875,429603247,429603247,7485] (by decide +kernel)
private def c12_923 : Claim 12 [2,4,5,2,0,5] := claimChunk [669,1533,1533,935535079,505067869,935535079,677254753,505067869,935535079,505067869,677254753,505067869,917466085,917466085,506130751,506130751,2685,506130751,486998875,659185759,506130751,486998875,506130751,246787543,486998875,506130751,7485] (by decide +kernel)
private def c12_924 : Claim 12 [2,4,5,2,0,6,0] := claimChunk [669,669,669,669] (by decide +kernel)
private def c12_925 : Claim 12 [2,4,5,2,0,6,1] := claimChunk [1533,935535079,505067869,935535079,677254753,505067869] (by decide +kernel)
private def c12_926 : Claim 12 [2,4,5,2,0,6,2] := claimChunk [849323539,332762887,246669445,849441637,849441637,361578799,9885,935416981,849441637,992812609,849441637,878139451] (by decide +kernel)
private def c12_927 : Claim 12 [2,4,5,2,0,6,3] := claimChunk [936597961,506130751,678317635,506130751] (by decide +kernel)
private def c12_928 : Claim 12 [2,4,5,2,0,6,4] := claimChunk [917466085,917466085,506130751,2685,506130751] (by decide +kernel)
private def c12_929 : Claim 12 [2,4,5,2,0,6,5] := claimChunk [486998875,659185759,659185759,506130751,486998875,506130751,916285105,486998875,849441637,506130751,916285105,332880985,506130751,677136655,849441637] (by decide +kernel)
private def c12_930 : Claim 12 [2,4,5,2,0,6,6] := claimChunk [333825769,314811991,831372643,247732327,917347987,831372643,247850425,9885,506012653,247850425] (by decide +kernel)
private def c12_931 : Claim 12 [2,4,5,2,0,6,7] := claimChunk [247732327,2877,313749109,247732327,830309761,314811991,247850425,9885,246787543] (by decide +kernel)
private def c12_932 : Claim 12 [2,4,5,2,0,6] := split 8 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_924⟩,c12_925⟩,c12_926⟩,c12_927⟩,c12_928⟩,c12_929⟩,c12_930⟩,c12_931⟩
private def c12_933 : Claim 12 [2,4,5,2,0] := split 7 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨trivial,c12_918⟩,c12_919⟩,c12_920⟩,c12_921⟩,c12_922⟩,c12_923⟩,c12_932⟩
private def c12_934 : Claim 12 [2,4,5,2] := split 1 (by decide +kernel) ⟨trivial,c12_933⟩
private def c12_935 : Claim 12 [2,4,5,3] := claimChunk [381,381,381,381,381,938136151,507668941,249388615,1533,934947505,504480295,676667179,504480295,1533,938136151,507668941,852042709,249388615,1533,934947505,504480295,934947505,676667179,504480295,852042709,852042709,364179871,9789,852042709,880740523,364179871] (by decide +kernel)
private def c12_936 : Claim 12 [2,4,5,4] := claimChunk [381,381,381,381,381,381,381,381,381,381,381,381,381,381,381,937781857,507314647,249034321,1533,937781857,507314647,335127763,249034321,1533,934593211,504126001,676312885,504126001,1533,937781857,507314647,851688415,249034321,1533,937781857,507314647,851688415,335127763,249034321,2301,934593211,676312885,733708513,937781857,937781857,736897159,2685,934593211,991988839,937781857] (by decide +kernel)
private def c12_937 : Claim 12 [2,4,5,5,0] := claimChunk [938710603,508243393,249963067,1533,922767373,836673931,922767373,836673931,1533,916390081,916390081,485922871,658109755,1533,913201435,913201435,827107993,913201435,913201435,227642545,485922871,485922871,9789,227642545,485922871,428527243] (by decide +kernel)
private def c12_938 : Claim 12 [2,4,5,5,1] := claimChunk [381,381,381,381,381,937899793,507432583,249152257,1533,937899793,507432583,335245699,249152257,1533,921956563,835863121,921956563,835863121,1533,928333855,842240413,497866645,325679761,1533,928333855,842240413,497866645,325679761,325679761,2301,921956563,921956563,950654377,670053529,928333855,957031669,2685,663676237,950654377,670053529] (by decide +kernel)
private def c12_939 : Claim 12 [2,4,5,5,2] := claimChunk [937781857,507314647,249034321,1533,937781857,507314647,335127763,249034321,573,573,573,573,573,1533,934593211,504126001,676312885,504126001,1533,1533,934593211,504126001,934593211,676312885,504126001,934593211,504126001,2301,934593211,676312885,733708513,848499769,245845675,933530329,675250003,732645631,990925957,934593211,732645631,7485] (by decide +kernel)
private def c12_940 : Claim 12 [2,4,5,5,3,0] := claimChunk [1533,921838627,835745185,921838627,835745185,1533,928215919,842122477,497748709,325561825,1533,928215919,842122477,497748709,325561825,325561825,2301,921838627,921838627,950536441,669935593,928215919,956913733,2685,663558301,950536441,669935593] (by decide +kernel)
private def c12_941 : Claim 12 [2,4,5,5,3,1] := claimChunk [1533,934711147,504243937,676430821,504243937,1533,1533,934711147,504243937,934711147,676430821,504243937,934711147,504243937,2301,934711147,676430821,733826449,848617705,245963611,933648265,675367939,732763567,991043893,934711147,732763567,7485] (by decide +kernel)
private def c12_942 : Claim 12 [2,4,5,5,3,2] := claimChunk [1533,1533,1533,915461335,915461335,484994125,657181009,657181009,934593211,504126001,676312885,504126001,934593211,504126001,915461335,676312885,2685,657181009,848499769,245845675,933530329,915461335,914398453,915461335,675250003,675250003,7485] (by decide +kernel)
private def c12_943 : Claim 12 [2,4,5,5,3,3,0] := claimChunk [941190661,510723451,338536567,252443125] (by decide +kernel)
private def c12_944 : Claim 12 [2,4,5,5,3,3,1] := claimChunk [1533,915461335,915461335,484994125,657181009,657181009] (by decide +kernel)
private def c12_945 : Claim 12 [2,4,5,5,3,3,2] := claimChunk [931624723,845531281,2301,501157513,242877187,242877187] (by decide +kernel)
private def c12_946 : Claim 12 [2,4,5,5,3,3,3] := claimChunk [501157513,328970629,328970629,829367893,829367893,829367893,312807241,829367893,829367893,501157513,214179373,312807241,485112061,312807241,829367893] (by decide +kernel)
private def c12_947 : Claim 12 [2,4,5,5,3,3,4] := claimChunk [934593211,504126001,676312885,504126001] (by decide +kernel)
private def c12_948 : Claim 12 [2,4,5,5,3,3,5] := claimChunk [933530329,503063119,914398453,675250003,2685,656118127] (by decide +kernel)
private def c12_949 : Claim 12 [2,4,5,5,3,3,6] := claimChunk [933530329,675250003,503063119,848499769,331939117,914398453,245963611,331939117,848499769,656118127,504243937,331939117,675250003,504243937,848499769] (by decide +kernel)
private def c12_950 : Claim 12 [2,4,5,5,3,3,7] := claimChunk [941190661,510723451,338536567,252443125] (by decide +kernel)
private def c12_951 : Claim 12 [2,4,5,5,3,3,8] := claimChunk [510723451,848499769,331939117,510723451,328970629,331939117,915461335,915461335,934593211,252443125,915461335,934593211,252443125,676430821,934593211] (by decide +kernel)
private def c12_952 : Claim 12 [2,4,5,5,3,3,9] := claimChunk [338536567,848499769,848499769,252443125,504243937,331939117,934593211,934593211,915461335,504243937,934593211,915461335,338536567,676430821,934593211] (by decide +kernel)
private def c12_953 : Claim 12 [2,4,5,5,3,3,10] := claimChunk [252443125,2877,848499769,252443125,848499769,847436887,848499769,914398453,848499769,676430821,933530329,328970629,915461335] (by decide +kernel)
private def c12_954 : Claim 12 [2,4,5,5,3,3] := split 11 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_943⟩,c12_944⟩,c12_945⟩,c12_946⟩,c12_947⟩,c12_948⟩,c12_949⟩,c12_950⟩,c12_951⟩,c12_952⟩,c12_953⟩
private def c12_955 : Claim 12 [2,4,5,5,3] := split 4 (by decide +kernel) ⟨⟨⟨⟨trivial,c12_940⟩,c12_941⟩,c12_942⟩,c12_954⟩
private def c12_956 : Claim 12 [2,4,5,5] := split 4 (by decide +kernel) ⟨⟨⟨⟨trivial,c12_937⟩,c12_938⟩,c12_939⟩,c12_955⟩
private def c12_957 : Claim 12 [2,4,5,6] := claimChunk [381,381,381,381,381,938136151,507668941,249388615,1533,934947505,504480295,676667179,504480295,1533,938136151,507668941,852042709,249388615,1533,934947505,504480295,934947505,676667179,504480295,852042709,852042709,364179871,9885,852042709,880740523,364179871] (by decide +kernel)
private def c12_958 : Claim 12 [2,4,5,7,0] := claimChunk [381,381,381,381,381,938710603,508243393,249963067,1533,922767373,836673931,922767373,836673931,1533,935521957,505054747,677241631,505054747,1533,916390081,916390081,485922871,658109755,1533,913201435,913201435,827107993,913201435,913201435,2301,485922871,485922871,485922871,227642545,485922871,485922871,2685,227642545,485922871,428527243] (by decide +kernel)
private def c12_959 : Claim 12 [2,4,5,7,1] := claimChunk [938608381,508141171,249860845,1533,922665151,836571709,922665151,836571709,1533,929042443,842949001,498575233,326388349,1533,922665151,836571709,922665151,922665151,836571709,498575233,498575233,240294907,9885,498575233,498575233,211597093] (by decide +kernel)
private def c12_960 : Claim 12 [2,4,5,7,2] := claimChunk [937781857,507314647,249034321,1533,937781857,507314647,335127763,249034321,1533,934947505,504480295,676667179,504480295,669,1533,1533,934947505,504480295,934947505,676667179,504480295,669,669,669,669,1533,934947505,504480295,934947505,676667179,504480295,848499769,331939117,245845675,848854063,848854063,360991225,9885,934593211,848854063,991988839,848854063,877551877] (by decide +kernel)
private def c12_961 : Claim 12 [2,4,5,7,3,0] := claimChunk [1533,921838627,835745185,921838627,835745185] (by decide +kernel)
private def c12_962 : Claim 12 [2,4,5,7,3,1] := claimChunk [1533,928215919,842122477,497748709,325561825] (by decide +kernel)
private def c12_963 : Claim 12 [2,4,5,7,3,2] := claimChunk [1533,928215919,842122477,497748709,325561825,325561825,2301,921838627,921838627,950536441,669935593,928215919,956913733,2685,663558301,950536441,669935593] (by decide +kernel)
private def c12_964 : Claim 12 [2,4,5,7,3,3] := claimChunk [1533,935419735,504952525,677139409,504952525] (by decide +kernel)
private def c12_965 : Claim 12 [2,4,5,7,3,4] := claimChunk [1533,1533,1533,915815629,915815629,485348419,657535303,657535303] (by decide +kernel)
private def c12_966 : Claim 12 [2,4,5,7,3,5] := claimChunk [940836367,510369157,338182273,252088831,1533,915815629,915815629,485348419,657535303,657535303,931270429,845176987,2301,500803219,242522893,242522893,500803219,328616335,328616335,829722187,829722187,829722187,313161535,829722187,829722187,500803219,213825079,313161535,485820649,313161535,829722187] (by decide +kernel)
private def c12_967 : Claim 12 [2,4,5,7,3,6] := claimChunk [1533,934947505,504480295,676667179,504480295] (by decide +kernel)
private def c12_968 : Claim 12 [2,4,5,7,3,7] := claimChunk [1533,940836367,510369157,854742925,338182273,252088831,934947505,504480295,676667179,504480295,934593211,504126001,915461335,676312885,2685,657181009,848499769,331939117,245845675,848854063,332293411,510369157,915461335,332293411,848854063,252088831,915461335,332293411,252088831,676312885,848854063] (by decide +kernel)
private def c12_969 : Claim 12 [2,4,5,7,3,8] := claimChunk [941190661,510723451,2301,855097219,338536567,367234381,934947505,504480295,915815629,676667179,2685,657535303,941190661,510723451,338536567,252443125,510723451,848854063,332293411,510723451,328970629,332293411,915815629,915815629,934947505,252443125,915815629,934947505,252443125,677139409,934947505] (by decide +kernel)
private def c12_970 : Claim 12 [2,4,5,7,3,9] := claimChunk [855097219,252443125,855097219,338536567,367234381,883795033,367234381,367234381,7581,848854063,246199969,934593211,915815629,915461335,915815629,676312885,676312885,7581,855097219,848854063,332293411,845531281,252443125,332293411,915815629,915815629,934947505,328970629,915815629,934947505,338536567,338182273,934947505,252443125,848854063,848499769,328970629,332293411,7581,848499769,829722187,658007533,829722187,328616335,848499769,848854063] (by decide +kernel)
private def c12_971 : Claim 12 [2,4,5,7,3] := split 10 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_961⟩,c12_962⟩,c12_963⟩,c12_964⟩,c12_965⟩,c12_966⟩,c12_967⟩,c12_968⟩,c12_969⟩,c12_970⟩
private def c12_972 : Claim 12 [2,4,5,7] := split 4 (by decide +kernel) ⟨⟨⟨⟨trivial,c12_958⟩,c12_959⟩,c12_960⟩,c12_971⟩
private def c12_973 : Claim 12 [2,4,5,8,0] := claimChunk [938723725,508256515,249976189,1533,922780495,836687053,922780495,836687053,573,573,573,573,573,1533,935535079,505067869,677254753,505067869,1125,1533,916403203,916403203,485935993,658122877,658122877,917466085,917466085,2301,486998875,486998875,486998875,486998875,659185759,486998875,486998875,486998875,486998875,429603247,429603247,7485] (by decide +kernel)
private def c12_974 : Claim 12 [2,4,5,8,1] := claimChunk [938608381,508141171,249860845,1533,922665151,836571709,922665151,836571709,1533,937899793,507432583,335245699,249152257,669,1125,1533,929042443,842949001,498575233,326388349,326388349,669,669,669,669,1533,928333855,842240413,497866645,325679761,325679761,929042443,929042443,842949001,498575233,498575233,240294907,9885,498575233,670053529,498575233,211597093,957031669] (by decide +kernel)
private def c12_975 : Claim 12 [2,4,5,8,2] := claimChunk [938136151,507668941,249388615,1533,934947505,504480295,676667179,504480295,1533,938136151,507668941,852042709,249388615,1533,934947505,504480295,934947505,676667179,504480295,852042709,852042709,364179871,9885,852042709,880740523,364179871] (by decide +kernel)
private def c12_976 : Claim 12 [2,4,5,8,3,0] := claimChunk [1533,922192921,836099479,922192921,836099479] (by decide +kernel)
private def c12_977 : Claim 12 [2,4,5,8,3,1] := claimChunk [1533,935419735,504952525,677139409,504952525] (by decide +kernel)
private def c12_978 : Claim 12 [2,4,5,8,3,2] := claimChunk [1533,1125,1533,915815629,915815629,485348419,657535303,657535303] (by decide +kernel)
private def c12_979 : Claim 12 [2,4,5,8,3,3] := claimChunk [940849489,510382279,338195395,252101953,1533,915815629,915815629,485348419,657535303,657535303,931283551,845190109,2301,500816341,242536015,242536015,500816341,328629457,328629457,829722187,829722187,829722187,313161535,829722187,829722187,500816341,213838201,313161535,485820649,313161535,829722187] (by decide +kernel)
private def c12_980 : Claim 12 [2,4,5,8,3,4] := claimChunk [1533,937899793,507432583,851806351,249152257] (by decide +kernel)
private def c12_981 : Claim 12 [2,4,5,8,3,5] := claimChunk [1533,937899793,507432583,851806351,335245699,249152257,2301,934711147,676430821,733826449,937899793,937899793,737015095,2877,934711147,992106775,937899793] (by decide +kernel)
private def c12_982 : Claim 12 [2,4,5,8,3,6] := claimChunk [1533,938136151,507668941,852042709,249388615] (by decide +kernel)
private def c12_983 : Claim 12 [2,4,5,8,3,7] := claimChunk [1533,940849489,510382279,854756047,338195395,252101953,934947505,504480295,934947505,676667179,504480295,944038135,513570925,513570925,852042709,335482057,513570925,252101953,335482057,341384041,852042709,852042709,255290599,508141171,335482057,255290599,2877,852042709,255290599,852042709,848854063] (by decide +kernel)
private def c12_984 : Claim 12 [2,4,5,8,3,8] := claimChunk [941203783,510736573,2301,855110341,338549689,367247503,938136151,507668941,944392429,513925219,513925219,852042709,335482057,513925219,249860845,335482057,855110341,338549689,252456247,341738335,938136151,938136151,255644893,508141171,938136151,2877,338549689,852042709,255644893,852042709,680328055] (by decide +kernel)
private def c12_985 : Claim 12 [2,4,5,8,3,9] := claimChunk [855110341,252456247,855110341,338549689,367247503,883808155,367247503,367247503,7581,852042709,249388615,858298987,852042709,335482057,508141171,255644893,335482057,255644893,852042709,934947505,249860845,335482057,7581,858298987,341738335,255644893,341738335,934947505,255644893,934947505,855110341,854756047,341738335,934947505,255644893,934947505,679619467,338549689,338195395,934947505,341738335,7581,852042709,341384041,680328055,852042709] (by decide +kernel)
private def c12_986 : Claim 12 [2,4,5,8,3] := split 10 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_976⟩,c12_977⟩,c12_978⟩,c12_979⟩,c12_980⟩,c12_981⟩,c12_982⟩,c12_983⟩,c12_984⟩,c12_985⟩
private def c12_987 : Claim 12 [2,4,5,8] := split 4 (by decide +kernel) ⟨⟨⟨⟨trivial,c12_973⟩,c12_974⟩,c12_975⟩,c12_986⟩
private def c12_988 : Claim 12 [2,4,5,9,0,0] := claimChunk [1533,935535079,505067869,677254753,505067869,11109,913214557,913214557,827121115,913214557,913214557,2301,485935993,485935993,485935993,227655667,485935993,485935993,2685,227655667,485935993,428540365] (by decide +kernel)
private def c12_989 : Claim 12 [2,4,5,9,0,1] := claimChunk [1533,935535079,505067869,677254753,505067869,1533,1533,916403203,916403203,485935993,658122877,658122877,917466085,917466085,2301,486998875,486998875,486998875,486998875,659185759,486998875,486998875,486998875,486998875,429603247,429603247,7485] (by decide +kernel)
private def c12_990 : Claim 12 [2,4,5,9,0,2,0] := claimChunk [936597961,506130751,678317635,506130751] (by decide +kernel)
private def c12_991 : Claim 12 [2,4,5,9,0,2,1] := claimChunk [1533,917466085,917466085,486998875,659185759,659185759] (by decide +kernel)
private def c12_992 : Claim 12 [2,4,5,9,0,2,2] := claimChunk [917466085,917466085,2301,486998875,486998875,486998875] (by decide +kernel)
private def c12_993 : Claim 12 [2,4,5,9,0,2,3] := claimChunk [486998875,659185759,659185759,486998875,486998875,486998875,849428515,849428515,361565677,486998875,429603247,429603247,868573513,352012861,868573513] (by decide +kernel)
private def c12_994 : Claim 12 [2,4,5,9,0,2,4] := claimChunk [1893,1893,1893,1893] (by decide +kernel)
private def c12_995 : Claim 12 [2,4,5,9,0,2,5] := claimChunk [11109,830296639,830296639,801611947,801611947,801611947,332867863,246774421,332867863,285051295,285051295,285051295,294617233,294617233,122430349] (by decide +kernel)
private def c12_996 : Claim 12 [2,4,5,9,0,2,6] := claimChunk [11109,314798869,831359521,286114177,802674829,802674829,333930745,314798869,286114177,286114177,286114177,247837303,295680115,123493231,123493231] (by decide +kernel)
private def c12_997 : Claim 12 [2,4,5,9,0,2,7] := claimChunk [11109,2877,313735987,285051295,801611947,801611947,247837303,285051295,285051295,285051295,247837303,286114177,113927293] (by decide +kernel)
private def c12_998 : Claim 12 [2,4,5,9,0,2] := split 8 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_990⟩,c12_991⟩,c12_992⟩,c12_993⟩,c12_994⟩,c12_995⟩,c12_996⟩,c12_997⟩
private def c12_999 : Claim 12 [2,4,5,9,0] := split 3 (by decide +kernel) ⟨⟨⟨trivial,c12_988⟩,c12_989⟩,c12_998⟩
private def c12_1000 : Claim 12 [2,4,5,9,1,0] := claimChunk [1533,935419735,504952525,677139409,504952525] (by decide +kernel)
private def c12_1001 : Claim 12 [2,4,5,9,1,1] := claimChunk [11109,913099213,913099213,827005771,913099213,913099213,2301,485820649,485820649,485820649,227540323,485820649,485820649,2685,227540323,485820649,428425021] (by decide +kernel)
private def c12_1002 : Claim 12 [2,4,5,9,1,2] := claimChunk [1533,938595259,508128049,335941165,249847723] (by decide +kernel)
private def c12_1003 : Claim 12 [2,4,5,9,1,3] := claimChunk [1533,1533,937899793,507432583,851806351,335245699,249152257] (by decide +kernel)
private def c12_1004 : Claim 12 [2,4,5,9,1,4] := claimChunk [937886671,507419461,335232577,249139135,1533,937899793,507432583,851806351,335245699,249152257,929029321,842935879,2301,498562111,240281785,240281785,929029321,929029321,842935879,937899793,679619467,737015095,937899793,937899793,737015095,1004848237,498562111,937899793,498562111,937899793,995295421] (by decide +kernel)
private def c12_1005 : Claim 12 [2,4,5,9,1,5] := claimChunk [929029321,842935879,2301,498562111,240281785,240281785,1893,1893,1893,1893,11109,929042443,929042443,957727135,957727135,929042443,680328055,508141171,680328055,699446809,508141171,670762117,718578685,718578685,508141171] (by decide +kernel)
private def c12_1006 : Claim 12 [2,4,5,9,1,6] := claimChunk [498562111,326375227,498562111,240281785,240281785,498562111,211583971,211583971,7581,11109,928333855,928333855,957018547,957018547,928333855,679619467,507432583,679619467,698738221,507432583,670053529,717870097,717870097,507432583,11109,928333855,670762117,957018547,928333855,7581,680328055,679619467,699446809,508141171,717870097,670762117,508141171] (by decide +kernel)
private def c12_1007 : Claim 12 [2,4,5,9,1] := split 7 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨trivial,c12_1000⟩,c12_1001⟩,c12_1002⟩,c12_1003⟩,c12_1004⟩,c12_1005⟩,c12_1006⟩
private def c12_1008 : Claim 12 [2,4,5,9,2,0] := claimChunk [1533,934947505,504480295,676667179,504480295] (by decide +kernel)
private def c12_1009 : Claim 12 [2,4,5,9,2,1] := claimChunk [1533,934947505,504480295,676667179,504480295] (by decide +kernel)
private def c12_1010 : Claim 12 [2,4,5,9,2,2] := claimChunk [1533,1533,1533,937781857,507314647,851688415,335127763,249034321] (by decide +kernel)
private def c12_1011 : Claim 12 [2,4,5,9,2,3] := claimChunk [934947505,504480295,676667179,504480295,1533,937781857,507314647,851688415,335127763,249034321,931270429,845176987,2301,500803219,242522893,242522893,500803219,328616335,328616335,937781857,679501531,736897159,937781857,937781857,736897159,867985939,351425287,351425287,867985939,351425287,867985939] (by decide +kernel)
private def c12_1012 : Claim 12 [2,4,5,9,2,4] := claimChunk [1533,937781857,507314647,851688415,249034321] (by decide +kernel)
private def c12_1013 : Claim 12 [2,4,5,9,2,5] := claimChunk [1533,937781857,507314647,851688415,335127763,249034321,2301,934593211,676312885,733708513,937781857,937781857,736897159,2877,934593211,991988839,937781857] (by decide +kernel)
private def c12_1014 : Claim 12 [2,4,5,9,2,6] := claimChunk [1533,938608381,508141171,852514939,249860845] (by decide +kernel)
private def c12_1015 : Claim 12 [2,4,5,9,2,7] := claimChunk [1533,934947505,504480295,934947505,676667179,504480295,940836367,510369157,854742925,338182273,252088831,944025013,513557803,513557803,513557803,252088831,880740523,364179871,364179871,341370919,255277477,508141171,880740523,880740523,364179871,255277477,2877,255277477,880740523,880740523,364179871] (by decide +kernel)
private def c12_1016 : Claim 12 [2,4,5,9,2,8] := claimChunk [934947505,504480295,2301,934947505,676667179,734062807,944379307,513912097,944379307,513912097,513912097,513912097,338536567,880740523,364179871,364179871,855097219,338536567,252443125,341725213,341725213,680328055,880740523,880740523,1052927407,2877,338536567,255631771,880740523,880740523,1052927407] (by decide +kernel)
private def c12_1017 : Claim 12 [2,4,5,9,2,9] := claimChunk [848854063,246199969,934593211,676312885,733708513,991988839,934947505,733708513,7581,858285865,255631771,858285865,855097219,255631771,880740523,364179871,364179871,255631771,880740523,364179871,364179871,338536567,7581,858285865,341725213,255631771,341725213,341725213,877551877,1049738761,855097219,854742925,341725213,255631771,880386229,880386229,1052573113,877551877,1049738761,1049738761,341725213,7581,880740523,1052927407,1052927407,508141171] (by decide +kernel)
private def c12_1018 : Claim 12 [2,4,5,9,2] := split 10 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_1008⟩,c12_1009⟩,c12_1010⟩,c12_1011⟩,c12_1012⟩,c12_1013⟩,c12_1014⟩,c12_1015⟩,c12_1016⟩,c12_1017⟩
private def c12_1019 : Claim 12 [2,4,5,9,3,0] := claimChunk [11109,912626983,912626983,826533541,912626983,912626983,2301,485348419,485348419,485348419,227068093,485348419,485348419,2685,227068093,485348419,427952791] (by decide +kernel)
private def c12_1020 : Claim 12 [2,4,5,9,3,1] := claimChunk [940836367,510369157,338182273,252088831,1533,931270429,845176987,500803219,328616335,328616335,915815629,915815629,2301,485348419,485348419,485348419,829722187,915815629,915815629,500803219,242522893,242522893,227068093,485348419,485348419,500803219,227068093,213825079,485348419,427952791,868458169] (by decide +kernel)
private def c12_1021 : Claim 12 [2,4,5,9,3,2] := claimChunk [915815629,915815629,2301,485348419,485348419,485348419,1893,1893,1893,1893,11109,928215919,928215919,801024373,801024373,801024373,679501531,507314647,679501531,284463721,284463721,284463721,294029659,294029659,121842775] (by decide +kernel)
private def c12_1022 : Claim 12 [2,4,5,9,3,3,0] := claimChunk [829722187,915815629,915815629,940849489,682569163,739964791,227068093,485348419,485348419,1007797933,227068093,940849489,485348419,427952791,998245117] (by decide +kernel)
private def c12_1023 : Claim 12 [2,4,5,9,3,3,1] := claimChunk [11109,928215919,928215919,801024373,801024373,801024373,679501531,507314647,679501531,284463721,284463721,284463721,294029659,294029659,121842775] (by decide +kernel)
private def c12_1024 : Claim 12 [2,4,5,9,3,3,2] := claimChunk [11109,673003225,931283551,701687917,959968243,931283551,682569163,673003225,510382279,701687917,673003225,510382279,720819793,634726351,510382279] (by decide +kernel)
private def c12_1025 : Claim 12 [2,4,5,9,3,3,3] := claimChunk [11109,801024373,801024373,801024373,928215919,801496603,673003225,928215919,701687917,931283551,510382279,294029659,294029659,294029659,294029659,294029659,121842775,679501531,701687917,679501531,669935593,679501531] (by decide +kernel)
private def c12_1026 : Claim 12 [2,4,5,9,3,3] := split 4 (by decide +kernel) ⟨⟨⟨⟨trivial,c12_1022⟩,c12_1023⟩,c12_1024⟩,c12_1025⟩
private def c12_1027 : Claim 12 [2,4,5,9,3,4] := claimChunk [1533,935406613,504939403,935406613,677126287,504939403,2301,852501817,335941165,364638979,852501817,852501817,364638979,2877,852501817,881199631,364638979] (by decide +kernel)
private def c12_1028 : Claim 12 [2,4,5,9,3,5] := claimChunk [1533,940849489,510382279,854756047,338195395,252101953,937781857,507314647,851688415,513570925,249034321,513570925,249034321,363943513,937781857,255290599,507314647,255290599,507314647,363943513,851688415,2877,255290599,255290599,880504165,249034321] (by decide +kernel)
private def c12_1029 : Claim 12 [2,4,5,9,3,6] := claimChunk [941190661,510723451,2301,855097219,338536567,367234381,944379307,513912097,937781857,507314647,851688415,513912097,249034321,513912097,249034321,338536567,934593211,676312885,504126001,937781857,341725213,679501531,255631771,507314647,1052691049,2877,934593211,255631771,255631771,676312885,679501531] (by decide +kernel)
private def c12_1030 : Claim 12 [2,4,5,9,3,7,0] := claimChunk [855097219,338536567,252443125] (by decide +kernel)
private def c12_1031 : Claim 12 [2,4,5,9,3,7,1] := claimChunk [940849489,682569163,739964791] (by decide +kernel)
private def c12_1032 : Claim 12 [2,4,5,9,3,7,2] := claimChunk [940849489,940849489,739964791] (by decide +kernel)
private def c12_1033 : Claim 12 [2,4,5,9,3,7,3] := claimChunk [883795033,367234381,940849489,880491043,940849489,998245117] (by decide +kernel)
private def c12_1034 : Claim 12 [2,4,5,9,3,7,4] := claimChunk [858285865,341725213,255631771] (by decide +kernel)
private def c12_1035 : Claim 12 [2,4,5,9,3,7,5] := claimChunk [937781857,940849489,507314647,504939403,507314647,682569163] (by decide +kernel)
private def c12_1036 : Claim 12 [2,4,5,9,3,7,6] := claimChunk [937781857,940849489,507314647,255631771,507314647,682569163] (by decide +kernel)
private def c12_1037 : Claim 12 [2,4,5,9,3,7,7] := claimChunk [851688415,855097219,255631771,940849489,255631771,880504165,249034321,338536567,249034321,940849489] (by decide +kernel)
private def c12_1038 : Claim 12 [2,4,5,9,3,7,8] := claimChunk [937781857,679501531,507314647] (by decide +kernel)
private def c12_1039 : Claim 12 [2,4,5,9,3,7,9] := claimChunk [937781857,685757809,679501531,513570925,507314647,1052691049] (by decide +kernel)
private def c12_1040 : Claim 12 [2,4,5,9,3,7,10] := claimChunk [934593211,335941165,937781857,513570925,676312885,880504165,679501531,676312885,1081375741,507314647] (by decide +kernel)
private def c12_1041 : Claim 12 [2,4,5,9,3,7,11] := claimChunk [944038135,685757809,513570925] (by decide +kernel)
private def c12_1042 : Claim 12 [2,4,5,9,3,7,12] := claimChunk [934593211,852501817,685757809,338536567,513570925,682569163,676312885,338536567,676312885,510382279] (by decide +kernel)
private def c12_1043 : Claim 12 [2,4,5,9,3,7,13] := claimChunk [937781857,852501817,944038135,341725213,1081375741,513570925,341725213,1052691049,679501531,679501531] (by decide +kernel)
private def c12_1044 : Claim 12 [2,4,5,9,3,7] := split 14 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_1030⟩,c12_1031⟩,c12_1032⟩,c12_1033⟩,c12_1034⟩,c12_1035⟩,c12_1036⟩,c12_1037⟩,c12_1038⟩,c12_1039⟩,c12_1040⟩,c12_1041⟩,c12_1042⟩,c12_1043⟩
private def c12_1045 : Claim 12 [2,4,5,9,3,8] := claimChunk [2301,934947505,504480295,934947505,676667179,504480295,852042709,852042709,364179871,11109,852042709,880740523,364179871] (by decide +kernel)
private def c12_1046 : Claim 12 [2,4,5,9,3,9] := claimChunk [944038135,685757809,743153437,848854063,944038135,246199969,998231995,246199969,685757809,934593211,676312885,504126001,934947505,685757809,676667179,513570925,504480295,1055640745,934593211,934947505,685757809,513570925,676312885,676667179,1055640745,676312885,676667179,1084325437,848854063,848854063,360991225,11109,851688415,848854063,880386229,848854063,877551877,857944693,857944693,370081855,11109,852042709,854756047,848499769,940836367,857944693,880740523,364179871,848499769,877197583,11109,852042709,851688415,852514939,857944693,944025013,880740523,880740523,880386229,880386229] (by decide +kernel)
private def c12_1047 : Claim 12 [2,4,5,9,3,10] := claimChunk [944392429,944392429,743507731,934947505,944392429,504480295,998586289,504480295,686112103,934947505,677139409,676667179,883808155,504480295,1055995039,944392429,686112103,513925219,934947505,852501817,686112103,883808155,513925219,1055995039,676667179,1084679731,676667179,1084679731,852042709,852042709,364179871,858298987,858298987,370436149,11109,852042709,852514939,848854063,938595259,858298987,880740523,364179871,848854063,877551877,11109,855110341,941190661,883808155,367247503,998586289,11109,852042709,938595259,858298987,852514939,944379307,370436149,880740523,880740523,944379307] (by decide +kernel)
private def c12_1048 : Claim 12 [2,4,5,9,3,11] := claimChunk [2973,944038135,1001433763,944392429,848854063,2973,944038135,998231995,944038135,246199969,2973,934593211,504952525,883808155,676312885,676667179,934593211,944038135,944392429,883808155,883808155,686112103,676312885,1084679731,676312885,513925219,11109,852042709,880740523,364179871,11109,852042709,858298987,848499769,857944693,852514939,880740523,364179871,848499769,877197583,11109,858298987,944379307,886996801,370436149,1001774935,11109,848854063,854756047,940836367,370436149,877551877,944379307] (by decide +kernel)
private def c12_1049 : Claim 12 [2,4,5,9,3] := split 12 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_1019⟩,c12_1020⟩,c12_1021⟩,c12_1026⟩,c12_1027⟩,c12_1028⟩,c12_1029⟩,c12_1044⟩,c12_1045⟩,c12_1046⟩,c12_1047⟩,c12_1048⟩
private def c12_1050 : Claim 12 [2,4,5,9] := split 4 (by decide +kernel) ⟨⟨⟨⟨trivial,c12_999⟩,c12_1007⟩,c12_1018⟩,c12_1049⟩
private def c12_1051 : Claim 12 [2,4,5] := split 10 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_916⟩,c12_917⟩,c12_934⟩,c12_935⟩,c12_936⟩,c12_956⟩,c12_957⟩,c12_972⟩,c12_987⟩,c12_1050⟩
private def c12_1052 : Claim 12 [2,4,6,0] := claimChunk [381,381,381,381,381,938372185,507904975,249624649,1533,935183539,504716329,676903213,504716329,1533,922428955,836335513,922428955,836335513,1329,916051663,916051663,485584453,657771337,657771337,2301,826769575,826769575,826769575,313397569,829958221,829958221,2685,310208923,826769575,313397569] (by decide +kernel)
private def c12_1053 : Claim 12 [2,4,6,1] := claimChunk [177,177,177,177,177,381,381,381,381,381,381,381,381,381,381,938136151,507668941,249388615,1533,934947505,504480295,676667179,504480295,1533,938136151,507668941,335482057,249388615,1533,938136151,507668941,852042709,249388615,1329,934947505,504480295,934947505,676667179,504480295,2301,852042709,335482057,364179871,852042709,852042709,364179871,2685,852042709,880740523,364179871] (by decide +kernel)
private def c12_1054 : Claim 12 [2,4,6,2] := claimChunk [381,381,381,381,381,938136151,507668941,249388615,1533,934947505,504480295,676667179,504480295,1533,938136151,507668941,852042709,249388615,1533,934947505,504480295,934947505,676667179,504480295,852042709,852042709,364179871,9885,852042709,880740523,364179871] (by decide +kernel)
private def c12_1055 : Claim 12 [2,4,6,3,0] := claimChunk [381,381,381,381,381,938359063,507891853,249611527,1533,935170417,504703207,676890091,504703207,1533,922415833,836322391,922415833,836322391,1533,916038541,916038541,485571331,657758215,1329,916038541,916038541,485571331,657758215,657758215,2301,826756453,826756453,826756453,313384447,829945099,829945099,2685,310195801,826756453,313384447] (by decide +kernel)
private def c12_1056 : Claim 12 [2,4,6,3,1] := claimChunk [938608381,508141171,249860845,1533,922665151,836571709,922665151,836571709,1533,929042443,842949001,498575233,326388349,1533,922665151,836571709,922665151,922665151,836571709,498575233,498575233,240294907,9885,498575233,498575233,211597093] (by decide +kernel)
private def c12_1057 : Claim 12 [2,4,6,3,2] := claimChunk [937781857,507314647,249034321,1533,937781857,507314647,335127763,249034321,1533,934947505,504480295,676667179,504480295,669,1533,1329,934947505,504480295,934947505,676667179,504480295,669,669,669,669,1533,934947505,504480295,934947505,676667179,504480295,848499769,331939117,245845675,848854063,848854063,360991225,9885,934593211,848854063,991988839,848854063,877551877] (by decide +kernel)
private def c12_1058 : Claim 12 [2,4,6,3,3,0] := claimChunk [1533,921838627,835745185,921838627,835745185] (by decide +kernel)
private def c12_1059 : Claim 12 [2,4,6,3,3,1] := claimChunk [1533,928215919,842122477,497748709,325561825] (by decide +kernel)
private def c12_1060 : Claim 12 [2,4,6,3,3,2] := claimChunk [1533,928215919,842122477,497748709,325561825,325561825,2301,921838627,921838627,950536441,669935593,928215919,956913733,2685,663558301,950536441,669935593] (by decide +kernel)
private def c12_1061 : Claim 12 [2,4,6,3,3,3] := claimChunk [1533,935419735,504952525,677139409,504952525] (by decide +kernel)
private def c12_1062 : Claim 12 [2,4,6,3,3,4] := claimChunk [1533,1533,1329,915815629,915815629,485348419,657535303,657535303] (by decide +kernel)
private def c12_1063 : Claim 12 [2,4,6,3,3,5] := claimChunk [939421945,508954735,336767851,250674409,1533,915815629,915815629,485348419,657535303,657535303,916287859,916287859,2301,485820649,485820649,485820649,830194417,916287859,916287859,829722187,829722187,829722187,313161535,829722187,829722187,882026317,227540323,313161535,485820649,313161535,829722187] (by decide +kernel)
private def c12_1064 : Claim 12 [2,4,6,3,3,6] := claimChunk [1533,934947505,504480295,676667179,504480295] (by decide +kernel)
private def c12_1065 : Claim 12 [2,4,6,3,3,7] := claimChunk [1533,929856007,843762565,499388797,327201913,327201913,934947505,504480295,676667179,504480295,934593211,504126001,915461335,676312885,2685,657181009,848499769,331939117,245845675,848854063,332293411,843762565,915461335,332293411,848854063,327201913,915461335,332293411,336767851,676312885,848854063] (by decide +kernel)
private def c12_1066 : Claim 12 [2,4,6,3,3,8] := claimChunk [930564595,844471153,2301,500097385,241817059,241817059,934947505,504480295,915815629,676667179,2685,657535303,935419735,504952525,677139409,504952525,849326293,848854063,332293411,844471153,246672199,332293411,915815629,915815629,934947505,327910501,915815629,934947505,337476439,677139409,934947505] (by decide +kernel)
private def c12_1067 : Claim 12 [2,4,6,3,3,9] := claimChunk [500097385,327910501,500097385,241817059,241817059,500097385,213119245,213119245,7581,848854063,246199969,934593211,915815629,915461335,915815629,676312885,676312885,7581,504952525,848854063,332293411,504952525,658007533,332293411,915815629,915815629,934947505,504952525,915815629,934947505,504952525,336767851,934947505,332765641,848854063,848499769,246672199,332293411,7581,848499769,829722187,658007533,829722187,336767851,848499769,848854063] (by decide +kernel)
private def c12_1068 : Claim 12 [2,4,6,3,3] := split 10 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_1058⟩,c12_1059⟩,c12_1060⟩,c12_1061⟩,c12_1062⟩,c12_1063⟩,c12_1064⟩,c12_1065⟩,c12_1066⟩,c12_1067⟩
private def c12_1069 : Claim 12 [2,4,6,3] := split 4 (by decide +kernel) ⟨⟨⟨⟨trivial,c12_1055⟩,c12_1056⟩,c12_1057⟩,c12_1068⟩
private def c12_1070 : Claim 12 [2,4,6,4,0] := claimChunk [12135,2919,12135,12135,12135] (by decide +kernel)
private def c12_1071 : Claim 12 [2,4,6,4,1] := claimChunk [938359225,507892015,249611689,1533,935170579,504703369,676890253,504703369] (by decide +kernel)
private def c12_1072 : Claim 12 [2,4,6,4,2] := claimChunk [1533,922415995,836322553,922415995,836322553,1533,916038703,916038703,485571493,657758377,1533,916038703,916038703,485571493,657758377,657758377,2301,826756615,826756615,826756615,313384609,829945261,829945261,9831,310195963,826756615,313384609] (by decide +kernel)
private def c12_1073 : Claim 12 [2,4,6,4,3] := claimChunk [669,669,669,669,669] (by decide +kernel)
private def c12_1074 : Claim 12 [2,4,6,4,4] := claimChunk [1533,938123029,507655819,335468935,249375493,1533,1533,938123029,507655819,852029587,335468935,249375493,939185911,508718701,2301,853092469,336531817,365229631,853092469,250438375,853092469,336531817,365229631,881790283,365229631,365229631,7581] (by decide +kernel)
private def c12_1075 : Claim 12 [2,4,6,4,5] := claimChunk [717,1533,1533,928793287,842699845,498326077,326139193,326139193,938359225,507892015,335705131,249611689,939422107,508954897,843762727,336768013,9831,327202075,853328665,250674571,853328665,336768013,843762727,842699845,336768013,336768013,7581] (by decide +kernel)
private def c12_1076 : Claim 12 [2,4,6,4,6,0] := claimChunk [717,717,717,717] (by decide +kernel)
private def c12_1077 : Claim 12 [2,4,6,4,6,1] := claimChunk [1533,928557091,842463649,498089881,325902997,325902997] (by decide +kernel)
private def c12_1078 : Claim 12 [2,4,6,4,6,2] := claimChunk [928793287,928793287,842699845,498326077,498326077,240045751,9933,498326077,670276765,498326077,211347937,957254905] (by decide +kernel)
private def c12_1079 : Claim 12 [2,4,6,4,6,3] := claimChunk [939185911,508718701,336531817,250438375] (by decide +kernel)
private def c12_1080 : Claim 12 [2,4,6,4,6,4] := claimChunk [928793287,842699845,249611689,9831,249611689] (by decide +kernel)
private def c12_1081 : Claim 12 [2,4,6,4,6,5] := claimChunk [928793287,928793287,842699845,853092469,507892015,843526531,507892015,336531817,507892015,326965879,507892015,240045751,336531817,249611689,938123029] (by decide +kernel)
private def c12_1082 : Claim 12 [2,4,6,4,6,6] := claimChunk [939422107,843762727,508954897,843762727,508954897,680905585,327202075,9933,336768013,853092469] (by decide +kernel)
private def c12_1083 : Claim 12 [2,4,6,4,6,7] := claimChunk [853328665,2973,843762727,843762727,938123029,250674571,336768013,9933,336768013] (by decide +kernel)
private def c12_1084 : Claim 12 [2,4,6,4,6] := split 8 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_1076⟩,c12_1077⟩,c12_1078⟩,c12_1079⟩,c12_1080⟩,c12_1081⟩,c12_1082⟩,c12_1083⟩
private def c12_1085 : Claim 12 [2,4,6,4] := split 7 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨trivial,c12_1070⟩,c12_1071⟩,c12_1072⟩,c12_1073⟩,c12_1074⟩,c12_1075⟩,c12_1084⟩
private def c12_1086 : Claim 12 [2,4,6,5,0] := claimChunk [615,615,615,12135,2919,12135,12135,12135] (by decide +kernel)
private def c12_1087 : Claim 12 [2,4,6,5,1] := claimChunk [938726479,508259269,249978943,1533,922783249,836689807,922783249,836689807] (by decide +kernel)
private def c12_1088 : Claim 12 [2,4,6,5,2] := claimChunk [938372347,507905137,249624811,1533,935183701,504716491,676903375,504716491] (by decide +kernel)
private def c12_1089 : Claim 12 [2,4,6,5,3] := claimChunk [1533,922429117,836335675,922429117,836335675,1533,935537833,505070623,677257507,505070623,615,1125,1329,916051825,916051825,485584615,657771499,657771499,615,615,615,615,1533,916051825,916051825,485584615,657771499,657771499,916405957,916405957,2301,485938747,485938747,485938747,830312515,916405957,916405957,829958383,829958383,829958383,313397731,829958383,829958383,9831,227658421,313397731,485938747,313397731,829958383] (by decide +kernel)
private def c12_1090 : Claim 12 [2,4,6,5,4] := claimChunk [669,669,669,669,669] (by decide +kernel)
private def c12_1091 : Claim 12 [2,4,6,5,5] := claimChunk [1533,938608381,508141171,335954287,249860845,1125,1533,929042443,842949001,498575233,326388349,326388349,931168207,845074765,2301,500700997,242420671,242420671,500700997,328514113,500700997,242420671,242420671,500700997,213722857,213722857,7581] (by decide +kernel)
private def c12_1092 : Claim 12 [2,4,6,5,6] := claimChunk [1533,938136151,507668941,335482057,249388615,1329,1533,938136151,507668941,852042709,335482057,249388615,939199033,508731823,2301,853105591,336544939,365242753,853105591,250451497,853105591,336544939,365242753,881803405,365242753,365242753,7581] (by decide +kernel)
private def c12_1093 : Claim 12 [2,4,6,5,7] := claimChunk [717,1125,1533,928806409,842712967,498339199,326152315,326152315,1329,1533,938726479,508259269,852633037,336072385,249978943,615,938372347,507905137,852278905,335718253,249624811,615,615,939435229,508968019,940852243,510385033,854758801,853341787,336781135,9831,252104707,336781135,615,615,853341787,250687693,510385033,853341787,336781135,510385033,508259269,336781135,338198149,853341787,852278905,252104707,336781135,7581] (by decide +kernel)
private def c12_1094 : Claim 12 [2,4,6,5,8,0] := claimChunk [717,717,717,717] (by decide +kernel)
private def c12_1095 : Claim 12 [2,4,6,5,8,1] := claimChunk [1533,928570213,842476771,498103003,325916119,325916119] (by decide +kernel)
private def c12_1096 : Claim 12 [2,4,6,5,8,2] := claimChunk [928806409,928806409,842712967,498339199,498339199,240058873,9933,498339199,670289887,498339199,211361059,957268027] (by decide +kernel)
private def c12_1097 : Claim 12 [2,4,6,5,8,3] := claimChunk [1533,938608381,508141171,852514939,335954287,249860845] (by decide +kernel)
private def c12_1098 : Claim 12 [2,4,6,5,8,4] := claimChunk [938726479,680446153,508259269,852633037,852633037,364770199,9933,852633037,938608381,881330851,364770199,996004009] (by decide +kernel)
private def c12_1099 : Claim 12 [2,4,6,5,8,5] := claimChunk [615,939199033,508731823,853105591,336544939,250451497] (by decide +kernel)
private def c12_1100 : Claim 12 [2,4,6,5,8,6] := claimChunk [615,615,939199033,508731823,852278905,249624811,9831,249624811,336544939] (by decide +kernel)
private def c12_1101 : Claim 12 [2,4,6,5,8,7] := claimChunk [615,615,615,853105591,336544939,250451497,938372347,853105591,507905137,510266935,507905137,336544939,938372347,938136151,507905137,251986609,507905137,679855825,852278905,853105591,852633037,938136151,336544939,852633037,249624811,336544939,249624811,938136151] (by decide +kernel)
private def c12_1102 : Claim 12 [2,4,6,5,8,8] := claimChunk [615,615,615,939435229,939199033,508968019,510385033,508968019,680918707,854758801,252104707,853341787,854758801,940734145,336781135,9933,336781135,853105591] (by decide +kernel)
private def c12_1103 : Claim 12 [2,4,6,5,8,9] := claimChunk [615,615,615,615,853341787,2973,938136151,510385033,938136151,250687693,853341787,938608381,338198149,336781135,9933,336781135,853105591] (by decide +kernel)
private def c12_1104 : Claim 12 [2,4,6,5,8] := split 10 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_1094⟩,c12_1095⟩,c12_1096⟩,c12_1097⟩,c12_1098⟩,c12_1099⟩,c12_1100⟩,c12_1101⟩,c12_1102⟩,c12_1103⟩
private def c12_1105 : Claim 12 [2,4,6,5] := split 9 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_1086⟩,c12_1087⟩,c12_1088⟩,c12_1089⟩,c12_1090⟩,c12_1091⟩,c12_1092⟩,c12_1093⟩,c12_1104⟩
private def c12_1106 : Claim 12 [2,4,6,6,0] := claimChunk [12135,2919,12135,12135,12135,12135,2919,12135,12135,12135,12135,12135,12135,12135,12135,12135,12135,12135,12135,12135,12135,12135] (by decide +kernel)
private def c12_1107 : Claim 12 [2,4,6,6,1] := claimChunk [1533,935537833,505070623,677257507,505070623,11109,913217311,913217311,827123869,913217311,913217311,2301,485938747,485938747,485938747,227658421,485938747,485938747,2685,227658421,485938747,428543119] (by decide +kernel)
private def c12_1108 : Claim 12 [2,4,6,6,2] := claimChunk [1533,935183701,504716491,676903375,504716491,1533,935183701,504716491,676903375,504716491,1533,1533,1329,935170579,504703369,935170579,676890253,504703369,935183701,504716491,676903375,504716491,1533,935170579,504703369,935170579,676890253,504703369,916405957,916405957,2301,485938747,485938747,485938747,830312515,916405957,916405957,849077137,332516485,361214299,849077137,849077137,361214299,868222135,351661483,351661483,868222135,351661483,868222135] (by decide +kernel)
private def c12_1109 : Claim 12 [2,4,6,6,3,0] := claimChunk [11109,912863179,912863179,826769737,912863179,912863179,2301,485584615,485584615,485584615,227304289,485584615,485584615,2685,227304289,485584615,428188987] (by decide +kernel)
private def c12_1110 : Claim 12 [2,4,6,6,3,1] := claimChunk [935537833,505070623,677257507,505070623,1533,935524711,505057501,935524711,677244385,505057501,916051825,916051825,2301,485584615,485584615,485584615,829958383,916051825,916051825,849431269,332870617,361568431,227304289,485584615,485584615,868576267,227304289,352015615,485584615,428188987,868576267] (by decide +kernel)
private def c12_1111 : Claim 12 [2,4,6,6,3,2] := claimChunk [916051825,916051825,2301,485584615,485584615,485584615,1893,1893,1893,1893,11109,829945261,829945261,801260569,801260569,801260569,332516485,246423043,332516485,284699917,284699917,284699917,294265855,294265855,122078971] (by decide +kernel)
private def c12_1112 : Claim 12 [2,4,6,6,3,3,0] := claimChunk [829958383,916051825,916051825,485938747,485938747,485938747,227304289,485584615,485584615,485938747,227304289,428543119,485584615,428188987,7527] (by decide +kernel)
private def c12_1113 : Claim 12 [2,4,6,6,3,3,1] := claimChunk [11109,829945261,829945261,801260569,801260569,801260569,332516485,246423043,332516485,284699917,284699917,284699917,294265855,294265855,122078971] (by decide +kernel)
private def c12_1114 : Claim 12 [2,4,6,6,3,3,2] := claimChunk [11109,313738741,830299393,285054049,801614701,801614701,332870617,313738741,285054049,285054049,285054049,246777175,294619987,122433103,122433103] (by decide +kernel)
private def c12_1115 : Claim 12 [2,4,6,6,3,3,3] := claimChunk [11109,801260569,801260569,801260569,829945261,801614701,801614701,829945261,830299393,7527,332870617,294265855,294265855,294265855,294265855,294265855,122078971,332516485,294619987,332516485,313384609,332516485] (by decide +kernel)
private def c12_1116 : Claim 12 [2,4,6,6,3,3] := split 4 (by decide +kernel) ⟨⟨⟨⟨trivial,c12_1112⟩,c12_1113⟩,c12_1114⟩,c12_1115⟩
private def c12_1117 : Claim 12 [2,4,6,6,3] := split 4 (by decide +kernel) ⟨⟨⟨⟨trivial,c12_1109⟩,c12_1110⟩,c12_1111⟩,c12_1116⟩
private def c12_1118 : Claim 12 [2,4,6,6,4] := claimChunk [1533,938595259,508128049,335941165,249847723,1533,1533,929029321,842935879,498562111,326375227,326375227,931155085,845061643,2301,500687875,242407549,242407549,500687875,328500991,500687875,242407549,242407549,500687875,213709735,213709735,7581] (by decide +kernel)
private def c12_1119 : Claim 12 [2,4,6,6,5,0] := claimChunk [940721023,510253813,338066929,251973487] (by decide +kernel)
private def c12_1120 : Claim 12 [2,4,6,6,5,1] := claimChunk [1533,938608381,508141171,852514939,335954287,249860845] (by decide +kernel)
private def c12_1121 : Claim 12 [2,4,6,6,5,2] := claimChunk [931155085,845061643,2301,500687875,242407549,242407549] (by decide +kernel)
private def c12_1122 : Claim 12 [2,4,6,6,5,3] := claimChunk [500687875,328500991,328500991,938608381,680328055,737723683,938608381,938608381,737723683,500687875,213709735,938608381,1005556825,938608381,996004009] (by decide +kernel)
private def c12_1123 : Claim 12 [2,4,6,6,5,4] := claimChunk [1893,1893,1893,1893] (by decide +kernel)
private def c12_1124 : Claim 12 [2,4,6,6,5,5] := claimChunk [11109,929042443,929042443,957727135,957727135,929042443,680328055,508141171,680328055,699446809,508141171,670762117,718578685,718578685,508141171] (by decide +kernel)
private def c12_1125 : Claim 12 [2,4,6,6,5,6] := claimChunk [11109,672887881,931168207,701572573,959852899,931168207,682453819,672887881,510266935,701572573,672887881,510266935,720704449,634611007,510266935] (by decide +kernel)
private def c12_1126 : Claim 12 [2,4,6,6,5,7] := claimChunk [11109,2973,670762117,699446809,929042443,672887881,510266935,510266935,500700997,699446809,510266935,701572573,508141171] (by decide +kernel)
private def c12_1127 : Claim 12 [2,4,6,6,5] := split 8 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_1119⟩,c12_1120⟩,c12_1121⟩,c12_1122⟩,c12_1123⟩,c12_1124⟩,c12_1125⟩,c12_1126⟩
private def c12_1128 : Claim 12 [2,4,6,6,6] := claimChunk [1533,938359225,507892015,335705131,249611689,1329,1533,938359225,507892015,852265783,335705131,249611689,939422107,508954897,2301,853328665,336768013,365465827,853328665,250674571,853328665,336768013,365465827,882026479,365465827,365465827,7581] (by decide +kernel)
private def c12_1129 : Claim 12 [2,4,6,6,7] := claimChunk [1533,1533,938136151,507668941,852042709,335482057,249388615,1329,1533,938136151,507668941,852042709,335482057,249388615,939199033,508731823,940734145,510266935,854640703,853328665,336768013,881803405,365242753,365242753,853105591,250451497,510266935,853328665,336768013,881803405,365242753,365242753,338080051,881803405,365242753,365242753,336768013,7581] (by decide +kernel)
private def c12_1130 : Claim 12 [2,4,6,6,8,0] := claimChunk [938123029,507655819,335468935,249375493] (by decide +kernel)
private def c12_1131 : Claim 12 [2,4,6,6,8,1] := claimChunk [1533,938136151,507668941,852042709,335482057,249388615] (by decide +kernel)
private def c12_1132 : Claim 12 [2,4,6,6,8,2] := claimChunk [928793287,842699845,2301,498326077,240045751,240045751] (by decide +kernel)
private def c12_1133 : Claim 12 [2,4,6,6,8,3] := claimChunk [928793287,928793287,842699845,938136151,679855825,737251453,938136151,938136151,737251453,1005084595,498326077,938136151,498326077,938136151,995531779] (by decide +kernel)
private def c12_1134 : Claim 12 [2,4,6,6,8,4] := claimChunk [1533,938136151,507668941,852042709,335482057,249388615] (by decide +kernel)
private def c12_1135 : Claim 12 [2,4,6,6,8,5] := claimChunk [939185911,508718701,2301,853092469,336531817,365229631] (by decide +kernel)
private def c12_1136 : Claim 12 [2,4,6,6,8,6] := claimChunk [853092469,336531817,250438375,938136151,679855825,737251453,938136151,938136151,737251453,881790283,365229631,938136151,881317729,938136151,995531779] (by decide +kernel)
private def c12_1137 : Claim 12 [2,4,6,6,8,7] := claimChunk [1533,940734145,510266935,854640703,338080051,251986609] (by decide +kernel)
private def c12_1138 : Claim 12 [2,4,6,6,8,8] := claimChunk [939199033,508731823,938713357,508246147,938359225,507892015,852265783,852619915,249611689,881803405,365242753,365242753] (by decide +kernel)
private def c12_1139 : Claim 12 [2,4,6,6,8,9] := claimChunk [853105591,336544939,250451497,938713357,680433031,508246147,938359225,510266935,507892015,881803405,365242753,365242753,938359225,251986609,507892015,995518657,507892015,737238331,852265783,881803405,365242753,365242753,3419146372961782670954,852619915,249611689,995518657,249611689,995518657] (by decide +kernel)
private def c12_1140 : Claim 12 [2,4,6,6,8,10] := claimChunk [2301,939422107,508954897,853328665,336768013,250674571] (by decide +kernel)
private def c12_1141 : Claim 12 [2,4,6,6,8,11] := claimChunk [938136151,679855825,737251453,853328665,510371911,250674571,995518657,250674571,737238331,853328665,336768013,250674571,852265783,338185027,335705131,880740523,880740523,1052927407,853328665,852265783,938608381,338185027,880740523,880740523,1052927407,336768013,335705131,1081612099] (by decide +kernel)
private def c12_1142 : Claim 12 [2,4,6,6,8,12] := claimChunk [939199033,939199033,738314335,939422107,510371911,508954897,996581539,508954897,738301213,853328665,682453819,336768013,881803405,881803405,1053990289,940734145,682453819,510266935,853328665,854745679,940734145,881803405,881803405,1053990289,336768013,1082674981,336768013,1082674981] (by decide +kernel)
private def c12_1143 : Claim 12 [2,4,6,6,8,13] := claimChunk [2973,938136151,995531779,939199033,853328665,2973,510371911,995518657,995518657,250674571,2973,853328665,510266935,881803405,881803405,1053990289,853328665,938608381,682453819,881803405,881803405,1053990289,336768013,1082674981,336768013,1082674981] (by decide +kernel)
private def c12_1144 : Claim 12 [2,4,6,6,8] := split 14 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_1130⟩,c12_1131⟩,c12_1132⟩,c12_1133⟩,c12_1134⟩,c12_1135⟩,c12_1136⟩,c12_1137⟩,c12_1138⟩,c12_1139⟩,c12_1140⟩,c12_1141⟩,c12_1142⟩,c12_1143⟩
private def c12_1145 : Claim 12 [2,4,6,6,9,0] := claimChunk [928793287,842699845,2301,498326077,240045751,240045751] (by decide +kernel)
private def c12_1146 : Claim 12 [2,4,6,6,9,1] := claimChunk [1893,1893,1893,1893] (by decide +kernel)
private def c12_1147 : Claim 12 [2,4,6,6,9,2] := claimChunk [11109,928806409,928806409,957491101,957491101,928806409,680092021,507905137,680092021,699210775,507905137,670526083,718342651,718342651,507905137] (by decide +kernel)
private def c12_1148 : Claim 12 [2,4,6,6,9,3] := claimChunk [940839121,510371911,2301,854745679,338185027,366882841] (by decide +kernel)
private def c12_1149 : Claim 12 [2,4,6,6,9,4] := claimChunk [938726479,508259269,938372347,507905137,852278905,854745679,249624811,881330851,249624811,364770199] (by decide +kernel)
private def c12_1150 : Claim 12 [2,4,6,6,9,5] := claimChunk [2301,939422107,508954897,853328665,336768013,250674571] (by decide +kernel)
private def c12_1151 : Claim 12 [2,4,6,6,9,6] := claimChunk [938726479,680446153,737841781,853328665,510371911,250674571,510371911,250674571,737828659,938372347,680092021,507905137,938372347,338185027,680092021,881330851,507905137,1053517735,853328665,338185027,938372347,338185027,336768013,881330851,680092021,336768013,1082202427,507905137] (by decide +kernel)
private def c12_1152 : Claim 12 [2,4,6,6,9,7] := claimChunk [938372347,680092021,507905137,852278905,852278905,364416067,11109,852278905,938359225,880976719,364416067,995754853] (by decide +kernel)
private def c12_1153 : Claim 12 [2,4,6,6,9,8] := claimChunk [939435229,682571917,681154903,510385033,508968019,7527,853341787,853341787,365478949,854758801,854758801,366895963,11109,853341787,854758801,939422107,940839121,7527,882039601,365478949,939422107,996817735] (by decide +kernel)
private def c12_1154 : Claim 12 [2,4,6,6,9,9] := claimChunk [2973,938372347,510385033,510385033,680092021,681154903,11109,853341787,882039601,365478949,11109,853341787,938713357,939422107,852633037,854758801,882039601,365478949,939422107,996817735] (by decide +kernel)
private def c12_1155 : Claim 12 [2,4,6,6,9] := split 10 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_1145⟩,c12_1146⟩,c12_1147⟩,c12_1148⟩,c12_1149⟩,c12_1150⟩,c12_1151⟩,c12_1152⟩,c12_1153⟩,c12_1154⟩
private def c12_1156 : Claim 12 [2,4,6,6,10,0] := claimChunk [498326077,326139193,498326077,240045751,240045751,498326077,211347937,211347937,7629] (by decide +kernel)
private def c12_1157 : Claim 12 [2,4,6,6,10,1] := claimChunk [11109,928570213,928570213,957254905,957254905,928570213,679855825,507668941,679855825,698974579,507668941,670289887,718106455,718106455,507668941] (by decide +kernel)
private def c12_1158 : Claim 12 [2,4,6,6,10,2] := claimChunk [11109,928570213,670526083,957254905,928570213,7629,680092021,679855825,699210775,507905137,718106455,670526083,507905137] (by decide +kernel)
private def c12_1159 : Claim 12 [2,4,6,6,10,3] := claimChunk [854745679,252091585,854745679,338185027,366882841,883443493,366882841,366882841,7629] (by decide +kernel)
private def c12_1160 : Claim 12 [2,4,6,6,10,4] := claimChunk [852633037,249978943,507905137,507905137,507668941,507905137,507668941,364770199,335718253,881330851,364770199,249624811,249624811,7629] (by decide +kernel)
private def c12_1161 : Claim 12 [2,4,6,6,10,5] := claimChunk [938608381,680328055,737723683,508954897,508954897,508718701,508954897,508718701,737710561,938136151,679855825,507668941,938136151,336768013,679855825,250674571,507668941,1053399637,854745679,336768013,938136151,336768013,881212753,336531817,679855825,250674571,336531817,507668941] (by decide +kernel)
private def c12_1162 : Claim 12 [2,4,6,6,10,6] := claimChunk [996004009,938726479,737723683,7629,336768013,995990887,252091585,250674571,250674571,7629,938136151,680092021,338185027,680092021,679855825,336531817,1082202427,507905137,336531817,1053517735,938136151,7629,881330851,1053517735,680092021,507905137] (by decide +kernel)
private def c12_1163 : Claim 12 [2,4,6,6,10,7] := claimChunk [939199033,680918707,508731823,853105591,853105591,365242753,11109,853105591,939185911,881803405,365242753,996581539] (by decide +kernel)
private def c12_1164 : Claim 12 [2,4,6,6,10,8] := claimChunk [680092021,680092021,507905137,7527,853105591,853105591,365242753,11109,853105591,939185911,7527,852278905,365242753,737474527] (by decide +kernel)
private def c12_1165 : Claim 12 [2,4,6,6,10,9] := claimChunk [938136151,680092021,939199033,680092021,679855825,680446153,680918707,507905137,680446153,508731823,11109,853105591,939185911,881803405,365242753,996581539,11109,853105591,938359225,852042709,852278905,854640703,881803405,852278905,852042709,364416067,11109,938123029,852042709,852278905,854640703,940721023,852278905,995518657,880740523,364416067] (by decide +kernel)
private def c12_1166 : Claim 12 [2,4,6,6,10,10] := claimChunk [939199033,7629,682453819,682571917,681154903,508968019,11109,939185911,853105591,853341787,940839121,854758801,853341787,996581539,881803405,365478949,11109,854758801,883456615,366895963] (by decide +kernel)
private def c12_1167 : Claim 12 [2,4,6,6,10] := split 11 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_1156⟩,c12_1157⟩,c12_1158⟩,c12_1159⟩,c12_1160⟩,c12_1161⟩,c12_1162⟩,c12_1163⟩,c12_1164⟩,c12_1165⟩,c12_1166⟩
private def c12_1168 : Claim 12 [2,4,6,6] := split 11 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_1106⟩,c12_1107⟩,c12_1108⟩,c12_1117⟩,c12_1118⟩,c12_1127⟩,c12_1128⟩,c12_1129⟩,c12_1144⟩,c12_1155⟩,c12_1167⟩
private def c12_1169 : Claim 12 [2,4,6] := split 7 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨trivial,c12_1052⟩,c12_1053⟩,c12_1054⟩,c12_1069⟩,c12_1085⟩,c12_1105⟩,c12_1168⟩
private def c12_1170 : Claim 12 [2,4,7,0,0,0] := claimChunk [381,381,381,381,381] (by decide +kernel)
private def c12_1171 : Claim 12 [2,4,7,0,0,1] := claimChunk [938135989,507668779,249388453,1533,934947343,504480133,676667017,504480133] (by decide +kernel)
private def c12_1172 : Claim 12 [2,4,7,0,0,2] := claimChunk [1533,938135989,507668779,335481895,249388453,1533,938135989,507668779,852042547,249388453,1533,934947343,504480133,934947343,676667017,504480133,2301,852042547,335481895,364179709,852042547,852042547,364179709,2685,852042547,880740361,364179709] (by decide +kernel)
private def c12_1173 : Claim 12 [2,4,7,0,0,3] := claimChunk [11697,1533,1533,922428955,836335513,922428955,922428955,836335513,922428955,836335513,922428955,836335513,912863017,912863017,836335513,836335513,2685,836335513,482395807,654582691,835272631,319774861,835272631,319774861,825706693,835272631,7485] (by decide +kernel)
private def c12_1174 : Claim 12 [2,4,7,0,0,4,0] := claimChunk [2481,11697,11697,11697] (by decide +kernel)
private def c12_1175 : Claim 12 [2,4,7,0,0,4,1] := claimChunk [1533,922428955,836335513,922428955,922428955,836335513] (by decide +kernel)
private def c12_1176 : Claim 12 [2,4,7,0,0,4,2] := claimChunk [491725549,319538665,319538665,491961745,491961745,233681419,2481,663912433,491961745,950890573,491961745,491961745] (by decide +kernel)
private def c12_1177 : Claim 12 [2,4,7,0,0,4,3] := claimChunk [922428955,836335513,922428955,836335513] (by decide +kernel)
private def c12_1178 : Claim 12 [2,4,7,0,0,4,4] := claimChunk [911800135,911800135,835272631,2685,835272631] (by decide +kernel)
private def c12_1179 : Claim 12 [2,4,7,0,0,4,5] := claimChunk [825706693,911800135,911800135,491961745,233681419,835272631,654346495,233681419,491961745,835272631,912626821,233681419,835272631,922192759,491961745] (by decide +kernel)
private def c12_1180 : Claim 12 [2,4,7,0,0,4,6] := claimChunk [319538665,224115481,482395807,319538665,912626821,482395807,319774861,2481,836099317,319774861] (by decide +kernel)
private def c12_1181 : Claim 12 [2,4,7,0,0,4,7] := claimChunk [233445223,2877,224115481,318475783,482395807,223052599,318711979,2481,319774861] (by decide +kernel)
private def c12_1182 : Claim 12 [2,4,7,0,0,4] := split 8 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_1174⟩,c12_1175⟩,c12_1176⟩,c12_1177⟩,c12_1178⟩,c12_1179⟩,c12_1180⟩,c12_1181⟩
private def c12_1183 : Claim 12 [2,4,7,0,0] := split 5 (by decide +kernel) ⟨⟨⟨⟨⟨trivial,c12_1170⟩,c12_1171⟩,c12_1172⟩,c12_1173⟩,c12_1182⟩
private def c12_1184 : Claim 12 [2,4,7,0] := split 1 (by decide +kernel) ⟨trivial,c12_1183⟩
private def c12_1185 : Claim 12 [2,4,7,1,0] := claimChunk [177,177,177,177,177,177,177,177,177,177,177,177,177,177,177,177,177,177,177,177,177,177,177,177,177,177] (by decide +kernel)
private def c12_1186 : Claim 12 [2,4,7,1,1] := claimChunk [381,381,381,381,381,938136151,507668941,249388615,1533,934947505,504480295,676667179,504480295,1533,938136151,507668941,335482057,249388615,1533,938136151,507668941,852042709,249388615,1533,934947505,504480295,934947505,676667179,504480295,2301,852042709,335482057,364179871,852042709,852042709,364179871,2685,852042709,880740523,364179871] (by decide +kernel)
private def c12_1187 : Claim 12 [2,4,7,1,2,0] := claimChunk [1533,922190005,836096563,922190005,836096563,1533,915812713,915812713,485345503,657532387,1533,915812713,915812713,485345503,657532387,657532387,2301,826530625,826530625,826530625,313158619,829719271,829719271,2685,309969973,826530625,313158619] (by decide +kernel)
private def c12_1188 : Claim 12 [2,4,7,1,2,1] := claimChunk [11697,1533,1533,922192921,836099479,922192921,922192921,836099479,922192921,836099479,922192921,836099479,912626983,912626983,836099479,836099479,2685,836099479,482159773,654346657,835036597,319538827,835036597,319538827,825470659,835036597,7485] (by decide +kernel)
private def c12_1189 : Claim 12 [2,4,7,1,2,2,0] := claimChunk [2481,11697,11697,11697] (by decide +kernel)
private def c12_1190 : Claim 12 [2,4,7,1,2,2,1] := claimChunk [1533,928567297,842473855,498100087,325913203,325913203] (by decide +kernel)
private def c12_1191 : Claim 12 [2,4,7,1,2,2,2] := claimChunk [922192921,836099479,2301,922192921,922192921,950890735] (by decide +kernel)
private def c12_1192 : Claim 12 [2,4,7,1,2,2,3] := claimChunk [491725711,319538827,319538827,928567297,928567297,957265111,663912595,922192921,950890735,2481,663912595,670286971,950890735,950890735,957265111] (by decide +kernel)
private def c12_1193 : Claim 12 [2,4,7,1,2,2,4] := claimChunk [939196117,508728907,336542023,250448581] (by decide +kernel)
private def c12_1194 : Claim 12 [2,4,7,1,2,2,5] := claimChunk [922192921,836099479,912626983,922192921,2685,912626983] (by decide +kernel)
private def c12_1195 : Claim 12 [2,4,7,1,2,2,6] := claimChunk [491725711,319538827,319538827,853102675,654346657,843536737,654346657,336542023,922192921,326976085,912626983,922192921,336542023,922192921,938133235] (by decide +kernel)
private def c12_1196 : Claim 12 [2,4,7,1,2,2,7] := claimChunk [922192921,836099479,922192921,836099479] (by decide +kernel)
private def c12_1197 : Claim 12 [2,4,7,1,2,2,8] := claimChunk [491725711,835036597,319538827,835036597,319538827,679852909,911564101,911564101,922192921,835036597,836099479,938133235,835036597,922192921,852039793] (by decide +kernel)
private def c12_1198 : Claim 12 [2,4,7,1,2,2,9] := claimChunk [319538827,319538827,912626983,319538827,912626983,680915791,939196117,912626983,843536737,912626983,939196117,836099479,2481,836099479,853102675] (by decide +kernel)
private def c12_1199 : Claim 12 [2,4,7,1,2,2,10] := claimChunk [233445385,2877,318475945,318475945,938133235,654346657,853102675,843536737,825470659,912626983,835036597,2481,825470659] (by decide +kernel)
private def c12_1200 : Claim 12 [2,4,7,1,2,2] := split 11 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_1189⟩,c12_1190⟩,c12_1191⟩,c12_1192⟩,c12_1193⟩,c12_1194⟩,c12_1195⟩,c12_1196⟩,c12_1197⟩,c12_1198⟩,c12_1199⟩
private def c12_1201 : Claim 12 [2,4,7,1,2] := split 3 (by decide +kernel) ⟨⟨⟨trivial,c12_1187⟩,c12_1188⟩,c12_1200⟩
private def c12_1202 : Claim 12 [2,4,7,1] := split 3 (by decide +kernel) ⟨⟨⟨trivial,c12_1185⟩,c12_1186⟩,c12_1201⟩
private def c12_1203 : Claim 12 [2,4,7,2,0] := claimChunk [381,381,381,381,381,938356147,507888937,249608611,1533,935167501,504700291,676887175,504700291,1533,922412917,836319475,922412917,836319475,1533,916035625,916035625,485568415,657755299,1533,916035625,916035625,485568415,657755299,657755299,2301,826753537,826753537,826753537,313381531,829942183,829942183,2685,310192885,826753537,313381531] (by decide +kernel)
private def c12_1204 : Claim 12 [2,4,7,2,1] := claimChunk [938136151,507668941,249388615,1533,934947505,504480295,676667179,504480295,1533,938136151,507668941,852042709,249388615,1533,934947505,504480295,934947505,676667179,504480295,852042709,852042709,364179871,9885,852042709,880740523,364179871] (by decide +kernel)
private def c12_1205 : Claim 12 [2,4,7,2,2] := claimChunk [938133235,507666025,249385699,1533,934944589,504477379,676664263,504477379,1533,937778941,507311731,335124847,249031405,669,1533,1533,938133235,507666025,852039793,335479141,249385699,669,669,669,669,1533,937778941,507311731,851685499,335124847,249031405,938133235,679852909,507666025,852039793,852039793,364176955,9885,852039793,937778941,880737607,364176955,995174569] (by decide +kernel)
private def c12_1206 : Claim 12 [2,4,7,2,3,0] := claimChunk [1533,922190005,836096563,922190005,836096563] (by decide +kernel)
private def c12_1207 : Claim 12 [2,4,7,2,3,1] := claimChunk [1533,915812713,915812713,485345503,657532387] (by decide +kernel)
private def c12_1208 : Claim 12 [2,4,7,2,3,2] := claimChunk [1533,915812713,915812713,485345503,657532387,657532387,2301,826530625,826530625,826530625,313158619,829719271,829719271,2685,309969973,826530625,313158619] (by decide +kernel)
private def c12_1209 : Claim 12 [2,4,7,2,3,3] := claimChunk [1533,922192921,836099479,922192921,836099479] (by decide +kernel)
private def c12_1210 : Claim 12 [2,4,7,2,3,4] := claimChunk [1533,1533,1533,912626983,912626983,826533541,912626983,912626983] (by decide +kernel)
private def c12_1211 : Claim 12 [2,4,7,2,3,5] := claimChunk [939419029,508951819,336764935,250671493,1533,928213003,842119561,497745793,325558909,325558909,912626983,912626983,2301,826533541,826533541,826533541,482159773,654346657,654346657,928213003,928213003,956910817,309972889,826533541,826533541,882023401,309972889,669932677,826533541,797835727,956910817] (by decide +kernel)
private def c12_1212 : Claim 12 [2,4,7,2,3,6] := claimChunk [1533,922192921,836099479,922192921,836099479] (by decide +kernel)
private def c12_1213 : Claim 12 [2,4,7,2,3,7] := claimChunk [1533,929853091,843759649,499385881,327198997,327198997,937778941,507311731,335124847,249031405,912626983,912626983,836099479,836099479,2685,836099479,482159773,654346657,654346657,937778941,319538827,843759649,319538827,679498615,836099479,327198997,836099479,826533541,336764935,836099479,937778941] (by decide +kernel)
private def c12_1214 : Claim 12 [2,4,7,2,3,8] := claimChunk [930561679,844468237,2301,500094469,241814143,241814143,938133235,507666025,842473855,335479141,2685,325913203,922192921,836099479,922192921,836099479,491725711,938133235,319538827,844468237,319538827,679852909,928567297,842473855,922192921,327907585,836099479,938133235,337473523,922192921,852039793] (by decide +kernel)
private def c12_1215 : Claim 12 [2,4,7,2,3,9] := claimChunk [500094469,327907585,500094469,241814143,241814143,500094469,213116329,213116329,7581,852039793,249385699,852039793,335479141,842473855,842119561,335479141,335479141,7581,836099479,836099479,912626983,836099479,912626983,679498615,912626983,912626983,937778941,836099479,842119561,937778941,836099479,336764935,851685499,233445385,937778941,938133235,319538827,319538827,7581,938133235,928213003,912626983,842473855,336764935,912626983,836099479] (by decide +kernel)
private def c12_1216 : Claim 12 [2,4,7,2,3] := split 10 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_1206⟩,c12_1207⟩,c12_1208⟩,c12_1209⟩,c12_1210⟩,c12_1211⟩,c12_1212⟩,c12_1213⟩,c12_1214⟩,c12_1215⟩
private def c12_1217 : Claim 12 [2,4,7,2] := split 4 (by decide +kernel) ⟨⟨⟨⟨trivial,c12_1203⟩,c12_1204⟩,c12_1205⟩,c12_1216⟩
private def c12_1218 : Claim 12 [2,4,7,3,0,0] := claimChunk [1533,938359063,507891853,335704969,249611527,1533,938359063,507891853,852265621,249611527,1533,935170417,504703207,935170417,676890091,504703207,2301,852265621,335704969,364402783,852265621,852265621,364402783,2685,852265621,880963435,364402783] (by decide +kernel)
private def c12_1219 : Claim 12 [2,4,7,3,0,1] := claimChunk [11697,1533,1533,922415833,836322391,922415833,922415833,836322391,922415833,836322391,922415833,836322391,912849895,912849895,836322391,836322391,2685,836322391,482382685,654569569,835259509,319761739,835259509,319761739,825693571,835259509,7485] (by decide +kernel)
private def c12_1220 : Claim 12 [2,4,7,3,0,2,0] := claimChunk [2481,11697,11697,11697] (by decide +kernel)
private def c12_1221 : Claim 12 [2,4,7,3,0,2,1] := claimChunk [1533,922415833,836322391,922415833,922415833,836322391] (by decide +kernel)
private def c12_1222 : Claim 12 [2,4,7,3,0,2,2] := claimChunk [928790209,842696767,2301,498322999,240042673,240042673] (by decide +kernel)
private def c12_1223 : Claim 12 [2,4,7,3,0,2,3] := claimChunk [928790209,928790209,842696767,491948623,233668297,233668297,491948623,491948623,233668297,2481,498322999,491948623,498322999,491948623,491948623] (by decide +kernel)
private def c12_1224 : Claim 12 [2,4,7,3,0,2,4] := claimChunk [922415833,836322391,922415833,836322391] (by decide +kernel)
private def c12_1225 : Claim 12 [2,4,7,3,0,2,5] := claimChunk [911787013,911787013,835259509,835259509,2685,835259509] (by decide +kernel)
private def c12_1226 : Claim 12 [2,4,7,3,0,2,6] := claimChunk [825693571,911787013,911787013,491948623,233668297,835259509,507888937,233668297,491948623,835259509,507888937,233668297,835259509,249608611,491948623] (by decide +kernel)
private def c12_1227 : Claim 12 [2,4,7,3,0,2,7] := claimChunk [939419029,508951819,336764935,250671493] (by decide +kernel)
private def c12_1228 : Claim 12 [2,4,7,3,0,2,8] := claimChunk [853325587,482382685,482382685,843759649,250671493,482382685,319761739,319761739,319761739,327198997,319761739,310195801,336764935,335702053,319761739] (by decide +kernel)
private def c12_1229 : Claim 12 [2,4,7,3,0,2,9] := claimChunk [939419029,224102359,482382685,843759649,508951819,482382685,319761739,310195801,319761739,250671493,310195801,319761739,2481,336764935,319761739] (by decide +kernel)
private def c12_1230 : Claim 12 [2,4,7,3,0,2,10] := claimChunk [853325587,2877,224102359,843759649,482382685,223039477,233668297,318698857,224102359,335702053,318698857,2481,319761739] (by decide +kernel)
private def c12_1231 : Claim 12 [2,4,7,3,0,2] := split 11 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_1220⟩,c12_1221⟩,c12_1222⟩,c12_1223⟩,c12_1224⟩,c12_1225⟩,c12_1226⟩,c12_1227⟩,c12_1228⟩,c12_1229⟩,c12_1230⟩
private def c12_1232 : Claim 12 [2,4,7,3,0] := split 3 (by decide +kernel) ⟨⟨⟨trivial,c12_1218⟩,c12_1219⟩,c12_1231⟩
private def c12_1233 : Claim 12 [2,4,7,3,1,0] := claimChunk [1533,934593211,504126001,676312885,504126001] (by decide +kernel)
private def c12_1234 : Claim 12 [2,4,7,3,1,1] := claimChunk [1533,937781857,507314647,851688415,249034321] (by decide +kernel)
private def c12_1235 : Claim 12 [2,4,7,3,1,2] := claimChunk [1533,937781857,507314647,851688415,335127763,249034321,2301,934593211,676312885,733708513,937781857,937781857,736897159,2685,934593211,991988839,937781857] (by decide +kernel)
private def c12_1236 : Claim 12 [2,4,7,3,1,3] := claimChunk [1533,934947505,504480295,676667179,504480295] (by decide +kernel)
private def c12_1237 : Claim 12 [2,4,7,3,1,4] := claimChunk [1533,1533,1533,934593211,504126001,934593211,676312885,504126001] (by decide +kernel)
private def c12_1238 : Claim 12 [2,4,7,3,1,5] := claimChunk [934947505,504480295,676667179,504480295,1533,913099213,913099213,827005771,913099213,913099213,934593211,504126001,2301,934593211,676312885,733708513,848499769,331939117,245845675,482632003,482632003,482632003,934593211,934593211,733708513,867985939,351425287,351425287,867985939,351425287,867985939] (by decide +kernel)
private def c12_1239 : Claim 12 [2,4,7,3,1,6] := claimChunk [1533,922665151,836571709,922665151,836571709] (by decide +kernel)
private def c12_1240 : Claim 12 [2,4,7,3,1,7] := claimChunk [1533,934947505,504480295,934947505,676667179,504480295,922665151,836571709,922665151,836571709,921956563,835863121,912390625,921956563,2685,912390625,491489353,319302469,319302469,492197941,233917615,877551877,360991225,360991225,492197941,877551877,877551877,360991225,877551877,877551877,877551877] (by decide +kernel)
private def c12_1241 : Claim 12 [2,4,7,3,1,8] := claimChunk [934947505,504480295,2301,934947505,676667179,734062807,922665151,836571709,913099213,922665151,2685,913099213,940127617,509660407,337473523,251380081,854034175,492197941,233917615,877551877,360991225,360991225,654818887,654818887,664384825,877551877,877551877,1049738761,877551877,1049738761,1049738761] (by decide +kernel)
private def c12_1242 : Claim 12 [2,4,7,3,1,9] := claimChunk [848854063,246199969,934593211,676312885,733708513,991988839,934947505,733708513,7581,492197941,320011057,921956563,654818887,912390625,654818887,921956563,921956563,7581,509660407,492197941,233917615,877551877,360991225,360991225,654818887,654818887,664384825,877551877,877551877,1049738761,877551877,1049738761,1049738761,337473523,877551877,360991225,360991225,233917615,7581,491489353,867985939,1040172823,867985939,1040172823,1040172823,492197941] (by decide +kernel)
private def c12_1243 : Claim 12 [2,4,7,3,1] := split 10 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_1233⟩,c12_1234⟩,c12_1235⟩,c12_1236⟩,c12_1237⟩,c12_1238⟩,c12_1239⟩,c12_1240⟩,c12_1241⟩,c12_1242⟩
private def c12_1244 : Claim 12 [2,4,7,3,2,0] := claimChunk [1533,915812713,915812713,485345503,657532387] (by decide +kernel)
private def c12_1245 : Claim 12 [2,4,7,3,2,1] := claimChunk [1533,1533,1533,912272689,912272689,826179247,912272689,912272689] (by decide +kernel)
private def c12_1246 : Claim 12 [2,4,7,3,2,2] := claimChunk [1533,921838627,835745185,921838627,835745185] (by decide +kernel)
private def c12_1247 : Claim 12 [2,4,7,3,2,3] := claimChunk [1533,915812713,915812713,485345503,657532387,657532387,937778941,507311731,335124847,249031405,921838627,835745185,912272689,921838627,2685,912272689,491371417,319184533,319184533,937778941,653992363,801021457,653992363,801021457,921838627,284460805,912272689,921838627,294026743,921838627,810587395] (by decide +kernel)
private def c12_1248 : Claim 12 [2,4,7,3,2,4] := claimChunk [11697,915815629,915815629,485348419,657535303,657535303,2685,826533541,826533541,826533541,313161535,829722187,829722187,2877,309972889,826533541,313161535] (by decide +kernel)
private def c12_1249 : Claim 12 [2,4,7,3,2,5] := claimChunk [2481,11697,934944589,504477379,915815629,915815629,485348419,934944589,657535303,2481,657535303,676664263,2685,852039793,335479141,364176955,826533541,826533541,826533541,313161535,852039793,829722187,2481,829722187,880737607,2877,309972889,852039793,826533541,2481,797835727] (by decide +kernel)
private def c12_1250 : Claim 12 [2,4,7,3,2,6] := claimChunk [11697,11697,848851147,246197053,829722187,915461335,915815629,915461335,915815629,676309969,227068093,934590295,934944589,657181009,657181009,7581,852039793,335479141,364176955,880737607,364176955,364176955,7581,829722187,829722187,829722187,313161535,826179247,826179247,877548961,826533541,826179247,313161535,797835727,797835727,880383313,797481433,848851147,829722187,829722187,313161535,7581,880737607,851685499,801024373,801024373] (by decide +kernel)
private def c12_1251 : Claim 12 [2,4,7,3,2] := split 7 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨trivial,c12_1244⟩,c12_1245⟩,c12_1246⟩,c12_1247⟩,c12_1248⟩,c12_1249⟩,c12_1250⟩
private def c12_1252 : Claim 12 [2,4,7,3,3,0] := claimChunk [1533,912624067,912624067,826530625,912624067,912624067,2301,485345503,485345503,485345503,227065177,485345503,485345503,2685,227065177,485345503,427949875] (by decide +kernel)
private def c12_1253 : Claim 12 [2,4,7,3,3,1] := claimChunk [934711147,504243937,676430821,504243937,1533,912272689,912272689,826179247,912272689,912272689,915812713,915812713,2301,485345503,485345503,485345503,829719271,915812713,915812713,481805479,481805479,481805479,223525153,481805479,481805479,867749581,227065177,223525153,485345503,223525153,481805479] (by decide +kernel)
private def c12_1254 : Claim 12 [2,4,7,3,3,2] := claimChunk [1533,934711147,504243937,934711147,676430821,504243937,921838627,835745185,921838627,835745185,928213003,842119561,507311731,249031405,2685,249031405,928213003,928213003,842119561,491371417,233091091,877315519,507311731,233091091,491371417,877315519,507311731,233091091,877315519,249031405,491371417] (by decide +kernel)
private def c12_1255 : Claim 12 [2,4,7,3,3,3] := claimChunk [915812713,915812713,2301,485345503,485345503,485345503,921838627,835745185,912272689,921838627,2685,912272689,940127617,509660407,337473523,251380081,854034175,491371417,233091091,801021457,801021457,233091091,653992363,653992363,663558301,284460805,653992363,663558301,294026743,294026743,663558301] (by decide +kernel)
private def c12_1256 : Claim 12 [2,4,7,3,3,4,0] := claimChunk [829719271,915812713,915812713,934711147,676430821,733826449,227065177,485345503,485345503,992106775,227065177,733826449,485345503,427949875,1006383511] (by decide +kernel)
private def c12_1257 : Claim 12 [2,4,7,3,3,4,1] := claimChunk [921838627,921838627,835745185,921838627,921838627,912272689,507311731,921838627,507311731,912272689,507311731,239465467,921838627,249031405,1006383511] (by decide +kernel)
private def c12_1258 : Claim 12 [2,4,7,3,3,4,2] := claimChunk [509660407,928213003,928213003,801021457,801021457,801021457,679498615,507311731,679498615,284460805,284460805,284460805,294026743,294026743,121839859] (by decide +kernel)
private def c12_1259 : Claim 12 [2,4,7,3,3,4,3] := claimChunk [337473523,491371417,491371417,877315519,877315519,233091091,663558301,663558301,653992363,877315519,663558301,653992363,1049502403,1049502403,663558301] (by decide +kernel)
private def c12_1260 : Claim 12 [2,4,7,3,3,4,4] := claimChunk [337473523,801021457,491371417,801021457,928213003,491371417,360754867,928213003,233091091,996817573,491371417,294026743,491371417,294026743,653992363,294026743,491371417,679498615,1039936465,653992363,669932677,663558301] (by decide +kernel)
private def c12_1261 : Claim 12 [2,4,7,3,3,4] := split 5 (by decide +kernel) ⟨⟨⟨⟨⟨trivial,c12_1256⟩,c12_1257⟩,c12_1258⟩,c12_1259⟩,c12_1260⟩
private def c12_1262 : Claim 12 [2,4,7,3,3,5] := claimChunk [11697,916287859,916287859,485820649,658007533,658007533,2685,827005771,827005771,827005771,313633765,830194417,830194417,2877,310445119,827005771,313633765] (by decide +kernel)
private def c12_1263 : Claim 12 [2,4,7,3,3,6] := claimChunk [2481,11697,915815629,915815629,934944589,504477379,934944589,485348419,485348419,2481,504477379,485348419,2685,826533541,826533541,826533541,852039793,335479141,364176955,852039793,313161535,313161535,2481,364176955,313161535,2877,852039793,309972889,309972889,2481,313161535] (by decide +kernel)
private def c12_1264 : Claim 12 [2,4,7,3,3,7,0] := claimChunk [11697,11697,11697] (by decide +kernel)
private def c12_1265 : Claim 12 [2,4,7,3,3,7,1] := claimChunk [829722187,915815629,915815629] (by decide +kernel)
private def c12_1266 : Claim 12 [2,4,7,3,3,7,2] := claimChunk [848851147,485820649,246197053,915579271,246197053,485820649] (by decide +kernel)
private def c12_1267 : Claim 12 [2,4,7,3,3,7,3] := claimChunk [934944589,227068093,485348419,657298945,504477379,485348419] (by decide +kernel)
private def c12_1268 : Claim 12 [2,4,7,3,3,7,4] := claimChunk [934944589,485820649,227068093,657298945,485820649,485348419,504477379,485820649,485348419,958553821] (by decide +kernel)
private def c12_1269 : Claim 12 [2,4,7,3,3,7,5] := claimChunk [826533541,826533541,826533541] (by decide +kernel)
private def c12_1270 : Claim 12 [2,4,7,3,3,7,6] := claimChunk [310445119,827005771,827005771] (by decide +kernel)
private def c12_1271 : Claim 12 [2,4,7,3,3,7,7] := claimChunk [826533541,797835727,797835727,827005771,798307957,958553821] (by decide +kernel)
private def c12_1272 : Claim 12 [2,4,7,3,3,7,8] := claimChunk [852039793,335479141,364176955] (by decide +kernel)
private def c12_1273 : Claim 12 [2,4,7,3,3,7,9] := claimChunk [848851147,313161535,313161535,826297183,360988309,313161535] (by decide +kernel)
private def c12_1274 : Claim 12 [2,4,7,3,3,7,10] := claimChunk [852039793,826297183,848851147,364176955,313161535,310445119,797599369,313161535,332290495,313161535] (by decide +kernel)
private def c12_1275 : Claim 12 [2,4,7,3,3,7,11] := claimChunk [829485829,829485829,829485829] (by decide +kernel)
private def c12_1276 : Claim 12 [2,4,7,3,3,7,12] := claimChunk [852039793,826297183,312925177,309972889,281275075,313633765,364176955,281275075,313633765,313633765] (by decide +kernel)
private def c12_1277 : Claim 12 [2,4,7,3,3,7,13] := claimChunk [852039793,312925177,929856007,313161535,313633765,284463721,364176955,284463721,313633765,284935951] (by decide +kernel)
private def c12_1278 : Claim 12 [2,4,7,3,3,7] := split 14 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_1264⟩,c12_1265⟩,c12_1266⟩,c12_1267⟩,c12_1268⟩,c12_1269⟩,c12_1270⟩,c12_1271⟩,c12_1272⟩,c12_1273⟩,c12_1274⟩,c12_1275⟩,c12_1276⟩,c12_1277⟩
private def c12_1279 : Claim 12 [2,4,7,3,3,8] := claimChunk [11697,915815629,915815629,485348419,657535303,657535303,2685,826533541,826533541,826533541,313161535,829722187,829722187,2877,309972889,826533541,313161535] (by decide +kernel)
private def c12_1280 : Claim 12 [2,4,7,3,3,9,0] := claimChunk [11697,11697,11697] (by decide +kernel)
private def c12_1281 : Claim 12 [2,4,7,3,3,9,1] := claimChunk [829722187,915461335,915815629,915461335,915815629,958553821] (by decide +kernel)
private def c12_1282 : Claim 12 [2,4,7,3,3,9,2] := claimChunk [934590295,676309969,504123085] (by decide +kernel)
private def c12_1283 : Claim 12 [2,4,7,3,3,9,3] := claimChunk [227068093,657181009,657535303,657181009,657535303,700273495] (by decide +kernel)
private def c12_1284 : Claim 12 [2,4,7,3,3,9,4] := claimChunk [934590295,227068093,977682781,484994125,676309969,485348419,719402455,657181009,657535303,614180053] (by decide +kernel)
private def c12_1285 : Claim 12 [2,4,7,3,3,9,5] := claimChunk [929856007,929856007,958553821] (by decide +kernel)
private def c12_1286 : Claim 12 [2,4,7,3,3,9,6] := claimChunk [826533541,826533541,826533541] (by decide +kernel)
private def c12_1287 : Claim 12 [2,4,7,3,3,9,7] := claimChunk [826179247,826179247,335124847,826179247,363822661,700273495] (by decide +kernel)
private def c12_1288 : Claim 12 [2,4,7,3,3,9,8] := claimChunk [826533541,826179247,926667361,797835727,797835727,363822661,797481433,363822661,719402455,700273495] (by decide +kernel)
private def c12_1289 : Claim 12 [2,4,7,3,3,9,9] := claimChunk [313161535,829722187,829722187] (by decide +kernel)
private def c12_1290 : Claim 12 [2,4,7,3,3,9,10] := claimChunk [1006380595,851685499,313161535,880383313,313161535,829722187] (by decide +kernel)
private def c12_1291 : Claim 12 [2,4,7,3,3,9,11] := claimChunk [312807241,829367893,829367893] (by decide +kernel)
private def c12_1292 : Claim 12 [2,4,7,3,3,9,12] := claimChunk [1006380595,309972889,309618595,848496853,312807241,668387035,797835727,797835727,797481433,829367893] (by decide +kernel)
private def c12_1293 : Claim 12 [2,4,7,3,3,9,13] := claimChunk [1009569241,313161535,851685499,312807241,751288915,671575681,284463721,801024373,880383313,800670079] (by decide +kernel)
private def c12_1294 : Claim 12 [2,4,7,3,3,9] := split 14 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_1280⟩,c12_1281⟩,c12_1282⟩,c12_1283⟩,c12_1284⟩,c12_1285⟩,c12_1286⟩,c12_1287⟩,c12_1288⟩,c12_1289⟩,c12_1290⟩,c12_1291⟩,c12_1292⟩,c12_1293⟩
private def c12_1295 : Claim 12 [2,4,7,3,3,10,0] := claimChunk [11697,11697,11697] (by decide +kernel)
private def c12_1296 : Claim 12 [2,4,7,3,3,10,1] := claimChunk [915815629,915815629,504477379,915815629,504477379,959262409] (by decide +kernel)
private def c12_1297 : Claim 12 [2,4,7,3,3,10,2] := claimChunk [934944589,658007533,676664263,658007533,504477379,700982083] (by decide +kernel)
private def c12_1298 : Claim 12 [2,4,7,3,3,10,3] := claimChunk [485348419,657535303,657535303] (by decide +kernel)
private def c12_1299 : Claim 12 [2,4,7,3,3,10,4] := claimChunk [934944589,485348419,978391369,485820649,485348419,720111043,676664263,658007533,657535303,614888641] (by decide +kernel)
private def c12_1300 : Claim 12 [2,4,7,3,3,10,5] := claimChunk [672284269,930564595,959262409] (by decide +kernel)
private def c12_1301 : Claim 12 [2,4,7,3,3,10,6] := claimChunk [826533541,826533541,335479141,826533541,364176955,700982083] (by decide +kernel)
private def c12_1302 : Claim 12 [2,4,7,3,3,10,7] := claimChunk [827005771,827005771,827005771] (by decide +kernel)
private def c12_1303 : Claim 12 [2,4,7,3,3,10,8] := claimChunk [826533541,827005771,927375949,826533541,364176955,797835727,364176955,720111043,798307957,700982083] (by decide +kernel)
private def c12_1304 : Claim 12 [2,4,7,3,3,10,9] := claimChunk [852039793,852039793,364176955] (by decide +kernel)
private def c12_1305 : Claim 12 [2,4,7,3,3,10,10] := claimChunk [313161535,829722187,829722187] (by decide +kernel)
private def c12_1306 : Claim 12 [2,4,7,3,3,10,11] := claimChunk [748808857,852039793,310445119,848851147,313161535,669095623,880737607,313161535,848851147,829722187] (by decide +kernel)
private def c12_1307 : Claim 12 [2,4,7,3,3,10,12] := claimChunk [1007089183,309972889,313633765,826533541,797835727,830194417] (by decide +kernel)
private def c12_1308 : Claim 12 [2,4,7,3,3,10,13] := claimChunk [1010277829,852039793,313161535,751997503,313633765,672284269,313161535,880737607,801024373,801496603] (by decide +kernel)
private def c12_1309 : Claim 12 [2,4,7,3,3,10] := split 14 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_1295⟩,c12_1296⟩,c12_1297⟩,c12_1298⟩,c12_1299⟩,c12_1300⟩,c12_1301⟩,c12_1302⟩,c12_1303⟩,c12_1304⟩,c12_1305⟩,c12_1306⟩,c12_1307⟩,c12_1308⟩
private def c12_1310 : Claim 12 [2,4,7,3,3,11,0] := claimChunk [11697,11697,11697,11697] (by decide +kernel)
private def c12_1311 : Claim 12 [2,4,7,3,3,11,1] := claimChunk [829722187,2973,915461335,915461335,958553821,246197053] (by decide +kernel)
private def c12_1312 : Claim 12 [2,4,7,3,3,11,2] := claimChunk [2973,934590295,485820649,657298945,676309969,676664263] (by decide +kernel)
private def c12_1313 : Claim 12 [2,4,7,3,3,11,3] := claimChunk [934590295,977682781,227068093,485820649,657181009,657535303,657181009,658007533,676309969,657535303] (by decide +kernel)
private def c12_1314 : Claim 12 [2,4,7,3,3,11,4] := claimChunk [2973,671575681,958553821,672284269] (by decide +kernel)
private def c12_1315 : Claim 12 [2,4,7,3,3,11,5] := claimChunk [2973,826533541,826533541,364176955,797835727,364176955] (by decide +kernel)
private def c12_1316 : Claim 12 [2,4,7,3,3,11,6] := claimChunk [826533541,926667361,310445119,826533541,364176955,797835727,364176955,827005771,826297183,827005771] (by decide +kernel)
private def c12_1317 : Claim 12 [2,4,7,3,3,11,7] := claimChunk [2973,852039793,880737607,364176955] (by decide +kernel)
private def c12_1318 : Claim 12 [2,4,7,3,3,11,8] := claimChunk [748100269,852039793,313161535,848496853,310445119,312807241,829722187,829367893,801024373,877194667] (by decide +kernel)
private def c12_1319 : Claim 12 [2,4,7,3,3,11,9] := claimChunk [1009569241,313161535,313633765,829722187,801024373,830194417] (by decide +kernel)
private def c12_1320 : Claim 12 [2,4,7,3,3,11,10] := claimChunk [748808857,848851147,313161535,310445119,313161535,797481433,798307957] (by decide +kernel)
private def c12_1321 : Claim 12 [2,4,7,3,3,11] := split 11 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_1310⟩,c12_1311⟩,c12_1312⟩,c12_1313⟩,c12_1314⟩,c12_1315⟩,c12_1316⟩,c12_1317⟩,c12_1318⟩,c12_1319⟩,c12_1320⟩
private def c12_1322 : Claim 12 [2,4,7,3,3] := split 12 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_1252⟩,c12_1253⟩,c12_1254⟩,c12_1255⟩,c12_1261⟩,c12_1262⟩,c12_1263⟩,c12_1278⟩,c12_1279⟩,c12_1294⟩,c12_1309⟩,c12_1321⟩
private def c12_1323 : Claim 12 [2,4,7,3] := split 4 (by decide +kernel) ⟨⟨⟨⟨trivial,c12_1232⟩,c12_1243⟩,c12_1251⟩,c12_1322⟩
private def c12_1324 : Claim 12 [2,4,7,4,0] := claimChunk [12135,2919,12135,12135,12135] (by decide +kernel)
private def c12_1325 : Claim 12 [2,4,7,4,1] := claimChunk [938369431,507902221,249621895,1533,935180785,504713575,676900459,504713575] (by decide +kernel)
private def c12_1326 : Claim 12 [2,4,7,4,2] := claimChunk [1533,922426201,836332759,922426201,836332759,1533,916048909,916048909,485581699,657768583,1533,916048909,916048909,485581699,657768583,657768583,2301,826766821,826766821,826766821,313394815,829955467,829955467,9831,310206169,826766821,313394815] (by decide +kernel)
private def c12_1327 : Claim 12 [2,4,7,4,3] := claimChunk [669,669,669,669,669] (by decide +kernel)
private def c12_1328 : Claim 12 [2,4,7,4,4] := claimChunk [1533,938133235,507666025,335479141,249385699,1533,1533,938133235,507666025,852039793,335479141,249385699,939196117,508728907,2301,853102675,336542023,365239837,853102675,250448581,853102675,336542023,365239837,881800489,365239837,365239837,7581] (by decide +kernel)
private def c12_1329 : Claim 12 [2,4,7,4,5] := claimChunk [717,1533,1533,928803493,842710051,498336283,326149399,326149399,938369431,507902221,335715337,249621895,939432313,508965103,843772933,336778219,9831,327212281,853338871,250684777,853338871,336778219,843772933,842710051,336778219,336778219,7581] (by decide +kernel)
private def c12_1330 : Claim 12 [2,4,7,4,6,0] := claimChunk [717,717,717,717] (by decide +kernel)
private def c12_1331 : Claim 12 [2,4,7,4,6,1] := claimChunk [1533,928567297,842473855,498100087,325913203,325913203] (by decide +kernel)
private def c12_1332 : Claim 12 [2,4,7,4,6,2] := claimChunk [928803493,928803493,842710051,498336283,498336283,240055957,9933,498336283,670286971,498336283,211358143,957265111] (by decide +kernel)
private def c12_1333 : Claim 12 [2,4,7,4,6,3] := claimChunk [939196117,508728907,336542023,250448581] (by decide +kernel)
private def c12_1334 : Claim 12 [2,4,7,4,6,4] := claimChunk [928803493,842710051,249621895,9831,249621895] (by decide +kernel)
private def c12_1335 : Claim 12 [2,4,7,4,6,5] := claimChunk [928803493,928803493,842710051,853102675,507902221,843536737,507902221,336542023,507902221,326976085,507902221,240055957,336542023,249621895,938133235] (by decide +kernel)
private def c12_1336 : Claim 12 [2,4,7,4,6,6] := claimChunk [939432313,843772933,508965103,843772933,508965103,680915791,327212281,9933,336778219,853102675] (by decide +kernel)
private def c12_1337 : Claim 12 [2,4,7,4,6,7] := claimChunk [853338871,2973,843772933,843772933,938133235,250684777,336778219,9933,336778219] (by decide +kernel)
private def c12_1338 : Claim 12 [2,4,7,4,6] := split 8 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_1330⟩,c12_1331⟩,c12_1332⟩,c12_1333⟩,c12_1334⟩,c12_1335⟩,c12_1336⟩,c12_1337⟩
private def c12_1339 : Claim 12 [2,4,7,4] := split 7 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨trivial,c12_1324⟩,c12_1325⟩,c12_1326⟩,c12_1327⟩,c12_1328⟩,c12_1329⟩,c12_1338⟩
private def c12_1340 : Claim 12 [2,4,7,5,0] := claimChunk [615,615,615,12135,2919,12135,12135,12135] (by decide +kernel)
private def c12_1341 : Claim 12 [2,4,7,5,1] := claimChunk [938359225,507892015,249611689,1533,935170579,504703369,676890253,504703369] (by decide +kernel)
private def c12_1342 : Claim 12 [2,4,7,5,2] := claimChunk [1533,922426201,836332759,922426201,836332759,615,1533,1533,912850057,912850057,826756615,912850057,912850057,615,615,615,615,1533,916048909,916048909,485581699,657768583,657768583,912850057,912850057,2301,826756615,826756615,826756615,482382847,654569731,654569731,829955467,829955467,829955467,310195963,826756615,826756615,9831,310195963,313394815,826756615,798058801,829955467] (by decide +kernel)
private def c12_1343 : Claim 12 [2,4,7,5,3] := claimChunk [669,669,669,669,669] (by decide +kernel)
private def c12_1344 : Claim 12 [2,4,7,5,4] := claimChunk [1533,938123029,507655819,335468935,249375493,1533,1533,938123029,507655819,852029587,335468935,249375493,939185911,508718701,2301,853092469,336531817,365229631,853092469,250438375,853092469,336531817,365229631,881790283,365229631,365229631,7581] (by decide +kernel)
private def c12_1345 : Claim 12 [2,4,7,5,5] := claimChunk [717,1533,1533,928803493,842710051,498336283,326149399,326149399,615,928793287,842699845,498326077,326139193,326139193,615,615,939432313,508965103,929856169,843762727,499388959,853338871,327202075,9831,327202075,336778219,615,615,853338871,250684777,843762727,843762727,842699845,843762727,842699845,336778219,241108633,853338871,852275989,327202075,327202075,7581] (by decide +kernel)
private def c12_1346 : Claim 12 [2,4,7,5,6,0] := claimChunk [717,717,717,717] (by decide +kernel)
private def c12_1347 : Claim 12 [2,4,7,5,6,1] := claimChunk [1533,928567297,842473855,498100087,325913203,325913203] (by decide +kernel)
private def c12_1348 : Claim 12 [2,4,7,5,6,2] := claimChunk [928803493,928803493,842710051,498336283,498336283,240055957,9933,498336283,670286971,498336283,211358143,957265111] (by decide +kernel)
private def c12_1349 : Claim 12 [2,4,7,5,6,3] := claimChunk [615,929619973,843526531,499152763,326965879,326965879] (by decide +kernel)
private def c12_1350 : Claim 12 [2,4,7,5,6,4] := claimChunk [615,615,928793287,842699845,499152763,240045751,9831,326965879,240045751] (by decide +kernel)
private def c12_1351 : Claim 12 [2,4,7,5,6,5] := claimChunk [615,615,615,928793287,928793287,842699845,843526531,843526531,928557091,843526531,507902221,928557091,326965879,498326077,498326077,326965879,507902221,240045751,240872437,853102675,498326077,326965879,336542023,498326077,670276765,326965879,240045751,928557091] (by decide +kernel)
private def c12_1352 : Claim 12 [2,4,7,5,6,6] := claimChunk [615,615,615,929856169,843762727,508965103,843762727,508965103,680915791,499388959,327202075,853338871,499388959,671339647,336778219,9933,327202075,843526531] (by decide +kernel)
private def c12_1353 : Claim 12 [2,4,7,5,6,7] := claimChunk [615,615,615,615,843762727,2973,843762727,843762727,938133235,250684777,853338871,928557091,241108633,327202075,9933,842463649,326139193] (by decide +kernel)
private def c12_1354 : Claim 12 [2,4,7,5,6] := split 8 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_1346⟩,c12_1347⟩,c12_1348⟩,c12_1349⟩,c12_1350⟩,c12_1351⟩,c12_1352⟩,c12_1353⟩
private def c12_1355 : Claim 12 [2,4,7,5] := split 7 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨trivial,c12_1340⟩,c12_1341⟩,c12_1342⟩,c12_1343⟩,c12_1344⟩,c12_1345⟩,c12_1354⟩
private def c12_1356 : Claim 12 [2,4,7,6,0] := claimChunk [12135,2919,12135,12135,12135,12135,2919,12135,12135,12135,12135,2919,12135,12135,12135,12135,12135,12135,12135,12135,12135,12135,12135,12135,12135,12135,12135] (by decide +kernel)
private def c12_1357 : Claim 12 [2,4,7,6,1] := claimChunk [1533,938359225,507892015,335705131,249611689,1533,938359225,507892015,852265783,249611689,1533,935170579,504703369,935170579,676890253,504703369,2301,852265783,335705131,364402945,852265783,852265783,364402945,2685,852265783,880963597,364402945] (by decide +kernel)
private def c12_1358 : Claim 12 [2,4,7,6,2] := claimChunk [1533,935180785,504713575,676900459,504713575,1533,935180785,504713575,676900459,504713575,1533,1533,1533,938356309,507889099,852262867,335702215,249608773,935180785,504713575,676900459,504713575,1533,922770127,836676685,922770127,922770127,836676685,938356309,507889099,2301,852262867,335702215,364400029,938356309,680075983,507889099,492302917,234022591,234022591,852262867,852262867,364400029,868219219,351658567,351658567,868219219,351658567,868219219] (by decide +kernel)
private def c12_1359 : Claim 12 [2,4,7,6,3] := claimChunk [1533,916048909,916048909,485581699,657768583,1533,1533,1533,922415995,836322553,922415995,922415995,836322553,1533,922415995,836322553,922415995,836322553,1533,916048909,916048909,485581699,657768583,657768583,922770127,836676685,922770127,836676685,912850057,912850057,836322553,836322553,2685,836322553,482382847,654569731,654569731,492302917,319761901,801257653,319761901,801257653,836322553,284697001,836322553,826756615,294262939,836322553,810823591] (by decide +kernel)
private def c12_1360 : Claim 12 [2,4,7,6,4,0] := claimChunk [1533,912860263,912860263,826766821,912860263,912860263,2301,485581699,485581699,485581699,227301373,485581699,485581699,2685,227301373,485581699,428186071] (by decide +kernel)
private def c12_1361 : Claim 12 [2,4,7,6,4,1] := claimChunk [935534917,505067707,677254591,505067707,1533,922415995,836322553,922415995,922415995,836322553,916048909,916048909,2301,485581699,485581699,485581699,829955467,916048909,916048909,491948785,233668459,233668459,491948785,491948785,233668459,868573351,227301373,491948785,485581699,491948785,491948785] (by decide +kernel)
private def c12_1362 : Claim 12 [2,4,7,6,4,2] := claimChunk [1533,916403041,916403041,485935831,658122715,658122715,922415995,836322553,922415995,836322553,928790371,842696929,507889099,249608773,2685,249608773,928790371,928790371,842696929,491948785,233668459,801611785,507889099,233668459,491948785,285051133,507889099,233668459,294617071,249608773,491948785] (by decide +kernel)
private def c12_1363 : Claim 12 [2,4,7,6,4,3] := claimChunk [916048909,916048909,2301,485581699,485581699,485581699,912850057,912850057,836322553,836322553,2685,836322553,938356309,507889099,335702215,249608773,938356309,482382847,482382847,801257653,801257653,482382847,319761901,319761901,319761901,284697001,319761901,310195963,294262939,294262939,319761901] (by decide +kernel)
private def c12_1364 : Claim 12 [2,4,7,6,4,4,0] := claimChunk [829955467,916048909,916048909,485935831,485935831,485935831,227301373,485581699,485581699,485935831,227301373,428540203,485581699,428186071,7527] (by decide +kernel)
private def c12_1365 : Claim 12 [2,4,7,6,4,4,1] := claimChunk [826756615,912850057,912850057,836322553,826756615,836322553,320116033,826756615,836676685,836322553,836676685,827110747,836322553,836676685,7527] (by decide +kernel)
private def c12_1366 : Claim 12 [2,4,7,6,4,4,2] := claimChunk [852262867,842696929,249608773,801257653,801257653,801257653,335702215,249608773,320116033,284697001,284697001,284697001,294262939,294262939,122076055] (by decide +kernel)
private def c12_1367 : Claim 12 [2,4,7,6,4,4,3] := claimChunk [938356309,224102521,482382847,842696929,507889099,482382847,319761901,310195963,319761901,249608773,310195963,319761901,294617071,335702215,319761901] (by decide +kernel)
private def c12_1368 : Claim 12 [2,4,7,6,4,4,4] := claimChunk [938356309,801257653,224102521,801257653,482736979,482382847,507889099,842696929,482382847,7527,233668459,294262939,224102521,294262939,319761901,294262939,224102521,234022591,294617071,319761901,326136277,319761901] (by decide +kernel)
private def c12_1369 : Claim 12 [2,4,7,6,4,4] := split 5 (by decide +kernel) ⟨⟨⟨⟨⟨trivial,c12_1364⟩,c12_1365⟩,c12_1366⟩,c12_1367⟩,c12_1368⟩
private def c12_1370 : Claim 12 [2,4,7,6,4] := split 5 (by decide +kernel) ⟨⟨⟨⟨⟨trivial,c12_1360⟩,c12_1361⟩,c12_1362⟩,c12_1363⟩,c12_1369⟩
private def c12_1371 : Claim 12 [2,4,7,6,5] := claimChunk [1533,938123029,507655819,335468935,249375493,1533,1533,938123029,507655819,852029587,335468935,249375493,939185911,508718701,2301,853092469,336531817,365229631,853092469,250438375,853092469,336531817,365229631,881790283,365229631,365229631,7581] (by decide +kernel)
private def c12_1372 : Claim 12 [2,4,7,6,6] := claimChunk [1533,1533,1533,928790371,842696929,498323161,326136277,326136277,938356309,507889099,335702215,249608773,939419191,508951981,843759811,336765097,2685,327199159,853325749,250671655,853325749,336765097,843759811,842696929,336765097,336765097,7581] (by decide +kernel)
private def c12_1373 : Claim 12 [2,4,7,6,7,0] := claimChunk [939185911,508718701,336531817,250438375] (by decide +kernel)
private def c12_1374 : Claim 12 [2,4,7,6,7,1] := claimChunk [1533,939185911,508718701,853092469,336531817,250438375] (by decide +kernel)
private def c12_1375 : Claim 12 [2,4,7,6,7,2] := claimChunk [939185911,508718701,2301,853092469,336531817,365229631] (by decide +kernel)
private def c12_1376 : Claim 12 [2,4,7,6,7,3] := claimChunk [853092469,336531817,250438375,853092469,336531817,365229631,498323161,498323161,240042835,881790283,365229631,365229631,1005084595,746804269,1005084595] (by decide +kernel)
private def c12_1377 : Claim 12 [2,4,7,6,7,4] := claimChunk [940731229,510264019,338077135,251983693] (by decide +kernel)
private def c12_1378 : Claim 12 [2,4,7,6,7,5] := claimChunk [928790371,842696929,507889099,249608773,2685,249608773] (by decide +kernel)
private def c12_1379 : Claim 12 [2,4,7,6,7,6] := claimChunk [928790371,928790371,842696929,510264019,507889099,995518657,737238331,737238331,507889099,995518657,995518657,737238331,1005084595,1005084595,1005084595] (by decide +kernel)
private def c12_1380 : Claim 12 [2,4,7,6,7,7] := claimChunk [939419191,508951981,336765097,250671655] (by decide +kernel)
private def c12_1381 : Claim 12 [2,4,7,6,7,8] := claimChunk [853325749,843759811,250671655,995518657,737238331,737238331,336765097,250671655,335702215,995518657,995518657,1081612099,1005084595,1091178037,1091178037] (by decide +kernel)
private def c12_1382 : Claim 12 [2,4,7,6,7,9] := claimChunk [939419191,843759811,508951981,996581539,996581539,738301213,682450903,336765097,996581539,996581539,1082674981,327199159,1092240919,1092240919,1092240919] (by decide +kernel)
private def c12_1383 : Claim 12 [2,4,7,6,7,10] := claimChunk [853325749,2973,843759811,995518657,995518657,737238331,510264019,995518657,995518657,1081612099,336765097,1082674981,1082674981] (by decide +kernel)
private def c12_1384 : Claim 12 [2,4,7,6,7] := split 11 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_1373⟩,c12_1374⟩,c12_1375⟩,c12_1376⟩,c12_1377⟩,c12_1378⟩,c12_1379⟩,c12_1380⟩,c12_1381⟩,c12_1382⟩,c12_1383⟩
private def c12_1385 : Claim 12 [2,4,7,6,8] := claimChunk [1533,938713357,508246147,336059263,249965821,1533,1533,929147419,843053977,498680209,326493325,326493325,931273183,845179741,2301,500805973,242525647,242525647,500805973,328619089,500805973,242525647,242525647,500805973,213827833,213827833,7581] (by decide +kernel)
private def c12_1386 : Claim 12 [2,4,7,6,9] := claimChunk [1533,1533,1533,938133235,507666025,852039793,335479141,249385699,1533,1533,928793287,842699845,498326077,326139193,326139193,1533,928793287,842699845,498326077,326139193,326139193,939196117,508728907,931273183,845179741,929856169,843762727,499388959,500805973,327202075,881800489,327202075,365239837,853102675,250448581,500805973,328619089,843762727,843762727,842699845,843762727,842699845,365239837,241108633,881800489,365239837,327202075,327202075,7581] (by decide +kernel)
private def c12_1387 : Claim 12 [2,4,7,6,10,0] := claimChunk [939182995,508715785,336528901,250435459] (by decide +kernel)
private def c12_1388 : Claim 12 [2,4,7,6,10,1] := claimChunk [1533,938133235,507666025,852039793,335479141,249385699] (by decide +kernel)
private def c12_1389 : Claim 12 [2,4,7,6,10,2] := claimChunk [939182995,508715785,2301,853089553,336528901,365226715] (by decide +kernel)
private def c12_1390 : Claim 12 [2,4,7,6,10,3] := claimChunk [853089553,336528901,250435459,938133235,679852909,737248537,938133235,938133235,737248537,881787367,365226715,938133235,881317729,938133235,995528863] (by decide +kernel)
private def c12_1391 : Claim 12 [2,4,7,6,10,4] := claimChunk [1533,938133235,507666025,852039793,335479141,249385699] (by decide +kernel)
private def c12_1392 : Claim 12 [2,4,7,6,10,5] := claimChunk [928793287,842699845,2301,498326077,240045751,240045751] (by decide +kernel)
private def c12_1393 : Claim 12 [2,4,7,6,10,6] := claimChunk [928793287,928793287,842699845,938133235,679852909,737248537,498326077,498326077,240045751,1005081679,498326077,938133235,498326077,211347937,995528863] (by decide +kernel)
private def c12_1394 : Claim 12 [2,4,7,6,10,7] := claimChunk [1533,940731229,510264019,854637787,338077135,251983693] (by decide +kernel)
private def c12_1395 : Claim 12 [2,4,7,6,10,8] := claimChunk [939196117,508728907,928793287,842699845,929147419,843053977,498680209,498326077,240045751,881800489,365239837,240045751] (by decide +kernel)
private def c12_1396 : Claim 12 [2,4,7,6,10,9] := claimChunk [853102675,336542023,250448581,928793287,928793287,842699845,929147419,510264019,843053977,881800489,365239837,365239837,670867093,498326077,498326077,699446809,843053977,240045751,498680209,881800489,498326077,365239837,1005081679,498326077,746801353,1005081679,240045751,1005081679] (by decide +kernel)
private def c12_1397 : Claim 12 [2,4,7,6,10,10] := claimChunk [2301,929856169,843762727,499388959,327202075,327202075] (by decide +kernel)
private def c12_1398 : Claim 12 [2,4,7,6,10,11] := claimChunk [938133235,679852909,737248537,843762727,843762727,842699845,843762727,842699845,957727135,500805973,328619089,328619089,241108633,327202075,326139193,327202075,326139193,1052924491,1005081679,241108633,746801353,241108633,880737607,240045751,1052924491,327202075,326139193,1091175121] (by decide +kernel)
private def c12_1399 : Claim 12 [2,4,7,6,10,12] := claimChunk [939196117,939196117,738311419,929856169,843762727,845179741,843762727,845179741,959852899,500805973,682450903,328619089,881800489,881800489,1053987373,499388959,327202075,327202075,1006144561,499388959,747864235,881800489,241108633,1053987373,242525647,1092238003,327202075,1092238003] (by decide +kernel)
private def c12_1400 : Claim 12 [2,4,7,6,10,13] := claimChunk [2973,938133235,995528863,939196117,843762727,2973,843762727,843762727,957727135,328619089,2973,500805973,510264019,881800489,881800489,1053987373,1005081679,1005081679,241108633,881800489,327202075,326139193,327202075,1091175121,1091175121,326139193] (by decide +kernel)
private def c12_1401 : Claim 12 [2,4,7,6,10] := split 14 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_1387⟩,c12_1388⟩,c12_1389⟩,c12_1390⟩,c12_1391⟩,c12_1392⟩,c12_1393⟩,c12_1394⟩,c12_1395⟩,c12_1396⟩,c12_1397⟩,c12_1398⟩,c12_1399⟩,c12_1400⟩
private def c12_1402 : Claim 12 [2,4,7,6,11] := claimChunk [1533,938369431,507902221,335715337,249621895,1533,1533,938369431,507902221,852275989,335715337,249621895,939432313,508965103,2685,853338871,336778219,365476033,853338871,250684777,853338871,336778219,365476033,882036685,365476033,365476033,7581] (by decide +kernel)
private def c12_1403 : Claim 12 [2,4,7,6,12,0] := claimChunk [1533,929617057,843523615,499149847,326962963,326962963] (by decide +kernel)
private def c12_1404 : Claim 12 [2,4,7,6,12,1] := claimChunk [938133235,507666025,335479141,249385699] (by decide +kernel)
private def c12_1405 : Claim 12 [2,4,7,6,12,2] := claimChunk [928803493,842710051,507902221,249621895,2685,249621895] (by decide +kernel)
private def c12_1406 : Claim 12 [2,4,7,6,12,3] := claimChunk [928803493,928803493,842710051,938133235,507902221,843523615,507902221,679852909,507902221,326962963,507902221,240055957,336528901,249621895,938133235] (by decide +kernel)
private def c12_1407 : Claim 12 [2,4,7,6,12,4] := claimChunk [1533,929619973,843526531,499152763,326965879,326965879] (by decide +kernel)
private def c12_1408 : Claim 12 [2,4,7,6,12,5] := claimChunk [1533,929619973,843526531,499152763,326965879,326965879] (by decide +kernel)
private def c12_1409 : Claim 12 [2,4,7,6,12,6] := claimChunk [938723563,508256353,931155085,845061643,929619973,843526531,499152763,500687875,326965879,881327935,326965879,242407549] (by decide +kernel)
private def c12_1410 : Claim 12 [2,4,7,6,12,7] := claimChunk [938723563,680443237,508256353,500687875,328500991,328500991,843526531,843526531,507902221,843526531,957254905,957254905,326965879,326965879,507902221,326965879,957254905,957254905,240872437,976383865,976383865,326965879,718103539,976383865,249621895,326965879,698974579,957254905] (by decide +kernel)
private def c12_1411 : Claim 12 [2,4,7,6,12,8] := claimChunk [939196117,508728907,2685,853102675,336542023,365239837] (by decide +kernel)
private def c12_1412 : Claim 12 [2,4,7,6,12,9] := claimChunk [853102675,336542023,250448581,928557091,928557091,957254905,670276765,928557091,957254905,881800489,365239837,670276765,1005081679,670276765,957254905] (by decide +kernel)
private def c12_1413 : Claim 12 [2,4,7,6,12,10] := claimChunk [939432313,508965103,2685,853338871,336778219,365476033] (by decide +kernel)
private def c12_1414 : Claim 12 [2,4,7,6,12,11] := claimChunk [853338871,938133235,250684777,510382117,250684777,679852909,929029321,929029321,957727135,928557091,928557091,957254905,670276765,852039793,928557091,366893047,957254905,880737607,853338871,852275989,670276765,365476033,365476033,364413151,366893047,364413151,928557091,957254905] (by decide +kernel)
private def c12_1415 : Claim 12 [2,4,7,6,12,12] := claimChunk [939432313,939196117,508965103,510382117,508965103,680915791,672874759,931155085,959852899,929619973,929619973,336778219,958317787,365476033,881800489,929619973,929619973,958317787,853338871,1006144561,671339647,881800489,365476033,977446747,365476033,929619973,977446747,958317787] (by decide +kernel)
private def c12_1416 : Claim 12 [2,4,7,6,12,13] := claimChunk [853338871,2973,938133235,510382117,938133235,250684777,2973,670748995,957727135,672874759,2973,928557091,928557091,365476033,929619973,365476033,853338871,928557091,929619973,881800489,928557091,976383865,929619973,881800489,929619973,1005081679] (by decide +kernel)
private def c12_1417 : Claim 12 [2,4,7,6,12] := split 14 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_1403⟩,c12_1404⟩,c12_1405⟩,c12_1406⟩,c12_1407⟩,c12_1408⟩,c12_1409⟩,c12_1410⟩,c12_1411⟩,c12_1412⟩,c12_1413⟩,c12_1414⟩,c12_1415⟩,c12_1416⟩
private def c12_1418 : Claim 12 [2,4,7,6,13,0] := claimChunk [929853253,843759811,2301,499386043,241105717,241105717] (by decide +kernel)
private def c12_1419 : Claim 12 [2,4,7,6,13,1] := claimChunk [928803493,842710051,507902221,249621895,2685,249621895] (by decide +kernel)
private def c12_1420 : Claim 12 [2,4,7,6,13,2] := claimChunk [939419191,508951981,336765097,250671655] (by decide +kernel)
private def c12_1421 : Claim 12 [2,4,7,6,13,3] := claimChunk [853325749,928803493,928803493,843759811,250671655,928803493,680089105,507902221,680089105,327199159,507902221,670523167,336765097,1091768365,507902221] (by decide +kernel)
private def c12_1422 : Claim 12 [2,4,7,6,13,4] := claimChunk [929856169,843762727,2301,499388959,241108633,241108633] (by decide +kernel)
private def c12_1423 : Claim 12 [2,4,7,6,13,5] := claimChunk [938723563,508256353,929856169,843762727,938369431,507902221,852275989,499388959,241108633,881327935,249621895,241108633] (by decide +kernel)
private def c12_1424 : Claim 12 [2,4,7,6,13,6] := claimChunk [2301,929856169,843762727,499388959,327202075,327202075] (by decide +kernel)
private def c12_1425 : Claim 12 [2,4,7,6,13,7] := claimChunk [938723563,680443237,737838865,843762727,843762727,328619089,843762727,957491101,957491101,938369431,680089105,507902221,241108633,327202075,680089105,327202075,699210775,699210775,976620061,241108633,938369431,241108633,718339735,718339735,680089105,327202075,699210775,613117333] (by decide +kernel)
private def c12_1426 : Claim 12 [2,4,7,6,13,8] := claimChunk [940849327,510382117,2685,854755885,338195233,366893047] (by decide +kernel)
private def c12_1427 : Claim 12 [2,4,7,6,13,9] := claimChunk [939432313,508965103,2685,853338871,336778219,365476033] (by decide +kernel)
private def c12_1428 : Claim 12 [2,4,7,6,13,10] := claimChunk [853338871,510382117,250684777,510382117,250684777,680443237,928793287,928793287,957491101,853338871,336778219,365476033,670867093,670512961,670512961,366893047,957845233,699210775,853338871,976620061,976620061,365476033,670512961,747037549,366893047,670512961,718339735,699210775] (by decide +kernel)
private def c12_1429 : Claim 12 [2,4,7,6,13,11] := claimChunk [938369431,680089105,507902221,928793287,928793287,957491101,670512961,928793287,957491101,1005317875,852275989,670512961,880973803,670512961,957491101] (by decide +kernel)
private def c12_1430 : Claim 12 [2,4,7,6,13,12] := claimChunk [939432313,682569001,681151987,510382117,508965103,7527,929856169,929856169,931273183,958553983,959970997,7527,853338871,853338871,365476033,671575843,929856169,958553983,1006380757,853338871,748100431,977682943,671575843,7527,882036685,671575843,977682943,958553983] (by decide +kernel)
private def c12_1431 : Claim 12 [2,4,7,6,13,13] := claimChunk [2973,938369431,510382117,510382117,680089105,681151987,2973,928793287,928793287,957845233,929856169,957845233,2973,853338871,882036685,365476033,1005317875,853338871,670512961,976620061,747037549,671575843,928793287,929856169,929856169,1005317875] (by decide +kernel)
private def c12_1432 : Claim 12 [2,4,7,6,13] := split 14 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_1418⟩,c12_1419⟩,c12_1420⟩,c12_1421⟩,c12_1422⟩,c12_1423⟩,c12_1424⟩,c12_1425⟩,c12_1426⟩,c12_1427⟩,c12_1428⟩,c12_1429⟩,c12_1430⟩,c12_1431⟩
private def c12_1433 : Claim 12 [2,4,7,6,14,0] := claimChunk [499386043,327199159,499386043,241105717,241105717,499386043,212407903,212407903,7629] (by decide +kernel)
private def c12_1434 : Claim 12 [2,4,7,6,14,1] := claimChunk [498336283,326149399,507902221,240055957,507902221,507666025,240055957,249621895,7629] (by decide +kernel)
private def c12_1435 : Claim 12 [2,4,7,6,14,2] := claimChunk [508951981,928567297,928567297,508951981,327199159,928567297,679852909,507666025,679852909,250671655,507666025,670286971,250671655,336528901,507666025] (by decide +kernel)
private def c12_1436 : Claim 12 [2,4,7,6,14,3] := claimChunk [336765097,928567297,670523167,250671655,928567297,7629,680089105,679852909,1082202427,507902221,336528901,670523167,507902221] (by decide +kernel)
private def c12_1437 : Claim 12 [2,4,7,6,14,4] := claimChunk [499388959,327202075,499388959,241108633,241108633,499388959,212410819,212410819,7629] (by decide +kernel)
private def c12_1438 : Claim 12 [2,4,7,6,14,5] := claimChunk [852630121,249976027,499388959,327202075,507902221,499388959,241108633,507902221,507666025,241108633,335715337,499388959,499152763,249621895,241108633,7629] (by decide +kernel)
private def c12_1439 : Claim 12 [2,4,7,6,14,6] := claimChunk [938605465,680325139,737720767,499388959,845179741,327202075,957254905,327202075,957254905,499388959,327202075,327202075,499152763,328619089,326965879,698974579,326965879,698974579,499388959,499152763,938133235,242525647,241108633,240872437,679852909,241108633,326965879,612881137] (by decide +kernel)
private def c12_1440 : Claim 12 [2,4,7,6,14,7] := claimChunk [996001093,938723563,737720767,7629,327202075,957254905,327202075,957254905,328619089,7629,938133235,680089105,241108633,327202075,327202075,699210775,699210775,507902221,718103539,632010097,241108633,7629,241108633,326965879,612881137,507902221] (by decide +kernel)
private def c12_1441 : Claim 12 [2,4,7,6,14,8] := claimChunk [854755885,252101791,854755885,338195233,366893047,883453699,366893047,366893047,7629] (by decide +kernel)
private def c12_1442 : Claim 12 [2,4,7,6,14,9] := claimChunk [508965103,508965103,508728907,508965103,508728907,680325139,928557091,928557091,957254905,929029321,929029321,957727135,336778219,670276765,670276765,365476033,365239837,698974579,976383865,336778219,976383865,336778219,670276765,365239837,365476033,670276765,718103539,698974579] (by decide +kernel)
private def c12_1443 : Claim 12 [2,4,7,6,14,10] := claimChunk [336778219,938605465,252101791,250684777,250684777,7629,957254905,670512961,957254905,7629,976383865,336778219,976383865,670512961,746801353,699210775,365476033,365239837,699210775,746801353,670748995,7629,698974579,670512961,929147419,698974579] (by decide +kernel)
private def c12_1444 : Claim 12 [2,4,7,6,14,11] := claimChunk [939196117,680915791,508728907,929619973,929619973,958317787,671339647,929619973,958317787,1006144561,853102675,671339647,881800489,671339647,958317787] (by decide +kernel)
private def c12_1445 : Claim 12 [2,4,7,6,14,12] := claimChunk [680089105,680089105,507902221,7527,670512961,929619973,958317787,7527,670512961,928793287,957491101,747037549,853102675,670512961,7527,852275989,671339647,699210775] (by decide +kernel)
private def c12_1446 : Claim 12 [2,4,7,6,14,13] := claimChunk [938133235,680089105,939196117,680089105,679852909,680443237,680915791,507902221,680443237,508728907,928557091,670512961,929619973,957254905,929619973,957491101,929619973,957491101,931155085,959852899,1005081679,670512961,746801353,957491101,957491101,1005081679,747037549,670276765,976620061,852039793,852275989,671339647,957254905,929619973,929619973,364413151,1006144561,670276765,670512961,852275989,747864235,671339647,698974579,929619973,699210775,699210775] (by decide +kernel)
private def c12_1447 : Claim 12 [2,4,7,6,14,14] := claimChunk [939196117,7629,682450903,682569001,681151987,508965103,929619973,7629,958317787,958317787,931273183,959852899,1006144561,977446747,853102675,853338871,671575843,747864235,929856169,1006144561,958553983,365476033,7629,671339647,958317787,671575843] (by decide +kernel)
private def c12_1448 : Claim 12 [2,4,7,6,14] := split 15 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_1433⟩,c12_1434⟩,c12_1435⟩,c12_1436⟩,c12_1437⟩,c12_1438⟩,c12_1439⟩,c12_1440⟩,c12_1441⟩,c12_1442⟩,c12_1443⟩,c12_1444⟩,c12_1445⟩,c12_1446⟩,c12_1447⟩
private def c12_1449 : Claim 12 [2,4,7,6] := split 15 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_1356⟩,c12_1357⟩,c12_1358⟩,c12_1359⟩,c12_1370⟩,c12_1371⟩,c12_1372⟩,c12_1384⟩,c12_1385⟩,c12_1386⟩,c12_1401⟩,c12_1402⟩,c12_1417⟩,c12_1432⟩,c12_1448⟩
private def c12_1450 : Claim 12 [2,4,7,7,0] := claimChunk [12135,12135,12135,2919,12135,12135,12135,12135,2919,12135,12135,12135,2919,12135,12135,12135,12135,12135,12135,12135,12135,12135,12135,12135,12135,12135,12135] (by decide +kernel)
private def c12_1451 : Claim 12 [2,4,7,7,1] := claimChunk [1533,938372347,507905137,852278905,249624811,741,1533,1533,935183701,504716491,935183701,676903375,504716491,1533,922783249,836689807,922783249,836689807,1533,935183701,504716491,935183701,676903375,504716491,922783249,836689807,922783249,836689807,929157625,843064183,508256353,249976027,2685,249976027,929157625,929157625,843064183,492316039,234035713,877788073,361227421,361227421,492316039,877788073,877788073,361227421,877788073,877788073,877788073] (by decide +kernel)
private def c12_1452 : Claim 12 [2,4,7,7,2] := claimChunk [1533,922429117,836335675,922429117,836335675,11697,916051825,916051825,485584615,657771499,657771499,2685,826769737,826769737,826769737,313397731,829958383,829958383,2877,310209085,826769737,313397731] (by decide +kernel)
private def c12_1453 : Claim 12 [2,4,7,7,3,0] := claimChunk [1533,935537833,505070623,935537833,677257507,505070623,922429117,836335675,922429117,836335675,928803493,842710051,507902221,249621895,2685,249621895,928803493,928803493,842710051,491961907,233681581,878142205,507902221,233681581,491961907,878142205,507902221,233681581,878142205,249621895,491961907] (by decide +kernel)
private def c12_1454 : Claim 12 [2,4,7,7,3,1] := claimChunk [11697,916405957,916405957,485938747,658125631,658125631,2685,827123869,827123869,827123869,313751863,830312515,830312515,2877,310563217,827123869,313751863] (by decide +kernel)
private def c12_1455 : Claim 12 [2,4,7,7,3,2] := claimChunk [2481,11697,916051825,916051825,935180785,504713575,935180785,485584615,485584615,2481,504713575,485584615,2685,826769737,826769737,826769737,852275989,335715337,364413151,852275989,313397731,313397731,2481,364413151,313397731,2877,852275989,310209085,310209085,2481,313397731] (by decide +kernel)
private def c12_1456 : Claim 12 [2,4,7,7,3,3,0] := claimChunk [11697,11697,11697] (by decide +kernel)
private def c12_1457 : Claim 12 [2,4,7,7,3,3,1] := claimChunk [829958383,916051825,916051825] (by decide +kernel)
private def c12_1458 : Claim 12 [2,4,7,7,3,3,2] := claimChunk [849087343,485938747,246433249,505067707,246433249,485938747] (by decide +kernel)
private def c12_1459 : Claim 12 [2,4,7,7,3,3,3] := claimChunk [935180785,227304289,485584615,505067707,504713575,485584615] (by decide +kernel)
private def c12_1460 : Claim 12 [2,4,7,7,3,3,4] := claimChunk [935180785,485938747,227304289,505067707,485938747,485584615,504713575,485938747,485584615,7527] (by decide +kernel)
private def c12_1461 : Claim 12 [2,4,7,7,3,3,5] := claimChunk [826769737,826769737,826769737] (by decide +kernel)
private def c12_1462 : Claim 12 [2,4,7,7,3,3,6] := claimChunk [310563217,827123869,827123869] (by decide +kernel)
private def c12_1463 : Claim 12 [2,4,7,7,3,3,7] := claimChunk [826769737,798071923,798071923,827123869,798426055,7527] (by decide +kernel)
private def c12_1464 : Claim 12 [2,4,7,7,3,3,8] := claimChunk [852275989,335715337,364413151] (by decide +kernel)
private def c12_1465 : Claim 12 [2,4,7,7,3,3,9] := claimChunk [849087343,313397731,313397731,364767283,361224505,313397731] (by decide +kernel)
private def c12_1466 : Claim 12 [2,4,7,7,3,3,10] := claimChunk [852275989,336069469,849087343,364413151,313397731,310563217,364767283,313397731,332526691,313397731] (by decide +kernel)
private def c12_1467 : Claim 12 [2,4,7,7,3,3,11] := claimChunk [852630121,336069469,364767283] (by decide +kernel)
private def c12_1468 : Claim 12 [2,4,7,7,3,3,12] := claimChunk [852275989,852630121,849441475,310209085,281511271,313751863,364413151,281511271,313751863,313751863] (by decide +kernel)
private def c12_1469 : Claim 12 [2,4,7,7,3,3,13] := claimChunk [852275989,852630121,7527,313397731,313751863,284699917,364413151,284699917,313751863,285054049] (by decide +kernel)
private def c12_1470 : Claim 12 [2,4,7,7,3,3] := split 14 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_1456⟩,c12_1457⟩,c12_1458⟩,c12_1459⟩,c12_1460⟩,c12_1461⟩,c12_1462⟩,c12_1463⟩,c12_1464⟩,c12_1465⟩,c12_1466⟩,c12_1467⟩,c12_1468⟩,c12_1469⟩
private def c12_1471 : Claim 12 [2,4,7,7,3] := split 4 (by decide +kernel) ⟨⟨⟨⟨trivial,c12_1453⟩,c12_1454⟩,c12_1455⟩,c12_1470⟩
private def c12_1472 : Claim 12 [2,4,7,7,4] := claimChunk [741,1533,1533,938723563,508256353,852630121,336069469,249976027,938723563,508256353,336069469,249976027,931283389,845189947,510382117,252101791,2685,252101791,500816179,328629295,510382117,242535853,510382117,508256353,242535853,252101791,7581] (by decide +kernel)
private def c12_1473 : Claim 12 [2,4,7,7,5] := claimChunk [741,1533,1533,938136151,507668941,852042709,335482057,249388615,1533,929042443,842949001,498575233,326388349,326388349,939199033,508731823,931168207,845074765,940849327,510382117,854755885,500700997,242420671,881803405,365242753,365242753,853105591,250451497,500700997,328514113,510382117,500700997,242420671,881803405,365242753,365242753,338195233,881803405,365242753,365242753,242420671,7581] (by decide +kernel)
private def c12_1474 : Claim 12 [2,4,7,7,6] := claimChunk [1533,938369431,507902221,335715337,249621895,1533,1533,938369431,507902221,852275989,335715337,249621895,939432313,508965103,2685,853338871,336778219,365476033,853338871,250684777,853338871,336778219,365476033,882036685,365476033,365476033,7581] (by decide +kernel)
private def c12_1475 : Claim 12 [2,4,7,7,7,0] := claimChunk [1533,938136151,507668941,852042709,335482057,249388615] (by decide +kernel)
private def c12_1476 : Claim 12 [2,4,7,7,7,1] := claimChunk [940731229,510264019,338077135,251983693] (by decide +kernel)
private def c12_1477 : Claim 12 [2,4,7,7,7,2] := claimChunk [928803493,842710051,507902221,249621895,2685,249621895] (by decide +kernel)
private def c12_1478 : Claim 12 [2,4,7,7,7,3] := claimChunk [928803493,928803493,842710051,510264019,507902221,995531779,737251453,737251453,507902221,995531779,995531779,737251453,1005097717,1005097717,1005097717] (by decide +kernel)
private def c12_1479 : Claim 12 [2,4,7,7,7,4] := claimChunk [1533,939199033,508731823,853105591,336544939,250451497] (by decide +kernel)
private def c12_1480 : Claim 12 [2,4,7,7,7,5] := claimChunk [1533,931168207,845074765,500700997,328514113,328514113] (by decide +kernel)
private def c12_1481 : Claim 12 [2,4,7,7,7,6] := claimChunk [939199033,508731823,931168207,845074765,938369431,507902221,852275989,500700997,249621895,881803405,365242753,365242753] (by decide +kernel)
private def c12_1482 : Claim 12 [2,4,7,7,7,7] := claimChunk [853105591,336544939,250451497,500700997,328514113,328514113,938369431,500700997,507902221,881803405,365242753,365242753,938369431,2100784742446689210371,507902221,995531779,995531779,737251453,852275989,881803405,365242753,365242753,242420671,881327935,249621895,995531779,995531779,995531779] (by decide +kernel)
private def c12_1483 : Claim 12 [2,4,7,7,7,8] := claimChunk [938723563,508256353,2685,852630121,336069469,364767283] (by decide +kernel)
private def c12_1484 : Claim 12 [2,4,7,7,7,9] := claimChunk [938723563,680443237,508256353,929042443,929042443,957740257,670762117,929042443,957740257,1005567031,852630121,670762117,881327935,670762117,957740257] (by decide +kernel)
private def c12_1485 : Claim 12 [2,4,7,7,7,10] := claimChunk [939432313,508965103,2685,853338871,336778219,365476033] (by decide +kernel)
private def c12_1486 : Claim 12 [2,4,7,7,7,11] := claimChunk [853338871,510382117,250684777,995531779,737251453,737251453,929042443,929042443,957740257,853338871,336778219,365476033,852275989,670762117,335715337,1081625221,1081625221,1081625221,853338871,852275989,976869217,365476033,365476033,364413151,1052927407,1052927407,1052927407,699459931] (by decide +kernel)
private def c12_1487 : Claim 12 [2,4,7,7,7,12] := claimChunk [939432313,510382117,508965103,996594661,996594661,738314335,672887881,931168207,959866021,853338871,672887881,336778219,1082688103,1082688103,1082688103,854755885,338195233,366893047,853338871,854755885,978994981,749412469,365476033,1053990289,1053990289,1053990289,672887881,701585695] (by decide +kernel)
private def c12_1488 : Claim 12 [2,4,7,7,7,13] := claimChunk [853338871,2973,510382117,995531779,995531779,737251453,2973,670762117,957740257,672887881,2973,853338871,670762117,365476033,1053990289,1053990289,853338871,976869217,338195233,747286705,365476033,1053990289,1053990289,1053990289,672887881,701585695] (by decide +kernel)
private def c12_1489 : Claim 12 [2,4,7,7,7] := split 14 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_1475⟩,c12_1476⟩,c12_1477⟩,c12_1478⟩,c12_1479⟩,c12_1480⟩,c12_1481⟩,c12_1482⟩,c12_1483⟩,c12_1484⟩,c12_1485⟩,c12_1486⟩,c12_1487⟩,c12_1488⟩
private def c12_1490 : Claim 12 [2,4,7,7,8,0] := claimChunk [939196117,508728907,336542023,250448581] (by decide +kernel)
private def c12_1491 : Claim 12 [2,4,7,7,8,1] := claimChunk [1533,928570213,842476771,498103003,325916119,325916119] (by decide +kernel)
private def c12_1492 : Claim 12 [2,4,7,7,8,2] := claimChunk [939196117,508728907,2685,853102675,336542023,365239837] (by decide +kernel)
private def c12_1493 : Claim 12 [2,4,7,7,8,3] := claimChunk [853102675,336542023,250448581,928570213,928570213,957268027,670289887,928570213,957268027,881800489,365239837,670289887,1005094801,670289887,957268027] (by decide +kernel)
private def c12_1494 : Claim 12 [2,4,7,7,8,4] := claimChunk [2481,2481,2481,2481] (by decide +kernel)
private def c12_1495 : Claim 12 [2,4,7,7,8,5] := claimChunk [11697,938136151,679855825,995528863,737248537,679855825,928570213,842476771,938136151,995528863,842476771,938136151,1005094801,1091188243,852042709] (by decide +kernel)
private def c12_1496 : Claim 12 [2,4,7,7,8,6] := claimChunk [11697,939199033,939199033,996591745,996591745,680918707,939199033,939199033,843539653,996591745,939199033,843539653,1092251125,1092251125,853105591] (by decide +kernel)
private def c12_1497 : Claim 12 [2,4,7,7,8,7] := claimChunk [11697,2973,938136151,995528863,938136151,939199033,853105591,843539653,853105591,1081622305,853105591,1082685187,842476771] (by decide +kernel)
private def c12_1498 : Claim 12 [2,4,7,7,8] := split 8 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_1490⟩,c12_1491⟩,c12_1492⟩,c12_1493⟩,c12_1494⟩,c12_1495⟩,c12_1496⟩,c12_1497⟩
private def c12_1499 : Claim 12 [2,4,7,7,9,0] := claimChunk [929866375,843772933,508965103,250684777,2685,250684777] (by decide +kernel)
private def c12_1500 : Claim 12 [2,4,7,7,9,1] := claimChunk [938726479,508259269,928806409,842712967,939432313,508965103,853338871,498339199,240058873,881330851,250684777,240058873] (by decide +kernel)
private def c12_1501 : Claim 12 [2,4,7,7,9,2] := claimChunk [940849327,510382117,2685,854755885,338195233,366893047] (by decide +kernel)
private def c12_1502 : Claim 12 [2,4,7,7,9,3] := claimChunk [939432313,508965103,2685,853338871,336778219,365476033] (by decide +kernel)
private def c12_1503 : Claim 12 [2,4,7,7,9,4] := claimChunk [853338871,510382117,250684777,996122107,250684777,737841781,928806409,928806409,957504223,853338871,336778219,365476033,338195233,670526083,670526083,1082215549,1082215549,699223897,853338871,976633183,976633183,365476033,670526083,747050671,1053517735,670526083,718352857,699223897] (by decide +kernel)
private def c12_1504 : Claim 12 [2,4,7,7,9,5] := claimChunk [2481,2481,2481,2481] (by decide +kernel)
private def c12_1505 : Claim 12 [2,4,7,7,9,6] := claimChunk [11697,938726479,680446153,996119191,737838865,680446153,929160541,843067099,938726479,996119191,843067099,938726479,1005685129,1091778571,852633037] (by decide +kernel)
private def c12_1506 : Claim 12 [2,4,7,7,9,7] := claimChunk [11697,938372347,680092021,995765059,737484733,680092021,928806409,842712967,938372347,995765059,842712967,938372347,1005330997,1091424439,852278905] (by decide +kernel)
private def c12_1507 : Claim 12 [2,4,7,7,9,8] := claimChunk [11697,939435229,682571917,681154903,996827941,739964629,738547615,682571917,681154903,7527,929869291,931286305,843775849,845192863,7527,939435229,996827941,996827941,939435229,998244955,843775849,940852243,1006393879,1007810893,7527,1092487321,853341787,854758801] (by decide +kernel)
private def c12_1508 : Claim 12 [2,4,7,7,9,9] := claimChunk [11697,11697,2973,938372347,2973,680446153,995765059,737838865,680092021,682571917,737484733,681154903,843775849,843775849,929160541,931286305,995765059,853341787,1081858501,1005685129,853341787,940852243,996827941,1005685129,842712967,845192863] (by decide +kernel)
private def c12_1509 : Claim 12 [2,4,7,7,9] := split 10 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_1499⟩,c12_1500⟩,c12_1501⟩,c12_1502⟩,c12_1503⟩,c12_1504⟩,c12_1505⟩,c12_1506⟩,c12_1507⟩,c12_1508⟩
private def c12_1510 : Claim 12 [2,4,7,7,10,0] := claimChunk [499399165,327212281,508965103,241118839,508965103,508728907,241118839,250684777,7629] (by decide +kernel)
private def c12_1511 : Claim 12 [2,4,7,7,10,1] := claimChunk [852633037,249978943,498339199,326152315,508965103,498339199,240058873,508965103,508728907,240058873,336778219,498339199,498103003,250684777,240058873,7629] (by decide +kernel)
private def c12_1512 : Claim 12 [2,4,7,7,10,2] := claimChunk [854755885,252101791,854755885,338195233,366893047,883453699,366893047,366893047,7629] (by decide +kernel)
private def c12_1513 : Claim 12 [2,4,7,7,10,3] := claimChunk [508965103,508965103,508728907,508965103,508728907,737723683,928570213,928570213,957268027,854755885,338195233,366893047,336778219,670289887,670289887,365476033,365239837,698987701,976396987,336778219,976396987,336778219,670289887,365239837,365476033,670289887,718116661,698987701] (by decide +kernel)
private def c12_1514 : Claim 12 [2,4,7,7,10,4] := claimChunk [336778219,996004009,737723683,250684777,250684777,7629,957268027,670526083,957268027,7629,976396987,336778219,976396987,670526083,746814475,699223897,365476033,365239837,699223897,746814475,338195233,7629,698987701,670526083,1053517735,698987701] (by decide +kernel)
private def c12_1515 : Claim 12 [2,4,7,7,10,5] := claimChunk [11697,938608381,680328055,996001093,737720767,680328055,929042443,842949001,938608381,996001093,842949001,938608381,1005567031,1091660473,852514939] (by decide +kernel)
private def c12_1516 : Claim 12 [2,4,7,7,10,6] := claimChunk [11697,938608381,938726479,737720767,680328055,7629,938726479,929042443,1082212633,843067099,1091660473,938726479,852633037] (by decide +kernel)
private def c12_1517 : Claim 12 [2,4,7,7,10,7] := claimChunk [11697,939199033,680918707,996591745,738311419,680918707,929633095,843539653,939199033,996591745,843539653,939199033,1006157683,1092251125,853105591] (by decide +kernel)
private def c12_1518 : Claim 12 [2,4,7,7,10,8] := claimChunk [11697,680092021,680092021,737484733,737484733,680092021,7527,929633095,843539653,7527,928806409,996591745,842712967,939199033,1006157683,7527,1005330997,853105591] (by decide +kernel)
private def c12_1519 : Claim 12 [2,4,7,7,10,9] := claimChunk [11697,11697,11697,938136151,680092021,939199033,995528863,680092021,737248537,737484733,679855825,680446153,737484733,737838865,680918707,996591745,679855825,680092021,680446153,738311419,680918707,843539653,843539653,928806409,931168207,928570213,928806409,845074765,1005094801,928806409,1091188243,996591745,928806409,853105591,1005330997,853105591,1091424439,996591745,1005330997,998126857,928570213,853105591,938372347,1007692795,938136151,938372347] (by decide +kernel)
private def c12_1520 : Claim 12 [2,4,7,7,10,10] := claimChunk [11697,11697,939199033,7629,996591745,682453819,739846531,682571917,681154903,738311419,7629,680918707,929633095,929869291,931286305,845192863,1006157683,939435229,1092251125,1006157683,998244955,843775849,1092251125,1007692795,939199033,939435229] (by decide +kernel)
private def c12_1521 : Claim 12 [2,4,7,7,10] := split 11 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_1510⟩,c12_1511⟩,c12_1512⟩,c12_1513⟩,c12_1514⟩,c12_1515⟩,c12_1516⟩,c12_1517⟩,c12_1518⟩,c12_1519⟩,c12_1520⟩
private def c12_1522 : Claim 12 [2,4,7,7] := split 11 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_1450⟩,c12_1451⟩,c12_1452⟩,c12_1471⟩,c12_1472⟩,c12_1473⟩,c12_1474⟩,c12_1489⟩,c12_1498⟩,c12_1509⟩,c12_1521⟩
private def c12_1523 : Claim 12 [2,4,7,8,0,0,0] := claimChunk [2919,12135,12135,12135] (by decide +kernel)
private def c12_1524 : Claim 12 [2,4,7,8,0,0,1] := claimChunk [12135,2919,12135,12135,12135,12135] (by decide +kernel)
private def c12_1525 : Claim 12 [2,4,7,8,0,0,2] := claimChunk [12135,12135,12135,12135,12135,12135,12135,12135,12135,12135,12135,12135] (by decide +kernel)
private def c12_1526 : Claim 12 [2,4,7,8,0,0,3] := claimChunk [2919,12135,12135,12135] (by decide +kernel)
private def c12_1527 : Claim 12 [2,4,7,8,0,0,4] := claimChunk [2919,12135,12135,12135,12135] (by decide +kernel)
private def c12_1528 : Claim 12 [2,4,7,8,0,0,5] := claimChunk [12135,12135,12135,12135,12135,12135,12135,12135,12135,12135,12135,12135,12135,12135,12135] (by decide +kernel)
private def c12_1529 : Claim 12 [2,4,7,8,0,0,6] := claimChunk [12135,12135,12135,12135,12135,12135,12135,12135,12135,12135] (by decide +kernel)
private def c12_1530 : Claim 12 [2,4,7,8,0,0,7] := claimChunk [12135,12135,12135,12135,12135,12135,12135,12135,12135] (by decide +kernel)
private def c12_1531 : Claim 12 [2,4,7,8,0,0] := split 8 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_1523⟩,c12_1524⟩,c12_1525⟩,c12_1526⟩,c12_1527⟩,c12_1528⟩,c12_1529⟩,c12_1530⟩
private def c12_1532 : Claim 12 [2,4,7,8,0] := split 1 (by decide +kernel) ⟨trivial,c12_1531⟩
private def c12_1533 : Claim 12 [2,4,7,8,1,0] := claimChunk [1533,935183701,504716491,935183701,676903375,504716491,852278905,852278905,364416067,9957,852278905,880976719,364416067] (by decide +kernel)
private def c12_1534 : Claim 12 [2,4,7,8,1,1] := claimChunk [741,741,741,741,1533,935183701,504716491,935183701,676903375,504716491,849077137,332516485,246423043,849090259,849090259,361227421,9957,935170579,849090259,992566207,849090259,877788073] (by decide +kernel)
private def c12_1535 : Claim 12 [2,4,7,8,1,2] := claimChunk [1533,935183701,504716491,935183701,676903375,504716491,938710441,508243231,336056347,249962905,913217311,913217311,836689807,836689807,2685,836689807,482750101,654936985,654936985,938710441,320129155,877788073,361227421,361227421,836689807,877788073,877788073,361227421,877788073,877788073,877788073] (by decide +kernel)
private def c12_1536 : Claim 12 [2,4,7,8,1,3] := claimChunk [849077137,332516485,246423043,849090259,849090259,361227421,9957,935170579,849090259,992566207,849090259,877788073,482750101,654936985,654936985,508243231,320129155,877788073,361227421,361227421,836689807,877788073,877788073,361227421,877788073,877788073,877788073,680443237,508256353,843064183,508256353,843064183,929144503,249976027,9957,249976027,508243231,680443237,868222135,351661483,351661483,868222135,868222135,351661483,868222135,868222135,868222135,234035713,9957,234035713,224469775,234035713] (by decide +kernel)
private def c12_1537 : Claim 12 [2,4,7,8,1] := split 4 (by decide +kernel) ⟨⟨⟨⟨trivial,c12_1533⟩,c12_1534⟩,c12_1535⟩,c12_1536⟩
private def c12_1538 : Claim 12 [2,4,7,8,2,0] := claimChunk [1533,935537833,505070623,935537833,677257507,505070623,938356309,507889099,335702215,249608773,912863179,912863179,836335675,836335675,2685,836335675,482395969,654582853,654582853,938356309,319775023,878142205,319775023,680075983,836335675,878142205,836335675,826769737,878142205,836335675,938356309] (by decide +kernel)
private def c12_1539 : Claim 12 [2,4,7,8,2,1] := claimChunk [11697,916051825,916051825,485584615,657771499,657771499,2685,826769737,826769737,826769737,313397731,829958383,829958383,2877,310209085,826769737,313397731] (by decide +kernel)
private def c12_1540 : Claim 12 [2,4,7,8,2,2] := claimChunk [2481,11697,935167663,504700453,916038703,916038703,485571493,935167663,657758377,2481,657758377,676887337,2685,852262867,335702215,364400029,826756615,826756615,826756615,313384609,852262867,829945261,2481,829945261,880960681,2877,310195963,852262867,826756615,2481,798058801] (by decide +kernel)
private def c12_1541 : Claim 12 [2,4,7,8,2,3,0] := claimChunk [11697,11697,11697] (by decide +kernel)
private def c12_1542 : Claim 12 [2,4,7,8,2,3,1] := claimChunk [849074221,332513569,246420127] (by decide +kernel)
private def c12_1543 : Claim 12 [2,4,7,8,2,3,2] := claimChunk [829945261,829958383,829958383,505067707,916038703,829958383] (by decide +kernel)
private def c12_1544 : Claim 12 [2,4,7,8,2,3,3] := claimChunk [313384609,313397731,829958383,505067707,916038703,829958383] (by decide +kernel)
private def c12_1545 : Claim 12 [2,4,7,8,2,3,4] := claimChunk [227291167,485938747,935167663,313397731,485938747,935167663,313397731,485938747,657758377,829958383] (by decide +kernel)
private def c12_1546 : Claim 12 [2,4,7,8,2,3,5] := claimChunk [829958383,829958383,829958383] (by decide +kernel)
private def c12_1547 : Claim 12 [2,4,7,8,2,3,6] := claimChunk [313397731,829958383,829958383] (by decide +kernel)
private def c12_1548 : Claim 12 [2,4,7,8,2,3,7] := claimChunk [880960681,364400029,313397731,827123869,313397731,829958383] (by decide +kernel)
private def c12_1549 : Claim 12 [2,4,7,8,2,3,8] := claimChunk [829945261,829945261,829945261] (by decide +kernel)
private def c12_1550 : Claim 12 [2,4,7,8,2,3,9] := claimChunk [313384609,849074221,829945261,364767283,829945261,877772035] (by decide +kernel)
private def c12_1551 : Claim 12 [2,4,7,8,2,3,10] := claimChunk [798071923,798071923,798071923,798058801,798058801,310563217,364767283,849074221,829945261,829945261] (by decide +kernel)
private def c12_1552 : Claim 12 [2,4,7,8,2,3,11] := claimChunk [852630121,336069469,364767283] (by decide +kernel)
private def c12_1553 : Claim 12 [2,4,7,8,2,3,12] := claimChunk [281511271,798071923,798071923,880960681,798058801,313751863,798058801,880960681,313751863,313751863] (by decide +kernel)
private def c12_1554 : Claim 12 [2,4,7,8,2,3,13] := claimChunk [284699917,284699917,801260569,880960681,313751863,880960681,801247447,801247447,313751863,285054049] (by decide +kernel)
private def c12_1555 : Claim 12 [2,4,7,8,2,3] := split 14 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_1541⟩,c12_1542⟩,c12_1543⟩,c12_1544⟩,c12_1545⟩,c12_1546⟩,c12_1547⟩,c12_1548⟩,c12_1549⟩,c12_1550⟩,c12_1551⟩,c12_1552⟩,c12_1553⟩,c12_1554⟩
private def c12_1556 : Claim 12 [2,4,7,8,2] := split 4 (by decide +kernel) ⟨⟨⟨⟨trivial,c12_1538⟩,c12_1539⟩,c12_1540⟩,c12_1555⟩
private def c12_1557 : Claim 12 [2,4,7,8,3,0] := claimChunk [849431269,332870617,246777175,849444391,849444391,361581553,9957,935524711,849444391,992920339,849444391,878142205,482395969,654582853,654582853,507889099,319775023,507889099,319775023,240042835,836335675,249608773,836335675,826769737,249608773,836335675,878142205,680089105,507902221,842710051,507902221,842710051,928790371,249621895,9957,249621895,507889099,680089105,482395969,670510045,507902221,482395969,928790371,842710051,482395969,842710051,868576267,233681581,9957,233681581,224115643,233681581] (by decide +kernel)
private def c12_1558 : Claim 12 [2,4,7,8,3,1,0] := claimChunk [11697,11697,11697] (by decide +kernel)
private def c12_1559 : Claim 12 [2,4,7,8,3,1,1] := claimChunk [485584615,657771499,657771499] (by decide +kernel)
private def c12_1560 : Claim 12 [2,4,7,8,3,1,2] := claimChunk [504713575,485584615,485584615,504713575,916392835,485584615] (by decide +kernel)
private def c12_1561 : Claim 12 [2,4,7,8,3,1,3] := claimChunk [676900459,504713575,830312515,504713575,916392835,830312515] (by decide +kernel)
private def c12_1562 : Claim 12 [2,4,7,8,3,1,4] := claimChunk [676900459,485584615,935521795,504713575,485584615,935521795,313751863,485584615,658112509,830312515] (by decide +kernel)
private def c12_1563 : Claim 12 [2,4,7,8,3,1,5] := claimChunk [830312515,830312515,830312515] (by decide +kernel)
private def c12_1564 : Claim 12 [2,4,7,8,3,1,6] := claimChunk [310209085,826769737,826769737] (by decide +kernel)
private def c12_1565 : Claim 12 [2,4,7,8,3,1,7] := claimChunk [881314813,310209085,313751863,826769737,798071923,830312515] (by decide +kernel)
private def c12_1566 : Claim 12 [2,4,7,8,3,1,8] := claimChunk [830299393,830299393,830299393] (by decide +kernel)
private def c12_1567 : Claim 12 [2,4,7,8,3,1,9] := claimChunk [335715337,310209085,310209085,364413151,830299393,310209085] (by decide +kernel)
private def c12_1568 : Claim 12 [2,4,7,8,3,1,10] := claimChunk [798426055,335715337,798426055,310209085,798412933,310209085,364413151,849428353,281511271,830299393] (by decide +kernel)
private def c12_1569 : Claim 12 [2,4,7,8,3,1,11] := claimChunk [852275989,335715337,364413151] (by decide +kernel)
private def c12_1570 : Claim 12 [2,4,7,8,3,1,12] := claimChunk [281865403,852275989,849087343,881314813,335715337,313397731,798412933,332526691,313397731,313397731] (by decide +kernel)
private def c12_1571 : Claim 12 [2,4,7,8,3,1,13] := claimChunk [285054049,852275989,801614701,881314813,313397731,881314813,335715337,801601579,313397731,284699917] (by decide +kernel)
private def c12_1572 : Claim 12 [2,4,7,8,3,1] := split 14 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_1558⟩,c12_1559⟩,c12_1560⟩,c12_1561⟩,c12_1562⟩,c12_1563⟩,c12_1564⟩,c12_1565⟩,c12_1566⟩,c12_1567⟩,c12_1568⟩,c12_1569⟩,c12_1570⟩,c12_1571⟩
private def c12_1573 : Claim 12 [2,4,7,8,3,2] := claimChunk [11697,11697,11697,313384609,313397731,829958383,246420127,916038703,829958383,849087343,246433249,227291167,935167663,849087343,227304289,9957,485571493,227304289,313397731,829958383,829958383,310195963,313397731,361224505,826756615,313397731,849087343,332526691,361224505,281511271,798071923,798071923,364400029,798058801,313397731,798058801,332526691,313397731,313397731,880973803,364413151,364413151,9957,880973803,284699917,852262867,364413151,284699917,284699917,9957] (by decide +kernel)
private def c12_1574 : Claim 12 [2,4,7,8,3,3,0] := claimChunk [2919,11697,11697,11697,11697,11697] (by decide +kernel)
private def c12_1575 : Claim 12 [2,4,7,8,3,3,1] := claimChunk [313384609,2919,313397731,246420127,246774259,829958383,916038703,246420127,829958383,830312515] (by decide +kernel)
private def c12_1576 : Claim 12 [2,4,7,8,3,3,2] := claimChunk [227645299,849087343,935167663,227658421,9957,246433249,504700453] (by decide +kernel)
private def c12_1577 : Claim 12 [2,4,7,8,3,3,3] := claimChunk [227291167,849087343,849441475,9957,227304289,485571493,227304289] (by decide +kernel)
private def c12_1578 : Claim 12 [2,4,7,8,3,3,4] := claimChunk [2919,313397731,313751863,829958383,801260569,830312515] (by decide +kernel)
private def c12_1579 : Claim 12 [2,4,7,8,3,3,5] := claimChunk [2919,310195963,310550095,313397731,361224505,798058801,284699917,313751863] (by decide +kernel)
private def c12_1580 : Claim 12 [2,4,7,8,3,3,6] := claimChunk [281511271,798071923,798071923,364400029,798058801,364400029,798058801,2152306080624455991008,361224505,313751863] (by decide +kernel)
private def c12_1581 : Claim 12 [2,4,7,8,3,3,7] := claimChunk [281865403,849087343,798426055,364754161,313397731,1333231202661716297258,332526691,798412933,313397731,284699917] (by decide +kernel)
private def c12_1582 : Claim 12 [2,4,7,8,3,3,8] := claimChunk [880973803,364413151,364413151,9957] (by decide +kernel)
private def c12_1583 : Claim 12 [2,4,7,8,3,3,9] := claimChunk [877785157,284699917,849074221,361224505,284699917,284699917,9957] (by decide +kernel)
private def c12_1584 : Claim 12 [2,4,7,8,3,3,10] := claimChunk [881327935,364767283,364767283,9957] (by decide +kernel)
private def c12_1585 : Claim 12 [2,4,7,8,3,3] := split 11 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_1574⟩,c12_1575⟩,c12_1576⟩,c12_1577⟩,c12_1578⟩,c12_1579⟩,c12_1580⟩,c12_1581⟩,c12_1582⟩,c12_1583⟩,c12_1584⟩
private def c12_1586 : Claim 12 [2,4,7,8,3] := split 4 (by decide +kernel) ⟨⟨⟨⟨trivial,c12_1557⟩,c12_1572⟩,c12_1573⟩,c12_1585⟩
private def c12_1587 : Claim 12 [2,4,7,8,4,0] := claimChunk [741,741,741,741] (by decide +kernel)
private def c12_1588 : Claim 12 [2,4,7,8,4,1] := claimChunk [1533,938710441,508243231,852616999,336056347,249962905] (by decide +kernel)
private def c12_1589 : Claim 12 [2,4,7,8,4,2] := claimChunk [938723563,680443237,508256353,852630121,852630121,364767283,9957,852630121,938710441,881327935,364767283,996106069] (by decide +kernel)
private def c12_1590 : Claim 12 [2,4,7,8,4,3] := claimChunk [940836205,510368995,338182111,252088669] (by decide +kernel)
private def c12_1591 : Claim 12 [2,4,7,8,4,4] := claimChunk [938723563,508256353,336069469,2685,326503531] (by decide +kernel)
private def c12_1592 : Claim 12 [2,4,7,8,4,5] := claimChunk [938723563,680443237,508256353,510368995,843064183,510368995,843064183,242522731,852630121,252088669,843064183,336069469,252088669,336069469,938710441] (by decide +kernel)
private def c12_1593 : Claim 12 [2,4,7,8,4,6] := claimChunk [682569001,510382117,845189947,510382117,845189947,931270267,252101791,9957,252101791,510368995] (by decide +kernel)
private def c12_1594 : Claim 12 [2,4,7,8,4,7] := claimChunk [510382117,2973,510382117,510382117,929144503,328629295,252101791,9957,242535853] (by decide +kernel)
private def c12_1595 : Claim 12 [2,4,7,8,4] := split 8 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_1587⟩,c12_1588⟩,c12_1589⟩,c12_1590⟩,c12_1591⟩,c12_1592⟩,c12_1593⟩,c12_1594⟩
private def c12_1596 : Claim 12 [2,4,7,8,5,0] := claimChunk [741,741,741,741] (by decide +kernel)
private def c12_1597 : Claim 12 [2,4,7,8,5,1] := claimChunk [1533,938123029,507655819,852029587,335468935,249375493] (by decide +kernel)
private def c12_1598 : Claim 12 [2,4,7,8,5,2] := claimChunk [938136151,679855825,507668941,852042709,852042709,364179871,9957,852042709,938123029,880740523,364179871,995518657] (by decide +kernel)
private def c12_1599 : Claim 12 [2,4,7,8,5,3] := claimChunk [1533,931155085,845061643,500687875,328500991,328500991] (by decide +kernel)
private def c12_1600 : Claim 12 [2,4,7,8,5,4] := claimChunk [938136151,507668941,931155085,845061643,498575233,326388349,880740523,364179871,364179871] (by decide +kernel)
private def c12_1601 : Claim 12 [2,4,7,8,5,5] := claimChunk [938136151,679855825,507668941,500687875,328500991,328500991,929042443,500687875,842949001,881790283,365229631,365229631,670762117,670748995,842949001,880740523,880740523,364179871,498575233,881790283,365229631,365229631,880740523,880740523,364179871,242407549,326388349,929029321] (by decide +kernel)
private def c12_1602 : Claim 12 [2,4,7,8,5,6] := claimChunk [853105591,853105591,365242753,672887881,672874759,845074765,881803405,881803405,365242753,854755885,252101791,881803405,881803405,365242753,242420671,9957,242420671,500687875] (by decide +kernel)
private def c12_1603 : Claim 12 [2,4,7,8,5,7] := claimChunk [9957,853105591,881803405,365242753,500700997,2973,670748995,881803405,881803405,365242753,881803405,881803405,365242753,242420671,9957,242420671,500687875] (by decide +kernel)
private def c12_1604 : Claim 12 [2,4,7,8,5] := split 8 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_1596⟩,c12_1597⟩,c12_1598⟩,c12_1599⟩,c12_1600⟩,c12_1601⟩,c12_1602⟩,c12_1603⟩
private def c12_1605 : Claim 12 [2,4,7,8,6,0] := claimChunk [1533,938123029,507655819,852029587,335468935,249375493] (by decide +kernel)
private def c12_1606 : Claim 12 [2,4,7,8,6,1] := claimChunk [938356309,507889099,335702215,249608773] (by decide +kernel)
private def c12_1607 : Claim 12 [2,4,7,8,6,2] := claimChunk [938369431,507902221,842710051,335715337,2685,326149399] (by decide +kernel)
private def c12_1608 : Claim 12 [2,4,7,8,6,3] := claimChunk [938369431,680089105,507902221,938356309,842710051,995518657,737238331,737238331,852275989,995518657,995518657,737238331,1005084595,1005084595,1005084595] (by decide +kernel)
private def c12_1609 : Claim 12 [2,4,7,8,6,4] := claimChunk [1533,939185911,508718701,853092469,336531817,250438375] (by decide +kernel)
private def c12_1610 : Claim 12 [2,4,7,8,6,5] := claimChunk [1533,938356309,507889099,852262867,335702215,249608773] (by decide +kernel)
private def c12_1611 : Claim 12 [2,4,7,8,6,6] := claimChunk [939185911,508718701,938369431,507902221,2935549711271910281897,965642937069945935726,966783192116765537726,852275989,335715337,881790283,365229631,365229631] (by decide +kernel)
private def c12_1612 : Claim 12 [2,4,7,8,6,7] := claimChunk [853092469,336531817,250438375,938369431,680089105,507902221,2063266785140172025457,938356309,680075983,881790283,365229631,365229631,1989700611556187650457,852275989,852275989,995518657,995518657,737238331,2935552604663310404267,881790283,365229631,365229631,242407549,852275989,938356309,995518657,995518657,995518657] (by decide +kernel)
private def c12_1613 : Claim 12 [2,4,7,8,6,8] := claimChunk [938369431,507902221,2685,852275989,335715337,364413151] (by decide +kernel)
private def c12_1614 : Claim 12 [2,4,7,8,6,9] := claimChunk [938369431,680089105,507902221,853325749,336765097,365462911,852275989,852275989,364413151,882023563,852275989,365462911,880973803,364413151,957727135] (by decide +kernel)
private def c12_1615 : Claim 12 [2,4,7,8,6,10] := claimChunk [940849327,510382117,2685,854755885,338195233,366893047] (by decide +kernel)
private def c12_1616 : Claim 12 [2,4,7,8,6,11] := claimChunk [510382117,853338871,336778219,995518657,737238331,737238331,853338871,336778219,365476033,1455032997995878763642,592552802644524981746,2063757229576650176087,338195233,852262867,852262867,1081612099,1081612099,1081612099,882036685,365476033,365476033,852262867,670748995,880960681,1052914285,1052914285,1052914285,699446809] (by decide +kernel)
private def c12_1617 : Claim 12 [2,4,7,8,6,12] := claimChunk [682569001,853338871,853338871,996581539,996581539,738301213,853338871,853338871,365476033,2954247811472513789105,853325749,853325749,1082674981,1082674981,1082674981,854755885,338195233,366893047,882036685,882036685,365476033,882023563,882023563,1053977167,1053977167,1053977167,672874759,701572573] (by decide +kernel)
private def c12_1618 : Claim 12 [2,4,7,8,6,13] := claimChunk [510382117,2973,853338871,995518657,995518657,737238331,2973,853338871,882036685,365476033,2973,1012319381429429813147,853325749,882023563,1053977167,1053977167,882036685,882036685,365476033,882023563,882023563,1053977167,1053977167,1053977167,672874759,701572573] (by decide +kernel)
private def c12_1619 : Claim 12 [2,4,7,8,6] := split 14 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_1605⟩,c12_1606⟩,c12_1607⟩,c12_1608⟩,c12_1609⟩,c12_1610⟩,c12_1611⟩,c12_1612⟩,c12_1613⟩,c12_1614⟩,c12_1615⟩,c12_1616⟩,c12_1617⟩,c12_1618⟩
private def c12_1620 : Claim 12 [2,4,7,8,7,0] := claimChunk [938136151,679855825,507668941,852042709,852042709,364179871,9957,852042709,938123029,880740523,364179871,995518657] (by decide +kernel)
private def c12_1621 : Claim 12 [2,4,7,8,7,1] := claimChunk [498323161,326136277,326136277,507889099,240042835,995518657,737238331,737238331,854637787,995518657,995518657,737238331,1005084595,1005084595,1005084595] (by decide +kernel)
private def c12_1622 : Claim 12 [2,4,7,8,7,2] := claimChunk [680089105,507902221,842710051,507902221,842710051,928790371,249621895,9957,249621895,507889099] (by decide +kernel)
private def c12_1623 : Claim 12 [2,4,7,8,7,3] := claimChunk [680089105,995531779,737251453,737251453,1005084595,1005084595,746804269,1005084595,1005084595,1005084595,251983693,9957,507889099,249621895,249621895] (by decide +kernel)
private def c12_1624 : Claim 12 [2,4,7,8,7,4] := claimChunk [939199033,680918707,508731823,853105591,853105591,365242753,9957,853105591,939185911,881803405,365242753,996581539] (by decide +kernel)
private def c12_1625 : Claim 12 [2,4,7,8,7,5] := claimChunk [939199033,680918707,508731823,2935915183857753690227,1990189838518383464957,2936039790744379931267,507889099,507889099,845074765,995518657,737238331,737238331,335702215,249608773,845074765,881803405,881803405,365242753,335702215,881314813,364754161,249608773,881803405,881803405,365242753,995518657,995518657,995518657] (by decide +kernel)
private def c12_1626 : Claim 12 [2,4,7,8,7,6] := claimChunk [853105591,853105591,365242753,680089105,507902221,845074765,881803405,881803405,365242753,852275989,249621895,881803405,881803405,365242753,242420671,9957,249621895,507889099] (by decide +kernel)
private def c12_1627 : Claim 12 [2,4,7,8,7,7] := claimChunk [9957,853105591,939185911,881803405,365242753,996581539,680089105,995531779,737251453,737251453,881803405,881803405,365242753,507902221,328514113,931155085,881803405,881803405,365242753,242420671,9957,507889099,249621895,995518657,995518657,995518657,9957,483271503834560330852,1645329534799006377635,249621895] (by decide +kernel)
private def c12_1628 : Claim 12 [2,4,7,8,7,8] := claimChunk [854742763,338182111,252088669,931155085,931155085,959852899,672874759,931155085,959852899,883440577,366879925,672874759,1007679673,672874759,959852899] (by decide +kernel)
private def c12_1629 : Claim 12 [2,4,7,8,7,9] := claimChunk [507902221,336069469,995531779,737251453,737251453,931155085,931155085,959852899,335715337,929042443,1081625221,1081625221,1081625221,881327935,335715337,670762117,1005567031,1052927407,1052927407,1052927407,957740257] (by decide +kernel)
private def c12_1630 : Claim 12 [2,4,7,8,7,10] := claimChunk [680089105,507902221,852630121,996581539,996581539,738301213,672874759,931155085,959852899,336765097,336765097,672874759,1082674981,1082674981,1082674981,852275989,335715337,364413151,336765097,852275989,364767283,365462911,335715337,1053977167,1053977167,1053977167,364413151,701572573] (by decide +kernel)
private def c12_1631 : Claim 12 [2,4,7,8,7,11] := claimChunk [680089105,995531779,737251453,737251453,252088669,938710441,852630121,996581539,996581539,996581539,1005553909,747273583,672874759,1005553909,672874759,959852899,929042443,336765097,957727135,336765097,957740257,1005567031,1053977167,1053977167,1053977167,701572573,336765097,957727135,852275989,365462911,957740257,1081625221,1081625221,1081625221,672874759,364413151,670762117,852275989,957727135,366879925,1081625221,1081625221,1081625221,957740257,749399347,364413151] (by decide +kernel)
private def c12_1632 : Claim 12 [2,4,7,8,7,12] := claimChunk [853338871,250684777,853338871,336778219,365476033,882036685,365476033,365476033,9957] (by decide +kernel)
private def c12_1633 : Claim 12 [2,4,7,8,7,13] := claimChunk [995518657,995518657,737238331,252101791,9957,250684777,249621895,670762117,853338871,852275989,747273583,336778219,1081625221,1081625221,1081625221,365476033,364413151,882036685,365476033,365476033,9957,880973803,1052927407,1052927407,1052927407,699446809,364413151,9957] (by decide +kernel)
private def c12_1634 : Claim 12 [2,4,7,8,7,14] := claimChunk [996581539,996581539,996581539,9957,510368995,252101791,250684777,672887881,853338871,959852899,749399347,1082688103,1082688103,1082688103,959866021,749399347,365476033,882036685,1053990289,1053990289,1053990289,701572573,365476033,9957,883453699,366893047,366893047,9957] (by decide +kernel)
private def c12_1635 : Claim 12 [2,4,7,8,7] := split 15 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_1620⟩,c12_1621⟩,c12_1622⟩,c12_1623⟩,c12_1624⟩,c12_1625⟩,c12_1626⟩,c12_1627⟩,c12_1628⟩,c12_1629⟩,c12_1630⟩,c12_1631⟩,c12_1632⟩,c12_1633⟩,c12_1634⟩
private def c12_1636 : Claim 12 [2,4,7,8,8,0] := claimChunk [939419191,508951981,336765097,250671655] (by decide +kernel)
private def c12_1637 : Claim 12 [2,4,7,8,8,1] := claimChunk [1533,928793287,842699845,498326077,326139193,326139193] (by decide +kernel)
private def c12_1638 : Claim 12 [2,4,7,8,8,2] := claimChunk [939419191,508951981,2685,853325749,336765097,365462911] (by decide +kernel)
private def c12_1639 : Claim 12 [2,4,7,8,8,3] := claimChunk [853325749,336765097,250671655,928793287,928793287,957491101,670512961,928793287,957491101,882023563,365462911,670512961,1005317875,670512961,957491101] (by decide +kernel)
private def c12_1640 : Claim 12 [2,4,7,8,8,4] := claimChunk [2481,2481,2481,2481] (by decide +kernel)
private def c12_1641 : Claim 12 [2,4,7,8,8,5] := claimChunk [11697,938359225,680078899,995751937,737471611,680078899,928793287,842699845,938359225,995751937,842699845,938359225,1005317875,1091411317,852265783] (by decide +kernel)
private def c12_1642 : Claim 12 [2,4,7,8,8,6] := claimChunk [11697,939422107,939422107,996814819,996814819,681141781,939422107,939422107,843762727,996814819,939422107,843762727,1092474199,1092474199,853328665] (by decide +kernel)
private def c12_1643 : Claim 12 [2,4,7,8,8,7] := claimChunk [11697,2973,938359225,995751937,938359225,939422107,853328665,843762727,853328665,1081845379,853328665,1082908261,842699845] (by decide +kernel)
private def c12_1644 : Claim 12 [2,4,7,8,8] := split 8 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_1636⟩,c12_1637⟩,c12_1638⟩,c12_1639⟩,c12_1640⟩,c12_1641⟩,c12_1642⟩,c12_1643⟩
private def c12_1645 : Claim 12 [2,4,7,8,9,0] := claimChunk [939196117,508728907,336542023,2685,326976085] (by decide +kernel)
private def c12_1646 : Claim 12 [2,4,7,8,9,1] := claimChunk [938608381,508141171,928793287,842699845,498103003,325916119,881212753,325916119,240045751] (by decide +kernel)
private def c12_1647 : Claim 12 [2,4,7,8,9,2] := claimChunk [939196117,508728907,2685,853102675,336542023,365239837] (by decide +kernel)
private def c12_1648 : Claim 12 [2,4,7,8,9,3] := claimChunk [853325749,336542023,996004009,250671655,336542023,928793287,928793287,957491101,670289887,928570213,1082097451,957268027,699210775,881800489,365239837,670289887,1005094801,1053399637,670512961,928570213,957268027] (by decide +kernel)
private def c12_1649 : Claim 12 [2,4,7,8,9,4] := claimChunk [2481,2481,2481,2481] (by decide +kernel)
private def c12_1650 : Claim 12 [2,4,7,8,9,5] := claimChunk [11697,938136151,679855825,995528863,737248537,679855825,928570213,842476771,938136151,995528863,842476771,938136151,1005094801,1091188243,852042709] (by decide +kernel)
private def c12_1651 : Claim 12 [2,4,7,8,9,6] := claimChunk [11697,939422107,939199033,996814819,996591745,682453819,681141781,939199033,939199033,939199033,843762727,996591745,939199033,843539653,940734145,1092251125,1092251125,853105591,854640703] (by decide +kernel)
private def c12_1652 : Claim 12 [2,4,7,8,9,7] := claimChunk [11697,11697,2973,938359225,995751937,938136151,682453819,939199033,681141781,853105591,843762727,853105591,1081622305,853105591,940734145,1082685187,842476771,845074765] (by decide +kernel)
private def c12_1653 : Claim 12 [2,4,7,8,9] := split 8 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_1645⟩,c12_1646⟩,c12_1647⟩,c12_1648⟩,c12_1649⟩,c12_1650⟩,c12_1651⟩,c12_1652⟩
private def c12_1654 : Claim 12 [2,4,7,8,10,0] := claimChunk [939196117,680915791,508728907,508951981,843536737,508951981,843536737,241105717,853102675,250671655,843536737,336542023,250671655,336542023,939182995] (by decide +kernel)
private def c12_1655 : Claim 12 [2,4,7,8,10,1] := claimChunk [938608381,680328055,508141171,498326077,326139193,326139193,928570213,498326077,842476771,508951981,842476771,240045751,670289887,670276765,842476771,250671655,842476771,928557091,498103003,498326077,853102675,670276765,240045751,853102675,325916119,240045751,325916119,928557091] (by decide +kernel)
private def c12_1656 : Claim 12 [2,4,7,8,10,2] := claimChunk [939196117,680915791,508728907,928557091,928557091,957254905,670276765,928557091,957254905,1005081679,853102675,670276765,881800489,670276765,957254905] (by decide +kernel)
private def c12_1657 : Claim 12 [2,4,7,8,10,3] := claimChunk [508951981,508951981,680902669,508951981,737723683,680902669,3240817195140204291767,4270062257029602812885,2063756738739013628087,928570213,928570213,957268027,670289887,336765097,928570213,365462911,957268027,881787367,1005094801,746814475,670289887,976396987,976396987,1005094801,365462911,976396987,928570213,957268027] (by decide +kernel)
private def c12_1658 : Claim 12 [2,4,7,8,10,4] := claimChunk [336765097,853102675,853102675,250671655,996108985,336542023,670512961,928793287,957491101,336765097,670512961,670512961,365462911,1082202427,699210775,854637787,338077135,366774949,881800489,881800489,365239837,365462911,718339735,670512961,1053504613,718339735,670512961,699210775] (by decide +kernel)
private def c12_1659 : Claim 12 [2,4,7,8,10,5] := claimChunk [336765097,996004009,853102675,250671655,996108985,853102675,939182995,250671655,336542023,939182995,1005081679,670512961,746801353,957491101,957491101,1005081679,928570213,957254905,957254905,957268027,957268027,699210775,365462911,976396987,699210775,1005094801,670289887,957254905,957254905,365462911,957268027,365462911,957268027,718339735,747037549,747037549,670289887,698974579,957254905,366879925,670512961,1082097451,957268027,957268027,699210775,699210775] (by decide +kernel)
private def c12_1660 : Claim 12 [2,4,7,8,10,6] := claimChunk [11697,938136151,679855825,995528863,737248537,679855825,928570213,842476771,938136151,995528863,842476771,938136151,1005094801,1091188243,852042709] (by decide +kernel)
private def c12_1661 : Claim 12 [2,4,7,8,10,7] := claimChunk [11697,939185911,939185911,996578623,996578623,680905585,939185911,939185911,843526531,996578623,939185911,843526531,1092238003,1092238003,853092469] (by decide +kernel)
private def c12_1662 : Claim 12 [2,4,7,8,10,8] := claimChunk [11697,938136151,737248537,939185911,679855825,938713357,939185911,679855825,996578623,939185911,853092469,928570213,853092469,1091188243,928570213,1091188243,853092469,938136151,1082672065,928570213,938136151,938136151] (by decide +kernel)
private def c12_1663 : Claim 12 [2,4,7,8,10,9] := claimChunk [11697,940734145,682453819,998126857,739846531,682453819,931168207,845074765,940734145,998126857,845074765,940734145,1007692795,1093786237,854640703] (by decide +kernel)
private def c12_1664 : Claim 12 [2,4,7,8,10,10] := claimChunk [11697,680078899,939199033,939199033,737471611,996591745,996591745,680078899,680433031,939199033,939199033,939199033,996591745,842699845,939199033,928793287,843539653,842699845,938713357,843539653,995751937,938359225,1092251125,1092251125,853105591,1005317875,852619915,852265783] (by decide +kernel)
private def c12_1665 : Claim 12 [2,4,7,8,10,11] := claimChunk [11697,11697,11697,995515741,680078899,737235415,938123029,680078899,939199033,679842703,737471611,680433031,737471611,939199033,4141665273269893412996,679842703,996591745,680078899,996591745,279442942587816098246,939199033,853105591,1005081679,853105591,1091175121,996591745,928793287,853105591,843539653,928793287,931168207,928557091,928793287,845074765,853105591,1005317875,1091411317,1082685187,928557091,853105591,1005317875,938608381,938359225,938123029,938608381,938359225] (by decide +kernel)
private def c12_1666 : Claim 12 [2,4,7,8,10,12] := claimChunk [11697,939422107,681141781,996814819,738534493,681141781,929856169,843762727,939422107,996814819,843762727,939422107,1006380757,1092474199,853328665] (by decide +kernel)
private def c12_1667 : Claim 12 [2,4,7,8,10,13] := claimChunk [11697,11697,11697,995515741,938359225,939422107,938123029,938136151,680078899,737720767,682558795,681141781,938123029,938136151,737471611,679842703,680328055,739951507,938136151,680078899,681141781,938136151,843762727,1081622305,938136151,1091175121,842699845,938136151,938123029,853328665,940839121,938123029,843762727,1081845379,842476771,1091188243,938123029,842699845,845179741,853328665,842476771,1082908261,853328665,852042709,1093891213,852265783] (by decide +kernel)
private def c12_1668 : Claim 12 [2,4,7,8,10,14] := claimChunk [11697,11697,11697,996578623,939422107,996578623,939185911,939199033,739846531,996591745,681141781,996591745,939185911,682453819,939199033,738534493,682558795,738534493,939185911,939199033,681141781,939199033,929856169,1082685187,1092238003,939199033,1092238003,939199033,939185911,939422107,940839121,843539653,939185911,1092251125,843762727,931168207,1082908261,939185911,931168207,939422107,853105591,1092474199,1092474199,853105591,1093891213,853328665] (by decide +kernel)
private def c12_1669 : Claim 12 [2,4,7,8,10] := split 15 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_1654⟩,c12_1655⟩,c12_1656⟩,c12_1657⟩,c12_1658⟩,c12_1659⟩,c12_1660⟩,c12_1661⟩,c12_1662⟩,c12_1663⟩,c12_1664⟩,c12_1665⟩,c12_1666⟩,c12_1667⟩,c12_1668⟩
private def c12_1670 : Claim 12 [2,4,7,8,11,0] := claimChunk [681151987,508965103,843772933,508965103,843772933,929853253,250684777,9957,250684777,508951981] (by decide +kernel)
private def c12_1671 : Claim 12 [2,4,7,8,11,1] := claimChunk [852633037,852633037,364770199,670526083,670512961,842712967,508965103,842712967,928793287,853338871,250684777,498339199,853338871,939419191,240058873,9957,240058873,498326077] (by decide +kernel)
private def c12_1672 : Claim 12 [2,4,7,8,11,2] := claimChunk [681151987,508965103,854755885,508965103,996108985,737828659,670512961,928793287,957491101,2954245641421763505605,670512961,670512961,1082202427,1082202427,699210775,853338871,336778219,365476033,718339735,853338871,976620061,747037549,336778219,670512961,1053504613,718339735,670512961,699210775] (by decide +kernel)
private def c12_1673 : Claim 12 [2,4,7,8,11,3] := claimChunk [853338871,250684777,853338871,336778219,365476033,882036685,365476033,365476033,9957] (by decide +kernel)
private def c12_1674 : Claim 12 [2,4,7,8,11,4] := claimChunk [996108985,853338871,939419191,252101791,9957,250684777,508951981,670526083,957491101,957491101,747037549,957504223,747037549,957504223,718339735,365476033,747037549,882036685,365476033,365476033,9957,366893047,670526083,1053517735,1053517735,699210775,699210775,9957] (by decide +kernel)
private def c12_1675 : Claim 12 [2,4,7,8,11,5] := claimChunk [11697,940839121,940839121,998231833,998231833,682558795,940839121,940839121,845179741,998231833,940839121,845179741,1093891213,1093891213,854745679] (by decide +kernel)
private def c12_1676 : Claim 12 [2,4,7,8,11,6] := claimChunk [11697,680092021,938726479,737484733,996119191,680092021,682558795,938726479,938726479,928806409,845179741,842712967,938726479,995765059,938372347,1091778571,1005330997,852633037,852278905] (by decide +kernel)
private def c12_1677 : Claim 12 [2,4,7,8,11,7] := claimChunk [11697,939422107,681141781,996814819,738534493,681141781,929856169,843762727,939422107,996814819,843762727,939422107,1006380757,1092474199,853328665] (by decide +kernel)
private def c12_1678 : Claim 12 [2,4,7,8,11,8] := claimChunk [11697,11697,11697,680092021,996106069,939422107,737484733,680092021,996119191,737484733,682558795,681141781,938713357,938726479,682558795,996814819,680092021,739951507,738534493,739951507,681141781,938726479,843762727,931273183,928806409,1091765449,928806409,938726479,938713357,853328665,940839121,1005330997,928806409,1091424439,843067099,1005330997,938713357,928806409,845179741,853328665,996814819,1082908261,938372347,852633037,1093891213,938372347] (by decide +kernel)
private def c12_1679 : Claim 12 [2,4,7,8,11,9] := claimChunk [11697,938359225,938372347,737471611,680078899,9957,938372347,928793287,1081858501,842712967,1091411317,938372347,852278905] (by decide +kernel)
private def c12_1680 : Claim 12 [2,4,7,8,11,10] := claimChunk [2919,11697,11697,939422107,2919,939435229,738534493,739951507,738534493,682558795,9957,681141781,9957,2919,939435229,940852243,2919,929856169,931273183,1082921383,843775849,1092474199,1092474199,845192863,1093891213,939435229,853341787] (by decide +kernel)
private def c12_1681 : Claim 12 [2,4,7,8,11] := split 11 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_1670⟩,c12_1671⟩,c12_1672⟩,c12_1673⟩,c12_1674⟩,c12_1675⟩,c12_1676⟩,c12_1677⟩,c12_1678⟩,c12_1679⟩,c12_1680⟩
private def c12_1682 : Claim 12 [2,4,7,8,12,0] := claimChunk [508965103,3021,508965103,508965103,929617057,327212281,250684777,9957,241118839] (by decide +kernel)
private def c12_1683 : Claim 12 [2,4,7,8,12,1] := claimChunk [9957,852633037,881330851,364770199,498339199,3021,670276765,508965103,928557091,326152315,498339199,939182995,336778219,240058873,9957,240058873,498326077] (by decide +kernel)
private def c12_1684 : Claim 12 [2,4,7,8,12,2] := claimChunk [508965103,3021,508965103,508965103,995990887,737710561,3021,670276765,957254905,670512961,3021,3239854322684457844745,670276765,698974579,1053504613,670512961,718103539,976383865,336778219,746801353,718103539,670512961,336778219,336542023,670512961,699210775] (by decide +kernel)
private def c12_1685 : Claim 12 [2,4,7,8,12,3] := claimChunk [995990887,939182995,336778219,250684777,9957,508715785,250448581,670289887,957254905,957254905,746801353,957268027,746801353,957268027,336542023,336778219,365239837,883453699,366893047,366893047,9957,365476033,670289887,365476033,365239837,698974579,698974579,9957] (by decide +kernel)
private def c12_1686 : Claim 12 [2,4,7,8,12,4] := claimChunk [11697,3021,940721023,998113735,940721023,940839121,854745679,845179741,854745679,1084207177,854745679,1084325275,845061643] (by decide +kernel)
private def c12_1687 : Claim 12 [2,4,7,8,12,5] := claimChunk [11697,11697,3021,679855825,737248537,938608381,680092021,938726479,682558795,852633037,845179741,928570213,928806409,1005094801,938372347,1082212633,1005094801,842712967] (by decide +kernel)
private def c12_1688 : Claim 12 [2,4,7,8,12,6] := claimChunk [11697,11697,11697,679855825,939185911,681141781,737248537,679855825,680905585,737248537,681141781,682558795,996578623,738298297,681141781,738534493,679855825,738534493,938608381,680905585,682558795,938608381,929619973,929856169,928570213,1091647351,928570213,843762727,938595259,939185911,939422107,1005094801,928570213,939422107,842949001,1005094801,996814819,928570213,843762727,939185911,1006144561,1092238003,938136151,1006380757,1092474199,938136151] (by decide +kernel)
private def c12_1689 : Claim 12 [2,4,7,8,12,7] := claimChunk [11697,939185911,939199033,738298297,680905585,9957,939199033,929619973,1082685187,843539653,1092238003,939199033,853105591] (by decide +kernel)
private def c12_1690 : Claim 12 [2,4,7,8,12,8] := claimChunk [2919,11697,680078899,2919,939199033,737471611,680078899,9957,2919,939199033,2919,929619973,995765059,843539653,1092238003,938372347,842712967] (by decide +kernel)
private def c12_1691 : Claim 12 [2,4,7,8,12] := split 9 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_1682⟩,c12_1683⟩,c12_1684⟩,c12_1685⟩,c12_1686⟩,c12_1687⟩,c12_1688⟩,c12_1689⟩,c12_1690⟩
private def c12_1692 : Claim 12 [2,4,7,8] := split 13 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_1532⟩,c12_1537⟩,c12_1556⟩,c12_1586⟩,c12_1595⟩,c12_1604⟩,c12_1619⟩,c12_1635⟩,c12_1644⟩,c12_1653⟩,c12_1669⟩,c12_1681⟩,c12_1691⟩
private def c12_1693 : Claim 12 [2,4,7] := split 9 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_1184⟩,c12_1202⟩,c12_1217⟩,c12_1323⟩,c12_1339⟩,c12_1355⟩,c12_1449⟩,c12_1522⟩,c12_1692⟩
private def c12_1694 : Claim 12 [2,4] := split 8 (by decide +kernel) ⟨⟨⟨⟨⟨⟨⟨⟨trivial,c12_735⟩,c12_757⟩,c12_874⟩,c12_893⟩,c12_915⟩,c12_1051⟩,c12_1169⟩,c12_1693⟩
private def c12_1695 : Claim 12 [2] := split 5 (by decide +kernel) ⟨⟨⟨⟨⟨trivial,c12_340⟩,c12_379⟩,c12_539⟩,c12_716⟩,c12_1694⟩
private def c12_1696 : Claim 12 [] := split 3 (by decide +kernel) ⟨⟨⟨trivial,c12_138⟩,c12_319⟩,c12_1695⟩
theorem verified12 : Verified 12 12 (List.replicate 12 (3,0)) 0 [] := c12_1696
end CubicDiagrams

open CubicDiagrams in
theorem OMA.solution :
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro W E _ _ m hn hr hc hs
  apply IncidenceMatrix.from_verified m ?_ hn hr hc hs
  intro n hb he
  have hd : n = 0 ∨ n = 2 ∨ n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 10 ∨ n = 12 := by
    obtain ⟨k, hk⟩ := he
    omega
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verified0
  · exact verified2
  · exact verified4
  · exact verified6
  · exact verified8
  · exact verified10
  · exact verified12
