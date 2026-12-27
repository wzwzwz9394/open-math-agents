-- Credit: @longvvy
import OMAReductions.R_mo_444983_R1_H3_R2

open Finset YoungDiagram OMA.R_mo_444983_R1_H3_R2

noncomputable section
namespace YoungDifferences

/-!
Write U for summing over all one-cell predecessors. The fifth difference
(1 - U)^5 annihilates the squared row statistic times the number of full
chains, above rank four. We prove this on shifted row coordinates, where
U becomes a sum of commuting translations on alternating functions.
A second expression with the same property uses only three chain counts.
It suffices to compare their values through rank four.
-/

def g (D : YoungDiagram) (k : ℕ) : ℕ :=
  {c : Fin (k+1) → YoungDiagram | c 0=D ∧ ∀ i : Fin k,
    c i.succ ≤ c i.castSucc ∧ (c i.castSucc).cells.card=(c i.succ).cells.card+1}.ncard

def M (D : YoungDiagram) : ℤ :=
  ∑ i ∈ range (D.colLen 0), (D.rowLen i : ℤ) * (D.rowLen i - 2*(i:ℤ) - 1)

def corners (D : YoungDiagram) :=
  (range (D.colLen 0)).filter fun i => D.rowLen (i+1) < D.rowLen i

lemma corner {D : YoungDiagram} {i : ℕ} :
    i ∈ corners D ↔ D.rowLen (i+1) < D.rowLen i := in_drops D i

def cut (D : YoungDiagram) (i : ℕ) : YoungDiagram :=
  if h : D.rowLen (i+1) < D.rowLen i then (can_erase D i h).choose else D

lemma cut_cells {D : YoungDiagram} {i : ℕ} (hi : i ∈ corners D) :
    (cut D i).cells = D.cells.erase (i,D.rowLen i-1) := by
  have h := corner.mp hi
  rw [cut, dif_pos h]
  exact (can_erase D i h).choose_spec

lemma cut_size {D : YoungDiagram} {i : ℕ} (hi : i ∈ corners D) :
    D.cells.card = (cut D i).cells.card + 1 :=
  (row_step.mpr ⟨i, corner.mp hi, cut_cells hi⟩).2

lemma cut_row {D : YoungDiagram} {i : ℕ} (hi : i ∈ corners D) (j : ℕ) :
    (cut D i).rowLen j = if j = i then D.rowLen j - 1 else D.rowLen j :=
  row_change (corner.mp hi) (cut_cells hi) j

lemma height (D : YoungDiagram) : D.colLen 0 ≤ D.cells.card := by
  rw [colLen_eq_card]
  exact card_le_card (filter_subset ..)

-- Split a nonempty chain at its first deletion, as in walk_data.
lemma paths : (∀ D, g D 0 = 1) ∧
    ∀ D k, g D (k+1) = ∑ i ∈ corners D, g (cut D i) k := by
  classical
  let u (D : YoungDiagram) := (corners D).image (cut D)
  have hu (D E : YoungDiagram) : E ∈ u D ↔ E ≤ D ∧ D.cells.card = E.cells.card+1 := by
    rw [row_step]
    constructor
    · intro he
      obtain ⟨i,hi,rfl⟩ := mem_image.mp he
      exact ⟨i,corner.mp hi,cut_cells hi⟩
    · rintro ⟨i,h,e⟩
      have hi : i ∈ corners D := corner.mpr h
      exact mem_image.mpr ⟨i,hi,YoungDiagram.ext ((cut_cells hi).trans e.symm)⟩
  have inj (D : YoungDiagram) : Set.InjOn (cut D) (↑(corners D)) := by
    intro i hi j hj eq
    have h := corner.mp hi
    have a := congrArg YoungDiagram.cells eq
    rw [cut_cells hi,cut_cells hj] at a
    by_contra ne
    have hit : (i,D.rowLen i-1) ∈ D.cells.erase (j,D.rowLen j-1) :=
      mem_erase.mpr ⟨by simp [ne],mem_iff_lt_rowLen.mpr (by omega)⟩
    rw [← a] at hit
    exact notMem_erase _ _ hit
  let W (x : YoungDiagram) (k : ℕ) :=
    {c : Fin (k+1) → YoungDiagram // c 0=x ∧ ∀ i : Fin k, c i.succ ∈ u (c i.castSucc)}
  let split (x : YoungDiagram) (k : ℕ) :
      W x (k+1) ≃ (y : ↥(u x)) × W y.val k :=
    {
      toFun c := ⟨⟨c.val (Fin.succ 0), by
          have h := c.property.2 0
          simpa [c.property.1] using h⟩,
        ⟨Fin.tail c.val, rfl, fun i => c.property.2 i.succ⟩⟩
      invFun z := ⟨Fin.cons x z.2.val, Fin.cons_zero .., by
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · change z.2.val 0 ∈ u x
          rw [z.2.property.1]; exact z.1.property
        · exact z.2.property.2 j⟩
      left_inv c := by
        apply Subtype.ext; funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact c.property.1.symm
        · rfl
      right_inv z := by
        rcases z with ⟨⟨y,hy⟩,⟨c,hyc,hc⟩⟩
        change c 0 = y at hyc
        subst y
        rfl }
  let zero (x : YoungDiagram) : W x 0 ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨fun _ => x, rfl, Fin.elim0⟩
      left_inv := by
        intro c; apply Subtype.ext; funext i; fin_cases i; exact c.property.1.symm
      right_inv := by intro; rfl }
  have fin (k : ℕ) (x : YoungDiagram) : Finite (W x k) := by
    induction k generalizing x with
    | zero => exact Finite.of_equiv Unit (zero x).symm
    | succ k ih =>
      let _ (y : ↥(u x)) : Finite (W y.val k) := ih _
      exact Finite.of_equiv _ (split x k).symm
  have eq (x : YoungDiagram) (k : ℕ) : g x k = Nat.card (W x k) := by
    unfold g W
    rw [← Nat.card_coe_set_eq]
    simp only [hu]
    rfl
  have base (x : YoungDiagram) : g x 0 = 1 := by
    rw [eq, Nat.card_congr (zero x)]; simp
  have step (x : YoungDiagram) (k : ℕ) : g x (k+1) = ∑ y ∈ u x, g y k := by
    let _ (y : ↥(u x)) : Finite (W y.val k) := fin _ _
    rw [eq, Nat.card_congr (split x k), Nat.card_sigma]
    simp only [eq]; exact Finset.sum_coe_sort (u x) (fun y => Nat.card (W y k))
  refine ⟨base, fun D k => ?_⟩
  rw [step]
  exact sum_image (inj D)

lemma full_pos (D : YoungDiagram) : 0 < g D D.cells.card := by
  induction h : D.cells.card generalizing D with
  | zero => rw [paths.1]; decide
  | succ n ih =>
    obtain ⟨⟨a,b⟩,hab⟩ := card_pos.mp (show 0 < D.cells.card by omega)
    have hh : a < D.colLen 0 :=
      mem_iff_lt_colLen.mp (D.up_left_mem le_rfl (Nat.zero_le _) hab)
    let i := D.colLen 0 - 1
    have hi : i ∈ corners D := by
      rw [corner]
      have := rows_pos D i
      have := rows_pos D (i+1)
      omega
    have hn := cut_size hi
    rw [paths.2]
    exact (ih (cut D i) (by omega)).trans_le
      (single_le_sum (f := fun j => g (cut D j) n) (fun _ _ => Nat.zero_le _) hi)

def mass (D : YoungDiagram) (t : ℕ) : ℤ :=
  ∑ i ∈ range t, (D.rowLen i : ℤ) * (D.rowLen i - 2*(i:ℤ) - 1)

lemma mass_eq {D : YoungDiagram} {t : ℕ} (h : D.colLen 0 ≤ t) :
    mass D t = M D := by
  symm
  apply sum_subset (range_mono h)
  intro i _ hi
  have e : D.rowLen i = 0 := by
    have := rows_pos D i
    rw [mem_range] at hi
    omega
  simp [e]

/-- Differences with respect to the branching rule. -/
def diff : ℕ → (YoungDiagram → ℤ) → YoungDiagram → ℤ
  | 0, f, D => f D
  | k+1, f, D => diff k f D - ∑ i ∈ corners D, diff k f (cut D i)

section Coordinates

variable {t : ℕ}

abbrev X (t : ℕ) := Fin t → ℤ

def point (t : ℕ) (D : YoungDiagram) : X t :=
  fun i => (D.rowLen i : ℤ) - i.val

def dec (x : X t) (i : Fin t) : X t :=
  fun j => x j - if j = i then 1 else 0

lemma dec_comm (x : X t) (i j : Fin t) : dec (dec x i) j = dec (dec x j) i := by
  funext l
  simp only [dec]
  ring

def stat (x : X t) : ℤ :=
  ∑ i, (x i * (x i - 1) - (i.val : ℤ) * (i.val + 1))

lemma stat_point {D : YoungDiagram} (h : D.colLen 0 ≤ t) : stat (point t D) = M D := by
  rw [← mass_eq h, mass, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  simp only [point]
  ring

lemma stat_perm (x : X t) (σ : Equiv.Perm (Fin t)) : stat (x ∘ σ) = stat x := by
  simp only [stat, sum_sub_distrib, Function.comp_apply]
  rw [Equiv.sum_comp σ (fun i => x i * (x i - 1))]

lemma stat_dec (x : X t) (i : Fin t) :
    stat (dec x i) = stat x - 2 * (x i - 1) := by
  rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq]
  symm
  unfold stat
  rw [← sum_sub_distrib, sum_eq_single i]
  · simp [dec]
    ring
  · intro j _ h
    simp [dec,h]
  · simp

-- Alternation makes a step into a repeated coordinate contribute zero.
-- The second condition disposes of a step below the lowest empty row.
structure Good (f : X t → ℤ) : Prop where
  swap : ∀ i j : Fin t, i ≠ j → ∀ x, f (x ∘ Equiv.swap i j) = - f x
  low : ∀ x : X t, ∀ i, x i ≤ -(t : ℤ) → f x = 0

def shift (f : X t → ℤ) (x : X t) := ∑ i, f (dec x i)

lemma Good.shifted {f : X t → ℤ} (hf : Good f) : Good (shift f) := by
  constructor
  · intro i j hij x
    let σ := Equiv.swap i j
    have e (l : Fin t) : dec (x ∘ σ) l = dec x (σ l) ∘ σ := by
      funext m
      simp [dec]
    change (∑ l, f (dec (x ∘ σ) l)) = - ∑ l, f (dec x l)
    simp_rw [e, show ∀ y, f (y ∘ σ) = -f y from hf.swap i j hij]
    rw [sum_neg_distrib, Equiv.sum_comp σ (fun l => f (dec x l))]
  · intro x i hi
    apply sum_eq_zero
    intro j _
    apply hf.low _ i
    simp only [dec]
    split <;> omega

lemma Good.sub {f g : X t → ℤ} (hf : Good f) (hg : Good g) : Good (fun x => f x - g x) := by
  constructor
  · intro i j h x
    rw [hf.swap i j h, hg.swap i j h]
    ring
  · intro x i hi
    rw [hf.low x i hi, hg.low x i hi, sub_zero]

def vacuum (x : X t) : Matrix (Fin t) (Fin t) ℤ :=
  Matrix.of fun i j => if x i = -(j.val : ℤ) then 1 else 0

def count (t : ℕ) : ℕ → X t → ℤ
  | 0 => fun x => (vacuum x).det
  | n+1 => shift (count t n)

lemma good_count (n : ℕ) : Good (count t n) := by
  induction n with
  | zero =>
    constructor
    · intro i j h x
      change ((vacuum x).submatrix (Equiv.swap i j) id).det = -(vacuum x).det
      rw [Matrix.det_permute, Equiv.Perm.sign_swap h]
      simp
    · intro x i hi
      apply Matrix.det_eq_zero_of_row_eq_zero i
      intro j
      simp [vacuum, show x i ≠ -(j.val : ℤ) by omega]
  | succ n ih => exact ih.shifted

lemma bad_step {D : YoungDiagram} {f : X t → ℤ} (hf : Good f)
    (ht : D.colLen 0 ≤ t) (i : Fin t) (h : i.val ∉ corners D) : f (dec (point t D) i) = 0 := by
  rw [corner] at h
  have hle := D.rowLen_anti i (i.val+1) (by omega)
  by_cases next : i.val + 1 < t
  · let j : Fin t := ⟨i.val+1, next⟩
    have ne : i ≠ j := by simp [j, Fin.ext_iff]
    let x := dec (point t D) i
    have e : x i = x j := by
      simp only [x, dec, point, if_neg ne.symm]
      dsimp [j]
      omega
    have same : x ∘ Equiv.swap i j = x := by
      funext k
      by_cases a : k = i
      · simp [a,e]
      by_cases b : k = j
      · simp [b,e]
      simp [Equiv.swap_apply_of_ne_of_ne a b]
    have hh := hf.swap i j ne x
    rw [same] at hh
    change f x = 0
    omega
  · apply hf.low _ i
    have hz : D.rowLen (i.val+1) = 0 := Nat.eq_zero_of_not_pos fun hp =>
      next (((rows_pos D (i.val+1)).mp hp).trans_le ht)
    have he : D.rowLen i = 0 := by omega
    simp [dec,point,he]
    omega

lemma shift_point {D : YoungDiagram} {f : X t → ℤ} (hf : Good f)
    (ht : D.colLen 0 ≤ t) :
    shift f (point t D) = ∑ i ∈ corners D, f (point t (cut D i)) := by
  let s := univ.filter (fun i : Fin t => i.val ∈ corners D)
  have e : shift f (point t D) = ∑ i ∈ s, f (dec (point t D) i) := by
    symm
    apply sum_subset (subset_univ s)
    intro i hi h
    exact bad_step hf ht i (fun a => h (mem_filter.mpr ⟨hi,a⟩))
  rw [e]
  refine sum_bij (fun i _ => i.val) (fun i hi => (mem_filter.mp hi).2)
    (fun i _ j _ h => Fin.ext h) ?_ ?_
  · intro i hi
    have bound := (mem_range.mp (mem_filter.mp hi).1).trans_le ht
    exact ⟨⟨i,bound⟩,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
  · intro i hi
    have hh := (mem_filter.mp hi).2
    have pos := corner.mp hh
    congr 1
    funext j
    simp only [dec, point, cut_row hh, Fin.val_inj]
    split <;> next h =>
      first | subst j; omega | omega

lemma count_point (D : YoungDiagram) (ht : D.cells.card ≤ t) :
    count t D.cells.card (point t D) = g D D.cells.card := by
  induction hn : D.cells.card generalizing D with
  | zero =>
    have z (i : ℕ) : D.rowLen i = 0 := by
      have := height D
      have := rows_pos D i
      omega
    have one : vacuum (point t D) = 1 := by
      ext i j
      simp [vacuum, point, z, Matrix.one_apply, Fin.val_inj]
    change (vacuum (point t D)).det = (g D 0 : ℤ)
    rw [one, Matrix.det_one, paths.1, Nat.cast_one]
  | succ n ih =>
    rw [count, shift_point (good_count _) ((height D).trans ht), paths.2, Nat.cast_sum]
    apply sum_congr rfl
    intro i hi
    have hs := cut_size hi
    exact ih (cut D i) (by omega) (by omega)

/-- Each translation commutes with the sum of all translations. -/
lemma shifted_rec {F : ℕ → X t → ℤ} (hF : ∀ n, F (n+1) = shift (F n)) (i : Fin t) :
    ∀ n, (fun x => F (n+1) (dec x i)) = shift (fun x => F n (dec x i)) := by
  intro n
  funext x
  rw [hF]
  apply sum_congr rfl
  intro j _
  rw [dec_comm]

def delta (t : ℕ) : AddMonoid.End (ℕ → X t → ℤ) where
  toFun F n x := F (n+1) x - shift (F n) x
  map_zero' := by funext n x; simp [shift]
  map_add' F G := by
    funext n x
    simp only [shift, Pi.add_apply, sum_add_distrib]
    ring

def Van : ℕ → (X t → ℤ) → Prop
  | 0, P => ∀ x, P x = 0
  | k+1, P => ∀ i, Van k (fun x => P x - P (dec x i))

lemma van_zero (k : ℕ) : Van k (fun _ : X t => 0) := by
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih => simp [Van,ih]

lemma Van.add {k : ℕ} {P Q : X t → ℤ} (hp : Van k P) (hq : Van k Q) :
    Van k (fun x => P x + Q x) := by
  induction k generalizing P Q with
  | zero =>
    rw [Van] at *
    intro x
    rw [hp,hq,add_zero]
  | succ k ih =>
    rw [Van] at *
    intro i
    simp_rw [add_sub_add_comm (P _) (Q _)]
    exact ih (hp i) (hq i)

lemma Van.translated {k : ℕ} {P : X t → ℤ} (hp : Van k P) (i : Fin t) :
    Van k (fun x => P (dec x i)) := by
  induction k generalizing P with
  | zero =>
    rw [Van] at *
    exact fun x => hp _
  | succ k ih =>
    rw [Van] at *
    intro j
    simp_rw [dec_comm _ j i]
    exact ih (hp j)

lemma Van.mul {a b : ℕ} {P Q : X t → ℤ} (hp : Van a P) (hq : Van b Q) :
    Van (a+b-1) (fun x => P x * Q x) := by
  induction a generalizing P Q b with
  | zero =>
    rw [Van] at hp
    simp_rw [hp,zero_mul]
    exact van_zero _
  | succ a iha =>
    induction b generalizing P Q with
    | zero =>
      rw [Van] at hq
      simp_rw [hq,mul_zero]
      exact van_zero _
    | succ b ihb =>
      rw [show a+1+(b+1)-1 = a+b+1 by omega, Van]
      intro i
      have p := iha (P := fun x => P x - P (dec x i)) (by rw [Van] at hp; exact hp i) hq
      have q := ihb (Q := fun x => Q x - Q (dec x i)) (hp.translated i) (by rw [Van] at hq; exact hq i)
      rw [show a+(b+1)-1 = a+b by omega] at p
      rw [show a+1+b-1 = a+b by omega] at q
      have e : (fun x => P x * Q x - P (dec x i) * Q (dec x i)) =
          (fun x => (P x - P (dec x i)) * Q x + P (dec x i) * (Q x - Q (dec x i))) := by
        funext x
        ring
      rw [e]
      exact p.add q

lemma van_stat : Van 3 (stat (t := t)) := by
  simp only [Van]
  intro i j l x
  simp only [stat_dec]
  simp only [dec]
  ring

/-- A difference of a polynomial times a recursively counted function
is a sum of translated counts with first differences as coefficients. -/
lemma annihilate {k : ℕ} {P : X t → ℤ} (hp : Van k P) {F : ℕ → X t → ℤ}
    (hF : ∀ n, F (n+1) = shift (F n)) :
    (delta t ^ k) (fun n x => P x * F n x) = 0 := by
  induction k generalizing P F with
  | zero =>
    rw [Van] at hp
    funext n x
    change P x * F n x = 0
    rw [hp,zero_mul]
  | succ k ih =>
    have e : delta t (fun n x => P x * F n x) =
        ∑ i, (fun n x => (P x - P (dec x i)) * F n (dec x i)) := by
      funext n x
      change P x * F (n+1) x - (∑ i, P (dec x i) * F n (dec x i)) = _
      rw [hF]
      simp only [shift, mul_sum, Finset.sum_apply, sub_mul, sum_sub_distrib]
    rw [pow_succ]
    change (delta t ^ k) (delta t (fun n x => P x * F n x)) = 0
    rw [e, map_sum]
    apply sum_eq_zero
    intro i _
    rw [Van] at hp
    exact ih (hp i) (F := fun n x => F n (dec x i)) (shifted_rec hF i)

def weighted (t : ℕ) (n : ℕ) (x : X t) := stat x ^ 2 * count t n x

lemma good_delta (k n : ℕ) : Good (((delta t)^k) (weighted t) n) := by
  induction k generalizing n with
  | zero =>
    change Good (weighted t n)
    constructor
    · intro i j h x
      unfold weighted
      rw [stat_perm, (good_count n).swap i j h, mul_neg]
    · intro x i hi
      unfold weighted
      rw [(good_count n).low x i hi, mul_zero]
  | succ k ih =>
    rw [pow_succ']
    exact (ih (n+1)).sub (ih n).shifted

def lhs (D : YoungDiagram) : ℤ := M D ^ 2 * g D D.cells.card

lemma transfer (k n : ℕ) (D : YoungDiagram) (hn : D.cells.card = n+k)
    (ht : D.cells.card ≤ t) :
    ((delta t)^k) (weighted t) n (point t D) = diff k lhs D := by
  induction k generalizing n D with
  | zero =>
    rw [Nat.add_zero] at hn
    subst n
    change stat (point t D) ^ 2 * count t D.cells.card (point t D) = lhs D
    rw [stat_point ((height D).trans ht),count_point D ht]
    rfl
  | succ k ih =>
    rw [pow_succ', diff]
    change (delta t ^ k) (weighted t) (n+1) (point t D) -
      shift ((delta t ^ k) (weighted t) n) (point t D) = _
    rw [ih (n+1) D (by omega) ht, shift_point (good_delta k n) ((height D).trans ht)]
    congr 1
    apply sum_congr rfl
    intro i hi
    have := cut_size hi
    exact ih n (cut D i) (by omega) (by omega)

lemma lhs_fifth (D : YoungDiagram) (h : 5 ≤ D.cells.card) : diff 5 lhs D = 0 := by
  let t := D.cells.card
  have hp : Van 5 (fun x : X t => stat x ^ 2) := by
    simp only [sq]
    exact van_stat.mul van_stat
  have e : (delta t ^ 5) (weighted t) = 0 :=
    annihilate hp (F := count t) (fun _ => rfl)
  rw [← transfer 5 (D.cells.card-5) D (by omega) (le_refl t), e]
  rfl

end Coordinates

/-- A chain count stopped at rank m, multiplied by a polynomial in the size. -/
def term (m : ℕ) (p : ℕ → ℤ) (D : YoungDiagram) : ℤ :=
  p D.cells.card * g D (D.cells.card - m)

def fd : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0, p, n => p n
  | k+1, p, n => fd k p (n+1) - fd k p n

lemma fd_zero {m : ℕ} {p : ℕ → ℤ} (hp : ∀ n < m, p n = 0)
    (k n : ℕ) (h : n+k < m) : fd k p n = 0 := by
  induction k generalizing n with
  | zero => exact hp n h
  | succ k ih => rw [fd, ih (n+1) (by omega), ih n (by omega), sub_zero]

lemma diff_term {m : ℕ} {p : ℕ → ℤ} (hp : ∀ n < m, p n = 0)
    (k n : ℕ) (D : YoungDiagram) (hn : D.cells.card = n+k) :
    diff k (term m p) D = fd k p n * g D (D.cells.card-m) := by
  induction k generalizing n D with
  | zero =>
    rw [diff, term, hn]
    rfl
  | succ k ih =>
    rw [diff, ih (n+1) D (by omega), fd, sub_mul]
    congr 1
    calc
      _ = ∑ i ∈ corners D, fd k p n * (g (cut D i) (n+k-m) : ℤ) := by
        apply sum_congr rfl
        intro i hi
        have hs : (cut D i).cells.card = n+k := by have := cut_size hi; omega
        rw [ih n _ hs, hs]
      _ = _ := by
        rw [← mul_sum]
        by_cases h : n+k < m
        · rw [fd_zero hp _ _ h,zero_mul,zero_mul]
        · rw [show D.cells.card-m = n+k-m+1 by omega, paths.2, Nat.cast_sum]

lemma diff_add (f g : YoungDiagram → ℤ) (k : ℕ) (D : YoungDiagram) :
    diff k (fun E => f E + g E) D = diff k f D + diff k g D := by
  induction k generalizing D with
  | zero => rfl
  | succ k ih =>
    simp only [diff, ih, sum_add_distrib]
    ring

def pair (n : ℕ) : ℤ := (n : ℤ) * (n-1)
def triple (n : ℕ) : ℤ := pair n * (n-2)
def quad (n : ℕ) : ℤ := triple n * (n-3)

def p₀ (n : ℕ) : ℤ := 2 * pair n - 8 * triple n + quad n
def p₃ (n : ℕ) : ℤ := 12 * triple n - 4 * quad n
def p₄ (n : ℕ) : ℤ := 4 * quad n

def rhs (D : YoungDiagram) : ℤ :=
  term 0 p₀ D + term 3 p₃ D + term 4 p₄ D

lemma rhs_fifth (D : YoungDiagram) (h : 5 ≤ D.cells.card) : diff 5 rhs D = 0 := by
  let n := D.cells.card - 5
  have hn : D.cells.card = n+5 := by omega
  have h₀ : ∀ j < 0, p₀ j = 0 := by omega
  have h₃ : ∀ j < 3, p₃ j = 0 := by intro j hj; interval_cases j <;> decide
  have h₄ : ∀ j < 4, p₄ j = 0 := by intro j hj; interval_cases j <;> decide
  have z₀ : fd 5 p₀ n = 0 := by
    simp only [fd,p₀,quad,triple,pair,Nat.cast_add,Nat.cast_one]
    ring
  have z₃ : fd 5 p₃ n = 0 := by
    simp only [fd,p₃,quad,triple,pair,Nat.cast_add,Nat.cast_one]
    ring
  have z₄ : fd 5 p₄ n = 0 := by
    simp only [fd,p₄,quad,triple,pair,Nat.cast_add,Nat.cast_one]
    ring
  unfold rhs
  rw [diff_add (fun E => term 0 p₀ E + term 3 p₃ E) (term 4 p₄),
    diff_add (term 0 p₀) (term 3 p₃), diff_term h₀ 5 n D hn,
    diff_term h₃ 5 n D hn, diff_term h₄ 5 n D hn, z₀, z₃, z₄]
  simp

/- For ranks at most four, pad the row lengths with zeros. The following
recursion gives the same count on a tuple of four natural numbers. -/
def small : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 1
  | k+1, a, b, c, d =>
      (if b < a then small k (a-1) b c d else 0) +
      (if c < b then small k a (b-1) c d else 0) +
      (if d < c then small k a b (c-1) d else 0) +
      (if 0 < d then small k a b c (d-1) else 0)

lemma small_eq (k : ℕ) (D : YoungDiagram) (h : D.cells.card ≤ 4) :
    g D k = small k (D.rowLen 0) (D.rowLen 1) (D.rowLen 2) (D.rowLen 3) := by
  induction k generalizing D with
  | zero => exact paths.1 D
  | succ k ih =>
    have z : D.rowLen 4 = 0 := by have := rows_pos D 4; have := height D; omega
    let f (i : ℕ) := small k
      (if 0 = i then D.rowLen 0 - 1 else D.rowLen 0)
      (if 1 = i then D.rowLen 1 - 1 else D.rowLen 1)
      (if 2 = i then D.rowLen 2 - 1 else D.rowLen 2)
      (if 3 = i then D.rowLen 3 - 1 else D.rowLen 3)
    have r : corners D = (range 4).filter (fun i => D.rowLen (i+1) < D.rowLen i) := by
      ext i
      rw [mem_filter,mem_range,corner]
      have := rows_pos D i
      have := height D
      omega
    rw [paths.2]
    calc
      _ = ∑ i ∈ corners D, f i := by
        apply sum_congr rfl
        intro i hi
        have := cut_size hi
        rw [ih _ (by omega)]
        simp only [f,cut_row hi]
      _ = _ := by
        rw [r,sum_filter,small]
        norm_num [sum_range_succ,f,z]

lemma area_four (D : YoungDiagram) (h : D.cells.card ≤ 4) :
    D.cells.card = D.rowLen 0 + D.rowLen 1 + D.rowLen 2 + D.rowLen 3 := by
  have m : ∀ p ∈ D.cells, Prod.fst p ∈ range 4 := by
    rintro ⟨i,j⟩ hp
    have hh := mem_iff_lt_rowLen.mp hp
    exact mem_range.mpr (((rows_pos D i).mp (by omega)).trans_le ((height D).trans h))
  have eq := sum_fiberwise_of_maps_to m (fun _ => (1:ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at eq
  calc
    _ = ∑ i ∈ range 4, D.rowLen i := by
      rw [← eq]
      apply sum_congr rfl
      intro i _
      rw [rowLen_eq_card]
      rfl
    _ = _ := by norm_num [sum_range_succ]

def moment4 (a b c d : ℕ) : ℤ :=
  (a : ℤ) * ((a : ℤ) - 1) + (b : ℤ) * ((b : ℤ) - 3) +
  (c : ℤ) * ((c : ℤ) - 5) + (d : ℤ) * ((d : ℤ) - 7)

lemma check_four (a b c d : ℕ) (hb : b ≤ a) (hc : c ≤ b) (hd : d ≤ c)
    (hs : a+b+c+d ≤ 4) :
    let n := a+b+c+d
    moment4 a b c d ^ 2 * (small n a b c d : ℤ) =
      p₀ n * small n a b c d + p₃ n * small (n-3) a b c d + p₄ n * small (n-4) a b c d := by
  have ed : d = 0 ∨ d = 1 := by omega
  rcases ed with rfl|rfl
  · have ec : c = 0 ∨ c = 1 := by omega
    rcases ec with rfl|rfl
    · have eb : b = 0 ∨ b = 1 ∨ b = 2 := by omega
      rcases eb with rfl|rfl|rfl
      · have ha : a ≤ 4 := by omega
        interval_cases a <;> decide
      · have ha : a ≤ 3 := by omega
        interval_cases a <;> decide
      · have ha : a = 2 := by omega
        subst a
        decide
    · have eb : b = 1 := by omega
      subst b
      have ha : a ≤ 2 := by omega
      interval_cases a <;> decide
  · have ea : a = 1 := by omega
    have eb : b = 1 := by omega
    have ec : c = 1 := by omega
    subst a b c
    decide

lemma initial (D : YoungDiagram) (h : D.cells.card ≤ 4) : lhs D = rhs D := by
  have hm : M D = moment4 (D.rowLen 0) (D.rowLen 1) (D.rowLen 2) (D.rowLen 3) := by
    rw [← mass_eq ((height D).trans h)]
    norm_num [mass,sum_range_succ,moment4]
    ring
  have hs := area_four D h
  have test := check_four _ _ _ _ (D.rowLen_anti 0 1 (by decide))
    (D.rowLen_anti 1 2 (by decide)) (D.rowLen_anti 2 3 (by decide)) (hs.symm.trans_le h)
  simp only [lhs, rhs, term, hm, Nat.sub_zero, small_eq _ D h, hs]
  exact test

/-- The fourth-degree identity, valid also at the truncated small ranks. -/
theorem formula (D : YoungDiagram) : lhs D = rhs D := by
  suffices ∀ n (E : YoungDiagram), E.cells.card = n → lhs E = rhs E from this _ D rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro E he
    by_cases hn : n ≤ 4
    · exact initial E (by omega)
    have aux (k : ℕ) (A : YoungDiagram) (ha : A.cells.card ≤ n) :
        diff k lhs A - diff k rhs A = lhs A - rhs A := by
      induction k generalizing A with
      | zero => rfl
      | succ k hk =>
        have same : (∑ i ∈ corners A, diff k lhs (cut A i)) =
            ∑ i ∈ corners A, diff k rhs (cut A i) := by
          apply sum_congr rfl
          intro i hi
          have hs : (cut A i).cells.card < n := by have := cut_size hi; omega
          apply sub_eq_zero.mp
          rw [hk _ hs.le, ih _ hs _ rfl, sub_self]
        rw [diff, diff, same, ← hk A ha]
        ring
    have h := aux 5 E he.le
    rw [lhs_fifth E (by omega), rhs_fifth E (by omega), sub_self] at h
    exact sub_eq_zero.mp h.symm

end YoungDifferences

open YoungDifferences

theorem OMA.solution : OMA.R_mo_444983_R1_H3_R2.H1 := by
  unfold OMA.R_mo_444983_R1_H3_R2.H1
  dsimp only
  intro n D E hd he hn h₃ h₄
  change g D n = g E n at hn
  change g D (n-3) = g E (n-3) at h₃
  change g D (n-4) = g E (n-4) at h₄
  change M D ^ 2 = M E ^ 2
  have same : rhs D = rhs E := by
    unfold rhs term
    rw [hd,he,Nat.sub_zero,hn,h₃,h₄]
  have eq := (formula D).trans (same.trans (formula E).symm)
  unfold lhs at eq
  rw [hd,he,hn] at eq
  have pos := full_pos E
  rw [he] at pos
  exact mul_right_cancel₀ (by exact_mod_cast pos.ne' : (g E n : ℤ) ≠ 0) eq
