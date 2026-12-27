import OMAReductions.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @czm111111 (diagonal reset on fourteen lines)
-- Source: https://oeis.org/A319018
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d8d6ae24adb703d8bfcab9bcd814631705f42bcb/proofs/oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H3.lean (via LTS Wiki)
-- The following prefix is reproduced through the end of KnightStrip.

-- Credit: @a458312
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/342819
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/334536
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/303a22fae2ad16af35687852582e30fc274b2e64/proofs/oeis-a322051.R1.H2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/194167 (via LTS Wiki)

/-!
# Two reflected branches at dyadic instants

A proof cannot import a sibling proof. The first part reuses the auxiliary
sector, gate and bitboard lemmas of @egil10 (PR 334536, Apache-2.0) with
the changed imports and namespaces from PR 342819. It also reproduces the
history lemma from PR 342819. The new argument, in KnightBranch below,
covers the lower and upper reflected images. In particular it removes the
ten-row guard by descent to five small scales, checked here by finite_tips.
-/

namespace KnightMismatch
open OMA.S_oeis_a322051
open OMA.R_oeis_a322051_R1_H1_R1

lemma reverse_step {a c : ℤ × ℤ} (h : c ∈ nbrs a) : a ∈ nbrs c := by
  rw [mem_nbrs] at h ⊢
  rw [← neg_sub c a]
  rcases (knight_mem _).mp h with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

lemma parent_new {t : ℕ} {c a : ℤ × ℤ}
    (hc : c ∈ gen (t+2) \ gen (t+1))
    (ha : a ∈ gen (t+1)) (hn : c ∈ nbrs a) :
    a ∈ gen (t+1) \ gen t := by
  refine Finset.mem_sdiff.mpr ⟨ha, ?_⟩
  intro old
  have hca : a ∈ nbrs c := reverse_step hn
  have hu := one_nbr hc
  have he : ((nbrs c).filter (fun d => d ∈ gen t)) =
      ((nbrs c).filter (fun d => d ∈ gen (t+1))) := by
    obtain ⟨b,hb⟩ := Finset.card_eq_one.mp hu
    have hab : a ∈ ({b} : Finset (ℤ × ℤ)) := by
      rw [← hb]
      exact Finset.mem_filter.mpr ⟨hca, ha⟩
    have e := Finset.mem_singleton.mp hab
    apply Finset.Subset.antisymm
    · intro x hx
      obtain ⟨hx1,hx2⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hx1, gen_mono t hx2⟩
    · rw [hb, ← e]
      exact Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hca,old⟩)
  have hv := (Finset.mem_sdiff.mp hc).2
  apply hv
  rw [mem_gen_succ]
  exact Or.inr ⟨⟨a,old,hn⟩, fun h => hv (gen_mono t h), by rw [he]; exact hu⟩


end KnightMismatch

namespace KnightBits

abbrev Cell := Int × Int
def steps : List Cell := [(1, 2), (2, 1), (-1, 2), (-2, 1), (1, -2), (2, -1), (-1, -2), (-2, -1)]
-- The index is injective on the square of radius 160. At each update
-- discard two rows of the validity region on every side.
def delta (p : Cell) : Int := 384*p.1 + p.2
def index (p : Cell) := (65536 + delta p).toNat
def shift (b : Nat) (p : Cell) := if 0 ≤ delta p then b >>> (delta p).toNat else b <<< (-delta p).toNat

-- The two masks record at least one hit and exactly one hit.
-- When v is present, a previous hit cancels the candidate.
def counts (b : Nat) : List Cell → Nat × Nat
  | [] => (0,0)
  | a::l =>
    let v := shift b a
    let r := counts b l
    (v ||| r.1, (v ||| r.2) ^^^ (v &&& r.1))

def board : Nat → Nat
  | 0 => 1 <<< 65536
  | t+1 => let b := board t; b ||| (counts b steps).2


open OMA.S_oeis_a322051 OMA.R_oeis_a322051_R1_H1_R1

def Box (r : ℤ) (p : Cell) : Prop :=
  -r ≤ p.1 ∧ p.1 ≤ r ∧ -r ≤ p.2 ∧ p.2 ≤ r

lemma widen {a b : ℤ} {p : Cell} (h : Box a p) (le : a ≤ b) : Box b p := by
  unfold Box at *
  omega

lemma small_delta {p : Cell} (hp : Box 160 p) : -65536 ≤ delta p := by
  unfold Box at hp
  unfold delta
  omega

lemma unique_index {p q : Cell} (hp : Box 160 p) (hq : Box 160 q) :
    index p = index q ↔ p = q := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  unfold Box at hp hq
  unfold index delta at h
  apply Prod.ext <;> omega

lemma offset {p : Cell} {r : ℤ} (h : Box r p) {a : Cell} (ha : a ∈ steps) :
    Box (r+2) (p+a) := by
  simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at ha
  unfold Box at *
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega

lemma shift_bit (b : ℕ) {p a : Cell} (h : Box 160 p) (h' : Box 160 (p+a)) :
    (shift b a).testBit (index p) = b.testBit (index (p+a)) := by
  have hp := small_delta h
  have hq := small_delta h'
  have hd : delta (p+a) = delta p + delta a := by
    simp [delta]; ring
  unfold shift index
  split
  · rw [Nat.testBit_shiftRight]
    congr 1
    omega
  · have ge : (65536 + delta p).toNat ≥ (-delta a).toNat := by omega
    rw [Nat.testBit_shiftLeft, decide_eq_true ge, Bool.true_and]
    congr 1
    omega

lemma counts_ok (b : ℕ) (i : ℕ) (ls : List Cell) :
    let k := (ls.filter fun d => (shift b d).testBit i).length
    ((counts b ls).1.testBit i = true ↔ 0 < k) ∧
    ((counts b ls).2.testBit i = true ↔ k = 1) := by
  induction ls with
  | nil => simp [counts]
  | cons a l ih =>
    simp only [counts, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, List.filter_cons]
    dsimp only at ih
    cases ha : (shift b a).testBit i
    · simpa using ih
    · simpa using not_congr ih.1

lemma adj (p : Cell) : (steps.map (p + ·)).toFinset = nbrs p := by
  ext x
  simp only [List.mem_toFinset, List.mem_map, nbrs, Finset.mem_image, knight_mem,
    steps, List.mem_cons, List.not_mem_nil, or_false]

lemma one_bit (t : ℕ) (p : Cell)
    (h : ∀ a ∈ steps, (shift (board t) a).testBit (index p) = true ↔ p+a ∈ gen t) :
    (counts (board t) steps).2.testBit (index p) = true ↔
      ((nbrs p).filter (fun c => c ∈ gen t)).card = 1 := by
  have hn : (steps.map (p + ·)).Nodup :=
    List.Nodup.map (add_right_injective p) (show steps.Nodup by decide)
  have he : ((steps.map (p + ·)).filter fun c => decide (c ∈ gen t)).toFinset =
      ((nbrs p).filter (fun c => c ∈ gen t)) := by
    rw [List.toFinset_filter, adj]
    simp
  rw [← he, List.toFinset_card_of_nodup (hn.filter _), List.filter_map, List.length_map]
  rw [(counts_ok _ _ _).2]
  have eq : (steps.filter fun d => (shift (board t) d).testBit (index p)) =
      steps.filter ((fun c => decide (c ∈ gen t)) ∘ (p + ·)) := by
    apply List.filter_congr
    intro d hd
    apply Bool.eq_iff_iff.mpr
    simp [h d hd]
  rw [eq]

lemma birth_iff (t : ℕ) (p : Cell) : p ∈ gen (t+1) ↔ p ∈ gen t ∨
    ((nbrs p).filter (fun c => c ∈ gen t)).card = 1 := by
  rw [mem_gen_succ]
  constructor
  · exact fun h => h.imp_right (fun k => k.2.2)
  · rintro (ho|hc)
    · exact Or.inl ho
    by_cases ho : p ∈ gen t
    · exact Or.inl ho
    refine Or.inr ⟨?_,ho,hc⟩
    obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hc
    have hx : a ∈ (nbrs p).filter (fun c => c ∈ gen t) := by rw [ha]; simp
    obtain ⟨hp,hg⟩ := Finset.mem_filter.mp hx
    exact ⟨a,hg,KnightMismatch.reverse_step hp⟩

lemma single (x i : ℕ) : (1 <<< x : ℕ).testBit i = true ↔ x = i := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff, Nat.testBit_one_eq_true_iff_self_eq_zero]
  omega

-- The extra margin in the original square covers every dependency of a
-- radius-80 query through turn 40, including intermediate neighbor tests.
lemma board_ok (t : ℕ) (p : Cell) (hp : Box (160 - 2*(t : ℤ)) p) :
    (board t).testBit (index p) = true ↔ p ∈ gen t := by
  induction t generalizing p with
  | zero =>
    have ho : Box 160 (0,0) := by unfold Box; decide
    have he := unique_index ho (widen hp (by omega : 160 - 2*((0 : ℕ) : ℤ) ≤ 160))
    rw [board, single, gen, Finset.mem_singleton]
    change index (0,0) = index p ↔ p = (0,0)
    rw [he, eq_comm]
  | succ t ih =>
    rw [board, Nat.testBit_or, Bool.or_eq_true, ih p (widen hp (by omega)), birth_iff]
    apply or_congr_right
    apply one_bit
    intro a ha
    have hnext : Box (160 - 2*(t : ℤ)) (p+a) := widen (offset hp ha) (by omega)
    rw [shift_bit _ (widen hp (by omega)) (widen hnext (by omega)), ih _ hnext]

lemma extent {t : ℕ} {p : Cell} (hp : p ∈ gen t) : Box (2*(t : ℤ)) p := by
  induction t generalizing p with
  | zero =>
    rw [gen, Finset.mem_singleton] at hp
    subst p
    unfold Box
    decide
  | succ t ih =>
    rw [mem_gen_succ] at hp
    rcases hp with hp | ⟨⟨a,ha,hn⟩,_⟩
    · exact widen (ih hp) (by omega)
    rw [← adj, List.mem_toFinset, List.mem_map] at hn
    obtain ⟨b,hb,rfl⟩ := hn
    exact widen (offset (ih ha) hb) (by omega)


def tip (s : ℕ) : Cell := (2 * (s : ℤ), (s : ℤ))
def front (s : ℕ) := gen s \ gen (s-1)

lemma sum_bound {t : ℕ} {p : Cell} (hp : p ∈ gen t) :
    p.1 + p.2 ≤ 3 * (t : ℤ) := by
  induction t generalizing p with
  | zero =>
    rw [gen, Finset.mem_singleton] at hp
    subst p
    decide
  | succ t ih =>
    rw [mem_gen_succ] at hp
    rcases hp with hp | ⟨⟨a,ha,hn⟩,_⟩
    · have := ih hp
      omega
    have := ih ha
    rw [mem_nbrs'] at hn
    rcases hn with h|h|h|h|h|h|h|h <;> omega

lemma tip_live (t : ℕ) : tip t ∈ gen t := by
  induction t with
  | zero => simp [tip, gen]
  | succ t ih =>
    apply (birth_iff _ _).mpr
    right
    apply Finset.card_eq_one.mpr
    refine ⟨tip t, ?_⟩
    ext p
    rw [Finset.mem_singleton, Finset.mem_filter]
    constructor
    · rintro ⟨hn, hp⟩
      have he := extent hp
      have hs := sum_bound hp
      unfold Box at he
      rw [mem_nbrs'] at hn
      dsimp only [tip] at hn ⊢
      rcases hn with h|h|h|h|h|h|h|h <;> apply Prod.ext <;> omega
    · rintro rfl
      refine ⟨?_, ih⟩
      rw [mem_nbrs']
      dsimp only [tip]
      omega

theorem tip_born (s : ℕ) (hs : 0 < s) : tip s ∈ front s := by
  refine Finset.mem_sdiff.mpr ⟨tip_live s, ?_⟩
  intro h
  have he := extent h
  unfold Box tip at he
  omega

lemma gen_le {u v : ℕ} (h : u ≤ v) : gen u ⊆ gen v := by
  induction v, h using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ v _ ih => exact Finset.Subset.trans ih (gen_mono v)


end KnightBits

/- Time zero is a genuine birth for the recurrence. The finite difference
   front 0 is empty because subtraction on naturals saturates. -/
namespace KnightBits
open OMA.S_oeis_a322051 OMA.R_oeis_a322051_R1_H1_R1

def Born (t : ℕ) (p : Cell) : Prop := p ∈ gen t ∧ ∀ u < t, p ∉ gen u

lemma born_zero {p : Cell} : Born 0 p ↔ p = (0,0) := by
  simp [Born, gen]

lemma born_front {t : ℕ} {p : Cell} (ht : 0 < t) : Born t p ↔ p ∈ front t := by
  unfold Born front
  rw [Finset.mem_sdiff]
  exact and_congr_right fun _ =>
    ⟨fun h => h _ (by omega), fun h u hu h' => h (gen_le (by omega : u ≤ t-1) h')⟩

lemma exists_born {t : ℕ} {p : Cell} (h : p ∈ gen t) : ∃ u ≤ t, Born u p := by
  induction t with
  | zero => exact ⟨0, le_rfl, h, fun u hu => by omega⟩
  | succ t ih =>
    by_cases h' : p ∈ gen t
    · obtain ⟨u,hu,hb⟩ := ih h'
      exact ⟨u,by omega,hb⟩
    · exact ⟨t+1, le_rfl, h, fun u hu h'' => h' (gen_le (by omega : u ≤ t) h'')⟩

lemma born_parent {t : ℕ} {p q : Cell} (h : Born (t+1) p) (hn : q ∈ nbrs p)
    (hq : q ∈ gen t) : Born t q := by
  cases t with
  | zero => exact ⟨hq,fun u hu => by omega⟩
  | succ t =>
    exact (born_front (by omega)).mpr
      (KnightMismatch.parent_new ((born_front (by omega)).mp h) hq
        (KnightMismatch.reverse_step hn))

lemma born_parity {t : ℕ} {p : Cell} (h : Born t p) :
    (p.1+p.2)%2 = (t:ℤ)%2 := by
  induction t generalizing p with
  | zero =>
    rw [born_zero] at h
    subst p
    decide
  | succ t ih =>
    have one := one_nbr (t := t) ((born_front (by omega)).mp h)
    obtain ⟨q,hq⟩ := Finset.card_eq_one.mp one
    have hh : q ∈ (nbrs p).filter (fun a => a ∈ gen t) := by rw [hq]; simp
    obtain ⟨hn,ha⟩ := Finset.mem_filter.mp hh
    have hp := ih (born_parent h hn ha)
    rw [mem_nbrs'] at hn
    rcases hn with h|h|h|h|h|h|h|h <;> omega

lemma front_parity {t : ℕ} {p : Cell} (h : p ∈ front t) :
    (p.1+p.2)%2 = (t:ℤ)%2 := by
  by_cases ht : t = 0
  · simp [ht,front] at h
  exact born_parity ((born_front (by omega)).mpr h)

lemma born_unique {t u : ℕ} {p : Cell} (h : Born t p) (g : Born u p) : t = u := by
  rcases lt_trichotomy t u with ht|ht|ht
  · exact (g.2 _ ht h.1).elim
  · exact ht
  · exact (h.2 _ ht g.1).elim

end KnightBits



/- On the two fastest facets only the two extreme moves can contribute.
   Their exclusive-or rule gives the binary Pascal row. -/
namespace KnightPascal
open KnightBits OMA.S_oeis_a322051 OMA.R_oeis_a322051_R1_H1_R1

/-- Every bit of the index `i` also occurs in the time `t`. -/
def Mask (t i : ℕ) : Prop := i &&& t = i

/-- Leading ordinate, measured from the positive extreme of the facet. -/
def Row (t : ℕ) (Y : ℤ) : Prop := ∃ i : ℕ, Mask t i ∧ Y = (t : ℤ) - 2 * i

lemma Mask.le {t i : ℕ} (h : Mask t i) : i ≤ t := by
  unfold Mask at h
  exact h ▸ (Nat.and_le_right (n := i) (m := t))

lemma mask_zero (t : ℕ) : Mask t 0 := by simp [Mask]
lemma mask_self (t : ℕ) : Mask t t := by simp [Mask]

/-- Split both integers at an arbitrary bit. -/
lemma mask_parts (n t i : ℕ) :
    Mask t i ↔ Mask (t % 2^n) (i % 2^n) ∧ Mask (t / 2^n) (i / 2^n) := by
  unfold Mask
  rw [← Nat.and_mod_two_pow, ← Nat.and_div_two_pow]
  constructor
  · intro h
    rw [h]
    exact ⟨rfl, rfl⟩
  · rintro ⟨h₁, h₂⟩
    have h := Nat.mod_add_div (i &&& t) (2^n)
    rw [h₁, h₂, Nat.mod_add_div] at h
    exact h.symm

lemma mask_choose (t i : ℕ) : Mask t i ↔ t.choose i % 2 = 1 := by
  induction i using Nat.strong_induction_on generalizing t with
  | h i ih =>
    by_cases hi : i = 0
    · simp [hi, mask_zero]
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := t) (k := i)
    change t.choose i % 2 = _ at h
    rw [mask_parts 1, pow_one, ih (i / 2) (by omega), h]
    rcases Nat.mod_two_eq_zero_or_one t with ht|ht <;>
      rcases Nat.mod_two_eq_zero_or_one i with hj|hj <;>
      simp [ht, hj, Mask]

lemma row_index (t i : ℕ) : Row t (t - 2 * (i : ℤ)) ↔ Mask t i := by
  constructor
  · rintro ⟨j, hj, he⟩
    rwa [show i = j by omega]
  · exact fun h => ⟨i,h,rfl⟩

lemma row_step (t : ℕ) (Y : ℤ) :
    Row (t+1) Y ↔ ¬ (Row t (Y-1) ↔ Row t (Y+1)) := by
  by_cases h : ∃ i : ℕ, Y = ((t+1 : ℕ) : ℤ) - 2 * i
  · obtain ⟨i, hi⟩ := h
    have hp : Y - 1 = (t : ℤ) - 2 * i := by omega
    rw [hp, row_index]
    cases i with
    | zero =>
      have hq : ¬ Row t (Y+1) := by rintro ⟨j,_,hj⟩; omega
      rw [hi, row_index]
      simp [mask_zero]
      simpa [hi] using hq
    | succ i =>
      have hq : Y + 1 = (t : ℤ) - 2 * i := by omega
      rw [hq, row_index, hi, row_index, mask_choose, mask_choose, mask_choose, Nat.choose_succ_succ, Nat.add_mod]
      rcases Nat.mod_two_eq_zero_or_one (t.choose i) with ha|ha <;>
        rcases Nat.mod_two_eq_zero_or_one (t.choose i.succ) with hb|hb <;>
        simp [ha, hb, Nat.succ_eq_add_one] at *
  · have hs : ¬ Row (t+1) Y := by rintro ⟨i,_,hi⟩; exact h ⟨i,hi⟩
    have hp : ¬ Row t (Y-1) := by rintro ⟨i,_,hi⟩; exact h ⟨i,by omega⟩
    have hq : ¬ Row t (Y+1) := by rintro ⟨i,_,hi⟩; exact h ⟨i+1,by omega⟩
    tauto

private lemma two_slots {p a b : Cell} {t : ℕ} (old : p ∉ gen t)
    (ha : a ∈ nbrs p) (hb : b ∈ nbrs p) (hne : a ≠ b)
    (only : ∀ q ∈ nbrs p, q ∈ gen t → q = a ∨ q = b) :
    p ∈ gen (t+1) ↔ ¬ (a ∈ gen t ↔ b ∈ gen t) := by
  rw [birth_iff, or_iff_right old, Finset.card_eq_one]
  simp only [Finset.ext_iff, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨q, hq⟩ h
    have hmem := (hq q).mpr rfl
    have hab : a ∈ gen t ∧ b ∈ gen t := by
      rcases only q hmem.1 hmem.2 with rfl|rfl
      · exact ⟨hmem.2,h.mp hmem.2⟩
      · exact ⟨h.mpr hmem.2,hmem.2⟩
    exact hne (((hq a).mp ⟨ha,hab.1⟩).trans ((hq b).mp ⟨hb,hab.2⟩).symm)
  · intro h
    by_cases h₁ : a ∈ gen t
    · refine ⟨a, fun q => ⟨fun hq => ?_, ?_⟩⟩
      · rcases only q hq.1 hq.2 with ha'|rfl
        · exact ha'
        exact (h (iff_of_true h₁ hq.2)).elim
      · rintro rfl
        exact ⟨ha,h₁⟩
    · have h₂ : b ∈ gen t := by
        by_contra h₂
        exact h (iff_of_false h₁ h₂)
      refine ⟨b, fun q => ⟨fun hq => ?_, ?_⟩⟩
      · rcases only q hq.1 hq.2 with rfl|hb'
        · exact (h₁ hq.2).elim
        exact hb'
      · rintro rfl
        exact ⟨hb,h₂⟩

lemma row_zero (Y : ℤ) : Row 0 Y ↔ Y = 0 := by
  constructor
  · rintro ⟨i, hi, he⟩
    have := hi.le
    omega
  · rintro rfl
    exact ⟨0, mask_zero 0, by omega⟩

/-- The whole vertical leading column, with both signs of the ordinate. -/
theorem vertical {t : ℕ} {p : Cell} (h : p.1 = 2 * (t : ℤ)) :
    p ∈ gen t ↔ Row t p.2 := by
  induction t generalizing p with
  | zero =>
    rw [gen, Finset.mem_singleton, row_zero, Prod.ext_iff]
    omega
  | succ t ih =>
    let a : Cell := (p.1 - 2, p.2 - 1)
    let b : Cell := (p.1 - 2, p.2 + 1)
    have old : p ∉ gen t := by
      intro hp
      have he := extent hp
      unfold Box at he
      omega
    have only : ∀ q ∈ nbrs p, q ∈ gen t → q = a ∨ q = b := by
      intro q hq hg
      have he := extent hg
      unfold Box at he
      rw [mem_nbrs'] at hq
      simp only [Prod.ext_iff, a, b]
      omega
    have ha : a ∈ nbrs p := by rw [mem_nbrs']; dsimp only [a]; omega
    have hb : b ∈ nbrs p := by rw [mem_nbrs']; dsimp only [b]; omega
    have hne : a ≠ b := by
      intro he
      have := congrArg Prod.snd he
      dsimp only [a,b] at this
      omega
    rw [two_slots old ha hb hne only, ih (p := a) (by dsimp only [a]; omega),
      ih (p := b) (by dsimp only [b]; omega), row_step]

/-- The leading diagonal, using the coordinate difference as ordinate. -/
theorem diagonal {t : ℕ} {p : Cell} (h : p.1 + p.2 = 3 * (t : ℤ)) :
    p ∈ gen t ↔ Row t (p.1 - p.2) := by
  induction t generalizing p with
  | zero =>
    rw [gen, Finset.mem_singleton, row_zero, Prod.ext_iff]
    omega
  | succ t ih =>
    let a : Cell := (p.1 - 2, p.2 - 1)
    let b : Cell := (p.1 - 1, p.2 - 2)
    have old : p ∉ gen t := by intro hp; have := sum_bound hp; omega
    have only : ∀ q ∈ nbrs p, q ∈ gen t → q = a ∨ q = b := by
      intro q hq hg
      have := sum_bound hg
      rw [mem_nbrs'] at hq
      simp only [Prod.ext_iff, a, b]
      omega
    have ha : a ∈ nbrs p := by rw [mem_nbrs']; dsimp only [a]; omega
    have hb : b ∈ nbrs p := by rw [mem_nbrs']; dsimp only [b]; omega
    have hne : a ≠ b := by
      intro he
      have := congrArg Prod.snd he
      dsimp only [a,b] at this
      omega
    rw [two_slots old ha hb hne only, ih (p := a) (by dsimp only [a]; omega),
      ih (p := b) (by dsimp only [b]; omega), row_step,
      show a.1 - a.2 = p.1 - p.2 - 1 by dsimp only [a]; omega,
      show b.1 - b.2 = p.1 - p.2 + 1 by dsimp only [b]; omega]

lemma Row.bounds {t : ℕ} {Y : ℤ} (h : Row t Y) : -(t : ℤ) ≤ Y ∧ Y ≤ (t : ℤ) := by
  obtain ⟨i, hi, _⟩ := h
  have := hi.le
  omega

lemma row_neg (t : ℕ) (Y : ℤ) : Row t (-Y) ↔ Row t Y := by
  rw [← vertical (p := (2 * (t : ℤ), -Y)) rfl,
      ← vertical (p := (2 * (t : ℤ), Y)) rfl, gen_ny]

lemma row_one (Y : ℤ) : Row 1 Y ↔ Y = 1 ∨ Y = -1 := by
  rw [row_step, row_zero, row_zero]
  omega

lemma mask_low {n t i : ℕ} (hi : i < 2^n) : Mask t i ↔ Mask (t % 2^n) i := by
  rw [mask_parts n, Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi, and_iff_left (mask_zero _)]

lemma mask_periodic {n t t' i : ℕ} (hi : i < 2^n) (h : t % 2^n = t' % 2^n) :
    Mask t i ↔ Mask t' i := by
  rw [mask_low hi, h, ← mask_low hi]

lemma mask_block {n b j : ℕ} (hb : b < 2^n) (hj : j < 2^n) (a i : ℕ) :
    Mask (2^n * a + b) (2^n * i + j) ↔ Mask b j ∧ Mask a i := by
  have h : 0 < (2 : ℕ)^n := by positivity
  rw [mask_parts n, Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt hj, Nat.mul_add_div h, Nat.mul_add_div h, Nat.div_eq_of_lt hb,
    Nat.div_eq_of_lt hj, add_zero, add_zero]

/-- Factor a Pascal row at an arbitrary binary boundary. -/
lemma row_block {n b : ℕ} (hb : b < 2^n) (a : ℕ) (Y : ℤ) :
    Row (2^n * a + b) Y ↔ ∃ Z : ℤ, Row a Z ∧ Row b (Y - 2^n * Z) := by
  constructor
  · rintro ⟨k,hk,rfl⟩
    obtain ⟨i,j,hj,rfl⟩ : ∃ i j : ℕ, j < 2^n ∧ k = 2^n * i + j :=
      ⟨k / 2^n, k % 2^n, Nat.mod_lt _ (by positivity), (Nat.div_add_mod k _).symm⟩
    obtain ⟨hl,hh⟩ := (mask_block hb hj a i).mp hk
    refine ⟨(a : ℤ) - 2 * i, ⟨i,hh,rfl⟩, j,hl,?_⟩
    push_cast
    ring
  · rintro ⟨Z,⟨i,hi,rfl⟩,j,hj,he⟩
    refine ⟨2^n * i + j, (mask_block hb (hj.le.trans_lt hb) a i).mpr ⟨hj,hi⟩,?_⟩
    push_cast
    linear_combination he

theorem row_mul (n t : ℕ) (Y : ℤ) :
    Row (2^n * t) Y ↔ ∃ Z : ℤ, Row t Z ∧ Y = 2^n * Z := by
  simpa only [add_zero, row_zero, sub_eq_zero] using
    row_block (show 0 < (2 : ℕ)^n by positivity) t Y

theorem row_split {n t : ℕ} (ht : t < 2^n) (Y : ℤ) :
    Row (2^n + t) Y ↔ Row t (Y - (2 : ℤ)^n) ∨ Row t (Y + (2 : ℤ)^n) := by
  simpa [row_one, or_and_right, exists_or] using row_block ht 1 Y

theorem row_pow (n : ℕ) (Y : ℤ) :
    Row (2^n) Y ↔ Y = (2 : ℤ)^n ∨ Y = -(2 : ℤ)^n := by
  simpa [row_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] using
    row_split (show 0 < (2 : ℕ)^n by positivity) Y

lemma mask_full (n i : ℕ) : Mask (2^n - 1) i ↔ i < 2^n := by
  constructor
  · intro h
    have := h.le
    have : 0 < (2 : ℕ)^n := by positivity
    omega
  · exact Nat.and_two_pow_sub_one_of_lt_two_pow

theorem row_full (n : ℕ) (Y : ℤ) :
    Row (2^n - 1) Y ↔ -((2 : ℤ)^n - 1) ≤ Y ∧ Y ≤ (2 : ℤ)^n - 1 ∧
      Y % 2 = ((2 : ℤ)^n - 1) % 2 := by
  have hp : 1 ≤ (2 : ℕ)^n := Nat.one_le_two_pow
  have hc : ((2^n - 1 : ℕ) : ℤ) = (2 : ℤ)^n - 1 := by
    rw [Nat.cast_sub hp]
    push_cast
    rfl
  constructor
  · intro h
    have := h.bounds
    obtain ⟨i,_,he⟩ := h
    omega
  · rintro ⟨h₁,h₂,h₃⟩
    refine ⟨(((2 : ℤ)^n - 1 - Y) / 2).toNat, (mask_full _ _).mpr ?_, ?_⟩ <;> omega

/-- At a dyadic multiple the leading points occupy a single lattice of
    spacing twice the period. -/
theorem row_sparse {n t : ℕ} {Y : ℤ} (ht : 2^n ∣ t) (h : Row t Y) :
    ∃ j : ℕ, Y = (t : ℤ) - 2 * (2 : ℤ)^n * j := by
  obtain ⟨a,rfl⟩ := ht
  obtain ⟨Z,⟨j,_,rfl⟩,rfl⟩ := (row_mul n a Y).mp h
  refine ⟨j,?_⟩
  push_cast
  ring

/-- Near the positive tip only low bits of the time affect the seed. -/
theorem row_tangent {n t u : ℕ} {Y Z : ℤ} (h : t % 2^n = u % 2^n)
    (he : Y - (t : ℤ) = Z - (u : ℤ)) (hb : (t : ℤ) - Y < 2 * ((2^n : ℕ) : ℤ)) :
    Row t Y ↔ Row u Z := by
  constructor
  · rintro ⟨i,hi,hy⟩
    exact ⟨i, (mask_periodic (by omega) h).mp hi, by omega⟩
  · rintro ⟨i,hi,hz⟩
    exact ⟨i, (mask_periodic (by omega) h).mpr hi, by omega⟩

end KnightPascal


namespace KnightStrip
open KnightBits OMA.S_oeis_a322051 OMA.R_oeis_a322051_R1_H1_R1 KnightPascal

def L (c : ℕ) (p : Cell) : ℤ := if c = 1 then p.1 else p.1 + p.2
def Y (c : ℕ) (p : Cell) : ℤ := if c = 1 then p.2 else p.1 - p.2
def gap (c : ℕ) (p : Cell) : ℕ := ((1 + (c : ℤ) + L c p) / c).toNat
def lag (c : ℕ) : ℕ := if c = 1 then 4 else 3
def width (base : Bool) (i : ℕ) : ℕ :=
  if base then 7 else if i < 8 then 2 else if i < 16 then 5 else 7

abbrev Band := List ℕ
def get (b : Band) (d : ℕ) : ℕ := b[d]?.getD 0
def prior (b : Band) (d h : ℕ) : ℕ := if h ≤ d then get b (d-h) else 0
def slide (b : ℕ) (dy : ℤ) : ℕ := if 0 ≤ dy then b >>> dy.toNat else b <<< (-dy).toNat
def tally (c : ℕ) (b : Band) (d : ℕ) : List Cell → ℕ × ℕ
  | [] => (0,0)
  | a::l =>
    let v := slide (prior b d (gap c a)) (Y c a)
    let r := tally c b d l
    (v ||| r.1, (v ||| r.2) ^^^ (v &&& r.1))

def rule (c : ℕ) (old b : Band) (w d : ℕ) : ℕ :=
   prior old d (lag c) ||| (if d ≤ w then (tally c b d steps).2 else 0)

def run (c : ℕ) (base : Bool) (seed : ℕ) : ℕ → Band × Band
  | 0 => ([], [seed])
  | i+1 =>
    let u := run c base seed i
    (u.2, (List.range 8).map (rule c u.1 u.2 (width base i)))

def newborn (c : ℕ) (base : Bool) (seed i d : ℕ) : ℕ :=
  let u := run c base seed i
  (tally c u.2 d steps).2 ^^^ ((tally c u.2 d steps).2 &&& prior u.1 d (lag c))


def spread (mask : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => spread mask k ||| (if mask.testBit k then 1 <<< (64 + 16*k) else 0)

/-- The two fastest directions move by v = 1+c. Only cells of the
    appropriate parity are read from an occupancy band. -/
def Site (c t d : ℕ) (p : Cell) : Prop :=
  L c p = ((1+c : ℕ) : ℤ) * t - (c:ℤ) * d ∧ (p.1+p.2)%2 = (t:ℤ)%2

def Clear (c t : ℕ) : Prop :=
  ∀ ⦃p : Cell⦄, Born t p →
    L c p = ((1+c : ℕ) : ℤ)*t ∨ L c p < ((1+c : ℕ) : ℤ)*t - 7*(c:ℤ)

def Ready (c a : ℕ) (base : Bool) : Prop :=
  (base = true → a = 0) ∧
  (base = false → Clear c a ∧ Clear c (a+8) ∧ Clear c (a+16))

def Reach (c i d : ℕ) (p : Cell) (lo hi : ℤ) : Prop :=
  lo + ((i + c*d : ℕ) : ℤ) ≤ Y c p ∧ Y c p + ((i + c*d : ℕ) : ℤ) ≤ hi

def Seed (a seed : ℕ) (o lo hi : ℤ) : Prop :=
  o ≤ lo ∧ ∀ y : ℤ, lo ≤ y → y ≤ hi →
    ((seed.testBit (y-o).toNat = true) ↔ Row a y)

def Match (c a seed : ℕ) (base : Bool) (o lo hi : ℤ) (i : ℕ) : Prop :=
  ∀ ⦃d : ℕ⦄ ⦃p : Cell⦄, d ≤ width base i → Site c (a+i) d p → Reach c i d p lo hi →
    ((get (run c base seed i).2 d).testBit (Y c p-o).toNat = true ↔ p ∈ gen (a+i))

lemma speed {c t : ℕ} (hc : c = 1 ∨ c = 2) {p : Cell} (hp : p ∈ gen t) :
    L c p ≤ ((1+c : ℕ) : ℤ)*t := by
  rcases hc with rfl|rfl
  · have := extent hp
    unfold Box at this
    simp [L]
    omega
  · simpa [L] using sum_bound hp

lemma clear_site {c t d : ℕ} (hc : c = 1 ∨ c = 2) {p : Cell} (h : Clear c t)
    (hp : Site c t d p) (hd : 0 < d) (hw : d ≤ 7) : ¬ Born t p := by
  intro hb
  have := h hb
  unfold Site at hp
  rcases hc with rfl|rfl <;> omega

lemma lead {c t : ℕ} (hc : c = 1 ∨ c = 2) {p : Cell} (h : Site c t 0 p) :
    p ∈ gen t ↔ Row t (Y c p) := by
  rcases hc with rfl|rfl
  · apply vertical
    simpa [L] using h.1
  · apply diagonal
    simpa [L] using h.1

lemma no_old {c t d : ℕ} (hc : c = 1 ∨ c = 2) {p : Cell} (hp : Site c (t+1) d p)
    (hd : d < lag c) : p ∉ gen t := by
  intro h
  obtain ⟨u,hu,hb⟩ := exists_born h
  have he := born_parity hb
  have hs := speed hc hb.1
  unfold Site at hp
  rcases hc with rfl|rfl <;> simp [lag] at hd <;> omega

lemma born_at_start {c a d : ℕ} {base : Bool} (hc : c = 1 ∨ c = 2)
    (hr : Ready c a base) {p : Cell} (hp : Site c a d p) (hd : d ≤ width base 0)
    (h : p ∈ gen a) : Born a p := by
  cases a with
  | zero => exact ⟨h,by intros; omega⟩
  | succ a =>
    rw [born_front (by omega), front, Finset.mem_sdiff, Nat.add_sub_cancel]
    refine ⟨h,no_old hc hp ?_⟩
    have hb : base = false := by cases base; rfl; have := hr.1 rfl; omega
    rcases hc with rfl|rfl <;> simp [hb,width,lag] at hd ⊢ <;> omega

lemma get_nil (d : ℕ) : get [] d = 0 := by simp [get]

lemma initial_match {c a seed : ℕ} {base : Bool} {o lo hi : ℤ}
    (hc : c = 1 ∨ c = 2) (hr : Ready c a base) (hs : Seed a seed o lo hi) :
    Match c a seed base o lo hi 0 := by
  intro d p hd hp hw
  cases d with
  | zero =>
    simp only [run, get, List.getElem?_cons_zero, Option.getD_some, Nat.add_zero]
    simp only [Reach, mul_zero, add_zero, Nat.cast_zero] at hw
    exact (hs.2 _ hw.1 hw.2).trans (lead hc hp).symm
  | succ d =>
    simp only [run, get, List.getElem?_cons_succ, List.getElem?_nil, Option.getD_none,
      Nat.zero_testBit, Bool.false_eq_true, false_iff]
    intro h
    have hb := born_at_start hc hr hp hd h
    cases base with
    | true =>
      obtain rfl := hr.1 rfl
      rw [born_zero] at hb
      subst p
      unfold Site at hp
      rcases hc with rfl|rfl <;> simp [L] at hp <;> omega
    | false =>
      exact clear_site hc (hr.2 rfl).1 hp (by omega) (by simp [width] at hd; omega) hb

lemma width_bound (base : Bool) (i : ℕ) : width base i ≤ 7 := by
  unfold width
  split_ifs <;> omega

lemma width_mono (base : Bool) (i : ℕ) : width base i ≤ width base (i+1) := by
  unfold width
  split_ifs <;> omega

lemma lag_width (c : ℕ) (base : Bool) (i : ℕ) :
    width base (i+2) ≤ width base i + lag c := by
  unfold width lag
  split_ifs <;> omega

lemma prior_ok {c a seed i d : ℕ} {base : Bool} {o lo hi : ℤ} {p : Cell}
    (hc : c = 1 ∨ c = 2) (hr : Ready c a base) (hd : d ≤ width base (i+1))
    (hp : Site c (a+i+1) d p) (hw : Reach c (i+1) d p lo hi)
    (ih : ∀ j < i, Match c a seed base o lo hi j) :
    (prior (run c base seed i).1 d (lag c)).testBit (Y c p-o).toNat = true ↔
      p ∈ gen (a+i) := by
  by_cases hl : lag c ≤ d
  · cases i with
    | zero =>
      have hb : base = true := by
        cases base
        · rcases hc with rfl|rfl <;> simp [width, lag] at hd hl <;> omega
        · rfl
      obtain rfl := hr.1 hb
      simp only [run, prior, hl, if_true, get_nil, Nat.zero_testBit,
        Bool.false_eq_true, false_iff, Nat.add_zero]
      intro h
      rw [gen, Finset.mem_singleton] at h
      subst p
      unfold Site at hp
      omega
    | succ j =>
      have hpar : p ∈ gen (a+j+1) ↔ p ∈ gen (a+j) := by
        refine ⟨fun h => ?_, fun h => gen_mono _ h⟩
        by_contra bad
        have hb : Born (a+j+1) p :=
          (born_front (by omega)).mpr (Finset.mem_sdiff.mpr ⟨h,bad⟩)
        have := born_parity hb
        unfold Site at hp
        omega
      have hd' : d-lag c ≤ width base j := by
        change d ≤ width base (j+2) at hd
        have := lag_width c base j
        omega
      have hp' : Site c (a+j) (d-lag c) p := by
        unfold Site at hp ⊢
        rcases hc with rfl|rfl <;> simp [lag] at hl ⊢ <;> omega
      have hw' : Reach c j (d-lag c) p lo hi := by
        unfold Reach at hw ⊢
        rcases hc with rfl|rfl <;> omega
      rw [prior, if_pos hl, run]
      exact (ih j (by omega) hd' hp' hw').trans hpar.symm
  · rw [prior, if_neg hl, Nat.zero_testBit, Bool.false_eq_true, false_iff]
    exact no_old hc hp (by omega)

lemma movement {c : ℕ} (hc : c = 1 ∨ c = 2) {m : Cell} (hm : m ∈ steps) :
    ((1+c : ℕ) : ℤ) + L c m = (c : ℤ)*gap c m ∧
    -1 - (c : ℤ)*gap c m ≤ Y c m ∧ Y c m ≤ 1 + (c : ℤ)*gap c m ∧
    (m.1 + m.2) % 2 = 1 := by
  simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hc with rfl|rfl <;>
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

lemma L_add (c : ℕ) (p m : Cell) : L c (p+m) = L c p + L c m := by
  simp only [L, Prod.fst_add, Prod.snd_add]
  split <;> ring

lemma Y_add (c : ℕ) (p m : Cell) : Y c (p+m) = Y c p + Y c m := by
  simp only [Y, Prod.fst_add, Prod.snd_add]
  split <;> ring

lemma slide_bit (b : ℕ) (dy x : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ x+dy) :
    (slide b dy).testBit x.toNat = b.testBit (x+dy).toNat := by
  unfold slide
  split
  · rw [Nat.testBit_shiftRight]
    congr 1
    omega
  · rw [Nat.testBit_shiftLeft, decide_eq_true (by omega : (-dy).toNat ≤ x.toNat),
      Bool.true_and]
    congr 1
    omega

lemma step_slot {c a seed i d : ℕ} {base : Bool} {o lo hi : ℤ} {p m : Cell}
    (hc : c = 1 ∨ c = 2) (ho : o ≤ lo) (hd : d ≤ width base i)
    (hp : Site c (a+i+1) d p) (hw : Reach c (i+1) d p lo hi)
    (ih : Match c a seed base o lo hi i) (hm : m ∈ steps) :
    (slide (prior (run c base seed i).2 d (gap c m)) (Y c m)).testBit (Y c p-o).toNat = true ↔
      p + m ∈ gen (a+i) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := movement hc hm
  by_cases h : gap c m ≤ d
  · have hp' : Site c (a+i) (d-gap c m) (p+m) := by
      unfold Site at hp ⊢
      rw [L_add, Prod.fst_add, Prod.snd_add]
      rcases hc with rfl|rfl <;> omega
    have hw' : Reach c i (d-gap c m) (p+m) lo hi := by
      unfold Reach at hw ⊢
      rw [Y_add]
      rcases hc with rfl|rfl <;> omega
    have h0 : 0 ≤ Y c p - o := by unfold Reach at hw; omega
    have h1 : 0 ≤ Y c p - o + Y c m := by
      unfold Reach at hw'
      rw [Y_add] at hw'
      omega
    rw [prior, if_pos h, slide_bit _ _ _ h0 h1,
      show Y c p - o + Y c m = Y c (p+m)-o by rw [Y_add]; ring]
    exact ih (by omega) hp' hw'
  · rw [prior, if_neg h, show slide 0 (Y c m) = 0 by unfold slide; split <;> simp,
      Nat.zero_testBit, Bool.false_eq_true, false_iff]
    intro hx
    have hs := speed hc hx
    rw [L_add] at hs
    unfold Site at hp
    rcases hc with rfl|rfl <;> omega

lemma tally_ok (c : ℕ) (b : Band) (d i : ℕ) (ls : List Cell) :
    let k := (ls.filter fun m => (slide (prior b d (gap c m)) (Y c m)).testBit i).length
    ((tally c b d ls).1.testBit i = true ↔ 0 < k) ∧
    ((tally c b d ls).2.testBit i = true ↔ k = 1) := by
  induction ls with
  | nil => simp [tally]
  | cons m l ih =>
    simp only [tally, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, List.filter_cons]
    dsimp only at ih
    cases ha : (slide (prior b d (gap c m)) (Y c m)).testBit i
    · simpa using ih
    · simpa using not_congr ih.1

lemma hits_ok {c a seed i d : ℕ} {base : Bool} {o lo hi : ℤ} {p : Cell}
    (hc : c = 1 ∨ c = 2) (ho : o ≤ lo) (hd : d ≤ width base i)
    (hp : Site c (a+i+1) d p) (hw : Reach c (i+1) d p lo hi)
    (ih : Match c a seed base o lo hi i) :
    (tally c (run c base seed i).2 d steps).2.testBit (Y c p-o).toNat = true ↔
      ((nbrs p).filter (fun q => q ∈ gen (a+i))).card = 1 := by
  have hn : (steps.map (p + ·)).Nodup :=
    List.Nodup.map (add_right_injective p) (show steps.Nodup by decide)
  have he : ((steps.map (p + ·)).filter fun q => decide (q ∈ gen (a+i))).toFinset =
      (nbrs p).filter (fun q => q ∈ gen (a+i)) := by
    rw [List.toFinset_filter, adj]
    simp
  rw [← he, List.toFinset_card_of_nodup (hn.filter _), List.filter_map, List.length_map,
    (tally_ok _ _ _ _ _).2]
  apply Iff.of_eq
  congr 2
  apply List.filter_congr
  intro m hm
  apply Bool.eq_iff_iff.mpr
  simpa using step_slot hc ho hd hp hw ih hm

lemma access_rule (c seed i d : ℕ) (base : Bool) (hd : d < 8) :
    get (run c base seed (i+1)).2 d =
      rule c (run c base seed i).1 (run c base seed i).2 (width base i) d := by
  simp [get,run,hd]


lemma opening {c a i d : ℕ} {base : Bool} (hr : Ready c a base)
    (hd : d ≤ width base (i+1)) (hx : ¬ d ≤ width base i) :
    Clear c (a+i+1) ∧ 0 < d := by
  cases base
  · obtain ⟨_,h₈,h₁₆⟩ := hr.2 rfl
    simp only [width, Bool.false_eq_true, if_false] at hd hx
    have hi : (i = 7 ∨ i = 15) ∧ 0 < d := by split_ifs at hd hx <;> omega
    rcases hi with ⟨rfl|rfl,hpos⟩
    · exact ⟨h₈,hpos⟩
    · exact ⟨h₁₆,hpos⟩
  · exact (hx hd).elim

/-- Every readable band is the restriction of the actual occupied board.
    A newly admitted depth keeps the old occupants carried from lag two. -/
theorem match_all {c a seed : ℕ} {base : Bool} {o lo hi : ℤ}
    (hc : c = 1 ∨ c = 2) (hr : Ready c a base) (hs : Seed a seed o lo hi) (k : ℕ) :
    Match c a seed base o lo hi k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => exact initial_match hc hr hs
    | succ i =>
      intro d p hd hp hw
      have h7 := hd.trans (width_bound _ _)
      have h0 := prior_ok hc hr hd hp hw
        (fun j hj => ih j (by omega))
      rw [access_rule _ _ _ _ _ (by omega), rule]
      by_cases hx : d ≤ width base i
      · rw [if_pos hx, Nat.testBit_or, Bool.or_eq_true, h0,
          hits_ok hc hs.1 hx hp hw (ih i (by omega))]
        exact (birth_iff _ _).symm
      · rw [if_neg hx, Nat.or_zero, h0]
        refine ⟨fun h => gen_mono _ h, fun h => ?_⟩
        by_contra hn
        obtain ⟨hr',hpos⟩ := opening hr hd hx
        exact clear_site hc hr' hp hpos h7
          ((born_front (by omega)).mpr (Finset.mem_sdiff.mpr ⟨h,hn⟩))

lemma erase_bit (x y : Bool) : (x ^^ (x && y)) = true ↔ x = true ∧ y ≠ true := by
  cases x <;> cases y <;> decide

/-- Pointwise correctness of the birth mask, with the exact local radius. -/
theorem newborn_ok {c a seed i d : ℕ} {base : Bool} {o lo hi : ℤ} {p : Cell}
    (hc : c = 1 ∨ c = 2) (hr : Ready c a base) (hs : Seed a seed o lo hi)
    (hd : d ≤ width base i) (hp : Site c (a+i+1) d p) (hw : Reach c (i+1) d p lo hi) :
    (newborn c base seed i d).testBit (Y c p-o).toNat = true ↔ Born (a+i+1) p := by
  have h0 := prior_ok hc hr (hd.trans (width_mono _ _)) hp hw
    (fun j _ => match_all hc hr hs j)
  have h1 := hits_ok hc hs.1 hd hp hw (match_all hc hr hs i)
  simp only [newborn, Nat.testBit_xor, Nat.testBit_and, erase_bit, h1, ne_eq, h0,
    born_front (by omega : 0 < a + i + 1), front, Finset.mem_sdiff, Nat.add_sub_cancel]
  rw [birth_iff]
  exact ⟨fun h => ⟨Or.inr h.1,h.2⟩,fun h => ⟨h.1.resolve_left h.2,h.2⟩⟩


lemma ready_zero (c : ℕ) : Ready c 0 true := by simp [Ready]

def pack (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k+1 => pack f k ||| (if f k then 1 <<< k else 0)

lemma single_ite (b : Bool) (k i : ℕ) :
    (if b then (1 : ℕ) <<< k else 0).testBit i = true ↔ b = true ∧ i = k := by
  cases b
  · simp
  · simp only [if_true, true_and]
    exact (KnightBits.single k i).trans eq_comm

lemma pack_ok (f : ℕ → Bool) (k i : ℕ) :
    (pack f k).testBit i = true ↔ i < k ∧ f i = true := by
  induction k with
  | zero => simp [pack]
  | succ k ih =>
    rw [pack, Nat.testBit_or, Bool.or_eq_true, ih]
    rw [single_ite]
    by_cases h : i = k
    · subst i
      simp
    · simp only [h, and_false, or_false, show i < k+1 ↔ i < k by omega]

lemma pack_lt (f : ℕ → Bool) (k : ℕ) : pack f k < 2^k := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  by_contra h
  have hi' := (pack_ok f k i).mp (by simpa using h)
  omega

lemma spread_ok (m k i : ℕ) :
    (spread m k).testBit i = true ↔
      ∃ j : ℕ, j < k ∧ m.testBit j = true ∧ i = 64 + 16*j := by
  induction k with
  | zero => simp [spread]
  | succ k ih =>
    rw [spread, Nat.testBit_or, Bool.or_eq_true, ih]
    rw [single_ite]
    constructor
    · rintro (⟨j,hj,h⟩ | h)
      · exact ⟨j,by omega,h⟩
      · exact ⟨k,by omega,h⟩
    · rintro ⟨j,hj,h⟩
      rcases Nat.lt_or_eq_of_le (by omega : j ≤ k) with h'|rfl
      · exact Or.inl ⟨j,h',h⟩
      · exact Or.inr h

/-- Every interval of diameter at most 79 in a leading row at a multiple of
    eight is represented by five bits. -/
lemma sparse_window {a : ℕ} (ha : 8 ∣ a) {lo hi : ℤ} (h : hi-lo ≤ 79) :
    ∃ (m : Fin 32) (o : ℤ), Seed a (spread m 5) o lo hi := by
  classical
  let z := lo + ((a : ℤ)-lo)%16
  let f (j : ℕ) := decide (Row a (z+16*j))
  refine ⟨⟨pack f 5,pack_lt _ _⟩, z-64, by unfold z; omega, ?_⟩
  intro y hy hy'
  simp only [spread_ok, pack_ok, f, decide_eq_true_eq]
  constructor
  · rintro ⟨j,hj,⟨_,hr⟩,he⟩
    have hyz : y = z + 16*j := by omega
    rwa [hyz]
  · intro hr
    obtain ⟨i,hi⟩ := row_sparse (n := 3) ha hr
    norm_num at hi
    refine ⟨((y-z) / 16).toNat, ?_, ⟨?_,?_⟩, ?_⟩
    · unfold z
      omega
    · unfold z
      omega
    · have he : z + 16 * (((y-z)/16).toNat : ℤ) = y := by unfold z; omega
      rwa [he]
    · unfold z
      omega

/- The finite checks read a whole output line at once. The initial two
   times have one origin. The later check covers every five-bit word. -/
set_option maxHeartbeats 8000000 in
theorem check_vertical : ∀ m : Fin 32, ∀ k : Fin 7,
    newborn 1 false (spread m 5) 23 (k.val+1) = 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem check_diagonal : ∀ m : Fin 32, ∀ k : Fin 7,
    newborn 2 false (spread m 5) 23 (k.val+1) = 0 := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem check_zero : ∀ k : Fin 7,
    newborn 1 true (1 <<< 128) 7 (k.val+1) = 0 ∧
    newborn 2 true (1 <<< 128) 7 (k.val+1) = 0 ∧
    newborn 1 true (1 <<< 128) 15 (k.val+1) = 0 ∧
    newborn 2 true (1 <<< 128) 15 (k.val+1) = 0 := by decide +kernel


lemma clear_of_sites {c t : ℕ} (hc : c = 1 ∨ c = 2)
    (h : ∀ ⦃p : Cell⦄ (d : ℕ), 0 < d → d ≤ 7 → Site c t d p → ¬ Born t p) :
    Clear c t := by
  intro p hp
  have hs := speed hc hp.1
  have he := born_parity hp
  by_contra bad
  rcases hc with rfl|rfl
  · apply h (p := p) (2 * (t : ℤ) - L 1 p).toNat _ _ _ hp <;> first | omega | unfold Site; omega
  · apply h (p := p) ((3 * (t : ℤ) - L 2 p)/2).toNat _ _ _ hp <;>
      simp only [Site, L, show (2 : ℕ) ≠ 1 by decide, if_false] at hs bad ⊢ <;> omega

lemma origin_seed (hi : ℤ) : Seed 0 (1 <<< 128) (-128) (-128) hi := by
  refine ⟨le_rfl,?_⟩
  intro y hy hy'
  rw [single, row_zero]
  omega

lemma clear_base {c i : ℕ} (hc : c = 1 ∨ c = 2) (hi : i = 7 ∨ i = 15) :
    Clear c (i+1) := by
  apply clear_of_sites hc
  intro p d hd hd' hp hb
  have hw : Reach c (i+1) d p (-128) 128 := by
    have he := extent hb.1
    unfold Box at he
    unfold Reach
    rcases hc with rfl|rfl <;> simp [Y] <;> omega
  have ht : Site c (0+i+1) d p := by simpa using hp
  have hbit := (newborn_ok hc (ready_zero c) (origin_seed 128) hd' ht hw).mpr
    (by simpa using hb)
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, d = k + 1 := ⟨d-1, by omega⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := check_zero ⟨k,by omega⟩
  rcases hc with rfl|rfl <;> rcases hi with rfl|rfl <;>
    simp only [h₁,h₂,h₃,h₄,Nat.zero_testBit,Bool.false_eq_true] at hbit

lemma clear_step {c a : ℕ} (hc : c = 1 ∨ c = 2) (ha : 8 ∣ a)
    (hr : Ready c a false) : Clear c (a+24) := by
  apply clear_of_sites hc
  intro p d hd hd' hp hb
  obtain ⟨m,o,hs⟩ := sparse_window ha
    (lo := Y c p - 38) (hi := Y c p + 38) (by omega)
  have hw : Reach c (23+1) d p (Y c p - 38) (Y c p + 38) := by
    unfold Reach
    rcases hc with rfl|rfl <;> omega
  have hbit := (newborn_ok (i := 23) hc hr hs hd' hp hw).mpr hb
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, d = k + 1 := ⟨d-1,by omega⟩
  have h0 : newborn c false (spread m 5) 23 (k+1) = 0 := by
    rcases hc with rfl|rfl
    · exact check_vertical m ⟨k,by omega⟩
    · exact check_diagonal m ⟨k,by omega⟩
  rw [h0, Nat.zero_testBit] at hbit
  contradiction

/-- All positive depths through seven are empty of births at every
    multiple of eight. There is no assumption of a full-board reset. -/
theorem clear {c t : ℕ} (hc : c = 1 ∨ c = 2) (ht : 8 ∣ t) : Clear c t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases h : t = 0
    · subst t
      intro p hp
      rw [born_zero] at hp
      subst p
      left
      simp [L]
    by_cases h8 : t = 8
    · subst t
      exact clear_base (i := 7) hc (Or.inl rfl)
    by_cases h16 : t = 16
    · subst t
      exact clear_base (i := 15) hc (Or.inr rfl)
    obtain ⟨a,rfl⟩ : ∃ a, t = a+24 := ⟨t-24,by omega⟩
    apply clear_step hc (by omega)
    refine ⟨by simp, fun _ => ?_⟩
    exact ⟨ih a (by omega) (by omega), ih (a+8) (by omega) (by omega),
      ih (a+16) (by omega) (by omega)⟩

theorem reset {c t : ℕ} (hc : c = 1 ∨ c = 2) (ht : 8 ∣ t) {p : Cell} (hp : Born t p) :
    L c p = ((1+c : ℕ) : ℤ)*t ∨ L c p < ((1+c : ℕ) : ℤ)*t - 7*(c:ℤ) :=
  clear hc ht hp

theorem ready {c a : ℕ} (hc : c = 1 ∨ c = 2) (ha : 8 ∣ a) : Ready c a false :=
  ⟨by simp, fun _ => ⟨clear hc ha,clear hc (by omega),clear hc (by omega)⟩⟩

end KnightStrip

open KnightBits

/-- The diagonal reset holds on the full half-open strip, including its
inner edge. The leading diagonal itself is deliberately excluded. -/
theorem OMA.solution : OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn x y hlo hhi hit
  have h8 : 8 ∣ (2 : ℕ)^n := Nat.pow_dvd_pow 2 (by omega : 3 ≤ n)
  have born : Born (2^n) (x, y) := (born_front (by positivity)).mpr hit
  have reset := KnightStrip.reset (Or.inr rfl) h8 born
  norm_num [KnightStrip.L] at reset
  omega
