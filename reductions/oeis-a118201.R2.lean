import OMAStatements.S_oeis_a118201
import Mathlib.Data.Nat.Dist
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Surjectivity from accumulated travel at doubling times

Source: https://oeis.org/A118201
Credit: @micmor624

At a doubling time i, put q = a i - i and L = total length of the
first i jumps. If a positive k below a i is still missing, the length
a i - k has already been spent. The other i-1 lengths cost at least
i(i-1)/2. Thus q ≤ k + L - i(i+1)/2. Every set of r missing labels
forces r distinct expenses and a triangular lower bound on the rest.

We sample strict positive records of q among doubling times.
Their distinct heights force at least quadratic growth of their sum.
A fixed fractional saving in aggregate travel excess then suffices.
Both trajectory estimates are open.
-/

namespace OMA.R_oeis_a118201_R2

open Finset OMA.S_oeis_a118201

/-- No upper bound on the departure excess at doubling times. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsA118201 a → ∀ B : ℕ,
    ∃ n : ℕ, 2 * a n ≤ a (n+1) ∧ B < a n - n

/-- Along arbitrarily long prefixes, the sum of the travel excesses
at record times is at most C/(C+1) of the sum of the record heights.
The factor two clears the triangular-number denominator. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsA118201 a →
    let q := fun n : ℕ => a n - n
    let L := fun n : ℕ => ∑ j ∈ range n, Nat.dist (a (j+1)) (a j)
    ∃ C : ℕ, ∀ B : ℕ, ∃ N : ℕ, B ≤ N ∧ ∃ R : Finset ℕ,
      (∀ n, n ∈ R ↔ n < N ∧ 2 * a n ≤ a (n+1) ∧ 0 < q n ∧
        ∀ i < n, 2 * a i ≤ a (i+1) → q i < q n) ∧
      (C+1) * (∑ n ∈ R, (2 * L n - n*(n+1))) ≤ 2 * C * ∑ n ∈ R, q n

lemma triangular (s : Finset ℕ) (pos : ∀ i ∈ s, 0 < i) :
    s.card * (s.card+1) ≤ 2 * ∑ i ∈ s, i := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hn : s.Nonempty
    · obtain ⟨m, hm, hmax⟩ := s.exists_max_image id hn
      have sub : s ⊆ (range (m+1)).erase 0 := by
        intro i hi
        exact mem_erase.mpr ⟨(pos i hi).ne', mem_range.mpr (Nat.lt_succ_of_le (hmax i hi))⟩
      have bound := card_le_card sub
      rw [card_erase_of_mem (mem_range.mpr (Nat.zero_lt_succ m)), card_range,
        Nat.succ_sub_one] at bound
      have prev := ih (s.erase m) (erase_ssubset hm)
        (fun i hi => pos i (mem_erase.mp hi).2)
      have he : s.card = (s.erase m).card + 1 := by
        have := card_pos.mpr hn
        rw [card_erase_of_mem hm]
        omega
      rw [he] at bound
      rw [he, ← sum_erase_add s (fun i => i) hm]
      nlinarith only [prev,bound]
    · simp [not_nonempty_iff_eq_empty.mp hn]

variable {a : ℕ → ℕ}

lemma jump (ha : IsA118201 a) (i : ℕ) :
    let d := Nat.dist (a (i+1)) (a i)
    0 < d ∧ ¬ UsedDiff a i d ∧ ∀ e, Admissible a i e → d ≤ e := by
  obtain ⟨d,hd,hmove⟩ := ha.2 i
  have good : Admissible a i d := hd.1
  have step : Nat.dist (a (i+1)) (a i) = d := by
    unfold Nat.dist
    rcases hmove with ⟨⟨lt,_⟩,eq⟩|⟨_,eq⟩ <;> omega
  dsimp only
  rw [step]
  exact ⟨good.1,good.2.1,fun _ he => hd.2 he⟩

lemma jump_inj (ha : IsA118201 a) :
    Function.Injective (fun i => Nat.dist (a (i+1)) (a i)) := by
  intro i j eq
  rcases lt_trichotomy i j with h|h|h
  · exact ((jump ha j).2.1 ⟨i,h,eq.symm⟩).elim
  · exact h
  · exact ((jump ha i).2.1 ⟨j,h,eq⟩).elim

/-- A blocked descent has already consumed its length. This includes
the boundary case of equality by the downward tie rule. -/
lemma spent (ha : IsA118201 a) {i k : ℕ} (hk : 0 < k) (lt : k < a i)
    (fresh : Fresh a (i+1) k) (reach : a i ≤ k + Nat.dist (a (i+1)) (a i)) :
    UsedDiff a i (a i - k) := by
  by_contra hu
  have down : DownOK a i (a i - k) := by
    refine ⟨by omega, ?_⟩
    rw [Nat.sub_sub_self lt.le]
    exact fun j hj => fresh j (by omega)
  have bound := (jump ha i).2.2 (a i-k) ⟨by omega,hu,Or.inl down⟩
  have eq : Nat.dist (a (i+1)) (a i) = a i-k := by omega
  obtain ⟨d,_,move⟩ := ha.2 i
  unfold Nat.dist at eq
  rcases move with ⟨⟨h,_⟩,e⟩ | ⟨h,e⟩
  · exact fresh (i+1) le_rfl (by omega)
  · apply h
    rw [show d = a i-k by omega]
    exact down

/-- Every positive label between the downward endpoint and the prior
record barrier has already occurred by the end of this step. -/
lemma interval (ha : IsA118201 a) {i k M : ℕ} (hk : 0 < k)
    (old : ∀ j < i, Nat.dist (a (j+1)) (a j) ≤ M)
    (lo : a i ≤ k + Nat.dist (a (i+1)) (a i)) (hi : k + M < a i) :
    ∃ j ≤ i+1, a j = k := by
  by_contra h
  obtain ⟨j,hj,ej⟩ := spent ha hk (by omega)
    (fun j h' e => h ⟨j,h',e⟩) lo
  have := old j hj
  omega

/-- The total travel accounts jointly for an arbitrary finite set of
skipped labels. The first term is the minimum cost of the jumps whose
lengths are outside the reflected set. -/
theorem missing_cost (ha : IsA118201 a) (n : ℕ) (K : Finset ℕ)
    (hk : ∀ k ∈ K, 0 < k ∧ k < a n ∧ Fresh a (n+1) k ∧
      a n ≤ k + Nat.dist (a (n+1)) (a n)) :
    (n-K.card)*(n-K.card+1) + 2 * (∑ k ∈ K, (a n-k)) ≤
      2 * ∑ j ∈ range n, Nat.dist (a (j+1)) (a j) := by
  let d := fun i => Nat.dist (a (i+1)) (a i)
  let S := (range n).image d
  let T := K.image (fun k => a n-k)
  have dj : Set.InjOn d (↑(range n) : Set ℕ) := (jump_inj ha).injOn
  have tj : Set.InjOn (fun k => a n-k) (↑K : Set ℕ) := by
    intro i hi j hj he
    have li := (hk i hi).2.1
    have lj := (hk j hj).2.1
    dsimp only at he
    omega
  have sub : T ⊆ S := by
    intro e he
    obtain ⟨k,hk',rfl⟩ := mem_image.mp he
    obtain ⟨p,l,f,b⟩ := hk k hk'
    obtain ⟨j,hj,eq⟩ := spent ha p l f b
    exact mem_image.mpr ⟨j,mem_range.mpr hj,eq.symm⟩
  have tri := triangular (S \ T) (by
    intro u hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_sdiff.mp hu).1
    exact (jump ha j).1)
  have cc : (S \ T).card = n-K.card := by
    have eq := card_sdiff_add_card_eq_card sub
    rw [show T.card = K.card from card_image_of_injOn tj,
        show S.card = n from (card_image_of_injOn dj).trans (card_range _)] at eq
    omega
  have sums := sum_sdiff (f := fun j : ℕ => j) sub
  rw [show (∑ j ∈ S, j) = ∑ j ∈ range n, d j from sum_image dj,
      show (∑ j ∈ T, j) = ∑ k ∈ K, (a n-k) from sum_image tj] at sums
  rw [cc] at tri
  change _ ≤ 2 * ∑ j ∈ range n, d j
  omega

/-- A single omission controls every doubling step. -/
lemma charge (ha : IsA118201 a) {n k : ℕ} (hk : 0 < k) (h : Fresh a (n+1) k)
    (dbl : 2 * a n ≤ a (n+1)) :
    2 * (a n - n) ≤ 2 * k +
      (2 * (∑ j ∈ range n, Nat.dist (a (j+1)) (a j)) - n*(n+1)) := by
  by_cases lt : k < a n
  · have e := missing_cost ha n {k} (by
      intro j hj
      rw [mem_singleton.mp hj]
      exact ⟨hk,lt,h,by unfold Nat.dist; omega⟩)
    rw [card_singleton, sum_singleton] at e
    have alg : n*(n+1) = (n-1)*(n-1+1) + 2*n := by
      cases n with
      | zero => rfl
      | succ m => simp only [Nat.succ_sub_one]; ring
    omega
  · omega

/-- The aggregate estimates give a uniform bound on each record
height if a label k is missing. -/
lemma aggregate {Q E t k C : ℕ} (tri : t*(t+1) ≤ 2*Q)
    (bill : 2*Q ≤ t*(2*k) + E) (save : (C+1)*E ≤ 2*C*Q) :
    Q ≤ 2*((C+1)*k)^2 := by
  have pay := Nat.mul_le_mul_left (C+1) bill
  have hQ : Q ≤ t*((C+1)*k) := by nlinarith only [pay,save]
  by_cases ht : t = 0
  · rw [ht,zero_mul] at hQ
    omega
  have ht' : t+1 ≤ 2*((C+1)*k) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero ht)
    nlinarith only [hQ,tri]
  have h := Nat.mul_le_mul_right ((C+1)*k) (le_trans (Nat.le_add_right t 1) ht')
  nlinarith only [hQ,h]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a118201.main := by
  classical
  intro grow save a ha k
  by_contra miss
  have hk : 0 < k := by
    by_contra! he
    exact miss ⟨0,ha.1.trans (by omega)⟩
  let q := fun n => a n - n
  let E := fun n => 2 * (∑ j ∈ range n, Nat.dist (a (j+1)) (a j)) - n*(n+1)
  obtain ⟨C,hC⟩ := save a ha
  let B := 2*((C+1)*k)^2
  have hit : ∃ n, 2 * a n ≤ a (n+1) ∧ B < q n := grow a ha B
  let m := Nat.find hit
  have hm : 2 * a m ≤ a (m+1) ∧ B < q m := Nat.find_spec hit
  obtain ⟨N,hn,R,hr,hcost⟩ := hC (m+1)
  have mR : m ∈ R := by
    refine (hr m).mpr ⟨hn, hm.1, lt_of_le_of_lt (Nat.zero_le _) hm.2, ?_⟩
    intro i hi hd
    exact lt_of_le_of_lt (le_of_not_gt (fun hb => Nat.find_min hit hi ⟨hd,hb⟩)) hm.2
  have inj : Set.InjOn q (↑R : Set ℕ) := by
    intro i hi j hj eq
    obtain ⟨_,di,_,ri⟩ := (hr i).mp hi
    obtain ⟨_,dj,_,rj⟩ := (hr j).mp hj
    rcases lt_trichotomy i j with h|h|h
    · exact ((rj i h di).ne eq).elim
    · exact h
    · exact ((ri j h dj).ne eq.symm).elim
  have tri := triangular (R.image q) (by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact ((hr i).mp hi).2.2.1)
  rw [card_image_of_injOn inj, sum_image inj] at tri
  have bill : 2 * (∑ i ∈ R, q i) ≤ R.card * (2*k) + ∑ i ∈ R, E i := by
    have agg := sum_le_sum (s := R) (f := fun i => 2*q i) (g := fun i => 2*k + E i)
      (fun i hi => charge ha hk (fun j _ eq => miss ⟨j,eq⟩) ((hr i).mp hi).2.1)
    rw [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, ← mul_sum] at agg
    exact agg
  have tot : (∑ i ∈ R, q i) ≤ B := aggregate (C := C) tri bill hcost
  have lower := single_le_sum (f := q) (fun _ _ => Nat.zero_le _) mR
  exact hm.2.not_ge (lower.trans tot)

end OMA.R_oeis_a118201_R2
