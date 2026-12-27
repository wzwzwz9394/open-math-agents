import OMAStatements.S_oeis_a229423
import Mathlib

/-!
# oeis-a229423: counting the n X 3 arrays

Compare consecutive lines lexicographically, keeping two flags for the comparisons
that are still tied. Each additional line acts linearly on the continuation counts.
The kernel checks the initial finite differences, and linearity propagates the recurrence.
The initial values then determine the polynomial by strong induction.

Source: OEIS A229423, https://oeis.org/A229423.
-/
namespace OMA.P_oeis_a229423

open OMA.S_oeis_a229423

abbrev R := Fin 3 → Fin 3

lemma lexle3 (r s : R) : toLex r ≤ toLex s ↔
    r 0 < s 0 ∨ (r 0 = s 0 ∧ (r 1 < s 1 ∨ (r 1 = s 1 ∧ r 2 ≤ s 2))) := by
  rw [le_iff_lt_or_eq]
  change (∃ i, (∀ j, j < i → r j = s j) ∧ r i < s i) ∨ r = s ↔ _
  rw [funext_iff]
  simp only [Fin.exists_fin_succ, Fin.forall_fin_succ, IsEmpty.exists_iff,
    IsEmpty.forall_iff]
  simp +decide only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.isValue,
    false_imp_iff, true_imp_iff, and_true, true_and, or_false]
  rw [le_iff_lt_or_eq (a := r 2)]
  tauto

def rowOK (r : R) : Prop := ∀ j : Fin 2, ((r j.succ : ℤ) - r j.castSucc) % 3 ≠ 1

def adj (r s : R) : Prop := (∀ j, ((s j : ℤ) - r j) % 3 ≠ 2) ∧ toLex r ≤ toLex s

/-- A decidable form of `adj`. -/
def adjE (r s : R) : Prop := (∀ j, ((s j : ℤ) - r j) % 3 ≠ 2) ∧
  (r 0 < s 0 ∨ (r 0 = s 0 ∧ (r 1 < s 1 ∨ (r 1 = s 1 ∧ r 2 ≤ s 2))))

lemma adj_iff (r s : R) : adj r s ↔ adjE r s := by unfold adj adjE; rw [lexle3]

instance : DecidablePred rowOK := fun r => by unfold rowOK; infer_instance
instance (r s : R) : Decidable (adjE r s) := by unfold adjE; infer_instance

open Classical

def Pall (l : List R) : Prop := (∀ r ∈ l, rowOK r) ∧ l.IsChain adj

def C0 (l : List R) : Prop := l.map (fun r => r 1) ≤ l.map (fun r => r 0)
def C1 (l : List R) : Prop := l.map (fun r => r 2) ≤ l.map (fun r => r 1)

lemma isSol_iff (l : List R) : IsSolution l ↔ Pall l ∧ C0 l ∧ C1 l := by
  unfold IsSolution Pall rowOK adj C0 C1
  simp only [Fin.forall_fin_two, Fin.succ_zero_eq_one, Fin.castSucc_zero, Fin.succ_one_eq_two,
    Fin.castSucc_one]
  tauto

lemma pall_cons_nil (r : R) : Pall [r] ↔ rowOK r := by
  simp [Pall]

lemma pall_cons_cons (r s : R) (m : List R) :
    Pall (r :: s :: m) ↔ rowOK r ∧ adj r s ∧ Pall (s :: m) := by
  unfold Pall
  rw [List.isChain_cons]
  simp only [List.mem_cons, forall_eq_or_imp, List.head?_cons, Option.mem_def,
    Option.some.injEq, forall_eq']
  tauto

lemma lcons (a b : Fin 3) (l m : List (Fin 3)) : a :: l ≤ b :: m ↔ a < b ∨ (a = b ∧ l ≤ m) := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq]
  change (List.Lex (· < ·) _ _ ∨ _) ↔ (_ ∨ _ ∧ (List.Lex (· < ·) _ _ ∨ _))
  rw [List.cons_lex_cons_iff, List.cons.injEq]
  tauto

lemma c0_cons (r : R) (l : List R) : C0 (r :: l) ↔ r 1 < r 0 ∨ (r 1 = r 0 ∧ C0 l) := by
  unfold C0; simp only [List.map_cons]; exact lcons _ _ _ _

lemma c1_cons (r : R) (l : List R) : C1 (r :: l) ↔ r 2 < r 1 ∨ (r 2 = r 1 ∧ C1 l) := by
  unfold C1; simp only [List.map_cons]; exact lcons _ _ _ _

lemma c_nil0 : C0 [] := by unfold C0; simp
lemma c_nil1 : C1 [] := by unfold C1; simp

def LL : ℕ → Finset (List R)
  | 0 => {[]}
  | n + 1 => ((Finset.univ : Finset R) ×ˢ LL n).image (fun p => p.1 :: p.2)

lemma mem_LL (n : ℕ) (l : List R) : l ∈ LL n ↔ l.length = n := by
  induction n generalizing l with
  | zero => simp [LL]
  | succ n ih =>
    cases l with
    | nil => simp [LL]
    | cons x m => simp [LL, ih]

lemma card_cons (n : ℕ) (Q : List R → Prop) [DecidablePred Q] :
    ((LL (n + 1)).filter Q).card = ∑ s : R, ((LL n).filter (fun m => Q (s :: m))).card := by
  rw [LL, Finset.filter_image, Finset.card_image_of_injective _ (by
    intro p q h; simp only [List.cons.injEq] at h; exact Prod.ext h.1 h.2)]
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.card_filter]

/-- The required column comparisons. -/
def Q (b0 b1 : Bool) (l : List R) : Prop := Pall l ∧ (b0 = true → C0 l) ∧ (b1 = true → C1 l)

/-- Condition on the top row. -/
def okT (b0 b1 : Bool) (r : R) : Prop :=
  rowOK r ∧ (b0 = true → r 1 ≤ r 0) ∧ (b1 = true → r 2 ≤ r 1)

instance (b0 b1 : Bool) (r : R) : Decidable (okT b0 b1 r) := by unfold okT; infer_instance

noncomputable def f (b0 b1 : Bool) (n : ℕ) (r : R) : ℕ := ((LL n).filter (fun l => Q b0 b1 (r :: l))).card

lemma a_succ (n : ℕ) : a (n + 1) = ∑ r : R, f true true n r := by
  have e : {l : List R // l.length = n + 1 ∧ IsSolution l} ≃
      {l // l ∈ (LL (n + 1)).filter (Q true true)} :=
    Equiv.subtypeEquivRight (fun l => by simp [mem_LL, Q, isSol_iff])
  rw [a, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, card_cons]
  rfl

lemma q_single (b0 b1 : Bool) (r : R) : Q b0 b1 [r] ↔ okT b0 b1 r := by
  unfold Q okT
  rw [pall_cons_nil,c0_cons,c1_cons]
  simp only [c_nil0,c_nil1,and_true]
  grind

lemma aux (b : Bool) (x y : Fin 3) (C : Prop) :
    (b = true → (x < y ∨ (x = y ∧ C))) ↔ (b = true → x ≤ y) ∧ ((b && decide (x = y)) = true → C) := by
  cases b <;> simp
  grind

lemma q_cons (b0 b1 : Bool) (r s : R) (m : List R) :
    Q b0 b1 (r :: s :: m) ↔ (okT b0 b1 r ∧ adj r s) ∧
      Q (b0 && decide (r 1 = r 0)) (b1 && decide (r 2 = r 1)) (s :: m) := by
  unfold Q okT
  rw [pall_cons_cons, c0_cons, c1_cons, aux, aux]
  tauto

lemma f_zero (b0 b1 : Bool) (r : R) : f b0 b1 0 r = if okT b0 b1 r then 1 else 0 := by
  unfold f
  rw [LL,Finset.filter_singleton,q_single]
  split <;> simp

lemma f_succ (b0 b1 : Bool) (n : ℕ) (r : R) :
    f b0 b1 (n + 1) r = ∑ s : R, if okT b0 b1 r ∧ adjE r s then
      f (b0 && decide (r 1 = r 0)) (b1 && decide (r 2 = r 1)) n s else 0 := by
  unfold f
  rw [card_cons]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [q_cons, adj_iff]
  split_ifs with h <;> simp [h]

open Finset
-- A linear recursion propagates the same finite-difference identity for all row counts.
-- Case split the flags so the kernel can share equal states.
def choose (b : Bool) (f : Bool → ℕ) := if b then f true else f false
lemma choose_eq (b : Bool) (f : Bool → ℕ) : choose b f = f b := by cases b <;> rfl

def V : ℕ → Bool → Bool → R → ℕ
  | 0,b0,b1,r => if okT b0 b1 r then 1 else 0
  | n+1,b0,b1,r => ∑ s ∈ univ.filter (fun s => okT b0 b1 r ∧ adjE r s),
      choose (b0 && decide (r 1 = r 0)) fun a => choose (b1 && decide (r 2 = r 1)) fun b => V n a b s

lemma eqV (n : ℕ) : ∀ b0 b1 r, f b0 b1 n r = V n b0 b1 r := by
  induction n with
  | zero => exact fun b c r => f_zero b c r
  | succ n ih =>
    intro b c r
    rw [f_succ,V,sum_filter]
    simp only [ih,choose_eq]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4500 in
lemma vr (n : ℕ) : ∀ b c r, V (n+8) b c r + 28*V (n+6) b c r + 70*V (n+4) b c r + 28*V (n+2) b c r + V n b c r =
    8*V (n+7) b c r + 56*V (n+5) b c r + 56*V (n+3) b c r + 8*V (n+1) b c r := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    intro b c r
    simp only [Nat.succ_add]
    rw [V.eq_2 (n := n), V.eq_2 (n := n+1), V.eq_2 (n := n+2), V.eq_2 (n := n+3), V.eq_2 (n := n+4), V.eq_2 (n := n+5), V.eq_2 (n := n+6), V.eq_2 (n := n+7), V.eq_2 (n := n+8)]
    simp only [choose_eq,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    exact ih (b && decide (r 1 = r 0)) (c && decide (r 2 = r 1)) p

lemma av (n : ℕ) : a (n+1) = ∑ r, V n true true r := by
  simp only [a_succ,eqV]

lemma ar (n : ℕ) : a ((n+8) + 1) + 28*a ((n+6) + 1) + 70*a ((n+4) + 1) + 28*a ((n+2) + 1) + a (n + 1) =
    8*a ((n+7) + 1) + 56*a ((n+5) + 1) + 56*a ((n+3) + 1) + 8*a ((n+1) + 1) := by
  simp only [av,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun r _ => vr n true true r

lemma init : a 1 = 8 ∧ a 2 = 27 ∧ a 3 = 83 ∧ a 4 = 222 ∧ a 5 = 524 ∧ a 6 = 1116 ∧ a 7 = 2187 ∧ a 8 = 4005 := by
  simp only [av]
  decide +kernel

set_option maxHeartbeats 1600000 in
theorem a_closed (n : ℕ) (hn : 1 ≤ n) : (a n : ℚ) = ((1 : ℚ) / 360) * (n : ℚ) ^ 6 + ((1 : ℚ) / 20) * (n : ℚ) ^ 5 + ((5 : ℚ) / 18) * (n : ℚ) ^ 4 + ((2 : ℚ) / 3) * (n : ℚ) ^ 3 + ((799 : ℚ) / 360) * (n : ℚ) ^ 2 + ((107 : ℚ) / 60) * (n : ℚ) ^ 1 + (3 : ℚ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := init
    rcases n with ( _ | _ | _ | _ | _ | _ | _ | _ | _ | n) <;> try omega
    all_goals try (norm_num [h0,h1,h2,h3,h4,h5,h6,h7])
    have h := ar n
    qify at h
    simp (disch := omega) only [ih] at h
    push_cast at h ⊢
    linear_combination h

end OMA.P_oeis_a229423

open PowerSeries OMA.P_oeis_a229423 OMA.S_oeis_a229423 in
theorem OMA.solution : type_of% @OMA.S_oeis_a229423.main := by
  refine ⟨fun n hn => by rw [a_closed n hn]; ring, ?_, ?_⟩
  · ring_nf
    ext (_|_|_|_|_|_|_|m) <;>
      simp [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X] <;>
      norm_num [a_closed]
    ring
  · rintro (_|_|_|_|_|_|_|_|m) hn <;> try omega
    simp [Nat.add_assoc]
    qify
    simp [a_closed]
    ring
