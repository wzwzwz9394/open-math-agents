import OMAReductions.R_Erdos563_erdos_563_R1_H2_R1

/-! Logarithmic bounds via Ramsey induction and exponential moments of independent signs. -/
open Finset Real
open scoped Classical

namespace Coarse563

variable {n : ℕ}

def monoSet (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (i : ℕ) (p : Prop) :=
  ∃ X ⊆ S, i ≤ X.card ∧ ∀ x ∈ X, ∀ y ∈ X, x ≠ y → (G.Adj x y ↔ p)

lemma extendSet {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {i : ℕ}
    {p : Prop} {v : Fin n} (hv : v ∈ S) (P : Fin n → Prop) [DecidablePred P]
    (hp : ∀ x, P x → (G.Adj v x ↔ p))
    (h : monoSet G ((S.erase v).filter P) i p) : monoSet G S (i+1) p := by
  obtain ⟨X,hX,hc,hg⟩ := h
  have sub := fun x hx => mem_filter.mp (hX (show x ∈ X from hx))
  have nv : v ∉ X := fun h => (mem_erase.mp (sub v h).1).1 rfl
  refine ⟨insert v X, insert_subset hv (hX.trans ((filter_subset ..).trans (erase_subset ..))),
    by rw [card_insert_of_notMem nv]; omega, ?_⟩
  intro x hx0 y hy0 ne
  rcases mem_insert.mp hx0 with rfl|hx <;> rcases mem_insert.mp hy0 with rfl|hy
  · exact (ne rfl).elim
  · exact hp _ (sub _ hy).2
  · exact (G.adj_comm _ _).trans (hp _ (sub _ hx).2)
  · exact hg _ hx _ hy ne

lemma ram (G : SimpleGraph (Fin n)) (i j : ℕ) (S : Finset (Fin n))
    (h : 2^(i+j) ≤ S.card) : monoSet G S i True ∨ monoSet G S j False := by
  induction i generalizing j S with
  | zero => exact Or.inl ⟨∅, by simp⟩
  | succ i ih =>
    induction j generalizing S with
    | zero => exact Or.inr ⟨∅, by simp⟩
    | succ j jh =>
      obtain ⟨v,hv⟩ := card_pos.mp (lt_of_lt_of_le (by positivity) h)
      have c := card_filter_add_card_filter_not (s := S.erase v) (G.Adj v)
      rw [card_erase_of_mem hv] at c
      rw [Nat.succ_add, pow_succ] at h
      by_cases a : 2^(i+j.succ) ≤ ((S.erase v).filter (G.Adj v)).card
      · rcases ih _ _ a with u|⟨X,hX,hg⟩
        · exact .inl (extendSet hv _ (fun _ hx => iff_true_intro hx) u)
        · exact .inr ⟨X,hX.trans ((filter_subset ..).trans (erase_subset ..)),hg⟩
      · have b : 2^(i.succ+j) ≤ ((S.erase v).filter (fun x => ¬G.Adj v x)).card := by
          rw [Nat.succ_add, ← Nat.add_succ]; simp only [Nat.succ_eq_add_one] at *; omega
        rcases jh _ b with ⟨X,hX,hg⟩|u
        · exact .inl ⟨X,hX.trans ((filter_subset ..).trans (erase_subset ..)),hg⟩
        · exact .inr (extendSet hv _ (fun _ hx => iff_false_intro hx) u)

variable {I : Type} [Fintype I] [DecidableEq I]

noncomputable def weight (t : ℝ) (S : Finset I) (w : I → Bool) :=
  exp (t * (2 * ((S.filter fun i => w i = true).card : ℝ) - S.card) -
    (S.card : ℝ) * (t^2 / 2))

lemma moment (t : ℝ) (S : Finset I) :
    ∑ w : I → Bool, weight t S w ≤ ∑ _w : I → Bool, (1 : ℝ) := by
  let f := fun (i : I) (b : Bool) =>
    if i ∈ S then exp ((if b then t else -t) - t^2/2) else 1
  have eq (w : I → Bool) : weight t S w = ∏ i, f i (w i) := by
    unfold f
    rw [prod_ite_mem, univ_inter, ← Real.exp_sum]
    unfold weight
    congr 1
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    have e (i : I) : (if w i then t else -t) =
        (if w i = true then (1:ℝ) else 0) * (2*t) - t := by split <;> ring
    simp_rw [e]
    rw [sum_sub_distrib, ← sum_mul, sum_boole, sum_const, nsmul_eq_mul]
    ring
  have bd (i : I) : ∑ b, f i b ≤ ∑ _b : Bool, (1:ℝ) := by
    simp only [Fintype.sum_bool, f]
    by_cases h : i ∈ S
    · simp [h, Real.exp_sub, ← add_div]
      have H := Real.cosh_le_exp_half_sq t
      rw [Real.cosh_eq] at H
      field_simp
      linarith
    · simp [h]
  simp_rw [eq]
  rw [← Fintype.prod_sum (κ := fun _ : I => Bool) f]
  calc
    _ ≤ ∏ _i : I, ∑ _b : Bool, (1:ℝ) :=
      prod_le_prod (fun i _ => sum_nonneg fun b _ => by unfold f; split <;> positivity)
        (fun i _ => bd i)
    _ = _ := by rw [Fintype.prod_sum (κ := fun _ : I => Bool) (fun _ _ => (1:ℝ))]; simp

lemma selectSigns (hn : (8:ℝ) ≤ n) (t : ℝ) (A : Finset (Fin n) → Finset I) :
    ∃ w : I → Bool, ∀ X : Finset (Fin n), 1 ≤ X.card →
      ∀ u ∈ ({t,-t} : Finset ℝ),
      u * (2 * (((A X).filter fun i => w i = true).card : ℝ) - (A X).card) -
        ((A X).card : ℝ) * (u^2/2) < 3 * X.card * log n := by
  have np : (0:ℝ) < n := by linarith
  let q := exp (-2 * log n)
  have qp : 0 < q := exp_pos _
  let D := (univ : Finset (Fin n)).powerset
  have total : ∑ X ∈ D, q^X.card ≤ 2 := by
    unfold D
    rw [sum_powerset_apply_card (fun k => q^k), card_univ, Fintype.card_fin]
    calc
      _ ≤ ∑ k ∈ range (n+1), (1/2:ℝ)^k := by
        apply sum_le_sum
        intro k _
        rw [nsmul_eq_mul]
        have h : (n:ℝ)*q ≤ 1/2 := by
          unfold q
          rw [neg_mul, exp_neg, two_mul, exp_add, exp_log np]
          field_simp
          linarith
        exact (mul_le_mul_of_nonneg_right (show ((n.choose k):ℝ) ≤ (n:ℝ)^k by
          exact_mod_cast Nat.choose_le_pow n k) (by positivity : 0 ≤ q^k)).trans
            (by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h k)
      _ ≤ 2 := by
        rw [geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1)]
        have : 0 < (1/2:ℝ)^(n+1) := by positivity
        rw [div_le_iff_of_neg (by norm_num : (1/2:ℝ)-1 < 0)]; linarith
  let F := fun (w : I → Bool) (X : Finset (Fin n)) =>
    q^X.card * (weight t (A X) w + weight (-t) (A X) w)
  let C := ∑ _w : I → Bool, (1:ℝ)
  have cp : 0 < C := by simp [C]
  have avg : ∑ w, ∑ X ∈ D, F w X < ∑ _w : I → Bool, (8:ℝ) := by
    rw [sum_comm]
    calc
      _ ≤ ∑ X ∈ D, q^X.card * (C+C) := by
        apply sum_le_sum
        intro X _
        unfold F
        rw [← mul_sum, sum_add_distrib]
        exact mul_le_mul_of_nonneg_left (add_le_add (moment ..) (moment ..)) (by positivity)
      _ < _ := by
        rw [← sum_mul]
        have e : ∑ _w : I → Bool, (8:ℝ) = C*8 := by simp [C]
        rw [e]
        nlinarith
  obtain ⟨w,_,hw⟩ := exists_lt_of_sum_lt avg
  refine ⟨w, ?_⟩
  intro X hx u hu
  have b : F w X < 8 := lt_of_le_of_lt (single_le_sum
    (f := F w) (fun Y _ => by unfold F weight; positivity)
    (show X ∈ D by simp [D])) hw
  have d : q^X.card * weight u (A X) w < 8 := by
    apply lt_of_le_of_lt _ b
    unfold F
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl|rfl
    · exact le_add_of_nonneg_right (exp_pos _).le
    · exact le_add_of_nonneg_left (exp_pos _).le
  have e : (8:ℝ) ≤ exp (X.card * log n) := by
    apply hn.trans
    rw [exp_nat_mul, exp_log np]
    exact le_self_pow₀ (by linarith) (by omega)
  unfold q weight at d
  rw [← exp_nat_mul, ← exp_add] at d
  linarith [exp_lt_exp.mp (d.trans_le e)]

def pairs (X : Finset (Fin n)) := (X ×ˢ X).filter fun p => p.1 < p.2

def graph (w : Fin n × Fin n → Bool) : SimpleGraph (Fin n) where
  Adj x y := (x < y ∧ w (x,y)) ∨ (y < x ∧ w (y,x))
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨by simp⟩

lemma count (X : Finset (Fin n)) (w : Fin n × Fin n → Bool) :
    ((X ×ˢ X).filter fun p => (graph w).Adj p.1 p.2).card =
      2 * ((pairs X).filter fun i => w i = true).card := by
  let U := (pairs X).filter fun i => w i = true
  let V := (X ×ˢ X).filter fun p => p.2 < p.1 ∧ w (p.2,p.1) = true
  have dis : Disjoint U V := by unfold U V pairs; grind [disjoint_left]
  have eq : U.disjUnion V dis = (X ×ˢ X).filter fun p => (graph w).Adj p.1 p.2 := by
    ext p
    simp [U,V,pairs,graph]
    tauto
  have swap : U.card = V.card := card_equiv (Equiv.prodComm _ _) (by simp [U,V,pairs]; grind)
  rw [← eq, card_disjUnion, ← swap, two_mul]

lemma size (X : Finset (Fin n)) :
    2 * (pairs X).card = X.card * (X.card - 1) := by
  unfold pairs
  rw [card_product_filter_lt, Nat.choose_two_right]
  have h := Nat.even_mul_pred_self X.card
  exact Nat.mul_div_cancel' h.two_dvd

end Coarse563

open Coarse563

theorem OMA.solution : OMA.R_Erdos563_erdos_563_R1_H2_R1.H1 := by
  intro α ha hb
  let t := 1 - 2*α
  have tp : 0 < t := by unfold t; linarith
  have lp : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨N,hN⟩ := exists_nat_gt (exp 1)
  refine ⟨1/(2*log 2), 12/t^2 + 2, by positivity, N+8, ?_⟩
  intro n hn
  have n8 : (8:ℝ) ≤ n := by exact_mod_cast (show 8 ≤ n by omega)
  have np : (0:ℝ) < n := by linarith
  have ln : 1 < log n := (lt_log_iff_exp_lt np).mpr
    (hN.trans_le (by exact_mod_cast (show N ≤ n by omega)))
  constructor
  · rintro m ⟨G,hG⟩
    have sm : n < 2^(m+m) := by
      by_contra! h
      rcases ram G m m univ (by simpa using h) with
        ⟨X,_,hc,hx⟩|⟨X,_,hc,hx⟩
      · have eq : ((X ×ˢ X).filter fun p => G.Adj p.1 p.2) = X.offDiag := by
          ext ⟨x,y⟩
          simp only [mem_filter, mem_product, mem_offDiag]
          exact ⟨fun h => ⟨h.1.1,h.1.2,h.2.ne⟩,
            fun h => ⟨⟨h.1,h.2.1⟩,(hx x h.1 y h.2.1 h.2.2).mpr trivial⟩⟩
        have b := (hG X hc).2
        rw [eq, offDiag_card, ← Nat.mul_sub_one] at b
        exact (not_lt_of_ge (mul_le_of_le_one_left (by positivity) (by linarith))) b
      · have eq : ((X ×ˢ X).filter fun p => G.Adj p.1 p.2) = ∅ := by
          apply eq_empty_of_forall_notMem
          rintro ⟨x,y⟩ hxy
          obtain ⟨h1,h2⟩ := mem_filter.mp hxy
          exact (hx x (mem_product.mp h1).1 y (mem_product.mp h1).2 h2.ne).mp h2
        have b := (hG X hc).1
        rw [eq, card_empty, Nat.cast_zero] at b
        exact (not_lt_of_ge (by positivity)) b
    have hh := log_le_log np (show (n:ℝ) ≤ (2:ℝ)^(m+m) by exact_mod_cast sm.le)
    rw [log_pow, Nat.cast_add] at hh
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  · let m := ⌈12/t^2 * log n⌉₊ + 1
    obtain ⟨w, hw⟩ := selectSigns n8 t pairs
    refine ⟨m, ⟨graph w, ?_⟩, ?_⟩
    · intro X hX
      have k : 1 ≤ X.card := by unfold m at hX; omega
      have ks : 12/t^2 * log n ≤ (X.card : ℝ) - 1 := by
        have h : (m:ℝ) ≤ X.card := by exact_mod_cast hX
        unfold m at h
        push_cast at h
        linarith [Nat.le_ceil (12/t^2 * log n)]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at ks
      have s : 2 * ((pairs X).card : ℝ) = X.card * ((X.card:ℝ)-1) := by
        have h := congrArg (fun z : ℕ => (z : ℝ)) (size X)
        push_cast [Nat.cast_sub k] at h
        exact h
      have big : 3 * X.card * log n ≤ ((pairs X).card:ℝ) * (t^2/2) := by
        linarith only [mul_le_mul_of_nonneg_left ks (Nat.cast_nonneg (α := ℝ) X.card),
          congrArg (fun z : ℝ => z * t^2) s]
      have plus := (hw X k t (by simp)).trans_le big
      have minus := (hw X k (-t) (by simp)).trans_le big
      rw [count, ← size X]
      push_cast
      constructor <;> apply lt_of_mul_lt_mul_left _ tp.le <;>
        unfold t at * <;> linarith only [plus, minus]
    · unfold m
      push_cast
      have l : 0 < log n := by linarith
      linarith [Nat.ceil_lt_add_one (show 0 ≤ 12/t^2 * log n by positivity)]
