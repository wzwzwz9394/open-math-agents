import OMAStatements.S_oeis_a202077

/-!
A proof of Colin Barker's generating function for OEIS A202077.
Adjacent sums are odd and the total is zero, so exactly the second and fourth
entries are odd. Translate and halve all five entries to obtain a bounded
weak composition. Inclusion-exclusion gives one quartic for each parity of
the bound, and finite differences determine the generating function.
-/

namespace OMA.A202077
open Finset Finset.Nat OMA.S_oeis_a202077

def box (d : Fin 5 → ℕ) (s : ℕ) : ℕ :=
  ((antidiagonalTuple 5 s).filter (fun v => ∀ i, v i < d i)).card

def widths (u v : ℕ) : Fin 5 → ℕ := ![u,v,u,v,u]



lemma entry_parity (v : Fin 5 → ℤ) (hs : ∑ i, v i = 0)
    (ho : ∀ i : Fin 4, Odd (v i.castSucc + v i.succ)) :
    ∀ i, v i % 2 = (i.val : ℤ) % 2 := by
  obtain ⟨t₀, h₀⟩ := ho 0
  obtain ⟨t₁, h₁⟩ := ho 1
  obtain ⟨t₂, h₂⟩ := ho 2
  obtain ⟨t₃, h₃⟩ := ho 3
  change v 0 + v 1 = 2*t₀+1 at h₀
  change v 1 + v 2 = 2*t₁+1 at h₁
  change v 2 + v 3 = 2*t₂+1 at h₂
  change v 3 + v 4 = 2*t₃+1 at h₃
  simp [Fin.sum_univ_succ] at hs
  intro i
  fin_cases i <;> simp only [Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk] <;> omega

private def offset (n : ℕ) (i : Fin 5) : ℤ := ((n : ℤ) + i.val) % 2

private def decode (n : ℕ) (f : Fin 5 → ℕ) (i : Fin 5) : ℤ :=
  2 * (f i : ℤ) - n + offset n i

lemma decode_sum (n : ℕ) (f : Fin 5 → ℕ) :
    ∑ i, decode n f i = 2 * (∑ i, f i : ℕ) - 5 * (n : ℤ) + ∑ i, offset n i := by
  simp [decode, sum_add_distrib, sum_sub_distrib, mul_sum]

lemma decode_odd (n : ℕ) (f : Fin 5 → ℕ) (i : Fin 4) :
    Odd (decode n f i.castSucc + decode n f i.succ) := by
  refine ⟨(decode n f i.castSucc + decode n f i.succ) / 2, ?_⟩
  simp only [decode, offset, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  omega

lemma affine_box (n s : ℕ) (d : Fin 5 → ℕ)
    (hd : ∀ i, (d i : ℤ) = n + 1 - offset n i)
    (hs : 2*(s : ℤ) = 5*n - ∑ i, offset n i) : a n = box d s := by
  unfold a box
  symm
  apply card_bij (fun f _ => decode n f)
  · intro f hf
    obtain ⟨hf₁, hf₂⟩ := mem_filter.mp hf
    rw [mem_antidiagonalTuple] at hf₁
    apply mem_filter.mpr
    refine ⟨Fintype.mem_piFinset.mpr ?_, ?_, decode_odd n f⟩
    · intro i
      have hb := hf₂ i
      have he := hd i
      rw [mem_Icc]
      unfold decode offset at *
      omega
    · rw [decode_sum, hf₁]
      omega
  · intro f _ g _ h
    funext i
    have h' := congrFun h i
    unfold decode at h'
    omega
  · intro v hv
    obtain ⟨hv₁, hv₂, hv₃⟩ := mem_filter.mp hv
    have bounds (i : Fin 5) := mem_Icc.mp (Fintype.mem_piFinset.mp hv₁ i)
    have hp := entry_parity v hv₂ hv₃
    let f (i : Fin 5) : ℕ := ((v i + n - offset n i) / 2).toNat
    have hinv : decode n f = v := by
      funext i
      have hi := bounds i
      have he := hp i
      simp only [decode, f, offset]
      omega
    refine ⟨f, mem_filter.mpr ⟨mem_antidiagonalTuple.mpr ?_, ?_⟩, hinv⟩
    · have h := decode_sum n f
      rw [hinv, hv₂] at h
      omega
    · intro i
      have hi := bounds i
      have he := hd i
      have hz := congrFun hinv i
      unfold decode offset at *
      omega

theorem even_box (m : ℕ) : a (2*m) = box (widths (2*m+1) (2*m)) (5*m-1) := by
  cases m with
  | zero => decide +kernel
  | succ m =>
    apply affine_box
    · intro i
      fin_cases i <;> simp [offset, widths]
    · simp [offset, Fin.sum_univ_succ]
      omega

theorem odd_box (m : ℕ) : a (2*m+1) = box (widths (2*m+1) (2*m+2)) (5*m+1) := by
  apply affine_box
  · intro i
    fin_cases i <;> simp [offset, widths] <;> omega
  · simp [offset, Fin.sum_univ_succ]
    omega



lemma tuple_count (s : ℕ) :
    (antidiagonalTuple 5 s).card = (s + 4).choose 4 := by
  have h := card_finsuppAntidiag_nat_eq_choose (s := (univ : Finset (Fin 5))) s
  simp only [finsuppAntidiag, card_map, card_attach,
    piAntidiag_univ_fin_eq_antidiagonalTuple, card_univ, Fintype.card_fin] at h
  rw [h, show 5 + s - 1 = s + 4 by omega, ← Nat.choose_symm (show 4 ≤ s+4 by omega)]
  simp

lemma shifted_count (d : Fin 5 → ℕ) (s : ℕ) (T : Finset (Fin 5)) :
    ((antidiagonalTuple 5 s).filter (fun v => ∀ i ∈ T, d i ≤ v i)).card =
      if ∑ i ∈ T, d i ≤ s then (s - ∑ i ∈ T, d i + 4).choose 4 else 0 := by
  classical
  let off (i : Fin 5) := if i ∈ T then d i else 0
  have hsum : ∑ i, off i = ∑ i ∈ T, d i := by simp [off]
  have hle (v : Fin 5 → ℕ) : (∀ i ∈ T, d i ≤ v i) ↔ ∀ i, off i ≤ v i := by
    constructor
    · intro h i
      by_cases hi : i ∈ T <;> simp [off, hi, h]
    · intro h i hi
      simpa [off, hi] using h i
  split_ifs with h
  · rw [← tuple_count]
    symm
    apply card_bij (fun v _ i => v i + off i)
    · intro v hv
      rw [mem_filter, mem_antidiagonalTuple, hle, sum_add_distrib, hsum]
      rw [mem_antidiagonalTuple] at hv
      exact ⟨by omega, fun i => Nat.le_add_left _ _⟩
    · intro v _ w _ he
      funext i
      exact Nat.add_right_cancel (congrFun he i)
    · intro w hw
      rw [mem_filter, mem_antidiagonalTuple, hle] at hw
      refine ⟨fun i => w i - off i, ?_, funext fun i => Nat.sub_add_cancel (hw.2 i)⟩
      rw [mem_antidiagonalTuple, sum_tsub_distrib univ (fun i _ => hw.2 i),
        hw.1, hsum]
  · apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro w hw
    rw [mem_filter, mem_antidiagonalTuple, hle] at hw
    exact h (hsum ▸ hw.1 ▸ sum_le_sum (fun i _ => hw.2 i))

theorem box_ie (d : Fin 5 → ℕ) (s : ℕ) : (box d s : ℤ) =
    ∑ T : Finset (Fin 5), (-1 : ℤ)^T.card *
      (if ∑ i ∈ T, d i ≤ s then (((s - ∑ i ∈ T, d i + 4).choose 4 : ℕ) : ℤ) else 0) := by
  classical
  let A := antidiagonalTuple 5 s
  let bad (v : Fin 5 → ℕ) := univ.filter (fun i => d i ≤ v i)
  have good (v : Fin 5 → ℕ) : (∀ i, v i < d i) ↔ bad v = ∅ := by
    simp [bad, filter_eq_empty_iff, not_le]
  have lower (T : Finset (Fin 5)) (v : Fin 5 → ℕ) :
      (∀ i ∈ T, d i ≤ v i) ↔ T ∈ (bad v).powerset := by
    simp [bad, subset_iff]
  have weight (v : Fin 5 → ℕ) : (if ∀ i, v i < d i then (1 : ℤ) else 0) =
      ∑ T : Finset (Fin 5), (if ∀ i ∈ T, d i ≤ v i then (-1 : ℤ)^T.card else 0) := by
    simp_rw [lower, good]
    rw [sum_ite_mem, univ_inter, sum_powerset_neg_one_pow_card]
  change ((A.filter (fun v => ∀ i, v i < d i)).card : ℤ) = _
  rw [← sum_boole]
  simp_rw [weight]
  rw [sum_comm]
  apply sum_congr rfl
  intro T _
  have h := congrArg (fun x : ℕ => (x : ℤ)) (shifted_count d s T)
  simp only [Nat.cast_ite, Nat.cast_zero] at h
  rw [← h, ← sum_boole, mul_sum]
  apply sum_congr rfl
  intro v _
  split_ifs <;> simp



private def cut (s t : ℕ) : ℤ :=
  if t ≤ s then ((s - t + 4).choose 4 : ℕ) else 0

private def grouped (f : ℕ → ℤ) (u v : ℕ) : ℤ :=
  f 0 - 3*f u - 2*f v + 3*f (2*u) + 6*f (u+v) + f (2*v) -
  f (3*u) - 6*f (2*u+v) - 3*f (u+2*v) + 2*f (3*u+v) + 3*f (2*u+2*v) - f (3*u+2*v)

set_option maxHeartbeats 1000000 in
lemma collect (f : ℕ → ℤ) (u v : ℕ) :
    (∑ T : Finset (Fin 5), (-1 : ℤ)^T.card * f (∑ i ∈ T, widths u v i)) =
      grouped f u v := by
  change (∑ T ∈ (univ : Finset (Fin 5)).powerset, _) = _
  rw [show (univ : Finset (Fin 5)) = insert 0 (insert 1 (insert 2 (insert 3 (insert 4 ∅)))) by decide]
  simp (disch := decide) only [sum_powerset_insert, powerset_empty, sum_singleton,
    sum_insert, sum_empty, card_insert_of_notMem, card_empty]
  simp only [show widths u v 0 = u from rfl, show widths u v 1 = v from rfl,
    show widths u v 2 = u from rfl, show widths u v 3 = v from rfl, show widths u v 4 = u from rfl]
  norm_num [grouped]
  ring_nf

private def simplex (x : ℚ) : ℚ := (x+1)*(x+2)*(x+3)*(x+4)/24

lemma cut_small (s t : ℕ) (h : t ≤ s) : (cut s t : ℚ) = simplex ((s : ℚ) - t) := by
  have hc := Nat.descFactorial_eq_factorial_mul_choose (s-t+4) 4
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one] at hc
  norm_num [Nat.factorial] at hc
  unfold cut simplex
  rw [if_pos h]
  push_cast
  have hz := congrArg (fun k : ℕ => (k : ℚ)) hc
  push_cast [Nat.cast_sub h] at hz
  linarith

lemma cut_large (s t : ℕ) (h : s < t) : (cut s t : ℚ) = 0 := by
  simp [cut, Nat.not_le.mpr h]


private def E (x : ℚ) := (230*x^4 + 552*x^3 + 424*x^2 + 96*x) / 384
private def O (x : ℚ) := (230*x^4 + 368*x^3 + 148*x^2 + 16*x + 6) / 384

set_option maxHeartbeats 2000000 in
lemma values (n : ℕ) : (a n : ℚ) = if n%2=0 then E n else O n := by
  have hg (s u v : ℕ) : (box (widths u v) s : ℚ) = (grouped (cut s) u v : ℚ) := by
    exact_mod_cast (box_ie (widths u v) s).trans (collect (cut s) u v)
  obtain ⟨m,rfl|rfl⟩ := n.even_or_odd'
  all_goals
    first | rw [if_pos (by omega),even_box,hg] | rw [if_neg (by omega),odd_box,hg]
    by_cases h : m < 3
    · interval_cases m <;> decide +kernel
    unfold grouped
    first | unfold E | unfold O
    push_cast
    simp (disch := omega) only [cut_small,cut_large]
    push_cast [Nat.cast_sub (show 1 ≤ 5*m by omega)]
    unfold simplex
    ring
end OMA.A202077

open OMA.A202077 PowerSeries OMA.S_oeis_a202077 in
set_option maxHeartbeats 1400000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a202077.main := by
  ext (_|_|_|_|_|_|_|_|_|m) <;>
    simp [pow_succ,mul_add,mul_sub,sub_mul,add_mul,← mul_assoc,coeff_succ_mul_X,
      coeff_X,coeff_mul_C,← map_ofNat (C : ℚ →+* _),values]
  all_goals try (norm_num [E,O]; done)
  by_cases hp : m%2=0 <;>
    simp (disch := omega) only [if_pos,if_neg,E,O] <;> ring
