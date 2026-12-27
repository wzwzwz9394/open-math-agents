import OMAReductions.R_santa_claus_config_lp_gap_R1
import Mathlib.Data.Finset.DenselyOrdered
import Mathlib.Data.Set.Finite.List

-- Credit: @amp2600

open Finset

/-- Eliminate a price, keeping the whole finite set of short tests at each step. -/
theorem OMA.solution : OMA.R_santa_claus_config_lp_gap_R1.H1 := by
  classical
  intro n D hd test
  let B (k : ℕ) : ℕ := 3 ^ (2 ^ k - 1)
  let v (x : List D) := x.unattach.sum
  -- With k coordinates eliminated, keep every short list nonpositive there.
  let S (s : Finset (Fin n)) (k : ℕ) :=
    {x : List D | x.length ≤ B k ∧ 0 < x.length ∧ ∀ j ∉ s, v x j ≤ 0}
  have bounds (i : Fin n) (x : List D) :
      -2 * (x.length : ℤ) ≤ v x i ∧ v x i ≤ x.length := by
    induction x with
    | nil => simp [v]
    | cons a x ih =>
      have := hd _ a.2 i
      simp [v] at ih ⊢
      omega
  -- The desired conclusion only needs singleton lists at k = 0.
  suffices sep : ∀ (s : Finset (Fin n)) (k : ℕ), k + s.card = n →
      ∃ w : Fin n → ℝ, (∀ j, 0 ≤ w j) ∧ ∀ x ∈ S s k, 0 < ∑ j ∈ s, (v x j : ℝ) * w j by
    obtain ⟨w,h,p⟩ := sep univ 0 (by simp)
    refine ⟨w,h,fun a ha => ?_⟩
    simpa [v] using p [⟨a,ha⟩] (by simp [S,B])
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro k hk
    simp at hk
    subst k
    refine ⟨fun _ => 0, fun _ => le_rfl, ?_⟩
    rintro x ⟨l,h,u⟩
    obtain ⟨j,hj⟩ := test x.unattach (List.length_pos_iff.mp (by simpa))
      (by simpa using l) (by simp; tauto)
    exact (hj.not_ge (u j (by simp))).elim
  | @insert i s hi ih =>
    intro k hk
    rw [card_insert_of_notMem hi] at hk
    obtain ⟨w,hw,p⟩ := ih (k+1) (by omega)
    have grow : B (k+1) = 3 * B k * B k := by
      have h : 0 < 2 ^ k := by positivity
      unfold B
      rw [← pow_succ', ← pow_add, pow_succ (2 : ℕ)]
      congr 1
      omega
    have fin : (S (insert i s) k).Finite :=
      (List.finite_length_le D (B k)).subset fun _ h => h.1
    let b (x : List D) := ∑ j ∈ s, (v x j : ℝ) * w j
    -- A nonpositive coefficient at i gives a positive residual sum.
    have lo : ∀ x ∈ S (insert i s) k, v x i ≤ 0 → 0 < b x := by
      rintro x ⟨l,h,u⟩ q
      refine p x ⟨by rw [grow]; nlinarith,h,fun j hj => ?_⟩
      by_cases e : j = i
      · exact e.symm ▸ q
      exact u j (by simp [e,hj])
    -- Separate the lower bounds, including zero, from all upper bounds.
    have H := (((fin.sep fun x => 0 < v x i).image fun x => -b x / v x i).insert 0).exists_between'
      ((fin.sep fun x => v x i < 0).image fun x => b x / -(v x i : ℝ))
    simp only [Set.forall_mem_insert,Set.forall_mem_image,Set.mem_sep_iff,and_imp] at H
    refine (H (fun ⦃y⦄ hy q => div_pos (lo y hy q.le) (by exact_mod_cast neg_pos.mpr q)) ?_).elim ?_
    · rintro x ⟨lx,hx,sx⟩ X y ⟨ly,hy,sy⟩ Y
      rw [div_lt_div_iff₀ (by exact_mod_cast X) (by exact_mod_cast neg_pos.mpr Y)]
      -- Combine lists so that their i-th entries cancel exactly.
      let z := (List.replicate (-v y i).toNat x).flatten ++
        (List.replicate (v x i).toNat y).flatten
      have val (j) : v z j = -v y i * v x j + v x i * v y j := by
        unfold v at X Y
        simp [v,z,List.sum_flatten,List.sum_replicate,max_eq_left (neg_nonneg.mpr Y.le),max_eq_left X.le]
      -- Coefficients in [-2B, B] yield at most 2B² + B² copies.
      have hz : z ∈ S s (k+1) := by
        have := bounds i x
        have := bounds i y
        have u : (-v y i).toNat ≤ 2 * B k := by omega
        have t : (v x i).toNat ≤ B k := by omega
        refine ⟨?_,?_,?_⟩
        · simp [z,List.length_flatten,List.sum_replicate,grow]
          nlinarith
        · simp [z,List.length_flatten,List.sum_replicate,Y,hx]
        intro j hj
        rw [val]
        by_cases e : j = i
        · subst j; exact le_of_eq (by ring)
        have h : j ∉ insert i s := by simp [e,hj]
        nlinarith [sx j h,sy j h]
      -- Apply the induction hypothesis before recovering the price.
      have h := p z hz
      simp [val,add_mul,sum_add_distrib,mul_assoc,← mul_sum] at h
      unfold b
      linarith only [h]
    · rintro t ⟨⟨ht,l⟩,u⟩
      -- Change only the price of i, leaving all earlier coordinates intact.
      refine ⟨fun j => if j = i then t else w j, fun j => by
        dsimp only; split <;> simp [ht.le,hw], ?_⟩
      intro x hx
      have ne : ∀ j ∈ s, j ≠ i := by grind
      simp only [sum_insert hi, if_true, mul_ite, sum_ite_of_false ne]
      rcases lt_trichotomy (v x i) 0 with q|q|q
      · linarith! only [(lt_div_iff₀ (by exact_mod_cast neg_pos.mpr q)).1 (u hx q)]
      · simpa [q,b] using lo x hx q.le
      · linarith! only [(div_lt_iff₀ (by exact_mod_cast q)).1 (l hx q)]
