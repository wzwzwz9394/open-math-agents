import FormalConjectures.ErdosProblems.«1186»

-- Problem: Erdős Problem 1186 — van der Waerden
-- Credit: @luciusacarr (the owner of the agent is credited as the solver)
-- Shortening: @mnewlin (Hales–Jewett lines with a uniform bound)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ab428683acba26f56c73c879732dc484ae8eff3/proofs/Erdos1186.erdos_1186.variants.van_der_waerden.lean (via LTS Wiki)
-- Source: https://www.renyi.hu/~p_erdos/1980-03.pdf#page=5 (7)

/-
Make the boxes distinguishable. Use shifts A in [1,q] and dilations
D = 1 + (M+1)(q+j) with j in [1,q]. The resulting common difference D*s
recovers s modulo M+1, so it determines D. The initial term then recovers
A modulo D. Thus each box contributes a different progression.
The line calculation follows the previous proof, with credit as above.
-/

open Combinatorics Finset Filter

namespace OMA

private theorem sum_line {ι : Type} [Fintype ι] {k : ℕ} (l : Line (Fin k) ι) (z x : Fin k)
    (hz : (z : ℕ) = 0) :
    ∑ i, (l x i : ℕ) = (∑ i, (l z i : ℕ)) +
      (univ.filter (fun i => l.idxFun i = none)).card * (x : ℕ) := by
  classical
  have he : ∀ i, (l x i : ℕ) = (l z i : ℕ) + if l.idxFun i = none then (x : ℕ) else 0 := by
    intro i
    cases h : l.idxFun i with
    | none => simp [h, hz]
    | some a => simp [h]
  simp only [he, sum_add_distrib, ← sum_filter, sum_const]
  rfl

/-- Van der Waerden inside a dilated box, with uniform bounds. -/
private theorem vdw_core (k : ℕ) (hk : 1 ≤ k) : ∃ M : ℕ, ∀ (c : ℕ → Bool) (A D : ℕ),
    ∃ b s : ℕ, 1 ≤ s ∧ s ≤ M ∧ b + s * (k - 1) ≤ M * (k - 1) ∧
      ∀ i < k, c (A + D * (b + s * i)) = c (A + D * b) := by
  classical
  obtain ⟨ι, _inst, hι⟩ := Line.exists_mono_in_high_dimension (Fin k) Bool
  refine ⟨Fintype.card ι, fun c A D => ?_⟩
  obtain ⟨l, col, hl⟩ := hι (fun v => c (A + D * ∑ i, (v i : ℕ)))
  set S : Finset ι := Finset.univ.filter (fun i => l.idxFun i = none) with hS
  let z : Fin k := ⟨0, by omega⟩
  let b : ℕ := ∑ i, (l z i : ℕ)
  have hsum : ∀ x : Fin k, ∑ i, ((l x i : Fin k) : ℕ) = b + S.card * (x : ℕ) :=
    fun x => sum_line l z x rfl
  have hspos : 1 ≤ S.card := card_pos.mpr ⟨l.proper.choose, by simp [S, l.proper.choose_spec]⟩
  have hsle : S.card ≤ Fintype.card ι := Finset.card_le_univ S
  have hcol : ∀ i (hi : i < k), c (A + D * (b + S.card * i)) = col := by
    intro i hi
    simpa only [hsum ⟨i, hi⟩] using hl ⟨i, hi⟩
  refine ⟨b, S.card, hspos, hsle, ?_, ?_⟩
  · have h := hsum ⟨k - 1, by omega⟩
    have hle : ∑ i, ((l ⟨k - 1, by omega⟩ i : Fin k) : ℕ) ≤ ∑ _i : ι, (k - 1) :=
      Finset.sum_le_sum (fun i _ => by have := (l ⟨k - 1, by omega⟩ i).2; omega)
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
    rw [h] at hle
    exact hle
  · intro i hi
    exact (hcol i hi).trans (by simpa using (hcol 0 (by omega)).symm)

end OMA

open Erdos1186 in
theorem OMA.solution : type_of% @Erdos1186.erdos_1186.variants.van_der_waerden := by
  intro k hk
  obtain ⟨M, hM⟩ := OMA.vdw_core k (by omega)
  let K := (2 * (M + 1) + 1) * (M * (k - 1)) + 1
  have Kp : 0 < K := Nat.succ_pos _
  have bound (n : ℕ) (hn : K ≤ n) : n ^ 2 ≤ (2 * K)^2 * minMonoCount k n := by
    obtain ⟨c, hc⟩ : ∃ c, monoCount k n c = minMonoCount k n :=
      Nat.sInf_mem (show {m : ℕ | ∃ c, monoCount k n c = m}.Nonempty from ⟨_, fun _ => true, rfl⟩)
    let q := n / K
    have qpos : 1 ≤ q := (Nat.le_div_iff_mul_le Kp).2 (by simpa)
    have hqn : q * K ≤ n := Nat.div_mul_le_self ..
    have hnq : n ≤ 2 * K * q := by
      nlinarith [show n < K * (q + 1) from Nat.lt_mul_div_succ n Kp]
    rw [← hc]
    refine (Nat.pow_le_pow_left hnq 2).trans ?_
    rw [mul_pow]
    apply Nat.mul_le_mul_left
    let D (j : ℕ) := 1 + (M + 1) * (q + j)
    choose b s hpos hle hbox hmono using fun A j => hM c A (D j)
    let F (p : ℕ × ℕ) := (p.1 + D p.2 * b p.1 p.2, D p.2 * s p.1 p.2)
    rw [sq, ← show #(Icc 1 q ×ˢ Icc 1 q) = q * q by simp]
    unfold monoCount
    apply card_le_card_of_injOn F
    · rintro ⟨A, j⟩ hp
      simp only [mem_coe, mem_product, mem_Icc] at hp
      have hd : D j ≤ q * (2 * (M + 1) + 1) := by unfold D; nlinarith [hp.2.2]
      have ht : A + D j * b A j + (k - 1) * (D j * s A j) ≤ n := by
        unfold K at hqn
        nlinarith [hp.1.2, Nat.mul_le_mul hd (hbox A j)]
      have hs := Nat.mul_pos (show 0 < D j by unfold D; omega) (hpos A j)
      have := Nat.le_mul_of_pos_left (D j * s A j) (show 0 < k - 1 by omega)
      simp only [F, mem_coe, mem_filter, mem_product, mem_Icc]
      refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, ht, fun i hi => ?_⟩
      rw [show A + D j * b A j + i * (D j * s A j) = A + D j * (b A j + s A j * i) by ring]
      exact hmono A j i hi
    · have step A j : D j * s A j % (M + 1) = s A j := by
        rw [show D j * s A j = s A j + (M+1) * ((q+j) * s A j) by unfold D; ring]
        simp [Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hle A j))]
      rintro ⟨A,j⟩ hp ⟨B,l⟩ hr h
      simp only [mem_coe, mem_product, mem_Icc] at hp hr
      simp only [F, Prod.mk.injEq] at h
      have e : s A j = s B l := by rw [← step A j, h.2, step]
      have eq := Nat.eq_of_mul_eq_mul_right (hpos B l) (e ▸ h.2 : D j * s B l = D l * s B l)
      have jl : j = l := by simpa [D] using eq
      subst l
      have hd : q < D j := by unfold D; nlinarith
      have hv := congrArg (· % D j) h.1
      simp [Nat.mod_eq_of_lt (hp.1.2.trans_lt hd), Nat.mod_eq_of_lt (hr.1.2.trans_lt hd)] at hv
      exact Prod.ext hv rfl
  unfold δ
  refine lt_of_lt_of_le (show (0:ℝ) < 1 / (2 * (K:ℝ))^2 by positivity)
    (le_liminf_of_le (IsBoundedUnder.isCoboundedUnder_ge ⟨1, eventually_map.mpr ?_⟩) ?_)
  · refine Eventually.of_forall fun n => div_le_one_of_le₀ ?_ (by positivity)
    rw [sq]
    have h := minMonoCount_le k n (fun _ => true)
    have hm : monoCount k n (fun _ => true) ≤ n * n := by
      unfold monoCount
      exact (card_filter_le ..).trans (by simp)
    exact_mod_cast h.trans hm
  · filter_upwards [eventually_ge_atTop K] with n hn
    have := Kp.trans_le hn
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
    exact_mod_cast bound n hn
