import FormalConjectures.ErdosProblems.«395»

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e5fd7983bd5d70595143b4271988be8bd632f97f/proofs/Erdos395.erdos_395.variants.sharp.lean (via LTS Wiki)
-- Source: https://arxiv.org/pdf/2408.11034#page=14

/-!
Use real and imaginary unit vectors. We retain the injection
from the earlier proof into pairs of middle layers of the Boolean cube.

Instead of separate real estimates for the two block sizes, round the
total length n down to a multiple 4j. Start both blocks at size 2j and
put all remaining vectors in the second block. Each extra vector costs
at most a factor two by Pascal’s identity. We obtain C = 12. The
entire count and estimate are over the naturals until the last cast.
-/

section
open Erdos395 Finset
open scoped Classical

private lemma cp (j : ℕ) : (2*j+1) * (Nat.centralBinom j)^2 ≤ 16^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (j+1)^2 by positivity)
    have h : (2*(j+1)+1) * (2*(2*j+1))^2 ≤ (j+1)^2 * 16 * (2*j+1) := by
      nlinarith
    calc
      _ = (2*(j+1)+1) * ((j+1) * Nat.centralBinom (j+1))^2 := by ring
      _ = (2*(j+1)+1) * (2*(2*j+1))^2 * (Nat.centralBinom j)^2 := by
        rw [Nat.succ_mul_centralBinom_succ, mul_pow, mul_assoc]
      _ ≤ _ := by
        rw [pow_succ 16]
        nlinarith only [Nat.mul_le_mul_right ((Nat.centralBinom j)^2) h,
          Nat.mul_le_mul_left ((j+1)^2 * 16) ih]

private def pp (m : ℕ) (ε : Fin m → ℤ) : Finset (Fin m) := univ.filter (ε · = 1)
private def ms (m : ℕ) : Finset (Finset (Fin m)) := univ.powersetCard (m / 2) ∪ univ.powersetCard (m / 2 + 1)

private lemma pm (m : ℕ) (ε : Fin m → ℤ) (hε : ∀ i, ε i = -1 ∨ ε i = 1) (hlo : -1 ≤ ∑ i, ε i) (hhi : (∑ i, ε i) ≤ 1) : pp m ε ∈ ms m := by
  have hs : (∑ i, ε i) = 2 * (#(pp m ε) : ℤ) - m := by
    calc (∑ i, ε i) = ∑ i, (2 * (if ε i = 1 then 1 else 0) - 1 : ℤ) := sum_congr rfl fun i _ => by rcases hε i with h | h <;> simp [h]
      _ = _ := by rw [sum_sub_distrib, ← mul_sum, sum_boole]; simp [pp]
  rw [hs] at hlo hhi; simpa [ms, mem_powersetCard] using (by omega : #(pp m ε) = m / 2 ∨ #(pp m ε) = m / 2 + 1)

private lemma layers (j r : ℕ) :
    #(ms (2*j+r)) ≤ 2 * (2^r * Nat.centralBinom j) := by
  have B (k : ℕ) : (2*j+r).choose k ≤ 2^r * Nat.centralBinom j := by
    induction r generalizing k with
    | zero => simpa using Nat.choose_le_centralBinom k j
    | succ r ih =>
      rw [pow_succ', mul_assoc, two_mul (2^r * Nat.centralBinom j), ← Nat.add_assoc]
      cases k with
      | zero => simpa using (ih 0).trans (Nat.le_add_right _ (2^r * Nat.centralBinom j))
      | succ k =>
        rw [Nat.choose_succ_succ]
        exact Nat.add_le_add (ih k) (ih (k+1))
  refine (card_union_le ..).trans ?_
  simp only [card_powersetCard, card_univ, Fintype.card_fin]
  rw [two_mul (2^r * Nat.centralBinom j)]
  exact Nat.add_le_add (B _) (B _)

private lemma ias (x : ℤ) (hx : |(x : ℝ)| ≤ √(2 : ℝ)) : -1 ≤ x ∧ x ≤ 1 := by
  obtain ⟨hlo, hhi⟩ := abs_lt.1 (hx.trans_lt (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)] : √(2 : ℝ) < 2))
  norm_cast at hlo hhi; omega

private lemma ppi {m : ℕ} {ε δ : Fin m → ℤ} (hε : ∀ i, ε i = -1 ∨ ε i = 1) (hδ : ∀ i, δ i = -1 ∨ δ i = 1) (h : pp m ε = pp m δ) : ε = δ := funext fun i => by
  have heq : (ε i = 1) ↔ (δ i = 1) := by simpa only [pp, mem_filter, mem_univ, true_and] using Iff.of_eq (congrArg (fun Q : Finset (Fin m) => i ∈ Q) h)
  have := hε i; have := hδ i; omega

private lemma csb (m k n : ℕ) (h : m + k = n) : ∃ z : Fin n → ℂ, (∀ i, ‖z i‖ = 1) ∧ signedSumCount z √(2 : ℝ) ≤ #(ms m) * #(ms k) := by
  let e : Fin m ⊕ Fin k ≃ Fin n := finSumFinEquiv.trans (finCongr h)
  let z (i : Fin n) : ℂ := Sum.elim (fun _ => 1) (fun _ => Complex.I) (e.symm i)
  have hzL (i : Fin m) : z (e (.inl i)) = 1 := by simp [z]
  have hzR (i : Fin k) : z (e (.inr i)) = Complex.I := by simp [z]
  refine ⟨z, fun i => by obtain ⟨j, rfl⟩ := e.surjective i; cases j <;> simp [hzL, hzR], ?_⟩
  let S : Set (Fin n → ℤ) := {ε | (∀ i, ε i = -1 ∨ ε i = 1) ∧ ‖∑ i, (ε i : ℂ) * z i‖ ≤ √(2 : ℝ)}
  let T := ((ms m : Finset (Finset (Fin m))) : Set (Finset (Fin m))) ×ˢ ((ms k : Finset (Finset (Fin k))) : Set (Finset (Fin k)))
  let f (ε : Fin n → ℤ) := (pp m (fun i => ε (e (.inl i))), pp k (fun i => ε (e (.inr i))))
  have hsum (ε : Fin n → ℤ) : (∑ i, (ε i : ℂ) * z i) = (∑ i : Fin m, (ε (e (.inl i)) : ℂ)) + ∑ i : Fin k, (ε (e (.inr i)) : ℂ) * Complex.I :=
    (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm.trans (by simp [Fintype.sum_sum_type, hzL, hzR])
  have hf (ε : Fin n → ℤ) (hε : ε ∈ S) : f ε ∈ T := by
    let u : ℤ := ∑ i : Fin m, ε (e (.inl i)); let v : ℤ := ∑ i : Fin k, ε (e (.inr i))
    have hu : |(u : ℝ)| ≤ √(2 : ℝ) := by rw [← show (∑ i, (ε i : ℂ) * z i).re = (u : ℝ) by rw [hsum]; simp [u, Complex.add_re, Complex.re_sum, Complex.mul_re]]; exact (Complex.abs_re_le_norm _).trans hε.2
    have hv : |(v : ℝ)| ≤ √(2 : ℝ) := by rw [← show (∑ i, (ε i : ℂ) * z i).im = (v : ℝ) by rw [hsum]; simp [v, Complex.add_im, Complex.im_sum, Complex.mul_im]]; exact (Complex.abs_im_le_norm _).trans hε.2
    obtain ⟨hl, hr⟩ := ias u hu; obtain ⟨hl', hr'⟩ := ias v hv
    exact Set.mk_mem_prod (pm m _ (fun i => hε.1 _) hl hr) (pm k _ (fun i => hε.1 _) hl' hr')
  have hinj : Set.InjOn f S := fun ε hε δ hδ heq => by
    have hL := ppi (fun i : Fin m => hε.1 (e (.inl i))) (fun i : Fin m => hδ.1 (e (.inl i))) (congrArg Prod.fst heq)
    have hR := ppi (fun i : Fin k => hε.1 (e (.inr i))) (fun i : Fin k => hδ.1 (e (.inr i))) (congrArg Prod.snd heq)
    funext i; obtain ⟨j, rfl⟩ := e.surjective i; cases j with | inl j => exact congrFun hL j | inr j => exact congrFun hR j
  exact (Set.ncard_le_ncard_of_injOn f hf hinj ((ms m).finite_toSet.prod (ms k).finite_toSet)).trans_eq (by simp [T, Set.ncard_prod])

theorem OMA.solution : type_of% @Erdos395.erdos_395.variants.sharp := by
  refine ⟨12, fun n hn => ?_⟩
  let j := n / 4
  let r := n % 4
  have he : 4*j+r = n := by omega
  obtain ⟨z,hz,hc⟩ := csb (2*j) (2*j+r) n (by omega)
  refine ⟨z,hz,(div_le_div_iff₀ (by positivity) (by positivity)).2 ?_⟩
  have hl : #(ms (2*j)) ≤ 2 * Nat.centralBinom j := by simpa using layers j 0
  have b : signedSumCount z √2 * n ≤ 12 * 2^n := by
    calc
      _ ≤ (2 * Nat.centralBinom j) * (2 * (2^r * Nat.centralBinom j)) * (3*(2*j+1)) :=
        Nat.mul_le_mul (hc.trans (Nat.mul_le_mul hl (layers j r))) (by omega)
      _ = 12 * 2^r * ((2*j+1) * (Nat.centralBinom j)^2) := by ring
      _ ≤ 12 * 2^r * 16^j := Nat.mul_le_mul_left _ (cp j)
      _ = _ := by
        rw [show 16 = 2^4 by decide, ← pow_mul, mul_assoc, ← pow_add, add_comm r, he]
  exact_mod_cast b

end
