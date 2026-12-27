import OMAReductions.R_Erdos373_erdos_373_variants_suranyi_R1_H3_R1
import Mathlib

-- Credit: @PythonProgrammer77
/-! Farhi’s divisibility for consecutive integers follows by finite differences.
The proof allocates divisors of the lcm among the terms using coprime factors. -/

open Finset
private theorem interval_dvd_common (a k L : ℕ) (h : ∀ i ≤ k, a+i ∣ L) :
    a.ascFactorial (k+1) ∣ L * k.factorial := by
  induction k generalizing a with
  | zero => simpa [Nat.ascFactorial] using h 0 (by omega)
  | succ k ih =>
    have left := ih a (fun i hi => h i (by omega))
    have right := ih (a+1) (fun i hi => by
      simpa only [Nat.add_assoc, Nat.add_comm 1 i] using h (i+1) (by omega))
    have h1 : a.ascFactorial (k+2) ∣ (L*k.factorial)*(a+(k+1)) := by
      rw [Nat.ascFactorial_succ]
      simpa only [Nat.mul_comm (a+(k+1))] using
        (Nat.mul_dvd_mul_right left (a+(k+1)))
    have h2 : a.ascFactorial (k+2) ∣ (L*k.factorial)*a := by
      rw [Nat.ascFactorial_succ, ← Nat.succ_ascFactorial a (k+1)]
      simpa only [Nat.mul_comm a] using (Nat.mul_dvd_mul_right right a)
    have hdiff := Nat.dvd_sub h1 h2
    rw [← Nat.mul_sub, Nat.add_sub_cancel_left] at hdiff
    simpa only [Nat.factorial_succ, Nat.mul_assoc, Nat.mul_comm (k+1)] using hdiff


private theorem split_lcm (s : Finset ℕ) (v : ℕ → ℕ) (hs : ∀ i ∈ s, v i ≠ 0)
    (M : ℕ) (hM : M ∣ s.lcm v) :
    ∃ d : ℕ → ℕ, (∀ i ∈ s, d i ∣ v i) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → (d i).Coprime (d j)) ∧ ∏ i ∈ s, d i = M := by
  induction s using Finset.induction_on generalizing M with
  | empty =>
    have h : M = 1 := Nat.dvd_one.mp (by simpa using hM)
    exact ⟨fun _ => 1, by simp, by simp, by simp [h]⟩
  | @insert t s ht ih =>
    let L := s.lcm v
    let U := Nat.factorizationLCMLeft (v t) L
    let V := Nat.factorizationLCMRight (v t) L
    have hs' : ∀ i ∈ s, v i ≠ 0 := fun i hi => hs i (mem_insert_of_mem hi)
    have hL : L ≠ 0 := Finset.lcm_ne_zero_iff.mpr hs'
    have hUV : U * V = (v t).lcm L :=
      Nat.factorizationLCMLeft_mul_factorizationLCMRight (hs t (mem_insert_self _ _)) hL
    have hc : U.Coprime V := Nat.coprime_factorizationLCMLeft_factorizationLCMRight _ _
    have hd : M ∣ U * V := by
      rw [hUV]
      rw [Finset.lcm_insert, lcm_eq_nat_lcm] at hM
      exact hM
    let X := M.gcd U
    let Y := M.gcd V
    have hXY : X * Y = M := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hc).mpr hd
    have hXL : X ∣ v t := (Nat.gcd_dvd_right M U).trans
      (Nat.factorizationLCMLeft_dvd_left _ _)
    have hYL : Y ∣ L := (Nat.gcd_dvd_right M V).trans
      (Nat.factorizationLCMRight_dvd_right _ _)
    obtain ⟨d, hdiv, hcop, hprod⟩ := ih hs' Y hYL
    have hcross (j : ℕ) (hj : j ∈ s) : X.Coprime (d j) := by
      have hjY : d j ∣ Y := hprod ▸ Finset.dvd_prod_of_mem d hj
      exact (hc.of_dvd_left (Nat.gcd_dvd_right M U)).of_dvd_right
        (hjY.trans (Nat.gcd_dvd_right M V))
    let part := fun i => if i = t then X else d i
    have hrest (i : ℕ) (hi : i ∈ s) : part i = d i := by
      simp [part, show i ≠ t from fun h => ht (h ▸ hi)]
    have hfirst : part t = X := by simp [part]
    refine ⟨part, ?_, ?_, ?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · simpa only [hfirst] using hXL
      · simpa only [hrest i hi] using hdiv i hi
    · intro i hi j hj hij
      by_cases hit : i = t
      · subst i
        have hjs : j ∈ s := mem_of_mem_insert_of_ne hj hij.symm
        simpa only [hfirst, hrest j hjs] using hcross j hjs
      have his : i ∈ s := mem_of_mem_insert_of_ne hi hit
      by_cases hjt : j = t
      · subst j
        simpa only [hfirst, hrest i his] using (hcross i his).symm
      have hjs : j ∈ s := mem_of_mem_insert_of_ne hj hjt
      simpa only [hrest i his, hrest j hjs] using hcop i his j hjs hij
    · rw [prod_insert ht, hfirst, prod_congr rfl hrest, hprod, hXY]

private theorem decompose_interval (a k : ℕ) (ha : 0 < a) (hk : 0 < k) :
    ∃ d u : ℕ → ℕ, (∀ i < k, d i * u i = a+i) ∧
    (∀ i < k, ∀ j < k, i ≠ j → (d i).Coprime (d j)) ∧
    (∏ i ∈ range k, u i) = (k-1).factorial ∧
    (∏ i ∈ range k, d i) = a.ascFactorial k / (k-1).factorial := by
  let L := (range k).lcm (fun i => a+i)
  let M := a.ascFactorial k / (k-1).factorial
  have hfac : (k-1).factorial ∣ a.ascFactorial k :=
    (Nat.factorial_dvd_factorial (Nat.sub_le k 1)).trans (Nat.factorial_dvd_ascFactorial _ _)
  have hP : M * (k-1).factorial = a.ascFactorial k := Nat.div_mul_cancel hfac
  have hn : a.ascFactorial k ≠ 0  := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    exact (Nat.ascFactorial_pos a k).ne'
  have hM : M ≠ 0 := by intro h; rw [h, zero_mul] at hP; exact hn hP.symm
  have hl := interval_dvd_common a (k-1) L (fun i hi =>
    Finset.dvd_lcm (f := fun i => a+i) (mem_range.mpr (by omega)))
  rw [show k-1+1=k by omega] at hl
  have hdL : M ∣ L := (Nat.div_dvd_iff_dvd_mul hfac (Nat.factorial_pos _)).mpr
    (by simpa only [Nat.mul_comm (k-1).factorial] using hl)
  obtain ⟨d, hdiv, hcop, hd⟩ := split_lcm (range k) (fun i => a+i) (fun i _ => by omega) M hdL
  let u := fun i => (a+i) / d i
  have hterm (i : ℕ) (hi : i ∈ range k) : d i * u i = a+i :=
    Nat.mul_div_cancel' (hdiv i hi)
  have hmul : M * (∏ i ∈ range k, u i) = a.ascFactorial k := calc
    _ = ∏ i ∈ range k, d i * u i := by rw [← hd, prod_mul_distrib]
    _ = ∏ i ∈ range k, (a+i) := prod_congr rfl hterm
    _ = a.ascFactorial k := (Nat.ascFactorial_eq_prod_range _ _).symm
  refine ⟨d, u, fun i hi => hterm i (mem_range.mpr hi), ?_, ?_, hd⟩
  · exact fun i hi j hj => hcop i (mem_range.mpr hi) j (mem_range.mpr hj)
  · exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hM) (hmul.trans hP.symm)


theorem OMA.solution : OMA.R_Erdos373_erdos_373_variants_suranyi_R1_H3_R1.H1 := by
  intro a k ha hk
  exact decompose_interval a k ha hk
