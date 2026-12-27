import OMAStatements.S_oeis_a216359
import Mathlib

open OMA.S_oeis_a216359 PowerSeries Finset
noncomputable section
def b (t : ℤ) : ℤ → ℚ | .ofNat k => gchoose t k | _ => 0
theorem b0 (t k : ℤ) : b (t+1) k = b t k+b t (k-1) ∧ t*b (t-1) (k-1) = k*b t k ∧ b t 0 = 1 := by
  have o t : b t 0 = 1 := by
    change gchoose t 0 = 1
    simp [gchoose]
  obtain (_|j)|j := k
  · change b _ 0 = b _ 0+0 ∧ _*0 = 0*_ ∧ _
    simp [o]
  · have := congrArg (Polynomial.eval (t:ℚ)) (descPochhammer_succ_right ℚ j)
    simp [b,gchoose,Nat.factorial_succ,descPochhammer_succ_left] at this ⊢
    field_simp
    grind
  · change 0 = 0+0 ∧ _*0 = _*0 ∧ _
    simp [o]
theorem k0 {t k : ℤ} (h : k < 0) : b t k = 0 := by
  obtain k|k := k
  · grind
  · rfl
def K t k l := b t k*b t l-2*b (t-1) (k-1)*b t l+b t k*b (t-1) (l-1)
theorem K0 t k l : K (t+1) k l = K t k l+K t (k-1) l+K t k (l-1)+K t (k-1) (l-1) := by
  grind [K,b0 t k,b0 t l,b0 (t-1) (k-1),b0 (t-1) (l-1)]
theorem K1 t k l : t*K t k l = (t-2*k+l)*b t k*b t l := by
  grind [K,b0 t k,b0 t l]
theorem b1 (k : ℤ) : b 0 k = if k = 0 then 1 else 0 := by
  have := b0 0 k
  simp at this
  grind
theorem K2 (n : ℤ) (k : ℕ) : K (0-n+3*k) k (n-k) = if k = 0 then if n = 0 then 1 else 0 else 0 := by
  by_cases h : 0-n+3*(k:ℤ) = 0 <;> grind [K,b1,k0,K1 (0-n+3*k) k (n-k),Int.cast_eq_zero (α:=ℚ) (n:=0-n+3*k)]
theorem k1 (t k l : ℤ) (h : k < 0 ∨ l < 0) : K t k l = 0 := by grind [K,k0]
def S (N : ℕ) (n r : ℤ) := ∑ k ∈ range N, K (r-n+3*k) k (n-k)
theorem G (N : ℕ) (n r : ℤ) (h : n < N) : S N n (r+1) = S N n r+S N (n-1) (r+2)+S N (n-1) (r-1)+S N (n-2) (r+1) := by
  have p := sum_range_succ (fun k : ℕ => K (r-n+3*k) (k-1) (n-k)+K (r-n+3*k) (k-1) (n-k-1)) N
  rw [sum_range_succ',k1 _ _ (n-N) (by grind),k1 _ _ (n-N-1) (by grind)] at p
  simp [k1] at p
  simp_rw [S,show ∀k:ℕ, r+1-n+3*k=r-n+3*k+1 by grind,K0]
  ring_nf at *
  simp only [sum_add_distrib] at *
  linarith
def c (p : ℚ⟦X⟧) (n : ℤ) := (HahnSeries.ofPowerSeries ℤ ℚ p).coeff n
theorem OMA.solution : type_of% @OMA.S_oeis_a216359.main := by
  intro A h e n g
  obtain ⟨u,rfl⟩ : IsUnit A := isUnit_iff_constantCoeff.2 (by simp [h])
  have M (m : ℕ) : m ≤ n+1 → ∀ i r : ℤ, i < m → c ↑(u^r) i = S (n+1) i r := by
    induction' m with m d
    · intro _ i r l
      rw [S,sum_eq_zero fun k _ => k1 _ _ _ (by grind)]
      simp_all [c,PowerSeries.coeff_coe]
    intro o i r l
    have D (r : ℤ) : c ↑(u^(r+1)) i-S (n+1) i (r+1) = c ↑(u^r) i-S (n+1) i r := by
      have := congrArg (c · i) (show (↑(u^(r+1)):ℚ⟦X⟧) = ↑(u^r)+X*(↑(u^(r+2))+↑(u^(r-1))+X*↑(u^(r+1))) by
        obtain ⟨s,rfl⟩ : ∃ s, r = s+1 := ⟨r-1,by ring⟩
        simp [add_assoc,zpow_add]
        linear_combination (↑(u^s):ℚ⟦X⟧)*e)
      simp only [c] at d ⊢
      simp [c,HahnSeries.coeff_single_mul] at this
      rw [this,G _ _ _ (by grind),d (by grind) (i-1) _ (by grind),d (by grind) (i-1) _ (by grind),d (by grind) (i-1-1) _ (by grind)]
      ring_nf
    rw [← sub_eq_zero]
    refine r.induction_on ?_ (fun r h => by rw [D,h]) fun r h => by rw [← D]; simp_all
    simp_rw [S,K2]
    simp [c,HahnSeries.coeff_one]
    grind
  have := M (n+1) le_rfl n 1 (by simp)
  simp [c,LaurentSeries.coeff_coe_powerSeries,S] at this
  rw [this]
  refine sum_congr rfl fun k l => ?_
  have := K1 (-n+3*k+1) k (n-k:ℕ)
  rw [show 1-(n:ℤ)+3*k = -n+3*k+1 by ring,show (n:ℤ)-k = (n-k:ℕ) by grind,eq_div_iff (by norm_cast; omega),mul_comm,this]
  change _*gchoose _ _*gchoose _ _ = _
  push_cast [show k ≤ n by grind]
  ring
end
