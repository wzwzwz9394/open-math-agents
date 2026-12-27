import OMAReductions.R_Erdos1093_erdos_1093_parts_ii_R1_H1_R1

-- Credit: @PythonProgrammer77

/-! The single marked identity below is from @BulletproofXXII's formalization
of Lemma 2 of Erdős, Lacampagne and Selfridge, Math. Comp. 61 (1993),
in Erdos1093.erdos_1093.parts.i.R1.H2.R1. Marking a second position
gives joint divisibility, and the trinomial expansion bounds the result. -/

private def quota (k i : ℕ) : ℕ := k * (k - 1).choose i

private theorem marked_binomial (n k i : ℕ) (hi : i < k) :
    n.choose k * quota k i =
      (n - i) * (n.choose i * (n - i - 1).choose (k - i - 1)) := by
  have left := Nat.choose_mul_succ_eq (k - 1) i
  rw [show k - 1 + 1 = k by omega] at left
  have right := Nat.choose_mul (n := n - i) (k := k - i) (s := 1) (by omega)
  simp only [Nat.choose_one_right] at right
  calc
    n.choose k * quota k i = n.choose k * (k.choose i * (k - i)) := by
      unfold quota
      rw [← left, Nat.mul_comm k]
    _ = (n.choose i * (n - i).choose (k - i)) * (k - i) := by
      rw [← Nat.mul_assoc, Nat.choose_mul hi.le]
    _ = n.choose i * ((n - i) * (n - i - 1).choose (k - i - 1)) := by
      rw [Nat.mul_assoc, right]
    _ = _ := by ring


/-- The product of two consecutive marked-position coefficients is a
three-block multinomial coefficient with two distinguished elements. -/
private theorem two_marked (n k i j : ℕ) (hkn : k ≤ n) (hij : i < j) (hjk : j < k) :
    (n-i)*(n-j) ∣ n.choose k * (quota k i * quota (k-i-1) (j-i-1)) := by
  have h₁ := marked_binomial n k i (by omega)
  have h₂ := marked_binomial (n-i-1) (k-i-1) (j-i-1) (by omega)
  have he : n-i-1-(j-i-1) = n-j := by omega
  rw [he] at h₂
  refine ⟨n.choose i * ((n-i-1).choose (j-i-1) * (n-i-1-(j-i-1)-1).choose (k-i-1-(j-i-1)-1)), ?_⟩
  calc
    n.choose k * (quota k i * quota (k-i-1) (j-i-1)) =
        (n-i) * n.choose i * ((n-i-1).choose (k-i-1) * quota (k-i-1) (j-i-1)) := by
          rw [← Nat.mul_assoc, h₁]; ring
    _ = _ := by rw [h₂]; simp only [he]; ring

private theorem single_factorial (k i : ℕ) (hi : i < k) :
    quota k i * (i.factorial * (k-i-1).factorial) = k.factorial := by
  have hc := Nat.choose_mul_factorial_mul_factorial (n := k-1) (k := i) (by omega)
  rw [show k-1-i = k-i-1 by omega] at hc
  calc
    _ = k * (((k-1).choose i * i.factorial) * (k-i-1).factorial) := by unfold quota; ring
    _ = k.factorial := by rw [hc]; simpa only [show k-1+1=k by omega] using (Nat.factorial_succ (k-1)).symm

private theorem two_factorial (k i j : ℕ) (hij : i < j) (hjk : j < k) :
    quota k i * quota (k-i-1) (j-i-1) ∣ k.factorial := by
  have h₁ := single_factorial k i (by omega)
  have h₂ := single_factorial (k-i-1) (j-i-1) (by omega)
  refine ⟨i.factorial * ((j-i-1).factorial * (k-i-1-(j-i-1)-1).factorial), ?_⟩
  rw [← h₁, ← h₂]; ring

private theorem joint_iff {n k i j : ℕ} (hkn : k ≤ n) (hij : i < j) (hjk : j < k)
    (rough : ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p) :
    (n-i ∈ Nat.smoothNumbers (k+1) ∧ n-j ∈ Nat.smoothNumbers (k+1)) ↔
      (n-i)*(n-j) ∣ quota k i * quota (k-i-1) (j-i-1) := by
  constructor
  · rintro ⟨hi,hj⟩
    have hc : ((n-i)*(n-j)).Coprime (n.choose k) := by
      apply Nat.coprime_of_dvd
      intro p hp hpm hpc
      have hlt := rough p hp hpc
      rcases hp.dvd_mul.mp hpm with h | h
      · have := Nat.mem_smoothNumbers'.mp hi p hp h; omega
      · have := Nat.mem_smoothNumbers'.mp hj p hp h; omega
    exact hc.dvd_mul_left.mp (two_marked n k i j hkn hij hjk)
  · intro hd
    have hf := hd.trans (two_factorial k i j hij hjk)
    have smooth (s : ℕ) (hs : s ∣ (n-i)*(n-j)) : s ∈ Nat.smoothNumbers (k+1) := by
      apply Nat.mem_smoothNumbers'.mpr
      intro p hp hps
      have h := hp.dvd_factorial.mp ((hps.trans hs).trans hf)
      omega
    exact ⟨smooth _ (dvd_mul_right _ _), smooth _ (dvd_mul_left _ _)⟩

/-- A single term of the trinomial expansion at (1,1,1). -/
private theorem two_choose_le_three_pow (s i t : ℕ) (hi : i ≤ s) :
    s.choose i * (s-i).choose t ≤ 3^s := by
  have ht := Nat.choose_le_two_pow (s-i) t
  have hsum := Finset.single_le_sum (f := fun h => (1 : ℕ)^h * 2^(s-h) * s.choose h)
    (fun h _ => Nat.zero_le _) (Finset.mem_range.mpr (show i < s+1 by omega))
  calc
    s.choose i * (s-i).choose t ≤ s.choose i * 2^(s-i) := Nat.mul_le_mul_left _ ht
    _ = 1^i * 2^(s-i) * s.choose i := by simp [mul_comm]
    _ ≤ ∑ h ∈ Finset.range (s+1), (1 : ℕ)^h * 2^(s-h) * s.choose h := hsum
    _ = 3^s := (add_pow (1 : ℕ) 2 s).symm

private theorem quota_bound (k i j : ℕ) (hij : i < j) (hjk : j < k) :
    quota k i * quota (k-i-1) (j-i-1) ≤ k*(k-1)*3^(k-2) := by
  have hr := Nat.choose_mul_succ_eq (k-2) i
  rw [show k-2+1 = k-1 by omega, show k-1-i=k-i-1 by omega] at hr
  have hb := two_choose_le_three_pow (k-2) i (j-i-1) (by omega)
  rw [show k-2-i=k-i-1-1 by omega] at hb
  calc
    _ = k * ((k-1).choose i * (k-i-1)) * (k-i-1-1).choose (j-i-1) := by unfold quota; ring
    _ = (k*(k-1)) * ((k-2).choose i * (k-i-1-1).choose (j-i-1)) := by rw [← hr]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ hb


theorem OMA.solution : OMA.R_Erdos1093_erdos_1093_parts_ii_R1_H1_R1.H1 := by
  intro n k i j hkn hij hjk rough
  exact ⟨joint_iff hkn hij hjk rough, quota_bound k i j hij hjk⟩
