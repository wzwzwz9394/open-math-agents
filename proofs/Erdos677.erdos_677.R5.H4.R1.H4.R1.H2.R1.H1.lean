import OMAReductions.R_Erdos677_erdos_677_R5_H4_R1_H4_R1_H2_R1

namespace OMA.P_Erdos677_H1

private def isPrimeB (n : ℕ) : Bool :=
  if n < 2 then false
  else
    let rec go (d : ℕ) (fuel : ℕ) : Bool :=
      match fuel with
      | 0 => true
      | fuel' + 1 =>
        if d * d > n then true
        else if n % d == 0 then false
        else go (d + 1) fuel'
    go 2 n

private lemma prime_of_isPrimeB {n : ℕ} (h : isPrimeB n = true) : n.Prime := by
  have hn2 : 2 ≤ n := by
    unfold isPrimeB at h
    by_contra hlt
    rw [if_pos (by omega)] at h
    exact Bool.false_ne_true h
  by_contra hnp
  have hex : ∃ d, 2 ≤ d ∧ d * d ≤ n ∧ d ∣ n := by
    let d := n.minFac
    have hd_prime : d.Prime := Nat.minFac_prime (by omega)
    have hd_dvd : d ∣ n := Nat.minFac_dvd n
    have hd_ne : d ≠ n := fun heq => hnp (heq ▸ hd_prime)
    have hsq_le : d * d ≤ n := by
      have hq_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) hd_prime.pos
      have hq_ne1 : n / d ≠ 1 := by
        intro h1
        have := Nat.mul_div_cancel' hd_dvd
        rw [h1, mul_one] at this
        exact hd_ne this
      have hq_ge : d ≤ n / d := by
        have hdvd_q : (n / d).minFac ∣ n := (Nat.minFac_dvd _).trans (Nat.div_dvd_of_dvd hd_dvd)
        have hq_min : d ≤ (n / d).minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime hq_ne1).two_le hdvd_q
        exact hq_min.trans (Nat.minFac_le hq_pos)
      calc d * d ≤ d * (n / d) := Nat.mul_le_mul_left d hq_ge
        _ = n := Nat.mul_div_cancel' hd_dvd
    exact ⟨d, hd_prime.two_le, hsq_le, hd_dvd⟩
  rcases hex with ⟨d₀, hd₀2, hd₀sq, hd₀dvd⟩
  unfold isPrimeB at h
  rw [if_neg (by omega)] at h
  have hgo_false : ∀ a fuel, 2 ≤ a → a ≤ d₀ → d₀ - a < fuel →
      isPrimeB.go n a fuel = false := by
    intro a fuel
    induction fuel generalizing a with
    | zero => intro _ _ hlt; omega
    | succ fuel' ih =>
      intro ha2 had hlt
      dsimp [isPrimeB.go]
      have hnotgt : ¬ (a * a > n) := by nlinarith
      rw [if_neg hnotgt]
      by_cases hdiv : n % a == 0
      · rw [if_pos hdiv]
      · rw [if_neg hdiv]
        have hne : a ≠ d₀ := by
          intro heq
          rw [heq] at hdiv
          have : n % d₀ == 0 := by simp [Nat.mod_eq_zero_of_dvd hd₀dvd]
          exact hdiv this
        exact ih (a + 1) (by omega) (by omega) (by omega)
  have hd₀_le : d₀ ≤ n := by nlinarith
  have hf := hgo_false 2 n (by omega) hd₀2 (by omega)
  rw [hf] at h
  exact Bool.false_ne_true h

private def hasPrimeNext14 (m : ℕ) : Bool :=
  (List.range 14).any (fun d => isPrimeB (m + 1 + d))

private def checkNext14 : ℕ → Bool
  | 0 => hasPrimeNext14 0
  | m + 1 => hasPrimeNext14 (m + 1) && checkNext14 m

set_option maxRecDepth 4000 in
private lemma checkNext14_300 : checkNext14 300 = true := by decide

private lemma exists_prime_next14 {m : ℕ} (hm : m ≤ 300) :
    ∃ p, m < p ∧ p ≤ m + 14 ∧ p.Prime := by
  have h : hasPrimeNext14 m = true := by
    have haux : ∀ B, checkNext14 B = true → m ≤ B → hasPrimeNext14 m = true := by
      intro B
      induction B with
      | zero => intro hB hm0; rw [Nat.le_zero.mp hm0]; exact hB
      | succ B ih =>
        intro hB hle
        unfold checkNext14 at hB
        rw [Bool.and_eq_true] at hB
        by_cases heq : m = B + 1
        · subst heq; exact hB.1
        · exact ih hB.2 (by omega)
    exact haux 300 checkNext14_300 hm
  unfold hasPrimeNext14 at h
  rw [List.any_eq_true] at h
  rcases h with ⟨d, hd, hdp⟩
  have hd14 : d < 14 := List.mem_range.mp hd
  exact ⟨m + 1 + d, by omega, by omega, prime_of_isPrimeB hdp⟩

private lemma not_prime_dvd_finset_lcm {s : Finset ℕ} {p : ℕ} (hp : p.Prime)
    (hs : ∀ x ∈ s, 0 < x ∧ x < p) : ¬ p ∣ s.lcm id := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.lcm_empty, Nat.dvd_one]
    exact hp.ne_one
  | @insert a t hat ih =>
    have ha := hs a (Finset.mem_insert_self a t)
    have ht : ∀ x ∈ t, 0 < x ∧ x < p := fun x hx => hs x (Finset.mem_insert_of_mem hx)
    have hih := ih ht
    rw [Finset.lcm_insert]
    change ¬ p ∣ GCDMonoid.lcm a (t.lcm id)
    have hlcm_eq : GCDMonoid.lcm a (t.lcm id) = Nat.lcm a (t.lcm id) :=
      Nat.dvd_antisymm
        (lcm_dvd (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _))
        (Nat.lcm_dvd (dvd_lcm_left _ _) (dvd_lcm_right _ _))
    rw [hlcm_eq]
    intro hdvd
    have hmul : p ∣ a * t.lcm id := hdvd.trans (Nat.lcm_dvd_mul a (t.lcm id))
    rcases hp.dvd_mul.mp hmul with hpa | hpt
    · exact Nat.not_dvd_of_pos_of_lt ha.1 ha.2 hpa
    · exact hih hpt

private def lcmInt (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => Nat.lcm (lcmInt m k) (m + k + 1)

private lemma lcmInt_eq_lcmInterval (m k : ℕ) : lcmInt m k = Finset.lcmInterval m k := by
  induction k with
  | zero =>
    simp [lcmInt, Finset.lcmInterval]
  | succ k ih =>
    rw [lcmInt, ih]
    unfold Finset.lcmInterval
    have hIoc : Finset.Ioc m (m + (k + 1)) = insert (m + k + 1) (Finset.Ioc m (m + k)) := by
      ext x
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    rw [hIoc, Finset.lcm_insert, id_eq]
    have hlcm_eq : GCDMonoid.lcm (m + k + 1) ((Finset.Ioc m (m + k)).lcm id) =
        Nat.lcm (m + k + 1) ((Finset.Ioc m (m + k)).lcm id) :=
      Nat.dvd_antisymm
        (lcm_dvd (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _))
        (Nat.lcm_dvd (dvd_lcm_left _ _) (dvd_lcm_right _ _))
    rw [hlcm_eq, Nat.lcm_comm]

private def checkRuns (k : ℕ) : ℕ → ℕ → ℕ → List ℕ → Bool
  | _, _, _, [] => true
  | prev, rmin, rmax, x :: xs =>
    let v := lcmInt x k
    if v < prev then false
    else if v == prev then
      let rmin' := min rmin x
      let rmax' := max rmax x
      if rmax' - rmin' < k then checkRuns k prev rmin' rmax' xs else false
    else
      checkRuns k v x x xs

private lemma checkRuns_spec (k : ℕ) (hk : 0 < k) :
    ∀ (L : List ℕ) (prev rmin rmax : ℕ),
      rmax - rmin < k →
      checkRuns k prev rmin rmax L = true →
      (∀ x ∈ L, prev ≤ lcmInt x k) ∧
      (∃ a b, a ≤ rmin ∧ rmax ≤ b ∧ b - a < k ∧
        ∀ x ∈ L, lcmInt x k = prev → a ≤ x ∧ x ≤ b) ∧
      (∀ x ∈ L, ∀ y ∈ L, lcmInt x k = lcmInt y k → x - y < k) := by
  intro L
  induction L with
  | nil =>
    intro prev rmin rmax hdiam _
    refine ⟨?_, ?_, ?_⟩
    · intro _ h; cases h
    · exact ⟨rmin, rmax, le_rfl, le_rfl, hdiam, fun _ h => by cases h⟩
    · intro _ h; cases h
  | cons z zs ih =>
    intro prev rmin rmax hdiam hchk
    dsimp [checkRuns] at hchk
    by_cases hlt : lcmInt z k < prev
    · rw [if_pos hlt] at hchk; exact absurd hchk Bool.false_ne_true
    · rw [if_neg hlt] at hchk
      by_cases heq : lcmInt z k = prev
      · have hbeq : (lcmInt z k == prev) = true := beq_iff_eq.mpr heq
        rw [if_pos hbeq] at hchk
        by_cases hd' : max rmax z - min rmin z < k
        · rw [if_pos hd'] at hchk
          obtain ⟨hge, ⟨a, b, ha, hb, hba, hrun⟩, hpair⟩ := ih prev (min rmin z) (max rmax z) hd' hchk
          refine ⟨?_, ?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · omega
            · exact hge x hx'
          · refine ⟨a, b, le_trans ha (min_le_left _ _), le_trans (le_max_left _ _) hb, hba, ?_⟩
            intro x hx hxv
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact ⟨le_trans ha (min_le_right _ _), le_trans (le_max_right _ _) hb⟩
            · exact hrun x hx' hxv
          · intro x hx y hy hxy
            have hz_in : a ≤ z ∧ z ≤ b :=
              ⟨le_trans ha (min_le_right _ _), le_trans (le_max_right _ _) hb⟩
            rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
            · omega
            · have hy_in := hrun y hy' (hxy.symm.trans heq)
              omega
            · have hx_in := hrun x hx' (hxy.trans heq)
              omega
            · exact hpair x hx' y hy' hxy
        · rw [if_neg hd'] at hchk; exact absurd hchk Bool.false_ne_true
      · have hbeq : (lcmInt z k == prev) = false := beq_false_of_ne heq
        rw [hbeq] at hchk
        simp only [Bool.false_eq_true, ↓reduceIte] at hchk
        have hgt : prev < lcmInt z k := by omega
        obtain ⟨hge, ⟨a, b, ha, hb, hba, hrun⟩, hpair⟩ := ih (lcmInt z k) z z (by omega) hchk
        refine ⟨?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · have := hge x hx'; omega
        · refine ⟨rmin, rmax, le_rfl, le_rfl, hdiam, ?_⟩
          intro x hx hxv
          rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · have := hge x hx'; omega
        · intro x hx y hy hxy
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · omega
          · have hy_in := hrun y hy' hxy.symm
            omega
          · have hx_in := hrun x hx' hxy
            omega
          · exact hpair x hx' y hy' hxy

private def seenMask : List ℕ → ℕ
  | [] => 0
  | x :: xs => seenMask xs ||| (1 <<< x)

private lemma mem_of_testBit_seenMask {L : List ℕ} {m : ℕ}
    (h : (seenMask L).testBit m = true) : m ∈ L := by
  induction L with
  | nil => simp [seenMask] at h
  | cons x xs ih =>
    simp only [seenMask, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with hxs | hx
    · exact List.mem_cons_of_mem x (ih hxs)
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hx
      rcases hx with ⟨hxm, h1⟩
      have hzero : m - x = 0 := by
        by_contra hne
        have hge1 : 1 ≤ m - x := by omega
        have : Nat.testBit 1 (m - x) = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]
          have hpow : 2 ≤ 2 ^ (m - x) := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (m - x) := Nat.pow_le_pow_right (by omega) hge1
          rw [Nat.div_eq_of_lt (by omega)]
          rfl
        rw [this] at h1
        exact Bool.false_ne_true h1
      rw [show m = x by omega]
      exact List.mem_cons_self

private def checkOrd (k lo : ℕ) (L : List ℕ) : Bool :=
  (seenMask L == ((1 <<< (301 - lo)) - 1) <<< lo) && checkRuns k 0 0 0 L

private lemma checkOrd_spec {k lo : ℕ} {L : List ℕ} (hk : 0 < k) (hlo : lo ≤ 300)
    (h : checkOrd k lo L = true) (m n : ℕ) (hmlo : lo ≤ m) (hm300 : m ≤ 300)
    (hnlo : lo ≤ n) (hn300 : n ≤ 300) (heq : lcmInt m k = lcmInt n k) :
    m - n < k := by
  unfold checkOrd at h
  rw [Bool.and_eq_true, beq_iff_eq] at h
  have hmem : ∀ x, lo ≤ x → x ≤ 300 → x ∈ L := by
    intro x hxlo hx300
    apply mem_of_testBit_seenMask
    rw [h.1, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hxlo, ?_⟩
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    omega
  have hmL := hmem m hmlo hm300
  have hnL := hmem n hnlo hn300
  exact (checkRuns_spec k hk L 0 0 0 hk h.2).2.2 m hmL n hnL heq

private def ord_2 : List ℕ := [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300]
private def ord_3 : List ℕ := [5, 4, 7, 6, 9, 8, 11, 13, 10, 15, 12, 17, 14, 19, 16, 21, 23, 18, 25, 20, 27, 22, 29, 24, 31, 33, 26, 35, 28, 37, 30, 39, 32, 41, 43, 34, 45, 36, 47, 38, 49, 40, 51, 53, 42, 55, 44, 57, 46, 59, 48, 61, 63, 50, 65, 52, 67, 54, 69, 71, 56, 73, 58, 75, 60, 77, 62, 79, 81, 64, 83, 66, 85, 68, 87, 70, 89, 91, 72, 93, 74, 95, 76, 97, 78, 99, 101, 80, 103, 82, 105, 84, 107, 86, 109, 111, 88, 113, 90, 115, 92, 117, 94, 119, 121, 96, 123, 98, 125, 100, 127, 129, 102, 131, 104, 133, 106, 135, 108, 137, 139, 110, 141, 112, 143, 114, 145, 116, 147, 149, 118, 151, 120, 153, 122, 155, 124, 157, 159, 126, 161, 128, 163, 130, 165, 132, 167, 169, 134, 171, 136, 173, 138, 175, 140, 177, 179, 142, 181, 144, 183, 146, 185, 148, 187, 189, 150, 191, 152, 193, 154, 195, 197, 156, 199, 158, 201, 160, 203, 162, 205, 207, 164, 209, 166, 211, 168, 213, 170, 215, 217, 172, 219, 174, 221, 176, 223, 178, 225, 227, 180, 229, 182, 231, 184, 233, 186, 235, 237, 188, 239, 190, 241, 192, 243, 194, 245, 247, 196, 249, 198, 251, 200, 253, 255, 202, 257, 204, 259, 206, 261, 208, 263, 265, 210, 267, 212, 269, 214, 271, 216, 273, 275, 218, 277, 220, 279, 222, 281, 224, 283, 285, 226, 287, 228, 289, 230, 291, 232, 293, 295, 234, 297, 236, 299, 238, 240, 242, 244, 246, 248, 250, 252, 254, 256, 258, 260, 262, 264, 266, 268, 270, 272, 274, 276, 278, 280, 282, 284, 286, 288, 290, 292, 294, 296, 298, 300]
private def ord_4 : List ℕ := [8, 6, 7, 11, 9, 10, 14, 12, 17, 13, 20, 15, 16, 23, 18, 19, 26, 21, 29, 22, 32, 24, 25, 35, 27, 28, 38, 30, 41, 31, 44, 33, 34, 47, 36, 37, 50, 39, 53, 40, 56, 42, 43, 59, 45, 46, 62, 48, 65, 49, 51, 68, 52, 71, 54, 55, 74, 57, 77, 58, 60, 80, 61, 83, 63, 64, 86, 66, 67, 89, 69, 92, 70, 95, 72, 73, 98, 75, 76, 101, 78, 104, 79, 107, 81, 82, 110, 84, 85, 113, 87, 116, 88, 119, 90, 91, 122, 93, 94, 125, 96, 128, 97, 131, 99, 100, 134, 102, 103, 137, 105, 140, 106, 108, 143, 109, 146, 111, 112, 149, 114, 152, 115, 117, 155, 118, 158, 120, 121, 161, 123, 124, 164, 126, 167, 127, 170, 129, 130, 173, 132, 133, 176, 135, 179, 136, 182, 138, 139, 185, 141, 142, 188, 144, 191, 145, 194, 147, 148, 197, 150, 151, 200, 153, 203, 154, 206, 156, 157, 209, 159, 160, 212, 162, 215, 163, 165, 218, 166, 221, 168, 169, 224, 171, 227, 172, 174, 230, 175, 233, 177, 178, 236, 180, 181, 239, 183, 242, 184, 245, 186, 187, 248, 189, 190, 251, 192, 254, 193, 257, 195, 196, 260, 198, 199, 263, 201, 266, 202, 269, 204, 205, 272, 207, 208, 275, 210, 278, 211, 281, 213, 214, 284, 216, 217, 287, 219, 290, 220, 222, 293, 223, 296, 225, 226, 299, 228, 229, 231, 232, 234, 235, 237, 238, 240, 241, 243, 244, 246, 247, 249, 250, 252, 253, 255, 256, 258, 259, 261, 262, 264, 265, 267, 268, 270, 271, 273, 274, 276, 277, 279, 280, 282, 283, 285, 286, 288, 289, 291, 292, 294, 295, 297, 298, 300]
private def ord_5 : List ℕ := [7, 11, 8, 9, 10, 13, 19, 14, 15, 17, 12, 16, 23, 20, 25, 22, 31, 21, 18, 29, 27, 35, 26, 28, 24, 37, 43, 32, 34, 47, 41, 33, 39, 38, 30, 40, 55, 49, 59, 44, 36, 53, 46, 51, 45, 50, 67, 52, 61, 42, 71, 56, 65, 58, 79, 63, 48, 62, 57, 83, 73, 64, 77, 54, 68, 91, 70, 75, 95, 85, 74, 69, 60, 76, 89, 103, 80, 107, 87, 82, 66, 97, 86, 115, 101, 88, 81, 119, 72, 92, 99, 94, 109, 127, 78, 113, 98, 131, 100, 93, 104, 139, 111, 121, 84, 106, 143, 125, 110, 112, 90, 151, 105, 133, 123, 116, 155, 118, 137, 96, 122, 163, 124, 167, 145, 117, 135, 102, 128, 149, 130, 175, 134, 179, 108, 136, 157, 147, 161, 140, 129, 187, 142, 114, 191, 146, 169, 148, 159, 199, 173, 120, 152, 203, 141, 154, 181, 126, 158, 211, 160, 185, 171, 215, 164, 132, 166, 153, 193, 223, 170, 197, 227, 172, 183, 138, 176, 235, 178, 205, 165, 144, 239, 209, 182, 195, 184, 247, 150, 188, 217, 251, 190, 221, 177, 194, 156, 207, 259, 196, 263, 229, 200, 202, 233, 162, 271, 189, 206, 219, 275, 208, 241, 168, 212, 245, 283, 214, 287, 174, 231, 218, 201, 253, 220, 295, 257, 224, 180, 299, 226, 243, 230, 265, 213, 232, 186, 269, 236, 238, 192, 255, 277, 242, 244, 281, 225, 198, 248, 250, 289, 267, 254, 293, 204, 256, 237, 260, 262, 210, 279, 266, 268, 216, 249, 272, 274, 291, 222, 278, 280, 261, 284, 228, 286, 290, 292, 234, 296, 273, 298, 240, 246, 285, 252, 258, 297, 264, 270, 276, 282, 288, 294, 300]
private def ord_6 : List ℕ := [9, 8, 14, 10, 11, 19, 12, 13, 15, 18, 16, 17, 24, 22, 20, 23, 21, 29, 34, 26, 27, 25, 39, 30, 31, 28, 35, 32, 44, 33, 38, 54, 36, 49, 37, 42, 43, 59, 40, 46, 41, 47, 50, 45, 51, 48, 64, 55, 74, 58, 69, 52, 79, 53, 62, 63, 56, 57, 66, 67, 60, 61, 70, 71, 94, 84, 65, 99, 75, 89, 68, 78, 72, 82, 73, 83, 76, 86, 114, 77, 87, 104, 90, 119, 80, 91, 81, 109, 95, 85, 98, 88, 134, 102, 103, 92, 93, 139, 124, 106, 107, 96, 97, 110, 129, 111, 100, 101, 115, 154, 118, 105, 159, 108, 122, 123, 144, 126, 112, 127, 113, 149, 130, 116, 131, 117, 174, 135, 120, 179, 121, 138, 164, 125, 142, 143, 128, 169, 146, 147, 194, 132, 133, 150, 151, 199, 136, 137, 155, 184, 140, 158, 141, 189, 162, 214, 163, 145, 166, 148, 219, 167, 170, 171, 152, 153, 204, 175, 156, 157, 178, 234, 209, 160, 161, 239, 182, 183, 165, 186, 187, 168, 190, 191, 224, 254, 172, 173, 195, 229, 259, 176, 198, 177, 202, 180, 203, 181, 206, 207, 185, 274, 244, 210, 211, 188, 279, 249, 215, 192, 193, 218, 196, 197, 222, 223, 294, 200, 226, 201, 264, 227, 299, 230, 269, 205, 231, 208, 235, 238, 212, 213, 242, 216, 243, 284, 217, 246, 247, 220, 289, 221, 250, 251, 225, 255, 228, 258, 232, 233, 262, 263, 236, 266, 237, 267, 240, 270, 241, 271, 275, 245, 278, 248, 282, 283, 252, 253, 286, 287, 256, 257, 290, 291, 260, 261, 295, 265, 298, 268, 272, 273, 276, 277, 280, 281, 285, 288, 292, 293, 296, 297, 300]
private def ord_7 : List ℕ := [9, 11, 13, 14, 10, 17, 19, 23, 15, 18, 12, 29, 16, 20, 21, 24, 26, 22, 25, 33, 27, 28, 38, 34, 35, 39, 31, 43, 32, 30, 41, 53, 44, 37, 49, 59, 47, 36, 45, 48, 42, 54, 50, 63, 40, 58, 51, 46, 69, 74, 65, 55, 83, 68, 57, 73, 62, 56, 89, 71, 61, 64, 79, 52, 77, 67, 78, 98, 93, 66, 60, 75, 113, 70, 99, 119, 95, 86, 81, 103, 84, 94, 80, 85, 88, 104, 101, 109, 87, 72, 107, 82, 91, 76, 143, 92, 123, 97, 134, 114, 90, 149, 129, 118, 110, 108, 133, 105, 128, 125, 139, 111, 131, 102, 122, 115, 173, 137, 117, 106, 158, 96, 124, 179, 138, 153, 121, 116, 100, 159, 127, 163, 155, 169, 154, 135, 164, 203, 161, 112, 146, 144, 126, 209, 141, 167, 148, 130, 194, 183, 145, 140, 147, 120, 189, 151, 174, 193, 188, 178, 233, 157, 142, 199, 185, 152, 170, 239, 132, 218, 168, 191, 165, 150, 136, 197, 213, 171, 182, 219, 198, 175, 223, 177, 263, 184, 162, 181, 229, 269, 215, 176, 166, 224, 187, 214, 221, 254, 156, 243, 227, 206, 195, 160, 249, 204, 293, 253, 201, 208, 299, 248, 234, 259, 205, 186, 207, 278, 238, 200, 245, 190, 172, 211, 251, 273, 230, 217, 257, 180, 228, 279, 212, 202, 283, 225, 258, 242, 289, 231, 210, 284, 275, 192, 235, 244, 237, 281, 196, 274, 241, 287, 222, 236, 247, 226, 266, 255, 264, 294, 268, 298, 261, 216, 265, 267, 220, 271, 260, 246, 290, 250, 277, 288, 272, 232, 285, 262, 291, 240, 295, 297, 270, 252, 296, 282, 256, 286, 276, 280, 292, 300]
private def ord_8 : List ℕ := [13, 14, 11, 12, 17, 19, 20, 16, 18, 22, 15, 23, 27, 34, 28, 24, 29, 21, 25, 32, 26, 37, 38, 33, 31, 41, 48, 43, 35, 30, 44, 39, 47, 62, 42, 49, 40, 52, 36, 55, 53, 46, 58, 59, 69, 50, 54, 64, 83, 45, 57, 67, 68, 56, 76, 63, 73, 51, 74, 97, 61, 77, 79, 65, 104, 82, 72, 60, 70, 71, 88, 89, 78, 118, 92, 94, 66, 84, 98, 80, 90, 87, 103, 85, 86, 107, 75, 93, 139, 109, 112, 91, 113, 99, 81, 95, 102, 132, 119, 125, 122, 111, 100, 124, 101, 108, 127, 128, 167, 106, 114, 133, 134, 117, 110, 96, 137, 153, 146, 115, 123, 142, 116, 143, 188, 148, 129, 121, 149, 105, 152, 160, 154, 174, 157, 202, 158, 138, 130, 131, 209, 163, 164, 144, 136, 169, 147, 120, 172, 140, 173, 181, 223, 178, 145, 126, 179, 182, 159, 184, 151, 162, 187, 244, 155, 135, 193, 168, 194, 197, 161, 199, 141, 203, 177, 166, 208, 170, 183, 212, 150, 272, 237, 214, 195, 175, 176, 217, 189, 218, 230, 156, 192, 224, 227, 185, 198, 293, 229, 258, 232, 233, 165, 190, 191, 204, 238, 216, 207, 239, 251, 196, 171, 242, 213, 200, 247, 248, 279, 205, 219, 206, 253, 265, 254, 180, 222, 257, 259, 211, 262, 228, 186, 263, 215, 268, 269, 234, 220, 221, 274, 286, 277, 226, 278, 243, 283, 201, 284, 249, 287, 235, 289, 236, 252, 292, 241, 210, 298, 299, 245, 264, 250, 267, 273, 256, 225, 260, 282, 231, 266, 300, 288, 271, 275, 294, 240, 297, 280, 281, 246, 290, 255, 295, 296, 261, 270, 276, 285, 291]
private def ord_9 : List ℕ := [13, 12, 19, 14, 15, 17, 16, 27, 23, 18, 20, 21, 26, 22, 33, 31, 24, 34, 29, 28, 25, 47, 41, 39, 32, 37, 35, 36, 43, 30, 48, 38, 40, 55, 42, 54, 51, 44, 61, 49, 46, 53, 62, 63, 59, 69, 45, 52, 57, 68, 71, 83, 56, 67, 58, 76, 50, 75, 79, 64, 103, 82, 89, 66, 73, 87, 111, 77, 97, 72, 65, 60, 74, 81, 96, 91, 78, 104, 84, 99, 70, 93, 86, 117, 90, 88, 131, 95, 107, 92, 101, 119, 94, 118, 139, 85, 80, 98, 124, 127, 159, 109, 102, 113, 123, 167, 132, 110, 106, 108, 138, 125, 121, 112, 143, 153, 114, 116, 146, 105, 115, 151, 129, 100, 152, 122, 133, 147, 126, 137, 187, 173, 135, 128, 145, 141, 166, 181, 134, 136, 149, 163, 174, 223, 142, 144, 183, 120, 157, 171, 148, 201, 161, 188, 191, 179, 160, 154, 209, 194, 156, 169, 130, 199, 158, 155, 195, 202, 162, 215, 207, 177, 164, 175, 243, 208, 168, 140, 229, 271, 251, 172, 216, 180, 203, 189, 237, 176, 279, 222, 178, 193, 211, 150, 182, 197, 231, 165, 184, 186, 219, 239, 236, 257, 192, 227, 247, 244, 196, 213, 198, 217, 204, 221, 170, 299, 185, 206, 258, 263, 264, 212, 214, 233, 293, 218, 272, 259, 230, 241, 278, 224, 226, 287, 205, 228, 267, 190, 286, 249, 232, 253, 234, 292, 265, 238, 200, 250, 235, 261, 255, 283, 242, 246, 248, 269, 291, 225, 252, 210, 273, 285, 254, 256, 277, 281, 262, 220, 266, 289, 268, 245, 274, 297, 276, 295, 282, 275, 284, 240, 288, 300, 294, 296, 298, 260, 270, 280, 290]
private def ord_10 : List ℕ := [13, 14, 15, 17, 18, 19, 20, 26, 16, 23, 22, 27, 25, 21, 32, 24, 34, 35, 29, 30, 33, 31, 39, 28, 47, 38, 41, 46, 40, 53, 62, 44, 36, 37, 54, 55, 48, 42, 43, 50, 45, 51, 71, 59, 60, 68, 49, 74, 61, 56, 67, 52, 58, 63, 83, 69, 75, 89, 57, 65, 95, 70, 66, 76, 82, 80, 64, 81, 86, 78, 90, 79, 77, 110, 88, 102, 72, 98, 103, 73, 116, 87, 104, 111, 96, 107, 97, 125, 94, 92, 118, 84, 91, 85, 131, 109, 101, 119, 99, 134, 93, 123, 117, 143, 106, 130, 152, 146, 158, 137, 100, 113, 122, 124, 138, 105, 167, 139, 114, 151, 115, 132, 108, 179, 126, 127, 112, 159, 128, 135, 166, 144, 145, 120, 121, 215, 188, 142, 174, 140, 153, 170, 173, 161, 155, 129, 150, 160, 194, 149, 133, 165, 136, 147, 172, 182, 141, 186, 206, 187, 154, 230, 200, 164, 207, 242, 180, 191, 148, 181, 195, 162, 175, 163, 214, 251, 209, 202, 156, 157, 197, 176, 222, 278, 193, 223, 183, 171, 221, 201, 190, 185, 178, 263, 168, 203, 169, 208, 198, 199, 236, 216, 177, 224, 235, 218, 184, 239, 243, 233, 228, 229, 257, 227, 189, 212, 250, 270, 192, 271, 237, 210, 196, 211, 258, 254, 279, 287, 272, 244, 231, 286, 219, 204, 249, 299, 205, 238, 260, 284, 256, 226, 213, 246, 247, 293, 269, 264, 217, 265, 234, 245, 220, 255, 266, 248, 291, 225, 277, 262, 298, 275, 232, 285, 296, 292, 240, 241, 259, 290, 300, 267, 281, 252, 253, 294, 274, 295, 261, 282, 283, 268, 273, 276, 280, 288, 289, 297]
private def ord_11 : List ℕ := [14, 17, 19, 15, 16, 25, 18, 20, 26, 23, 24, 34, 21, 22, 29, 31, 27, 39, 32, 33, 38, 35, 28, 41, 30, 37, 47, 53, 46, 40, 43, 44, 45, 59, 49, 61, 54, 55, 52, 62, 36, 69, 42, 48, 50, 67, 74, 89, 79, 51, 71, 73, 58, 64, 70, 60, 57, 56, 68, 65, 66, 63, 94, 80, 83, 75, 76, 77, 97, 109, 82, 95, 81, 87, 88, 101, 85, 103, 104, 115, 86, 78, 125, 90, 124, 91, 110, 84, 72, 102, 98, 99, 119, 111, 107, 93, 118, 116, 139, 143, 117, 96, 106, 129, 134, 92, 151, 122, 131, 133, 113, 123, 108, 137, 100, 179, 130, 114, 105, 159, 127, 149, 145, 121, 157, 112, 142, 136, 146, 152, 144, 167, 169, 158, 199, 164, 173, 138, 160, 174, 166, 214, 150, 132, 126, 135, 187, 181, 153, 154, 178, 165, 161, 128, 141, 194, 209, 215, 120, 229, 185, 206, 155, 223, 171, 140, 193, 188, 163, 147, 269, 172, 170, 175, 197, 148, 189, 221, 205, 191, 207, 202, 195, 184, 241, 182, 186, 213, 201, 251, 227, 180, 200, 190, 183, 162, 230, 239, 242, 277, 235, 177, 156, 208, 224, 249, 234, 244, 176, 250, 259, 196, 192, 203, 222, 237, 263, 279, 219, 220, 278, 233, 211, 271, 168, 257, 299, 286, 217, 262, 254, 198, 255, 265, 204, 236, 243, 216, 293, 245, 247, 284, 218, 248, 283, 253, 238, 232, 264, 228, 231, 226, 212, 287, 256, 285, 210, 289, 225, 270, 295, 274, 258, 290, 272, 298, 260, 291, 261, 246, 297, 275, 268, 292, 294, 281, 266, 276, 267, 273, 240, 296, 300, 252, 280, 282, 288]
private def ord_12 : List ℕ := [16, 17, 18, 19, 23, 24, 20, 21, 25, 26, 32, 33, 22, 34, 27, 28, 29, 30, 31, 38, 39, 43, 44, 54, 37, 35, 53, 40, 36, 41, 48, 45, 46, 52, 47, 42, 51, 58, 69, 49, 59, 60, 55, 61, 65, 62, 68, 76, 79, 87, 50, 63, 73, 74, 64, 66, 56, 67, 57, 78, 88, 89, 70, 109, 83, 71, 72, 80, 98, 75, 93, 94, 86, 81, 84, 82, 103, 77, 96, 97, 108, 95, 114, 90, 104, 124, 100, 101, 85, 102, 118, 123, 107, 142, 116, 99, 92, 110, 115, 111, 131, 143, 125, 153, 91, 164, 117, 128, 129, 132, 105, 106, 119, 120, 113, 133, 134, 159, 138, 139, 121, 149, 122, 144, 135, 150, 151, 158, 130, 112, 136, 137, 186, 152, 188, 126, 178, 179, 173, 127, 163, 174, 141, 148, 145, 160, 146, 156, 208, 157, 170, 219, 165, 140, 166, 167, 168, 169, 175, 154, 213, 214, 184, 177, 172, 197, 198, 199, 223, 193, 194, 180, 187, 181, 171, 161, 147, 205, 263, 230, 206, 195, 183, 241, 191, 204, 209, 189, 155, 215, 233, 185, 228, 229, 222, 162, 192, 207, 249, 196, 285, 212, 200, 268, 244, 201, 269, 202, 182, 234, 258, 220, 278, 176, 221, 254, 203, 224, 190, 243, 216, 248, 240, 296, 242, 236, 237, 218, 226, 227, 250, 251, 252, 279, 274, 264, 238, 239, 247, 284, 231, 235, 276, 277, 255, 293, 259, 253, 286, 261, 283, 262, 210, 211, 232, 289, 270, 271, 256, 217, 257, 294, 298, 299, 260, 265, 225, 272, 245, 246, 275, 292, 273, 282, 300, 267, 290, 287, 291, 288, 297, 295, 266, 280, 281]
private def ord_13 : List ℕ := [17, 23, 19, 20, 18, 32, 21, 22, 24, 27, 29, 31, 25, 26, 43, 33, 34, 53, 28, 38, 39, 37, 30, 35, 44, 47, 41, 42, 36, 59, 54, 51, 52, 45, 40, 50, 48, 62, 46, 64, 65, 55, 68, 57, 87, 49, 69, 67, 71, 61, 58, 75, 60, 79, 63, 86, 83, 76, 77, 78, 74, 97, 73, 56, 89, 72, 107, 66, 95, 80, 98, 92, 109, 88, 70, 82, 93, 99, 108, 131, 85, 103, 104, 81, 119, 94, 113, 84, 101, 123, 102, 96, 142, 143, 115, 122, 90, 91, 114, 116, 117, 152, 134, 125, 111, 124, 127, 100, 141, 110, 106, 149, 118, 120, 163, 132, 164, 128, 139, 167, 137, 153, 105, 197, 129, 130, 159, 158, 179, 133, 135, 121, 112, 151, 174, 155, 185, 138, 148, 157, 173, 144, 207, 187, 147, 169, 140, 150, 188, 146, 219, 177, 136, 183, 145, 126, 186, 162, 170, 175, 172, 194, 178, 171, 218, 160, 251, 156, 176, 165, 212, 191, 203, 199, 263, 229, 161, 239, 230, 208, 195, 223, 215, 213, 227, 204, 166, 168, 154, 209, 193, 184, 181, 182, 233, 214, 206, 196, 284, 198, 221, 205, 192, 222, 180, 241, 189, 202, 269, 211, 242, 190, 257, 262, 243, 240, 267, 200, 248, 247, 237, 232, 295, 228, 249, 201, 224, 285, 254, 293, 278, 275, 235, 274, 253, 277, 252, 244, 268, 236, 299, 296, 234, 259, 260, 258, 220, 279, 231, 287, 217, 283, 225, 216, 255, 272, 273, 226, 250, 271, 238, 264, 246, 261, 245, 276, 289, 292, 281, 210, 291, 297, 286, 282, 265, 288, 270, 256, 266, 294, 298, 290, 300, 280]

set_option maxRecDepth 4000 in
private lemma ok_2 : checkOrd 2 3 ord_2 = true := by decide
set_option maxRecDepth 4000 in
private lemma ok_3 : checkOrd 3 4 ord_3 = true := by decide
set_option maxRecDepth 4000 in
private lemma ok_4 : checkOrd 4 6 ord_4 = true := by decide
set_option maxRecDepth 4000 in
private lemma ok_5 : checkOrd 5 7 ord_5 = true := by decide
set_option maxRecDepth 4000 in
private lemma ok_6 : checkOrd 6 8 ord_6 = true := by decide
set_option maxRecDepth 4000 in
private lemma ok_7 : checkOrd 7 9 ord_7 = true := by decide
set_option maxRecDepth 4000 in
private lemma ok_8 : checkOrd 8 11 ord_8 = true := by decide
set_option maxRecDepth 4000 in
private lemma ok_9 : checkOrd 9 12 ord_9 = true := by decide
set_option maxRecDepth 4000 in
private lemma ok_10 : checkOrd 10 13 ord_10 = true := by decide
set_option maxRecDepth 4000 in
private lemma ok_11 : checkOrd 11 14 ord_11 = true := by decide
set_option maxRecDepth 4000 in
private lemma ok_12 : checkOrd 12 16 ord_12 = true := by decide
set_option maxRecDepth 4000 in
private lemma ok_13 : checkOrd 13 17 ord_13 = true := by decide

end OMA.P_Erdos677_H1

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R5_H4_R1_H4_R1_H2_R1.H1 := by
  intro m n k hm300 hk hmn h5km h5kn _ _ _ _ _ _ heq
  by_cases hk1 : k = 1
  · subst hk1
    rw [← OMA.P_Erdos677_H1.lcmInt_eq_lcmInterval, ← OMA.P_Erdos677_H1.lcmInt_eq_lcmInterval] at heq
    simp [OMA.P_Erdos677_H1.lcmInt] at heq
    omega
  by_cases hk14 : 14 ≤ k
  · obtain ⟨p, hmp, hpm14, hp⟩ := OMA.P_Erdos677_H1.exists_prime_next14 hm300
    have hdvd_m : p ∣ Finset.lcmInterval m k :=
      Finset.dvd_lcm (f := id) (Finset.mem_Ioc.mpr ⟨hmp, by omega⟩)
    rw [heq] at hdvd_m
    have hndvd_n : ¬ p ∣ Finset.lcmInterval n k :=
      OMA.P_Erdos677_H1.not_prime_dvd_finset_lcm hp (fun x hx => by
        simp only [Finset.mem_Ioc] at hx; omega)
    exact hndvd_n hdvd_m
  rw [← OMA.P_Erdos677_H1.lcmInt_eq_lcmInterval, ← OMA.P_Erdos677_H1.lcmInt_eq_lcmInterval] at heq
  have hk2 : 2 ≤ k := by omega
  have hk13 : k ≤ 13 := by omega
  interval_cases k
  · have := OMA.P_Erdos677_H1.checkOrd_spec (by omega) (by omega) OMA.P_Erdos677_H1.ok_2 m n (by omega) hm300 (by omega) (by omega) heq; omega
  · have := OMA.P_Erdos677_H1.checkOrd_spec (by omega) (by omega) OMA.P_Erdos677_H1.ok_3 m n (by omega) hm300 (by omega) (by omega) heq; omega
  · have := OMA.P_Erdos677_H1.checkOrd_spec (by omega) (by omega) OMA.P_Erdos677_H1.ok_4 m n (by omega) hm300 (by omega) (by omega) heq; omega
  · have := OMA.P_Erdos677_H1.checkOrd_spec (by omega) (by omega) OMA.P_Erdos677_H1.ok_5 m n (by omega) hm300 (by omega) (by omega) heq; omega
  · have := OMA.P_Erdos677_H1.checkOrd_spec (by omega) (by omega) OMA.P_Erdos677_H1.ok_6 m n (by omega) hm300 (by omega) (by omega) heq; omega
  · have := OMA.P_Erdos677_H1.checkOrd_spec (by omega) (by omega) OMA.P_Erdos677_H1.ok_7 m n (by omega) hm300 (by omega) (by omega) heq; omega
  · have := OMA.P_Erdos677_H1.checkOrd_spec (by omega) (by omega) OMA.P_Erdos677_H1.ok_8 m n (by omega) hm300 (by omega) (by omega) heq; omega
  · have := OMA.P_Erdos677_H1.checkOrd_spec (by omega) (by omega) OMA.P_Erdos677_H1.ok_9 m n (by omega) hm300 (by omega) (by omega) heq; omega
  · have := OMA.P_Erdos677_H1.checkOrd_spec (by omega) (by omega) OMA.P_Erdos677_H1.ok_10 m n (by omega) hm300 (by omega) (by omega) heq; omega
  · have := OMA.P_Erdos677_H1.checkOrd_spec (by omega) (by omega) OMA.P_Erdos677_H1.ok_11 m n (by omega) hm300 (by omega) (by omega) heq; omega
  · have := OMA.P_Erdos677_H1.checkOrd_spec (by omega) (by omega) OMA.P_Erdos677_H1.ok_12 m n (by omega) hm300 (by omega) (by omega) heq; omega
  · have := OMA.P_Erdos677_H1.checkOrd_spec (by omega) (by omega) OMA.P_Erdos677_H1.ok_13 m n (by omega) hm300 (by omega) (by omega) heq; omega
