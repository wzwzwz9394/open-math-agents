import OMAReductions.R_oeis_a389517_R1_H2_R1

-- Adapted from @deepqntm's prime table and verification lemmas in
-- proofs/oeis-a389517.R1.H1.lean at 83d2625225e7.
-- All 300 quadruples below were found separately for 5001 through 5300.
namespace A389517Next

open OMA.S_oeis_a389517

def isP (n : ℕ) : Bool := n.minFac == n && decide (2 ≤ n)

theorem isP_iff (n : ℕ) : isP n = true ↔ n.Prime := by
  rw [Nat.prime_def_minFac]
  simp only [isP, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  exact and_comm

def cnt (n : ℕ) : ℕ := @Nat.count Nat.Prime (fun m => decidable_of_iff _ (isP_iff m)) n

def V : List ℕ := [
  2, 7, 23, 53, 97, 151, 227, 311, 419, 541, 661, 827,
  1009, 1193, 1427, 1619, 1879, 2143, 2437, 2741, 3083, 3461, 3803, 4211,
  4637, 5051, 5519, 6007, 6481, 6997, 7573, 8161, 8737, 9341, 9931]

theorem V_chk : (List.range 35).all
    (fun i => isP (V.getD i 0) && cnt (V.getD i 0) == (i + 1) ^ 2 - 1) = true := by
  decide +kernel

theorem prime_sq (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 35) : prime (k ^ 2) = V.getD (k - 1) 0 := by
  have h := List.all_eq_true.mp V_chk (k - 1) (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hk : k - 1 + 1 = k := by omega
  rw [hk] at h
  unfold prime
  rw [← h.2]
  exact @Nat.nth_count Nat.Prime (fun m => decidable_of_iff _ (isP_iff m)) _ ((isP_iff _).mp h.1)

def okB (n : ℕ) (w : ℕ × ℕ × ℕ × ℕ) : Bool :=
  decide (1 ≤ w.1 ∧ w.1 ≤ 35 ∧ 1 ≤ w.2.1 ∧ w.2.1 ≤ 35 ∧ 1 ≤ w.2.2.1 ∧ w.2.2.1 ≤ 35 ∧
    1 ≤ w.2.2.2 ∧ w.2.2.2 ≤ 35 ∧
    2 * n = V.getD (w.1 - 1) 0 + V.getD (w.2.1 - 1) 0 + V.getD (w.2.2.1 - 1) 0 +
      V.getD (w.2.2.2 - 1) 0)

def chkW : ℕ → List (ℕ × ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | n, w :: ws => okB n w && chkW (n + 1) ws

theorem chkW_sound : ∀ (ws : List (ℕ × ℕ × ℕ × ℕ)) (n : ℕ), chkW n ws = true →
    ∀ m, n ≤ m → m < n + ws.length → ∃ w, okB m w = true := by
  intro ws
  induction ws with
  | nil =>
    intro n _ m h1 h2
    simp only [List.length_nil, Nat.add_zero] at h2
    omega
  | cons w ws ih =>
    intro n h m h1 h2
    simp only [chkW, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with h3 | h3
    · exact ⟨w, h3 ▸ h.1⟩
    · simp only [List.length_cons] at h2
      exact ih (n + 1) h.2 m h3 (by omega)

-- Preserve @KoaOkano's 300 witnesses from PR #354401.
-- Encode offsets from (2, 2, 16, 20) with radices 18, 21, 11, 11.
-- The checker verifies the bounds and sum after decoding.
def unpack (x : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (x / 2541 + 2, x / 121 % 21 + 2, x / 11 % 11 + 16, x % 11 + 20)

def W : List (ℕ × ℕ × ℕ × ℕ) :=
  [37546, 17472, 29694, 11588, 5782, 2367, 37405, 16770, 37295, 24994, 7439, 32355, 22223, 4908,
   35146, 29363, 26943, 4417, 29945, 10702, 37446, 12060, 20143, 1786, 2137, 45287, 1535, 21500,
   7449, 17262, 42757, 4327, 35136, 24874, 4076, 24613, 29955, 27765, 11537, 8796, 20033, 27274,
   34875, 7319, 14701, 22213, 30045, 7219, 24864, 42747, 40337, 35126, 32245, 29594, 42637, 27645,
   35026, 37536, 34675, 12521, 4517, 37326, 17252, 12050, 3493, 9860, 11337, 32716, 9409, 40217,
   4768, 9158, 24764, 34665, 27525, 29835, 6396, 12531, 29443, 37336, 7209, 2017, 27164, 22684,
   24051, 24964, 32606, 24041, 16901, 4558, 29825, 37797, 27535, 40107, 37316, 34906, 12301, 15062,
   8937, 11427, 24713, 22574, 9750, 5440, 7099, 24754, 40207, 27515, 35006, 11637, 37687, 40097,
   32145, 34916, 5510, 15072, 27415, 34865, 27154, 34755, 22454, 4297, 16439, 2007, 16891, 11478,
   9640, 26682, 30306, 12291, 40087, 27405, 29815, 27064, 14842, 22444, 39946, 24413, 32586, 17603,
   19783, 1997, 19442, 25225, 22344, 32135, 30186, 37667, 4207, 29715, 39987, 4197, 37567, 12181,
   34796, 27305, 590, 17613, 9379, 16288, 29543, 25115, 1897, 6748, 7079, 30066, 35267, 32376,
   27505, 34786, 4438, 19883, 17483, 27395, 34996, 17032, 2368, 45298, 19432, 5672, 24995, 24100,
   42878, 30076, 35257, 6979, 9620, 40077, 27295, 34886, 5803, 37447, 11868, 20144, 2488, 24985,
   45288, 19673, 30056, 7450, 6276, 42758, 5029, 35147, 24885, 16560, 24624, 29956, 32266, 37457,
   11589, 20154, 27285, 37406, 7440, 37296, 22224, 7570, 26803, 29374, 32847, 40338, 29946, 19422,
   37437, 42648, 27766, 35027, 2138, 34686, 19924, 21511, 7330, 17263, 12061, 76, 9981, 24875,
   42748, 10111, 40228, 32256, 16871, 42638, 27656, 35037, 29846, 4318, 12532, 34876, 37337, 7220,
   32084, 26703, 22685, 35127, 7320, 32607, 40218, 27636, 35017, 24865, 37808, 27536, 29936, 37327,
   12652, 31974, 39957, 17353, 37537, 27175, 22695, 9761, 19553, 32617, 24765, 40208, 27526, 29836,
   37798, 12412, 40108, 6397, 34917, 2028, 15073, 27426, 2118, 27165, 32597, 22465, 16912, 4569,
   2018, 16902, 16681, 24062, 3494, 37688].map unpack

theorem W_chk : chkW 5001 W = true := by decide +kernel

theorem W_len : W.length = 300 := by decide +kernel

end A389517Next

open OMA.S_oeis_a389517 A389517Next in
theorem OMA.solution : OMA.R_oeis_a389517_R1_H2_R1.H1 := by
  intro n h1 h2
  obtain ⟨⟨a, b, c, d⟩, hw⟩ := chkW_sound W 5001 W_chk n (by omega) (by rw [W_len]; omega)
  simp only [okB, decide_eq_true_eq] at hw
  obtain ⟨ha1, ha2, hb1, hb2, hc1, hc2, hd1, hd2, he⟩ := hw
  refine ⟨a, b, c, d, ha1, hb1, hc1, hd1, ?_⟩
  rw [prime_sq a ha1 ha2, prime_sq b hb1 hb2, prime_sq c hc1 hc2, prime_sq d hd1 hd2]
  exact he
