import OMAReductions.R_OeisA233566_conjecture_1_R1_H2_R1_H1_R1

private def idx (i : ℕ) : ℕ := (0x21c101b00c6967e080806e78e9c1a2d1d5101e60508701013260b28a84d412387cf387614e9c122da11341c7302c3850d16288090e9432b081928f069a00066c8404486821c405a4ac2691490b25c4281e7020c04042b10e2d7c1301e1951a88b943c9c88d182d111441c336a6201010a1290202d931338d1cac0634b1a104de1f085110d224078946a070a540c5220004c9e3e70a8d6c2629c2ee0cb116341010e2571f06a9e806f28a04480110f1c080b31434db73281a960c8c992040471d386c5192e415051a9493b20391a21629c080f14e843255dc92a51803040400b1e080870c1da06092c0011a845c416b43890f082820298a1e5c4540b4ce1207502551f2ee4e213a65d1a6820a342410f8202406111e0808d162cc86040530a44488960a8c98c473c4a32c5cb131240c80a0345af502439f0abc682023470d0e6c10142b8200563460b4a78f870c2df03441e19638505a422d439528781911a005b89220386ac10623209ce0d0404f1d0e64d1344c4b1f1c4e70014347075454557245a4c8040508ba2244070cd42174cd03459a080b80721a0b14ecc072c1a3936642531630059c60683ac0aa950304053108118822 >>> (7*i)) &&& 127

private def pair (j : ℕ) : ℕ := (0xe07b65955a552e71397449d211d6444db8fd543d538ed5435da4d35a34550cb6331d40bb482e4f0b75a2d4e8b13c2bd38a942285389d3c26d2c972a24ce0913c23cb88d4522d10892421cd8852a204fc7f371e4c077241d4b073241bcd86d181a4786330184905f1e174905b2c16480552914c6c512713c784d1412c90492311c58452110c6041120fc783d1d0ec4839140dc6835100cc5431170bc302d150ac50290c09c48250c08c28210f07c381d0906c28190b05c18150904c20110403c180d0502c0c090301c0805 >>> (18*j)) &&& 262143

private def m (j : ℕ) : ℕ := pair j % 512

private def phi (j : ℕ) : ℕ := pair j / 512

private theorem phi_ok (j : ℕ) (hj : j < 90) :
    3 < m j ∧ m j % 2 = 1 ∧ (m j).totient = phi j := by
  have h := (by decide +kernel : ∀ i : Fin 90,
    3 < m i.val ∧ m i.val % 2 = 1 ∧
      (m i.val).factorization.prod (fun p e => p^(e-1)*(p-1)) = phi i.val) ⟨j,hj⟩
  change 3 < m j ∧ m j % 2 = 1 ∧ _ at h
  rw [Nat.totient_eq_prod_factorization (by omega : m j ≠ 0)]
  exact h

private theorem prime (x : ℕ) (lo : 2400 < x) (hi : x < 2400^2)
    (h : x.gcd (Nat.factorial 2400) = 1) : x.Prime := by
  have hc := Nat.coprime_iff_gcd_eq_one.mpr h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨by omega, ?_⟩
  intro d hd hd' dvd
  have hs : x.sqrt < 2400 := Nat.sqrt_lt.mpr hi
  have h' := (hc.of_dvd_left dvd).eq_one_of_dvd (Nat.dvd_factorial (by omega) (by omega))
  omega

private def pairProduct (i : ℕ) : ℕ :=
  let p := 10002+2*i-m (idx i)
  p * (p * phi (idx i) - 1)

private def product : ℕ → ℕ
  | 0 => 1
  | i+1 => pairProduct i * product i

private theorem component (i n : ℕ) (hi : i < n) : pairProduct i ∣ product n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [product]
    by_cases e : i = n
    · subst i; exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih (by omega)) _

private def valid (i : ℕ) : Bool :=
  let j := idx i
  let p := 10002 + 2*i - m j
  let q := p * phi j - 1
  decide (j < 90) && decide (2400 < p) && decide (p < 2400^2) &&
    decide (2400 < q) && decide (q < 2400^2)

private def verify : ℕ → Bool
  | 0 => true
  | i+1 => valid i && verify i

private theorem verified : verify 500 = true := by decide +kernel

private theorem checked (i n : ℕ) (hi : i < n) (h : verify n = true) : valid i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [verify, Bool.and_eq_true] at h
    by_cases e : i = n
    · subst i; exact h.1
    · exact ih (by omega) h.2

private theorem all_coprime : (product 500).gcd (Nat.factorial 2400) = 1 := by decide +kernel

theorem OMA.solution : OMA.R_OeisA233566_conjecture_1_R1_H2_R1_H1_R1.H1 := by
  intro n lo hi he _ _
  obtain ⟨k,hk⟩ := he
  let i := k-5001
  have h := checked i 500 (by dsimp [i]; omega) verified
  dsimp only [valid] at h
  rw [show 10002+2*i=n by dsimp [i]; omega] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hj,hp⟩,hp'⟩,hq⟩,hq'⟩ := h
  have cp := (Nat.coprime_iff_gcd_eq_one.mpr all_coprime).of_dvd_left
    (component i 500 (by dsimp [i]; omega))
  dsimp only [pairProduct] at cp
  rw [show 10002+2*i=n by dsimp [i]; omega] at cp
  obtain ⟨hm,hm',ht⟩ := phi_ok _ hj
  rw [Nat.coprime_mul_iff_left] at cp
  refine ⟨n - m (idx i), m (idx i), prime _ hp hp' (Nat.coprime_iff_gcd_eq_one.mp cp.1), ?_, hm, by omega, ?_⟩
  · exact ⟨m (idx i) / 2, by omega⟩
  · rw [ht]
    exact prime _ hq hq' (Nat.coprime_iff_gcd_eq_one.mp cp.2)
