import OMAStatements.S_oeis_a067992

namespace OMA.R_oeis_a067992_R5

open OMA.S_oeis_a067992 Finset

-- Adapted from the saved Arrival argument. Fraction uniqueness follows LDJAI.
-- The replay square comes from dzako. The counting approach builds on
-- jaykobdetar, DTitovAI, minilozio and osvo.

/-- Finite replay of the original greedy rule and exhaustion of the square. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 1 →
    (∀ k, 0 < k → k ≤ 97793142154 → 0 < a k ∧ Admissible a k (a k) ∧
      ∀ m, 0 < m → m < a k → ¬ Admissible a k m) →
    (∀ i < 97793142154, Nat.Coprime (a i) (a (i + 1))) ∧
    ∀ u v : ℕ, 0 < u → 0 < v → Nat.Coprime u v → u ≤ 400000 → v ≤ 400000 →
      ∃ i < 97793142154, ratio (a (i + 1)) (a i) = ratio v u

/-- Absolute cutoff for a primitive walk ending in the extra move to t
while the reduced pair u,v is still missing. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℕ) (n t u v : ℕ), a 0 = 1 →
    (∀ i ≤ n, 0 < a i) →
    (∀ i < n, Nat.Coprime (a i) (a (i + 1)) ∧ Admissible a (i + 1) (a (i + 1)) ∧
      ∀ m, 0 < m → Nat.Coprime (a i) m → Admissible a (i + 1) m → a (i + 1) ≤ m) →
    0 < t → Nat.Coprime (a n) t → Admissible a (n + 1) t →
    (∀ m, 0 < m → Nat.Coprime (a n) m → Admissible a (n + 1) m → t ≤ m) →
    0 < u → 0 < v → Nat.Coprime u v →
    (∀ i < n, ratio (a (i + 1)) (a i) ≠ ratio v u) →
    ratio t (a n) ≠ ratio v u → 2 * u ≤ a n → 2 * v < t →
    ∃ M : ℕ, M < 2 ^ 112 ∧ t ≤ M ∧ ∀ i ≤ n, a i ≤ M

/-- Bounded exclusion outside the replay square. -/
def H3 : Prop :=
  ∀ (a : ℕ → ℕ) (n t u v : ℕ), a 0 = 1 →
    (∀ i ≤ n, 0 < a i) →
    (∀ i < n, Nat.Coprime (a i) (a (i + 1)) ∧ Admissible a (i + 1) (a (i + 1)) ∧
      ∀ m, 0 < m → Nat.Coprime (a i) m → Admissible a (i + 1) m → a (i + 1) ≤ m) →
    0 < t → Nat.Coprime (a n) t → Admissible a (n + 1) t →
    (∀ m, 0 < m → Nat.Coprime (a n) m → Admissible a (n + 1) m → t ≤ m) →
    0 < u → 0 < v → Nat.Coprime u v →
    (∀ i < n, ratio (a (i + 1)) (a i) ≠ ratio v u) →
    ratio t (a n) ≠ ratio v u → 2 * u ≤ a n → 2 * v < t →
    400000 < max u v →
    ∀ M : ℕ, M < 2 ^ 112 → t ≤ M → (∀ i ≤ n, a i ≤ M) → n ≤ M ^ 2 → False

variable {a : ℕ → ℕ} {n x y u v d : ℕ}

lemma scaled (hd : 0 < d) (u v : ℕ) : ratio (d * u) (d * v) = ratio u v := by
  unfold ratio
  push_cast
  have h : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [mul_div_mul_left _ _ h, mul_div_mul_left _ _ h]

lemma same_fraction (hy : 0 < y) (hv : 0 < v)
    (hxy : Nat.Coprime x y) (huv : Nat.Coprime u v)
    (h : (x : ℚ) / y = (u : ℚ) / v) : x = u ∧ y = v := by
  have e := Rat.div_int_inj (a := (x : ℤ)) (b := (y : ℤ))
    (c := (u : ℤ)) (d := (v : ℤ)) (by exact_mod_cast hy) (by exact_mod_cast hv)
    (by simpa using hxy) (by simpa using huv) (by simpa using h)
  exact ⟨by exact_mod_cast e.1, by exact_mod_cast e.2⟩

lemma same_pair (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v)
    (hxy : Nat.Coprime x y) (huv : Nat.Coprime u v) (h : ratio x y = ratio u v) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  unfold ratio at h
  rcases min_choice ((x : ℚ) / y) ((y : ℚ) / x) with h₁ | h₁ <;>
    rcases min_choice ((u : ℚ) / v) ((v : ℚ) / u) with h₂ | h₂ <;> rw [h₁, h₂] at h
  · exact Or.inl (same_fraction hy hv hxy huv h)
  · exact Or.inr (same_fraction hy hu hxy huv.symm h)
  · exact Or.inr (same_fraction hx hv hxy.symm huv h).symm
  · exact Or.inl (same_fraction hx hu hxy.symm huv.symm h).symm

lemma next_exists (pos : ∀ i, 0 < a i)
    (prim : ∀ i < n, Nat.Coprime (a i) (a (i + 1))) :
    ∃ t, 0 < t ∧ Nat.Coprime (a n) t ∧ Admissible a (n + 1) t := by
  obtain ⟨k, _, hmax⟩ := exists_max_image (range (n + 1)) a ⟨0, mem_range.mpr (by omega)⟩
  let t := a k * a n + 1
  have ht : 0 < t := Nat.succ_pos _
  have hl : a k < t := by
    have h := Nat.mul_le_mul_left (a k) (show 1 ≤ a n from pos n)
    rw [Nat.mul_one] at h
    unfold t
    omega
  have hc : Nat.Coprime (a n) t :=
    (Nat.coprime_mul_right_add_right _ _ _).mpr (by simp)
  refine ⟨t, ht, hc, ?_⟩
  rintro (_ | i) hi hin he
  · omega
  simp only [Nat.add_sub_cancel] at he
  have hi' : a i ≤ a k := hmax i (mem_range.mpr (by omega))
  have hj' : a (i + 1) ≤ a k := hmax (i + 1) (mem_range.mpr hin)
  rcases same_pair (pos _) (pos _) ht (pos n) (prim i (by omega)).symm hc.symm he with h | h
  · omega
  · omega

lemma steps {M : ℕ} (pos : ∀ i, 0 < a i) (bound : ∀ i ≤ n, a i ≤ M)
    (fresh : ∀ i, Admissible a (i + 1) (a (i + 1))) : n ≤ M ^ 2 := by
  have distinct (i j : ℕ) (h : i < j) (e : (a i, a (i + 1)) = (a j, a (j + 1))) : False := by
    have ne := fresh j (i + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at ne
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact ne (by rw [e₁, e₂])
  have hle : (range n).card ≤ ((Icc 1 M) ×ˢ (Icc 1 M)).card := by
    apply card_le_card_of_injOn (fun i : ℕ => (a i, a (i + 1)))
    · intro i hi
      have h := mem_range.mp hi
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨pos i, bound i h.le⟩,
        mem_Icc.mpr ⟨pos _, bound _ h⟩⟩
    · intro i _ j _ he
      rcases lt_trichotomy i j with h | h | h
      · exact (distinct i j h he).elim
      · exact h
      · exact (distinct j i h he.symm).elim
  simpa [pow_two] using hle

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a067992.main := by
  classical
  intro replay cutoff exclude a start greedy n
  have pos : ∀ i, 0 < a i := by
    rintro (_ | i)
    · simp [start]
    · exact (greedy _ (by omega)).1
  have fresh (i : ℕ) := (greedy (i + 1) (by omega)).2.1
  have least (i m : ℕ) (hm : 0 < m) (hf : Admissible a (i + 1) m) : a (i + 1) ≤ m :=
    le_of_not_gt fun h => (greedy (i + 1) (by omega)).2.2 m hm h hf
  obtain ⟨early, square⟩ := replay a start (fun k hk _ => greedy k hk)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_contra bad
    have late : 97793142154 ≤ n := le_of_not_gt fun h => bad (early n h)
    let d := Nat.gcd (a n) (a (n + 1))
    have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (pos n)
    have hne : d ≠ 1 := bad
    have hd₂ : 2 ≤ d := by omega
    let u := a n / d
    let v := a (n + 1) / d
    have ex : a n = d * u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
    have ey : a (n + 1) = d * v := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
    have hu : 0 < u := Nat.pos_of_mul_pos_left (ex ▸ pos n : 0 < d * u)
    have hv : 0 < v := Nat.pos_of_mul_pos_left (ey ▸ pos (n + 1) : 0 < d * v)
    have hc : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hd
    have missing : ∀ i < n, ratio (a (i + 1)) (a i) ≠ ratio v u := by
      intro i hi
      have h := fresh n (i + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at h
      rw [ey, ex, scaled hd] at h
      exact h
    have outside : 400000 < max u v := by
      by_contra! small
      obtain ⟨h₁, h₂⟩ := max_le_iff.mp small
      obtain ⟨i, hi, he⟩ := square u v hu hv hc h₁ h₂
      exact missing i (lt_of_lt_of_le hi late) he
    let choices := next_exists pos ih
    let t := Nat.find choices
    obtain ⟨ht, hct, hft⟩ : 0 < t ∧ Nat.Coprime (a n) t ∧ Admissible a (n + 1) t :=
      Nat.find_spec choices
    have minimal (m) (hm : 0 < m) (cm : Nat.Coprime (a n) m) (fm : Admissible a (n + 1) m) :
        t ≤ m := Nat.find_min' choices ⟨hm, cm, fm⟩
    have lt : a (n + 1) < t := by
      refine lt_of_le_of_ne (least n t ht hft) ?_
      intro e
      exact bad (e.symm ▸ hct)
    have hx : 2 * u ≤ a n := (Nat.mul_le_mul_right u hd₂).trans_eq ex.symm
    have hy : 2 * v < t := lt_of_le_of_lt (Nat.mul_le_mul_right v hd₂) (ey ▸ lt)
    have still : ratio t (a n) ≠ ratio v u := by
      intro eq
      rcases same_pair ht (pos n) hv hu hct.symm hc.symm eq with h | h
      · omega
      · omega
    have prefixWalk := fun (i : ℕ) (hi : i < n) =>
      And.intro (ih i hi) (And.intro (fresh i)
        (fun m hm (_ : Nat.Coprime (a i) m) => least i m hm))
    obtain ⟨M, hm, htm, bound⟩ := cutoff a n t u v start (fun i _ => pos i)
      prefixWalk ht hct hft minimal hu hv hc missing still hx hy
    exact exclude a n t u v start (fun i _ => pos i) prefixWalk ht hct hft minimal
      hu hv hc missing still hx hy outside M hm htm bound (steps pos bound fresh)

end OMA.R_oeis_a067992_R5
