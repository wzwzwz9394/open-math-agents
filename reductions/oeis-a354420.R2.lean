import OMAStatements.S_oeis_a354420

/-!
# A range obstruction for A354420

If m > 1 is missed, consider any term x = m + 2^m * m * t.
Every prime divisor and every set bit of m occurs in x. The next
term therefore avoids m in both senses. This gives an opportunity
to insert m two positions after x, independently of the order in
which such terms x are visited. Only finitely many opportunities
can be passed over, by injectivity.

H1 is local extendibility after the initial triple. For a fresh
admissible replacement, extend a compatible pair u,v with u > 1
by u * (1 + v * 2^k) with k large: keep the low bits of u and
its residue modulo v, and exceed all earlier entries. The initial
value 1 can be dealt with separately because index 0 is never used
in a comparison. See also the extension discussion in PR #375715.

H2 is a question about the unordered range alone. In every tail it asks for
arbitrarily long blocks d, 2*d, ..., L*d with odd d. The step may
vary with the tail and length. Neither the order of visits nor any
prescribed small value is required. Choose r inverse to d modulo
2^m to find the obstructing term x = d * (m*r) in such a block.
-/

namespace OMA.R_oeis_a354420_R2

open OMA.S_oeis_a354420

theorem bounded_indices (s : ℕ → ℕ) (hinj : Function.Injective s) (m : ℕ) :
    ∃ N : ℕ, ∀ i : ℕ, N ≤ i → m < s i := by
  induction m with
  | zero =>
    by_cases h : ∃ j, s j = 0
    · obtain ⟨j, hj⟩ := h
      refine ⟨j + 1, ?_⟩
      intro i hi
      by_contra hle
      have : i = j := hinj (by omega)
      omega
    · exact ⟨0, fun i _ => Nat.pos_of_ne_zero (fun e => h ⟨i, e⟩)⟩
  | succ m ih =>
    obtain ⟨N, hN⟩ := ih
    by_cases h : ∃ j, s j = m + 1
    · obtain ⟨j, hj⟩ := h
      refine ⟨N + j + 1, ?_⟩
      intro i hi
      have := hN i (by omega)
      by_contra hle
      have : i = j := hinj (by omega)
      omega
    · refine ⟨N, ?_⟩
      intro i hi
      have := hN i hi
      have hne : s i ≠ m + 1 := fun e => h ⟨i, e⟩
      omega

theorem one_occurs (s : ℕ → ℕ) (hs : IsLexEarliest s) : ∃ i, s i = 1 := by
  by_contra h
  let t : ℕ → ℕ := fun i => if i = 0 then 1 else s i
  have ht : IsValid t := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      dsimp [t]
      split
      · decide
      · exact hs.1.1 i
    · intro i j hij
      by_cases hi : i = 0
      · by_cases hj : j = 0
        · exact hi.trans hj.symm
        · exact False.elim (h ⟨j, by simpa [t, hi, hj] using hij.symm⟩)
      · by_cases hj : j = 0
        · exact False.elim (h ⟨i, by simpa [t, hi, hj] using hij⟩)
        · exact hs.1.2.1 (by simpa [t, hi, hj] using hij)
    · intro n hn
      have h0 : n ≠ 0 := by omega
      have h1 : n - 1 ≠ 0 := by omega
      have h2 : n - 2 ≠ 0 := by omega
      simpa only [t, if_neg h0, if_neg h1, if_neg h2] using hs.1.2.2 n hn
  have hp := hs.1.1 0
  have hn : s 0 ≠ 1 := fun e => h ⟨0, e⟩
  apply hs.2 t ht
  refine ⟨0, fun i hi => by omega, ?_⟩
  change 1 < s 0
  omega

theorem mask (m t x : ℕ) (hx : x = m + m * 2 ^ m * t) :
    Nat.gcd m x = m ∧ (m &&& x) = m ∧
      ∀ y : ℕ, Nat.gcd y x = 1 → y &&& x = 0 →
        Nat.gcd m y = 1 ∧ m &&& y = 0 := by
  have hd : m ∣ x := by
    refine ⟨1 + 2 ^ m * t, ?_⟩
    rw [hx]
    ring
  have hp : m < 2 ^ m := Nat.lt_two_pow_self
  have hmod : x % 2 ^ m = m := by
    rw [hx, show m * 2 ^ m * t = 2 ^ m * (m * t) by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp]
  have hland (z : ℕ) : (z &&& x) % 2 ^ m = z &&& m := by
    calc
      _ = z % 2 ^ m &&& m := by rw [Nat.and_mod_two_pow, hmod]
      _ = (z &&& m) % 2 ^ m := by rw [Nat.and_mod_two_pow, Nat.mod_eq_of_lt hp]
      _ = z &&& m := Nat.mod_eq_of_lt (Nat.and_lt_two_pow z hp)
  refine ⟨Nat.gcd_eq_left_iff_dvd.mpr hd, ?_, ?_⟩
  · calc
      m &&& x = (m &&& x) % 2 ^ m :=
        (Nat.mod_eq_of_lt (Nat.and_le_left.trans_lt hp)).symm
      _ = m := (hland m).trans (Nat.and_self m)
  · intro y hg hb
    have hcop : Nat.Coprime y x := hg
    have hbit : y &&& m = 0 := by simpa [hb] using (hland y).symm
    exact ⟨(hcop.symm.of_dvd_left hd).gcd_eq_one, (Nat.and_comm m y).trans hbit⟩

theorem multiplier (m d : ℕ) (hm : 1 < m) (hd : Nat.Coprime 2 d) :
    ∃ r : ℕ, 0 < r ∧ r < 2 ^ m ∧ ∃ t : ℕ, d * r = 1 + 2 ^ m * t := by
  have hp : m < 2 ^ m := Nat.lt_two_pow_self
  have hpos : 0 < 2 ^ m := by omega
  obtain ⟨z, hz, hzd⟩ := Nat.chineseRemainder (hd.pow_left m) 1 0
  obtain ⟨q, rfl⟩ := Nat.modEq_zero_iff_dvd.mp hzd
  let r := q % 2 ^ m
  have hq : Nat.ModEq (2 ^ m) r q := Nat.mod_mod _ _
  have h : Nat.ModEq (2 ^ m) (d * r) 1 := (hq.mul_left d).trans hz
  have hne : d * r ≠ 0 := by
    intro e
    change (d * r) % 2 ^ m = 1 % 2 ^ m at h
    rw [e, Nat.zero_mod, Nat.mod_eq_of_lt (show 1 < 2 ^ m by omega)] at h
    omega
  have hr : 0 < r := Nat.pos_of_ne_zero (fun e => hne (by rw [e, Nat.mul_zero]))
  exact ⟨r, hr, Nat.mod_lt _ hpos,
    (Nat.modEq_iff_exists_eq_add (show 1 ≤ d * r by omega)).mp h.symm⟩

def H1 : Prop :=
  ∀ (s : ℕ → ℕ), IsValid s → ∀ i m : ℕ, 1 ≤ i → 1 < m →
    (∀ j, j < i + 2 → s j ≠ m) →
    1 < Nat.gcd m (s i) → m &&& s i ≠ 0 →
    Nat.gcd m (s (i+1)) = 1 → m &&& s (i+1) = 0 →
    ∃ u : ℕ → ℕ, IsValid u ∧ (∀ j, j < i + 2 → u j = s j) ∧ u (i+2) = m

def H2 : Prop :=
  ∀ s : ℕ → ℕ, IsLexEarliest s → ∀ L N : ℕ,
    ∃ d : ℕ, Nat.Coprime 2 d ∧ ∀ j : ℕ, 1 ≤ j → j ≤ L →
      ∃ i : ℕ, N ≤ i ∧ s i = d * j

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a354420.main := by
  intro hExt blocks s hs m hm
  by_cases h : m = 1
  · subst m
    exact one_occurs s hs
  have hm' : 1 < m := by omega
  by_contra missing
  obtain ⟨N, hN⟩ := bounded_indices s hs.1.2.1 m
  obtain ⟨d, hd, block⟩ := blocks s hs (m * 2 ^ m) (N + 2)
  obtain ⟨r, hr, hr', t, ht⟩ := multiplier m d hm' hd
  obtain ⟨i, hi, hi'⟩ := block (m * r) (Nat.mul_pos hm hr)
    (Nat.mul_le_mul_left m hr'.le)
  have hx : s i = m + m * 2 ^ m * t := by
    rw [hi', show d * (m * r) = m * (d * r) by ring, ht]
    ring
  obtain ⟨hg, hb, avoid⟩ := mask m t (s i) hx
  have hv := hs.1.2.2 (i + 1) (by omega)
  rw [Nat.add_sub_cancel] at hv
  obtain ⟨hc, hz⟩ := avoid (s (i + 1)) hv.2.2.1 hv.2.2.2
  obtain ⟨u, hu, agree, value⟩ := hExt s hs.1 i m (by omega) hm'
    (fun j _ e => missing ⟨j, e⟩) (by omega) (by omega) hc hz
  exact hs.2 u hu ⟨i + 2, agree, by rw [value]; exact hN (i + 2) (by omega)⟩

end OMA.R_oeis_a354420_R2
