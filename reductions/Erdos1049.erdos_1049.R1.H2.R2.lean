import OMAReductions.R_Erdos1049_erdos_1049_R1

/-!
For t = a/b, multiply the first N divisor terms by a^N to get an integer P.
The remaining positive tail after scaling is bounded by
b^N ∑_{j≥1} (N+j)(b/a)^j ≤ b^N (N+1) ab/(a-b)^2,
using τ(n) ≤ n. H1 asks for the resulting slightly weaker integral bound.

H2 is a finite witness problem for each multiplier q. One can generate the
prefixes by P₀ = 0 and Pₙ₊₁ = a Pₙ + τ(n+1) b^(n+1). The open difficulty
is to show that the residues of qP modulo a^N escape the terminal interval
of length q times the tail bound even once.
-/

namespace OMA.R_Erdos1049_erdos_1049_R1_H2_R2

def H1 : Prop :=
  ∀ (a b : ℤ), 0 < b → b < a → ∀ N : ℕ,
    let S := ∑' n : ℕ+, ((n : ℕ).divisors.card : ℝ) / ((a : ℝ) / b) ^ (n : ℕ)
    0 < (a : ℝ) ^ N * S - (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℤ) * b ^ n * a ^ (N - n)) ∧
      (a : ℝ) ^ N * S - (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℤ) * b ^ n * a ^ (N - n)) ≤ (b ^ N * (N + 1 : ℤ) * a * b)

def H2 : Prop :=
  ∀ (a b q : ℤ), 0 < b → b < a → ¬ b ∣ a → 0 < q →
    ∃ N : ℕ, (q * (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℤ) * b ^ n * a ^ (N - n))) % (a ^ N) + q * (b ^ N * (N + 1 : ℤ) * a * b) < a ^ N

theorem main : H1 → H2 → OMA.R_Erdos1049_erdos_1049_R1.H2 := by
  intro tail escape t ht hn
  rw [Erdos1049.lambert_series_eq_num_divisor_sum]
  rintro ⟨r, hr⟩
  have hb : 0 < (t.den : ℤ) := by exact_mod_cast t.den_pos
  have hb' : 0 < (t.den : ℚ) := by exact_mod_cast t.den_pos
  have ha : (t.den : ℤ) < t.num := by
    rw [← t.num_div_den, gt_iff_lt, lt_div_iff₀ hb', one_mul] at ht
    exact_mod_cast ht
  have hnd : ¬ (t.den : ℤ) ∣ t.num := by
    rintro ⟨k, hk⟩
    apply hn k
    rw [← t.num_div_den, div_eq_iff hb'.ne', hk]
    push_cast
    ring
  have hq : 0 < (r.den : ℤ) := by exact_mod_cast r.den_pos
  obtain ⟨N, hN⟩ := escape t.num t.den r.den hb ha hnd hq
  let P : ℤ := ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℤ) * (t.den : ℤ) ^ n * t.num ^ (N - n)
  let B : ℤ := (t.den : ℤ) ^ N * (N + 1 : ℤ) * t.num * t.den
  change ((r.den : ℤ) * P) % (t.num ^ N) + r.den * B < t.num ^ N at hN
  have he := tail t.num t.den hb ha N
  dsimp only at he
  rw [Rat.cast_def r, Rat.cast_def t] at hr
  simp only [Int.cast_natCast, ← hr] at he
  have hq' : 0 < (r.den : ℝ) := by exact_mod_cast r.den_pos
  have hpos := mul_pos hq' he.1
  have hle := mul_le_mul_of_nonneg_left he.2 hq'.le
  have hclear : (r.den : ℝ) * ((t.num : ℝ)^N * ((r.num : ℝ) / r.den) - P) =
      (t.num : ℝ)^N * r.num - r.den * (P : ℝ) := by
    rw [mul_sub, mul_left_comm, mul_div_cancel₀ _ hq'.ne']
  rw [hclear] at hpos hle
  have hi : 0 < t.num ^ N * r.num - (r.den : ℤ) * P ∧
      t.num ^ N * r.num - (r.den : ℤ) * P ≤
        (r.den : ℤ) * B := by
    exact_mod_cast And.intro hpos hle
  have hd : 0 < t.num ^ N := pow_pos (lt_trans hb ha) _
  generalize t.num ^ N = d, (r.den : ℤ) * P = p,
    (r.den : ℤ) * B = C at hi hN hd
  have hm := Int.emod_add_mul_ediv p d
  have hrpos := Int.emod_nonneg p hd.ne'
  have hprod : 0 < d * (r.num - p / d) := by
    rw [mul_sub]
    omega
  have hk := pos_of_mul_pos_right hprod hd.le
  have hmul := mul_le_mul_of_nonneg_left (show 1 ≤ r.num - p / d by omega) hd.le
  rw [mul_sub, mul_one] at hmul
  omega

end OMA.R_Erdos1049_erdos_1049_R1_H2_R2
