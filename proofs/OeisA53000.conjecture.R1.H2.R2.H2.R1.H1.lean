import OMAReductions.R_OeisA53000_conjecture_R1_H2_R2_H2_R1
-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2c47f2a439439c5d48de3570650306f0fc4202dd/reductions/OeisA53000.conjecture.R1.H2.R2.lean

/-!
For 100001 ≤ n ≤ 100300 we give an offset at most 137.
The offset decoder and least-factor argument adapt @mikkolaaks0's proof.
Here all the candidates can share one gcd with a balanced product of
the integers 1 through 131072. The depth of the product tree is 17.
-/
namespace SquareOffsets

private def product : ℕ → ℕ → ℕ
  | 0, lo => lo
  | m + 1, lo => product m lo * product m (lo + 2^m)

private theorem divides (m lo d : ℕ) (hl : lo ≤ d) (hu : d < lo + 2^m) :
    d ∣ product m lo := by
  induction m generalizing lo with
  | zero =>
    rw [pow_zero] at hu
    rw [product, show lo = d by omega]
  | succ m ih =>
    rw [pow_succ] at hu
    rw [product]
    by_cases h : d < lo + 2^m
    · exact dvd_mul_of_dvd_left (ih lo hl h) _
    · exact dvd_mul_of_dvd_right (ih _ (by omega) (by omega)) _

private theorem prime_of_witness {x : ℕ} (hl : 1 < x) (hu : x < 100301^2)
    (h : x.Coprime (product 17 1)) : x.Prime := by
  by_contra hn
  have hp := Nat.minFac_prime (n := x) (by omega)
  have hs := Nat.minFac_sq_le_self (n := x) (by omega) hn
  have hx : x.minFac < 100301 := by
    by_contra! hge
    have := Nat.pow_le_pow_left hge 2
    omega
  have hd := Nat.dvd_gcd (Nat.minFac_dvd x) (divides 17 1 _ hp.one_lt.le (by omega))
  change x.gcd (product 17 1) = 1 at h
  exact hp.not_dvd_one (h ▸ hd)

private def candidate (lo code : ℕ) := lo^2 + code%137 + 1

private def squareProduct (k lo code : ℕ) : ℕ :=
  match k with
  | 0 => 1
  | k+1 => candidate lo code * squareProduct k (lo+1) (code/137)

private def Covered (lo hi : ℕ) : Prop :=
  ∀ n : ℕ, lo ≤ n → n < hi → ∃ p : ℕ, p.Prime ∧ n^2 < p ∧ p ≤ n^2+137

private theorem decode_sound (k lo code : ℕ) (hl : 100000 < lo) (hu : lo+k ≤ 100301)
    (h : (squareProduct k lo code).Coprime (product 17 1)) : Covered lo (lo+k) := by
  induction k generalizing lo code with
  | zero => exact fun n hn hn' => False.elim (by omega)
  | succ k ih =>
    change (candidate lo code * squareProduct k (lo+1) (code/137)).Coprime (product 17 1) at h
    obtain ⟨hlp, hrp⟩ := Nat.coprime_mul_iff_left.mp h
    intro n hnl hnu
    by_cases he : n = lo
    · subst n
      have hbs := Nat.pow_le_pow_left (show lo ≤ 100300 by omega) 2
      have hbi := Nat.pow_le_pow_left (show 2 ≤ lo by omega) 2
      have hoff := Nat.mod_lt code (by decide : 0 < 137)
      refine ⟨candidate lo code, prime_of_witness ?_ ?_ hlp, ?_, ?_⟩ <;> unfold candidate <;> omega
    · exact ih (lo+1) (code/137) (by omega) (by omega) hrp n (by omega) (by omega)

private def offsets : ℕ := 0x3c55915aa15f0ff91e04850e66ca0bcb37107cd69ca3015ba174dd5cc1ab1635b8416553e21304b733ed185f25302d1384107944039a87f10f7809b5a8bff39f17d621b305031381e9ecf658d5de392a3e8c7e0ec0de671f89716027665dc0162b4c5997d16953b3bf081e9c4b81f6b61d00d11af057242d3012bbe656301fb73fecfc8237091b21af0feaa958675771626cf9247f2a7dab43b37120f601a68775087b54cf5f3e4a3622bc71be463ade4861b5b651f8c29794724fc45b1360de4fdc5ae5274a8b76c64e05bc284b38820ae9d5e81bb4e48a87668f10e7b7342c69ad4915f7b57c7de4a744756ccc2df6dc568587c14293b1349633daebc0ad36a40b7c45b096c1161678

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked : (squareProduct 300 100001 offsets).gcd (product 17 1) = 1 :=
  by decide +kernel

theorem above (n : ℕ) (hl : 100000 < n) (hu : n ≤ 100300) :
    ∃ p : ℕ, p.Prime ∧ n^2 < p ∧ p ≤ n^2 + 137 :=
  decode_sound 300 100001 offsets (by decide) (by decide) checked n hl (by omega)

end SquareOffsets

theorem OMA.solution : OMA.R_OeisA53000_conjecture_R1_H2_R2_H2_R1.H1 := by
  intro n hn hu _
  obtain ⟨p,hp,hlo,hhi⟩ := SquareOffsets.above n hn hu
  exact ⟨p,hp,hlo,by omega⟩
