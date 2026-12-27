import OMAReductions.R_Grimm_grimm_conjecture_weak_R1_H1_R1
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Prime-power gaps and continued fractions

Ordering the cofactors A ≤ B leaves an equal-cofactor case, where common
exponent factors are impossible. In the strict case A/B must be a proper
convergent of the ratio Y/X of the two prime powers. Thus only the
convergents, rather than all cofactor pairs, need a separation bound.
-/

namespace OMA.R_Grimm_grimm_conjecture_weak_R1_H1_R1_H1_R1

/-- A pair of sufficiently large pure prime powers with coprime exponents. -/
def H1 : Prop :=
  ∀ k p q e f : ℕ, 2^38 ≤ k → p.Prime → q.Prime → p ≠ q → p ≤ k → q ≤ k →
    1 ≤ e → 1 ≤ f → e.Coprime f →
    k^9 < p^e → k^9 < q^f → k^2 ≤ (Nat.log 2 ((p^e)^2))^5 →
    p^e ≠ q^f → p^e + k ≤ q^f ∨ q^f + k ≤ p^e

/-- A separation estimate only at proper continued-fraction convergents
with a small denominator. No localization parameter n or cofactors occur. -/
def H2 : Prop :=
  ∀ k p q e f : ℕ, 2^38 ≤ k → p.Prime → q.Prime → p ≠ q → p ≤ k → q ≤ k →
    1 ≤ e → 1 ≤ f →
    k^9 < p^e → k^9 < q^f → k^2 ≤ (Nat.log 2 ((p^e)^2))^5 →
    q^f < p^e →
    let ξ := ((q^f : ℕ) : ℝ) / (p^e : ℕ)
    ∀ i : ℕ, let r := ξ.convergent i
    0 < r → r < 1 → k^3 * r.den^3 < p^e →
    r.den ^ (Nat.primeCounting k / 2) ≤ Nat.factorial (k-1) →
    0 < |ξ - (r : ℝ)| → (k : ℝ) ≤ |ξ - (r : ℝ)| * (p^e : ℕ) * r.den

/-- Consecutive distinct powers of the same degree d ≥ 2 have gaps at
least k once the smaller value exceeds k². -/
theorem common_power_gap {a b d k : ℕ} (hd : 2 ≤ d) (ha : k^2 < a^d) (hab : a < b) :
    a^d + k ≤ b^d := by
  obtain ⟨t, rfl⟩ : ∃ t, d = t + 2 := ⟨d - 2, by omega⟩
  have ap : 0 < a := by
    by_contra! h
    have h0 : a = 0 := by omega
    simp [h0] at ha
  have hl : k ≤ a^(t+1) := by
    by_contra! h
    have hsq : (a^(t+1))^2 ≤ k^2 := Nat.pow_le_pow_left h.le 2
    rw [← pow_mul] at hsq
    exact ha.not_ge ((Nat.pow_le_pow_right ap (by omega : t+2 ≤ (t+1)*2)).trans hsq)
  calc
    a^(t+2) + k ≤ a^(t+1) * (a+1) := by rw [pow_succ a (t+1), mul_add, mul_one]; omega
    _ ≤ b^(t+1) * b := Nat.mul_le_mul (Nat.pow_le_pow_left hab.le _) hab
    _ = b^(t+2) := (pow_succ b (t+1)).symm

theorem coprime_exponents {p q e f k : ℕ} (hx : k^2 < p^e) (hy : k^2 < q^f)
    (hne : p^e ≠ q^f) (hxy : p^e < q^f + k) (hyx : q^f < p^e + k) :
    e.Coprime f := by
  by_contra h
  obtain ⟨d, hd, ⟨a, rfl⟩, ⟨b, rfl⟩⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  rw [mul_comm d a, mul_comm d b, pow_mul, pow_mul] at hne hxy hyx
  rw [mul_comm d a, pow_mul] at hx
  rw [mul_comm d b, pow_mul] at hy
  rcases lt_trichotomy (p^a) (q^b) with hlt | he | hgt
  · exact hyx.not_ge (common_power_gap hd.two_le hx hlt)
  · exact hne (congrArg (fun u : ℕ => u^d) he)
  · exact hxy.not_ge (common_power_gap hd.two_le hy hgt)

/-- Denominators only decrease on reducing a fraction. -/
theorem den_le {A B : ℕ} (hB : 0 < B) : ((A : ℚ) / B).den ≤ B := by
  have h := Rat.den_dvd (A : ℤ) (B : ℤ)
  rw [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast] at h
  exact Nat.le_of_dvd hB (Int.natCast_dvd_natCast.mp h)

/-- A short interval forces a continued-fraction convergent. The
conclusion keeps the stronger scaled error as well as Legendre's test. -/
theorem forced_convergent {X Y A B k : ℕ}
    (hX : 0 < X) (hB : 0 < B) (hsmall : 2*k*B < X)
    (hne : X*A ≠ Y*B) (hxy : X*A < Y*B+k) (hyx : Y*B < X*A+k) :
    let ξ := (Y : ℝ) / X
    let r := (A : ℚ) / B
    (∃ i, r = ξ.convergent i) ∧ 0 < |ξ - (r : ℝ)| ∧
      |ξ - (r : ℝ)| * X * r.den < (k : ℝ) := by
  let ξ := (Y : ℝ) / X
  let r := (A : ℚ) / B
  have xp : 0 < (X : ℝ) := by exact_mod_cast hX
  have bp : 0 < (B : ℝ) := by exact_mod_cast hB
  have dp : 0 < (r.den : ℝ) := by exact_mod_cast r.den_pos
  have db : (r.den : ℝ) ≤ B := by exact_mod_cast den_le (A := A) hB
  have ident : |ξ - (r : ℝ)| * X * B = |(Y : ℝ)*B - X*A| := by
    rw [show |ξ - (r : ℝ)| * X * B = |(ξ - (r : ℝ)) * X * B| by
      rw [abs_mul, abs_mul, abs_of_pos xp, abs_of_pos bp]]
    congr 1
    dsimp [ξ, r]
    push_cast
    field_simp

  have neq : (Y : ℝ)*B ≠ X*A := by exact_mod_cast hne.symm
  have hp : 0 < |ξ - (r : ℝ)| * X * B := by
    rw [ident]
    exact abs_pos.mpr (sub_ne_zero.mpr neq)
  have pos : 0 < |ξ - (r : ℝ)| := by
    by_contra! hh
    rw [le_antisymm hh (abs_nonneg _), zero_mul, zero_mul] at hp
    exact lt_irrefl _ hp
  have herr : |ξ - (r : ℝ)| * X * B < (k : ℝ) := by
    rw [ident, abs_lt]
    have h₁ : (X : ℝ)*A < Y*B+k := by exact_mod_cast hxy
    have h₂ : (Y : ℝ)*B < X*A+k := by exact_mod_cast hyx
    constructor <;> linarith
  have bound : |ξ - (r : ℝ)| * X * r.den < (k : ℝ) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left db (by positivity)) herr
  refine ⟨Real.exists_rat_eq_convergent ?_, pos, bound⟩
  change |ξ - (r : ℝ)| < 1 / (2 * (r.den : ℝ)^2)
  rw [lt_div_iff₀ (by positivity)]
  have hcut : 2*(k : ℝ)*B < X := by exact_mod_cast hsmall
  apply lt_of_mul_lt_mul_right _ xp.le
  calc
    |ξ - (r : ℝ)| * (2 * (r.den : ℝ)^2) * X =
        2 * (|ξ - (r : ℝ)| * X * r.den) * r.den := by ring
    _ < 2 * (k : ℝ) * r.den := by gcongr
    _ ≤ 2 * (k : ℝ) * B := by gcongr
    _ < 1 * (X : ℝ) := by simpa

/-- For M=max(k³,AB), one has M³<X. Multiplying only by A also
gives the stronger k³B³<X needed for the denominator estimate. -/
theorem size_bounds {n k X A B : ℕ} (hk : 2 ≤ k) (ha : 1 ≤ A) (hb : 1 ≤ B)
    (hn : k^12 < n) (hp : (A*B)^4 < n) (hx : n ≤ X*A) :
    k^9 < X ∧ n ≤ X^2 ∧ k^3*B^3 < X ∧ 2*k*B < X := by
  let M := max (k^3) (A*B)
  have km : k^3 ≤ M := le_max_left _ _
  have pm : A*B ≤ M := le_max_right _ _
  have am : A ≤ M := (Nat.le_mul_of_pos_right A hb).trans pm
  have bm : B ≤ M := (Nat.le_mul_of_pos_left B ha).trans pm
  have mp : 0 < M := ha.trans am
  have mn : M^4 < n := by
    rcases le_total (k^3) (A*B) with h | h
    · simpa only [M,max_eq_right h] using hp
    · simpa only [M,max_eq_left h,← pow_mul] using hn
  have cut (t : ℕ) (ht : t * A ≤ M^4) : t < X :=
    Nat.lt_of_mul_lt_mul_right (ht.trans_lt (mn.trans_le hx))
  have mx : M^3 < X := cut _ (by rw [pow_succ M 3]; exact Nat.mul_le_mul_left _ am)
  have bx : k^3 * B^3 < X := by
    apply cut
    calc
      k^3 * B^3 * A = k^3 * (A*B) * B * B := by ring
      _ ≤ M * M * M * M := by gcongr
      _ = M^4 := by ring
  refine ⟨?_, ?_, bx, ?_⟩
  · have h := Nat.pow_le_pow_left km 3
    rw [← pow_mul] at h
    exact h.trans_lt mx
  · have le : A ≤ X := am.trans ((Nat.le_self_pow (by decide : 3 ≠ 0) M).trans mx.le)
    exact hx.trans (by rw [pow_two]; exact Nat.mul_le_mul_left _ le)
  · have kk : 2*k ≤ k^3 := by
      have h := Nat.pow_le_pow_right (by omega : 0 < k) (by decide : 2 ≤ 3)
      rw [pow_two] at h
      exact (Nat.mul_le_mul_right _ hk).trans h
    exact lt_of_le_of_lt (Nat.mul_le_mul kk (Nat.le_self_pow (by decide : 3 ≠ 0) B)) bx

/-- The interval argument after ordering the two cofactors. -/
theorem ordered (pure : H1) (conv : H2) {n k p q e f A B : ℕ}
    (hk : 2^38 ≤ k) (hn : k^12 < n) (hl : k^2 ≤ (Nat.log 2 n)^5)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hpk : p ≤ k) (hqk : q ≤ k)
    (he : 1 ≤ e) (hf : 1 ≤ f) (ha : 1 ≤ A) (hb : 1 ≤ B) (hab : A ≤ B)
    (hfac : B ^ (Nat.primeCounting k / 2) ≤ Nat.factorial (k-1))
    (hprod : (A*B)^4 < n)
    (hx : n ≤ p^e*A) (hx' : p^e*A < n+k)
    (hy : n ≤ q^f*B) (hy' : q^f*B < n+k)
    (hdiff : p^e*A ≠ q^f*B) : False := by
  have hk2 : 2 ≤ k := (by decide : 2 ≤ 2^38).trans hk
  obtain ⟨xlarge,nsq,xb,small⟩ := size_bounds hk2 ha hb hn hprod hx
  have ylarge := (size_bounds hk2 hb ha hn (by rwa [mul_comm B A]) hy).1
  have logx := hl.trans (Nat.pow_le_pow_left (Nat.log_mono_right nsq) 5)
  have xgap : p^e*A < q^f*B+k := hx'.trans_le (Nat.add_le_add_right hy _)
  have ygap : q^f*B < p^e*A+k := hy'.trans_le (Nat.add_le_add_right hx _)
  rcases eq_or_lt_of_le hab with rfl | hab'
  · have xne : p^e ≠ q^f := fun h => hdiff (by rw [h])
    have xclose : p^e < q^f + k := by
      by_contra! h
      have t := Nat.mul_le_mul_right A h
      rw [add_mul] at t
      have t' := Nat.le_mul_of_pos_right k ha
      omega
    have yclose : q^f < p^e + k := by
      by_contra! h
      have t := Nat.mul_le_mul_right A h
      rw [add_mul] at t
      have t' := Nat.le_mul_of_pos_right k ha
      omega
    have kk := Nat.pow_le_pow_right (by omega : 0 < k) (by decide : 2 ≤ 9)
    have cop := coprime_exponents (kk.trans_lt xlarge) (kk.trans_lt ylarge) xne xclose yclose
    exact (pure k p q e f hk hp hq hne hpk hqk he hf cop xlarge ylarge logx xne).elim
      yclose.not_ge xclose.not_ge
  have yx : q^f < p^e := by
    by_contra! h
    have hkq := (Nat.le_self_pow (by decide : 9 ≠ 0) k).trans ylarge.le
    have gap := Nat.mul_le_mul_left (q^f) (show A+1 ≤ B from hab')
    rw [mul_add, mul_one] at gap
    have t := Nat.mul_le_mul_right A h
    omega
  obtain ⟨⟨i, hi⟩, pos, err⟩ := forced_convergent (by omega : 0 < p^e)
    hb small hdiff xgap ygap
  let r := (A : ℚ) / B
  have rpos : 0 < r := div_pos (by exact_mod_cast ha) (by exact_mod_cast hb)
  have rlt : r < 1 := (div_lt_one (by exact_mod_cast hb : (0 : ℚ) < B)).mpr
    (by exact_mod_cast hab')
  have db : r.den ≤ B := den_le hb
  have bound := conv k p q e f hk hp hq hne hpk hqk he hf xlarge ylarge logx yx i
  dsimp only at bound
  rw [← hi] at bound
  exact err.not_ge (bound rpos rlt
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left db _)) xb)
    ((Nat.pow_le_pow_left db _).trans hfac) pos)

theorem main : H1 → H2 → OMA.R_Grimm_grimm_conjecture_weak_R1_H1_R1.H1 := by
  rintro pure conv n k hk hn hl
    ⟨p,q,e,f,A,B,hp,hq,hne,hpk,hqk,he,hf,ha,hb,_,_,fa,fb,prod,hx,hx',hy,hy',hdiff⟩
  rcases le_total A B with le | le
  · exact ordered pure conv hk hn hl hp hq hne hpk hqk he hf ha hb le fb prod hx hx' hy hy' hdiff
  · exact ordered pure conv hk hn hl hq hp hne.symm hqk hpk hf he hb ha le fa
      (by rwa [mul_comm B A]) hy hy' hx hx' hdiff.symm

end OMA.R_Grimm_grimm_conjecture_weak_R1_H1_R1_H1_R1

