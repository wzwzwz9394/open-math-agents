import OMAStatements.S_oeis_a204573
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

-- Source: https://oeis.org/A204573, Colin Barker, September 20, 2014.
-- Credit: @NOELOO6
-- The three interleaved orbits are suggested by Jianing Song's formulas
-- in A204519. Include the initial zero to index the scan directly.
open OMA.S_oeis_a204573 PowerSeries

def M (p : ℕ × ℕ) := (5*p.1+12*p.2, 2*p.1+5*p.2)
def P : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | 1 => (1,0)
  | 2 => (2,0)
  | 3 => (3,1)
  | n+4 => M (P (n+1))

def G (p : ℕ × ℕ) := p.1^2/6 = p.2^2

theorem invariant (p) : G (M p) ↔ G p := by
  have : (M p).1^2 + 6*p.2^2 = 6*(M p).2^2 + p.1^2 := by unfold M; ring
  unfold G
  omega

theorem valid (n) : G (P n) := by
  match n with
  | 0 | 1 | 2 | 3 => rfl
  | n+4 => exact (invariant _).mpr (valid (n+1))

theorem inc (n) : (P n).1 < (P (n+1)).1 ∧ (P n).2 ≤ (P (n+1)).2 := by
  match n with
  | 0 | 1 | 2 | 3 => decide
  | n+4 =>
    obtain ⟨h,g⟩ := inc (n+1)
    change (M (P (n+1))).1 < (M (P (n+1+1))).1 ∧ (M (P (n+1))).2 ≤ (M (P (n+1+1))).2
    simp only [M]
    omega

theorem cover (x y : ℕ) (h : x^2/6=y^2) : ∃ i, P i = (x,y) := by
  induction x using Nat.strongRecOn generalizing y with
  | ind x ih =>
    have l : 6*y^2 ≤ x^2 := by omega
    have u : x^2 ≤ 6*y^2+5 := by omega
    by_cases b : y < 5
    · have g : x < 12 := by
        by_contra! t
        nlinarith [Nat.mul_self_le_mul_self (show y ≤ 4 by omega),Nat.mul_self_le_mul_self t]
      have s : ∀ i : Fin 12, ∀ j : Fin 5, i.val^2/6=j.val^2 →
          ∃ k : Fin 7, P k.val = (i.val,j.val) := by decide
      obtain ⟨k,hk⟩ := s ⟨x,g⟩ ⟨y,b⟩ h
      exact ⟨k,hk⟩
    have d := Nat.mul_self_le_mul_self (show 5 ≤ y by omega)
    have a : 12*y < 5*x := by by_contra! t; nlinarith [Nat.mul_self_le_mul_self t]
    have c : 2*x ≤ 5*y := by by_contra! t; nlinarith [Nat.mul_self_le_mul_self t.le]
    let p := (5*x-12*y,5*y-2*x)
    have e : M p = (x,y) := by simp only [M,p,Prod.mk.injEq]; omega
    have gp : G p := (invariant _).mp (e.symm ▸ (show G (x,y) from h))
    obtain ⟨_|i,g⟩ := ih p.1 (by dsimp [p]; omega) p.2 gp
    · simp [P,p] at g; omega
    · exact ⟨i+4,by rw [P,g]; exact e⟩

def roots (n) := (P n).1

theorem scan : Nat.nth (fun x => IsSquare (x^2/6)) = roots := by
  have m : StrictMono roots := strictMono_nat_of_lt_succ fun n => (inc n).1
  have g : Set.range roots = {x | IsSquare (x^2/6)} := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨(P i).2, (valid i).trans (pow_two _)⟩
    · rintro ⟨y,h⟩
      obtain ⟨i,e⟩ := cover x y (h.trans (pow_two _).symm)
      exact ⟨i,congrArg Prod.fst e⟩
  have h : {x : ℕ | IsSquare (x^2/6)}.Infinite := g ▸ Set.infinite_range_of_injective m.injective
  exact ((Nat.nth_strictMono h).range_inj m).mp ((Nat.range_nth_of_infinite h).trans g.symm)

theorem OMA.solution : type_of% @OMA.S_oeis_a204573.main := by
  have e (n) : a (n+1) = (P n).2^2 := by
    simpa [a,scan,roots] using (show (P n).1^2/6=(P n).2^2 from valid n)
  have recu (n) (hn : 10<n) : (a n:ℤ) = 99*a (n-3)-99*a (n-6)+a (n-9) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
    change (a (k+10+1):ℤ) = 99*a (k+7+1)-99*a (k+4+1)+a (k+1+1)
    simp only [e,P,M,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    ring
  refine ⟨recu,?_⟩
  let f := mk fun n => (a n:ℤ)
  rw [show (1-99*X^3+99*X^6-X^9)*f = f-C 99*(X^3*f)+C 99*(X^6*f)-X^9*f by
        simp only [map_ofNat]; ring,
      show (X^4*(X^6+16*X^5+4*X^4+22*X^3+16*X^2+4*X+1) : ℤ⟦X⟧) =
        X^10+C 16*X^9+C 4*X^8+C 22*X^7+C 16*X^6+C 4*X^5+X^4 by
        simp only [map_ofNat]; ring]
  ext n
  simp only [map_sub,map_add,coeff_C_mul,coeff_X_pow_mul',coeff_X_pow,f,coeff_mk]
  by_cases h : n ≤ 10
  · interval_cases n <;> norm_num [a,scan,roots,P,M]
  simp (disch := omega) only [if_pos,if_neg,mul_zero,add_zero]
  linarith [recu n (by omega)]
