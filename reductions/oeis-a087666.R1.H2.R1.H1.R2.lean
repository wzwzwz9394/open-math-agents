import OMAReductions.R_oeis_a087666_R1_H2_R1
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-!
Two maximal constant-digit runs for floor approximate squaring. This removes
whole infinite families of progressions at arbitrarily large stopping times.
The remaining cases switch from digit two to one and then back to two.
The initial run parity determines the required leading ternary unit.
-/
-- Credit: @KishanBagaria
namespace OMA.R_oeis_a087666_R1_H2_R1_H1_R2
open OMA.S_oeis_a087666
open OMA.R_oeis_a087666_R1 (b_eq den_third)

private lemma exit_digit (r s u : ℕ) (hr : r<3) :
    ((fun z : ℕ => z*(z/3))^[s] (3+r+3^s*u))%3 = (r+r^s*u)%3 := by
  let f := fun z : ℕ => z*(z/3)
  change (f^[s] _)%3=_
  induction s generalizing u with
  | zero => simp [Nat.add_assoc,Function.iterate_zero_apply]
  | succ s ih =>
    let e := 3^s*u
    let v := u*(6+r+3*e)
    have seed : 3+r+3^(s+1)*u=3+r+3*e := by dsimp [e]; ring
    have step : f (3+r+3^(s+1)*u)=3+r+3^s*v := by
      rw [seed]; unfold f
      rw [show (3+r+3*e)/3 = 1+e by omega]
      dsimp [v,e]; ring
    have vmod : v ≡ u*r [MOD 3] := by
      apply Nat.ModEq.mul_left
      change (6+r+3*e)%3=r%3
      omega
    rw [Function.iterate_succ_apply,step,ih]
    have heq : r+r^s*(u*r)=r+r^(s+1)*u := by ring
    rw [←heq]; exact (vmod.mul_left _).add_left _

private lemma three_part (m : ℕ) (hm : 0 < m) : ∃ a u : ℕ, m=3^a*u ∧ u%3≠0 := by
  refine ⟨m.factorization 3, m / (3^m.factorization 3), (Nat.ordProj_mul_ordCompl_eq_self m 3).symm,?_⟩
  intro hz
  exact Nat.not_dvd_ordCompl (by decide : Nat.Prime 3) (by omega : m≠0) (Nat.dvd_of_mod_eq_zero hz)

private lemma power_digit (s : ℕ) : 2^s%3 = if s%2=0 then 1 else 2 := by
  induction s with
  | zero => decide
  | succ s ih => rw [pow_succ,Nat.mul_mod,ih]; split_ifs <;> omega

private lemma above {n : ℕ} (hn : 6≤n) (s : ℕ) : 6≤(fun z : ℕ => z*(z/3))^[s] n := by
  induction s with
  | zero => exact hn
  | succ s ih =>
    rw [Function.iterate_succ_apply']
    let a := (fun z : ℕ => z*(z/3))^[s] n
    change 6≤a at ih
    change 6≤a*(a/3)
    have h := Nat.mul_le_mul_left a (show 1≤a/3 by omega)
    omega

/-- Odd initial run length. The surviving first unit is one. The numerator
reached after the second run is restricted to actual two-switch images. -/
def H1 : Prop := ∀ s u t v : ℕ, 3 ≤ s → s%2=1 → u%3=1 → 1 ≤ t → v%3=1 →
  let f := fun z : ℕ => z*(z/3)
  f^[s] (5+3^s*u)=4+3^t*v → ∃ k : ℕ, (b (f^[t] (4+3^t*v)) k).den=1

/-- Even initial run length. The surviving first unit is two. -/
def H2 : Prop := ∀ s u t v : ℕ, 3 ≤ s → s%2=0 → u%3=2 → 1 ≤ t → v%3=1 →
  let f := fun z : ℕ => z*(z/3)
  f^[s] (5+3^s*u)=4+3^t*v → ∃ k : ℕ, (b (f^[t] (4+3^t*v)) k).den=1

theorem main : H1 → H2 → OMA.R_oeis_a087666_R1_H2_R1.H1 := by
  intro oddCase evenCase n hn hres
  let f := fun z : ℕ => z*(z/3)
  have hn0 : n = 5+27*((n-5)/27) := by omega
  obtain ⟨a,u,ha,hu⟩ := three_part ((n-5)/27) (by omega)
  let s := a+3
  have hn' : n=5+3^s*u := by
    calc n = 5+27*((n-5)/27) := hn0
         _ = 5+3^s*u := by rw [ha]; dsimp [s]; ring
  let m := f^[s] n
  have e1 : m%3=(2+2^s*u)%3 := by
    dsimp [m]; rw [hn']; exact exit_digit 2 s u (by decide)
  have hd1 : m%3=(2+(if s%2=0 then 1 else 2)*(u%3))%3 := by
    rw [e1,Nat.add_mod, Nat.mul_mod, power_digit]; simp [Nat.add_mod]
  by_cases hstop : m%3=0
  · exact ⟨s,by rw [b_eq]; exact den_third _ hstop⟩
  have hmres : m%3=1 := by split_ifs at hd1 <;> omega
  have hm := above hn s
  change 6 ≤ m at hm
  have hm0 : m=4+3*((m-4)/3) := by omega
  obtain ⟨d,v,hd,hv⟩ := three_part ((m-4)/3) (by omega)
  let t := d+1
  have hm' : m=4+3^t*v := by
    calc m = 4+3*((m-4)/3) := hm0
         _ = 4+3^t*v := by rw [hd]; dsimp [t]; ring
  let z := f^[t] m
  have e2 : z%3=(1+v)%3 := by
    dsimp [z]; rw [hm']; simpa using exit_digit 1 t v (by decide)
  have joinI (k : ℕ) : f^[s+t+k] n=f^[k] z := by
    rw [Nat.add_comm (s+t) k,Function.iterate_add_apply,Nat.add_comm s t,Function.iterate_add_apply]
  by_cases hstop2 : z%3=0
  · refine ⟨s+t, ?_⟩
    rw [b_eq]; apply den_third
    change (f^[s+t] n)%3=0
    have he : f^[s+t] n=z := by simpa using joinI 0
    rw [he];exact hstop2
  have hv1 : v%3=1 := by omega
  have linking : f^[s] (5+3^s*u)=4+3^t*v := hn' ▸ hm'
  have tail : ∃ k : ℕ, (b (f^[t] (4+3^t*v)) k).den=1 := by
    by_cases hp : s%2=0
    · exact evenCase s u t v (by dsimp [s];omega) hp (by rw [if_pos hp] at hd1;omega) (by dsimp [t];omega) hv1 linking
    · exact oddCase s u t v (by dsimp [s];omega) (by omega) (by rw [if_neg hp] at hd1;omega) (by dsimp [t];omega) hv1 linking
  obtain ⟨k,hk⟩ := tail
  rw [←hm',b_eq] at hk
  refine ⟨s+t+k, ?_⟩
  rw [b_eq];change (((f^[s+t+k] n : ℕ) : ℚ)/3).den=1
  rw [joinI];exact hk

end OMA.R_oeis_a087666_R1_H2_R1_H1_R2
