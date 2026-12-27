import OMAReductions.R_oeis_a338095_R1
import Mathlib

/-!
# Removing the sign constraint by a triangular bound
Source: Zhi-Wei Sun, https://oeis.org/A338095. Statement by @JeremyDevs.
Credit: @Zihanbubu. The finite-box argument follows @StarrySky123123
(A338095.R2). Here the arithmetic criterion uses a different ternary form.

Write 3(2n+1)=2t^2+R at the largest dyadic level t allowed.
Use R = v^2 + 6u^2 + 3w^2. The bound v+3u ≤ t allows us to
choose either sign of v, so the mod-three condition is automatic.
At 5R ≤ 2t^2 even the linear bound is automatic. Outside that region
ask for a small representation at this level or the preceding one.
The omitted input 21445 has a direct witness below. The two
representation hypotheses are not proved here.
-/

namespace OMA.R_oeis_a338095_R1_H2_R1
open Filter Finset OMA.S_oeis_a338095
open scoped Topology

/-- Unrestricted representation on just one arithmetic progression. -/
def H1 : Prop :=
  ∀ R : ℕ, R % 6 = 1 → ∃ v u w : ℕ, R = v^2 + 6*u^2 + 3*w^2

/-- Two adjacent scales suffice in the outer region, with one explicit exception. -/
def H2 : Prop :=
  ∀ j R : ℕ, 7 ≤ j → R % 6 = 1 → 2*4^j < 5*R → R < 6*4^j →
    2*4^j + R ≠ 128673 →
    ∃ k v u w : ℕ, (k = j ∨ k+1 = j) ∧ v + 3*u ≤ 2^k ∧
      2*4^j + R = 2*4^k + v^2 + 6*u^2 + 3*w^2

lemma hit {n x y z w : ℕ} (h : P n x y z w) : 0 < a n := by
  let S := {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}
  let B := Set.Iic (2*n+1)
  have sub : S ⊆ B ×ˢ (B ×ˢ (B ×ˢ B)) := by
    rintro ⟨p,q,r,s⟩ ht
    have eq : p^2 + q^2 + r^2 + s^2 = 2*n+1 := ht.1
    have small (i : ℕ) : i ≤ i^2 := Nat.le_self_pow (by decide) i
    have hp := small p
    have hq := small q
    have hr := small r
    have hs := small s
    exact ⟨show p ≤ 2*n+1 by omega, show q ≤ 2*n+1 by omega,
      show r ≤ 2*n+1 by omega, show s ≤ 2*n+1 by omega⟩
  have f := Set.finite_Iic (2*n+1)
  exact (Set.ncard_pos ((f.prod (f.prod (f.prod f))).subset sub)).mpr ⟨(x,y,z,w), h⟩

lemma orient (t v u : ℕ) (ht : v+3*u ≤ t)
    (hm : (2*t^2 + v^2) % 3 = 0) :
    ∃ b : ℕ, u ≤ b ∧ b ≤ t ∧ (3*b = t+v ∨ 3*b+v = t) := by
  have cases3 (a : ℕ) : a%3 = 0 ∨ a%3 = 1 ∨ a%3 = 2 := by omega
  have hx : (t+v)%3 = 0 ∨ (t-v)%3 = 0 := by
    rw [pow_two, pow_two, Nat.add_mod, Nat.mul_mod 2, Nat.mul_mod t t, Nat.mul_mod v v] at hm
    rcases cases3 t with e|e|e <;> rcases cases3 v with f|f|f <;>
      norm_num [e,f] at hm <;> omega
  rcases hx with e|e
  · exact ⟨(t+v)/3, by omega, by omega, Or.inl (by omega)⟩
  · exact ⟨(t-v)/3, by omega, by omega, Or.inr (by omega)⟩

lemma buildRep (n k v u w : ℕ) (h : v+3*u ≤ 2^k)
    (e : 3*(2*n+1) = 2*4^k + v^2 + 6*u^2 + 3*w^2) : 0 < a n := by
  have sq : 4^k = (2^k)^2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  rw [sq] at e
  obtain ⟨b,hu,hb,hv⟩ := orient _ v u h (by omega)
  let x := b-u
  let z := 2^k-b
  have xu : x+u = b := Nat.sub_add_cancel hu
  have zb : z+b = 2^k := Nat.sub_add_cancel hb
  apply hit (x := x) (y := b+u) (z := z) (w := w)
  refine ⟨?_, by omega, k+1, by omega, ?_⟩
  · have hs : 9*b^2 + (2^k)^2 = v^2 + 6*b*2^k := by
      rcases hv with h1|h1
      · nlinarith only [congrArg (fun a : ℕ => a^2) h1, congrArg (fun a : ℕ => 2*2^k*a) h1]
      · nlinarith only [congrArg (fun a : ℕ => a^2) h1, congrArg (fun a : ℕ => 6*b*a) h1]
    rw [← zb, ← xu] at hs e
    rw [← xu]
    nlinarith only [hs, e]
  · rw [pow_succ]
    omega

theorem main : H1 → H2 → OMA.R_oeis_a338095_R1.H2 := by
  intro h1 h2 n hn
  by_cases ex : n = 21445
  · subst n
    exact hit (x := 81) (y := 173) (z := 1) (w := 80)
      ⟨by norm_num, by decide, 8, by decide, by norm_num⟩
  let M := 3*(2*n+1)
  let j := Nat.log 4 (M/2)
  have hj : 7 ≤ j := Nat.le_log_of_pow_le (by decide) (by norm_num; unfold M; omega)
  have lo : 4^j ≤ M/2 := Nat.pow_log_le_self _ (by unfold M; omega)
  have hi : M/2 < 4^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at hi
  let R := M - 2*4^j
  have cut : 2*4^j + R = 3*(2*n+1) := by unfold R M; unfold M at lo; omega
  have res : R % 6 = 1 := by
    have : 4^j % 3 = 1 := by rw [Nat.pow_mod]; norm_num
    omega
  by_cases near : 5*R ≤ 2*4^j
  · obtain ⟨v,u,w,hw⟩ := h1 R res
    apply buildRep n j v u w
    · have sq : 4^j = (2^j)^2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
      rw [sq] at near
      have tri : 2*(v+3*u)^2 ≤ 5*R := by
        rw [hw]
        zify
        nlinarith only [sq_nonneg ((v : ℤ) - 2*(u : ℤ)), sq_nonneg (w : ℤ)]
      by_contra! hh
      have : (2^j)^2 < (v+3*u)^2 := Nat.pow_lt_pow_left hh (by decide)
      omega
    · omega
  · obtain ⟨k,v,u,w,_,hb,he⟩ := h2 j R hj res (by omega) (by unfold R; omega) (by omega)
    exact buildRep n k v u w hb (by omega)

end OMA.R_oeis_a338095_R1_H2_R1
