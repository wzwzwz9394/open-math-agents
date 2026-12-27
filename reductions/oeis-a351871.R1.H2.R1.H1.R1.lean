import OMAReductions.R_oeis_a351871_R1_H2_R1

-- Reduction oeis-a351871.R1.H2.R1.H1.R1 of step oeis-a351871.R1.H2.R1.H1
-- Credit: @LiamQuatrevaux

/-!
# Reduction of the periodic-gcd alternative to coprime seeds

Eventual periodicity of the adjacent gcd sequence is reduced to the case
of a coprime mixed starting pair, together with the existence of a coprime
consecutive pair somewhere in every positive orbit.
-/

namespace OMA.R_oeis_a351871_R1_H2_R1_H1_R1

open OMA.S_oeis_a351871

private theorem step (x y n : ℕ) :
    let a := term x y
    let g := (a n).gcd (a (n+1))
    a (n+2) = g + (a n+a (n+1))/g := rfl

private theorem multiplied (x y n : ℕ) :
    let a := term x y
    let g := (a n).gcd (a (n+1))
    g*a (n+2) = g*g+a n+a (n+1) := by
  dsimp only
  rw [step x y n, Nat.mul_add]
  have hd := Nat.dvd_add (Nat.gcd_dvd_left (term x y n) (term x y (n+1)))
    (Nat.gcd_dvd_right (term x y n) (term x y (n+1)))
  have h := Nat.div_mul_cancel hd
  grind

private theorem term_pos {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (n : ℕ) :
    0 < term x y n ∧ 0 < term x y (n+1) := by
  induction n with
  | zero => exact ⟨hx,hy⟩
  | succ n ih =>
    refine ⟨ih.2,?_⟩
    rw [step]
    exact Nat.add_pos_left (Nat.gcd_pos_of_pos_left _ ih.1) _

private theorem mixed_parity {x y : ℕ} (mixed : ¬(Odd x ∧ Odd y)) (n : ℕ) :
    term x y n % 2 = 0 ∨ term x y (n+1) % 2 = 0 := by
  induction n with
  | zero =>
    change x%2=0 ∨ y%2=0
    by_cases hx : x%2=0
    · exact Or.inl hx
    by_cases hy : y%2=0
    · exact Or.inr hy
    exact False.elim (mixed ⟨⟨x/2, by omega⟩,⟨y/2, by omega⟩⟩)
  | succ n ih =>
    let a := term x y n
    let b := term x y (n+1)
    let c := term x y (n+2)
    let g := a.gcd b
    change b%2=0 ∨ c%2=0
    change a%2=0 ∨ b%2=0 at ih
    by_cases h : b%2=0
    · exact Or.inl h
    have ha : a%2=0 := ih.resolve_right h
    have hg : g%2=1 := by
      obtain ⟨l,hl⟩ := Nat.gcd_dvd_right a b
      change b=g*l at hl
      have hmod := congrArg (fun t : ℕ => t%2) hl
      rw [Nat.mul_mod] at hmod
      by_cases z : g%2=0
      · simp [z] at hmod
        contradiction
      · omega
    have he : g*c = g*g+a+b := multiplied x y n
    have hmod := congrArg (fun t : ℕ => t%2) he
    rw [Nat.mul_mod, Nat.add_mod, Nat.add_mod (g*g), Nat.mul_mod g g, hg, ha] at hmod
    simp at hmod
    exact Or.inr (by omega)

private theorem reseed (x y K t : ℕ) :
    st (term x y K) (term x y (K+1)) t = st x y (K+t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [show K+(t+1)=(K+t)+1 by omega]
    simp only [st,ih]

private theorem term_shift (x y K t : ℕ) :
    term (term x y K) (term x y (K+1)) t = term x y (K+t) :=
  congrArg Prod.fst (reseed x y K t)

private theorem gcd_shift (x y K t : ℕ) :
    (term (term x y K) (term x y (K+1)) t).gcd
        (term (term x y K) (term x y (K+1)) (t+1)) =
      (term x y (K+t)).gcd (term x y (K+t+1)) := by
  rw [term_shift, term_shift, Nat.add_assoc]

/-- Eventual periodicity of adjacent gcds for coprime mixed seeds. -/
def H1 : Prop := ∀ x y : ℕ, 0 < x → 0 < y → ¬ (Odd x ∧ Odd y) →
  x.gcd y = 1 →
  let g := fun n => (term x y n).gcd (term x y (n+1))
  ∃ N p : ℕ, 0 < p ∧ ∀ n, g (N+(n+p)) = g (N+n)

/-- Every positive orbit has a consecutive coprime pair. -/
def H2 : Prop := ∀ x y : ℕ, 0 < x → 0 < y →
  ∃ n : ℕ, (term x y n).gcd (term x y (n+1)) = 1

theorem main : H1 → H2 → OMA.R_oeis_a351871_R1_H2_R1.H1 := by
  intro h1 h2 x y hx hy hmix
  obtain ⟨k, hkg⟩ := h2 x y hx hy
  let u := term x y k
  let v := term x y (k+1)
  have hup : 0 < u := (term_pos hx hy k).1
  have hvp : 0 < v := (term_pos hx hy k).2
  have hmuv : ¬ (Odd u ∧ Odd v) := by
    have h := mixed_parity hmix k
    change u % 2 = 0 ∨ v % 2 = 0 at h
    rintro ⟨hou, hov⟩
    have hu := Nat.odd_iff.mp hou
    have hv := Nat.odd_iff.mp hov
    omega
  obtain ⟨N, p, hp, hper⟩ := h1 u v hup hvp hmuv hkg
  refine ⟨k+N, p, hp, ?_⟩
  intro n
  have h := hper n
  change (term x y (k+N+(n+p))).gcd (term x y (k+N+(n+p)+1)) =
    (term x y (k+N+n)).gcd (term x y (k+N+n+1))
  rw [show k+N+(n+p)+1 = (k+(N+(n+p)))+1 by omega,
      show k+N+n+1 = (k+(N+n))+1 by omega,
      show k+N+(n+p) = k+(N+(n+p)) by omega,
      show k+N+n = k+(N+n) by omega]
  rw [← gcd_shift x y k (N+(n+p)), ← gcd_shift x y k (N+n)]
  simpa only [u, v] using h

end OMA.R_oeis_a351871_R1_H2_R1_H1_R1
