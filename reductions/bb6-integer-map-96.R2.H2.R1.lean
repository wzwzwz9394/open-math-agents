import OMAReductions.R_bb6_integer_map_96_R2
import Mathlib

-- Credit: @qixingyiguan
-- Source: bb6-integer-map-96.R2 by @sturdy4days
-- Only two precursor lines of the forbidden diagonal need be excluded.
namespace OMA.R_bb6_integer_map_96_R2_H2_R1

def H1 : Prop :=
  let F := fun p : ℕ × ℕ × ℕ =>
    let a := p.1
    let b := p.2.1
    let d := p.2.2
    if a = 0 then
      if d = 0 then (0,0,2*b+4)
      else if d = 1 then (0,2,if b = 0 then 5 else 2*b+1)
      else if d ≤ b+1 then (3*d-4,3,2*b+3-2*d)
      else if d = b+3 then (3*b+2,0,6)
      else if d = b+4 then (3*b+4,0,4)
      else (3*b+3,2,d-(b+5))
    else if a = 1 then
      if d = 0 then (0,1,2*b+1)
      else if b = 0 then (0,0,d+2)
      else (0,1,2*b+4*d+1)
    else if d = 0 then (a-2,2,2*b+1)
    else if a = 2 then (0,b+1,d-1)
    else (a-3,b+2,d-1)
  ∀ n b : ℕ, F^[n] (0,1,57) ≠ (2,b,b+4)

def H2 : Prop :=
  let F := fun p : ℕ × ℕ × ℕ =>
    let a := p.1
    let b := p.2.1
    let d := p.2.2
    if a = 0 then
      if d = 0 then (0,0,2*b+4)
      else if d = 1 then (0,2,if b = 0 then 5 else 2*b+1)
      else if d ≤ b+1 then (3*d-4,3,2*b+3-2*d)
      else if d = b+3 then (3*b+2,0,6)
      else if d = b+4 then (3*b+4,0,4)
      else (3*b+3,2,d-(b+5))
    else if a = 1 then
      if d = 0 then (0,1,2*b+1)
      else if b = 0 then (0,0,d+2)
      else (0,1,2*b+4*d+1)
    else if d = 0 then (a-2,2,2*b+1)
    else if a = 2 then (0,b+1,d-1)
    else (a-3,b+2,d-1)
  ∀ n b : ℕ, F^[n] (0,1,57) ≠ (3,b,b+5)

section

set_option maxHeartbeats 2400000 in
theorem main : H1 → H2 → OMA.R_bb6_integer_map_96_R2.H2 := by
  intro h₁ h₂
  let F := fun p : ℕ × ℕ × ℕ =>
    let a := p.1
    let b := p.2.1
    let d := p.2.2
    if a = 0 then
      if d = 0 then (0,0,2*b+4)
      else if d = 1 then (0,2,if b = 0 then 5 else 2*b+1)
      else if d ≤ b+1 then (3*d-4,3,2*b+3-2*d)
      else if d = b+3 then (3*b+2,0,6)
      else if d = b+4 then (3*b+4,0,4)
      else (3*b+3,2,d-(b+5))
    else if a = 1 then
      if d = 0 then (0,1,2*b+1)
      else if b = 0 then (0,0,d+2)
      else (0,1,2*b+4*d+1)
    else if d = 0 then (a-2,2,2*b+1)
    else if a = 2 then (0,b+1,d-1)
    else (a-3,b+2,d-1)
  change ∀ n b : ℕ, F^[n] (0,1,57) ≠ (2,b,b+4) at h₁
  change ∀ n b : ℕ, F^[n] (0,1,57) ≠ (3,b,b+5) at h₂
  let R := fun p : ℕ × ℕ × ℕ => ∃ n : ℕ, F^[n] (0,1,57) = p
  let I := fun a b d : ℕ => R (a,b,d)
  have go (a b d : ℕ) (h : I a b d) : R (F (a,b,d)) := by
    obtain ⟨n,hn⟩ := h
    exact ⟨n+1, by rw [Function.iterate_succ_apply',hn]⟩
  have inv (n : ℕ) : ∀ a b d : ℕ, F^[n] (0,1,57) = (a,b,d) →
      (a=0 → d≠b+2) ∧ (a≠0 → b≠1) := by
    induction n with
    | zero =>
      intro a b d e
      change ((0,1,57) : ℕ × ℕ × ℕ) = (a,b,d) at e
      simp only [Prod.mk.injEq] at e
      omega
    | succ n ih =>
      intro a b d e
      rw [Function.iterate_succ_apply'] at e
      obtain ⟨u,v,w,hu⟩ : ∃ u v w : ℕ, F^[n] (0,1,57) = (u,v,w) := ⟨_,_,_,rfl⟩
      rw [hu] at e
      have h := ih u v w hu
      have h2 : u=2 → w≠v+4 := fun j k => h₁ n v (hu.trans (by rw [j,k]))
      have h3 : u=3 → w≠v+5 := fun j k => h₂ n v (hu.trans (by rw [j,k]))
      dsimp only [F] at e
      split_ifs at e <;> simp only [Prod.mk.injEq] at e <;> omega
  let L := fun (a : ℕ) (f : ∀ i : ℕ, i < a → ℕ → ℕ → ℕ × ℕ) (b d : ℕ) =>
    if hzero : a = 0 then (b,d)
    else if hone : a = 1 then
      if d = 0 then (1,2*b+1)
      else if b = 0 then (0,d+2)
      else (1,2*b+4*d+1)
    else if d = 0 then f (a-2) (by omega) 2 (2*b+1)
    else if a = 2 then (b+1,d-1)
    else f (a-3) (by omega) (b+2) (d-1)
  let D : ℕ → ℕ → ℕ → ℕ × ℕ :=
    WellFounded.fix (C := fun _ : ℕ => ℕ → ℕ → ℕ × ℕ) Nat.lt_wfRel.wf L
  have de (a : ℕ) : D a = L a (fun i _ => D i) :=
    WellFounded.fix_eq (C := fun _ : ℕ => ℕ → ℕ → ℕ × ℕ) Nat.lt_wfRel.wf L a
  have z0 (b d : ℕ) : D 0 b d = (b,d) := by
    rw [de 0]
    simp [L]
  have z1 (b : ℕ) : D 1 b 0 = (1,2*b+1) := by
    rw [de 1]
    simp [L]
  have z2 (d : ℕ) : D 1 0 (d+1) = (0,d+3) := by
    rw [de 1]
    simp [L]
  have z3 (b d : ℕ) : D 1 (b+1) (d+1) = (1,2*b+4*d+7) := by
    rw [de 1]
    simp [L] <;> omega
  have z4 (b d : ℕ) : D 2 b (d+1) = (b+1,d) := by
    rw [de 2]
    simp [L]
  have z5 (a b d : ℕ) : D (a+3) b (d+1) = D a (b+2) d := by
    rw [de (a+3)]
    simp [L, (by omega : a+3 ≠ 1), (by omega : a+3 ≠ 2)]
  have z6 (a b : ℕ) : D (a+2) b 0 = D a 2 (2*b+1) := by
    rw [de (a+2)]
    simp [L, (by omega : a+2 ≠ 1)]
  have drain (a b d : ℕ) (h : I a b d) : R (0,D a b d) := by
    induction a using Nat.strong_induction_on generalizing b d with
    | h a ih =>
      have g := go a b d h
      match a,b,d with
      | 0,b,d => rw [z0]; exact h
      | 1,b,0 => rw [z1]; simpa [F] using g
      | 1,0,d+1 => rw [z2]; simpa [F] using g
      | 1,b+1,d+1 =>
        rw [z3, show 2*b+4*d+7 = 2*(b+1)+4*(d+1)+1 by omega]
        simpa [F] using g
      | 2,b,d+1 => rw [z4]; simpa [F] using g
      | a+3,b,d+1 =>
        rw [z5]
        apply ih a (by omega)
        simpa [F,I,(by omega : a+3 ≠ 1), (by omega : a+3 ≠ 2)] using g
      | a+2,b,0 =>
        rw [z6]
        apply ih a (by omega)
        simpa [F,I,(by omega : a+2 ≠ 1)] using g
  have diag (a b d t : ℕ) : D (a+3*t) b (d+t) = D a (b+2*t) d := by
    induction t generalizing b with
    | zero => simp
    | succ t ih =>
      rw [show a+3*(t+1)=a+3*t+3 by omega, show d+(t+1)=d+t+1 by omega,
        z5,ih,show b+2+2*t=b+2*(t+1) by omega]
  have many (d b : ℕ) (h : I 0 b d) : ∃ n x y : ℕ, x+4=(b+4)*2^n ∧
      y+2*x=d+2*b+2*n ∧ y<2*x+6 ∧ I 0 x y ∧ (2*b+6 ≤ d → 0<n) := by
    induction d using Nat.strong_induction_on generalizing b with
    | h d ih =>
      by_cases hd : 2*b+6 ≤ d
      · let e := d-(2*b+6)
        have hh : R (0,D (3*b+3) 2 (d-(b+5))) := by
          apply drain
          simpa [F,I,show d≠0 by omega,show d≠1 by omega,show ¬d≤b+1 by omega,
            show d≠b+3 by omega,show d≠b+4 by omega] using go 0 b d h
        rw [show 3*b+3=0+3*(b+1) by omega,show d-(b+5)=e+(b+1) by unfold e; omega,
          diag,z0,show 2+2*(b+1)=2*b+4 by omega] at hh
        obtain ⟨n,x,y,hx,hy,hl,hi,_⟩ := ih e (by unfold e; omega) (2*b+4) hh
        refine ⟨n+1,x,y,?_,by unfold e at hy; omega,hl,hi,by omega⟩
        rw [pow_succ,show (b+4)*(2^n*2)=(2*b+4+4)*2^n by ring]
        exact hx
      · exact ⟨0,b,d,by simp,by omega,by omega,h,by omega⟩
  refine ⟨D,z0,z1,z2,z3,z4,z5,z6,fun p => R (0,p),⟨0,rfl⟩,?_⟩
  intro b d hp
  have safe : d ≠ b+2 := by
    obtain ⟨n,hn⟩ := hp
    exact (inv n 0 b d hn).1 rfl
  refine ⟨safe,?_⟩
  split
  · next hd =>
      obtain ⟨n,x,y,hx,hy,hl,hi,hn⟩ := many d b hp
      exact ⟨n,x,y,hn hd,hx,hy,hl,hi⟩
  · have g := go 0 b d hp
    simp only [F, if_true] at g
    split_ifs at g ⊢ <;> first | exact g | exact drain _ _ _ g

end
end OMA.R_bb6_integer_map_96_R2_H2_R1
