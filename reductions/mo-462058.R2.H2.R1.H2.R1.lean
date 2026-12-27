import OMAReductions.R_mo_462058_R2_H2_R1

-- Reduction mo-462058.R2.H2.R1.H2.R1 of step mo-462058.R2.H2.R1.H2
-- Credit: @MonMothma1ABY

/-!
# Polarization of the finite orientation problem

GSofer's MathOverflow question 462058, formalized by Brean0.
We use the marked moments of a458312 and the reflection lemmas of
the parent. The idea of extracting an outer layer from the leading
period coefficients is due to a458312.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6966106ee76f738be40e7509961fbb5932aa52a6/proofs/mo-462058.R2.H2.R1.H1.lean

Form the signed sources A = f - g and B = f - transpose(g). They
are skew, disjoint, and take only the three values -1,0,1. The two
first-moment differences R and T evolve by the ordinary grid recurrence
with forcing terms A*P and B*P, where P is the unmarked walk count.
We prove that the symmetric cross term vanishes at every length.
This eliminates the symmetric part of the markings and the multiset
of observations.

For H1, consider the period expansion of the corner series U at (a,b)
in the sibling proof. In the coefficient of its derivative period,
after multiplication by X^(a+b+4), the constant term is
  -(a+1)! (b+1)! / (4 (a+b+3)!).
The kernel between (a,b) and (c,d) is the sum of the corner series at
(a+c-2i,b+d-2j) for i up to min a c and j up to min b d, by the path
recurrence in each coordinate. In the cubic derivative term of the
cross response, after multiplication by X^(2r+2s+12), only a+b=r,
c+d=s and i=j=0 can contribute at degree zero. Clearing the common
denominator gives the weights below. Extracting this coefficient calls
for the cubic analogue of the sibling's independence argument.

H2 is a separate finite noncancellation question about signed rows.
Both H1 and H2 are proposed sufficient conditions.
-/

namespace OMA.R_mo_462058_R2_H2_R1_H2_R1

open Finset OMA.S_mo_462058 OMA.R_mo_462058_R2
open OMA.R_mo_462058_R2_H2_R1

/-- Extract the outer coefficient of a vanishing cross response. -/
def H1 : Prop :=
  ∀ (r s : ℕ) (A B : Vertex → ℚ) (P R T : ℕ → Vertex → ℚ),
  (∀ v, A v ≠ 0 → v.1 + v.2 ≤ r) →
  (∀ v, B v ≠ 0 → v.1 + v.2 ≤ s) →
  (∀ v : Vertex, A (v.2,v.1) = -A v) →
  (∀ v : Vertex, B (v.2,v.1) = -B v) →
  (∀ v, P 0 v = if v = (0,0) then 1 else 0) →
  (∀ n v, P (n+1) v = ((neighbors v).map (P n)).sum) →
  (∀ v, R 0 v = 0) → (∀ v, T 0 v = 0) →
  (∀ n v, R (n+1) v = ((neighbors v).map (R n)).sum + A v * P (n+1) v) →
  (∀ n v, T (n+1) v = ((neighbors v).map (T n)).sum + B v * P (n+1) v) →
  (∀ N : ℕ, (∑ j ∈ range (N+1), ∑ v ∈ Iic ((N,N) : Vertex),
    P j v * (A v * T (N-j) v + B v * R (N-j) v)) = 0) →
  let a := fun i => A (i,r-i)
  let b := fun i => B (i,s-i)
  let W := fun m i : ℕ => ((i+1).factorial : ℚ) * (m-i+1).factorial
  (∑ i ∈ range (r+1), ∑ j ∈ range (s+1),
    a i * b j * W r i * W s j * W (r+s) (i+j)) = 0

/-- Finite noncancellation for two signed outer rows. -/
def H2 : Prop :=
  ∀ (r s : ℕ) (a b : ℕ → ℚ),
  (∀ i ≤ r, a i = 0 ∨ a i = 1 ∨ a i = -1) →
  (∀ i ≤ s, b i = 0 ∨ b i = 1 ∨ b i = -1) →
  (∀ i ≤ r, a (r-i) = -a i) →
  (∀ i ≤ s, b (s-i) = -b i) →
  (r = s → ∀ i ≤ r, a i = 0 ∨ b i = 0) →
  (∃ i ≤ r, a i ≠ 0) → (∃ i ≤ s, b i ≠ 0) →
  let W := fun m i : ℕ => ((i+1).factorial : ℚ) * (m-i+1).factorial
  (∑ i ∈ range (r+1), ∑ j ∈ range (s+1),
    a i * b j * W r i * W s j * W (r+s) (i+j)) ≠ 0

lemma outer_row (A : Vertex → ℚ) (f : {v | A v ≠ 0}.Finite)
    (h : ∃ v, A v ≠ 0) :
    ∃ r : ℕ, (∀ v, A v ≠ 0 → v.1 + v.2 ≤ r) ∧ ∃ i ≤ r, A (i,r-i) ≠ 0 := by
  obtain ⟨⟨x,y⟩,hxy,hmax⟩ := Set.exists_max_image {v | A v ≠ 0}
    (fun v : Vertex => v.1 + v.2) f h
  refine ⟨x+y,hmax,x,by omega,?_⟩
  rw [Nat.add_sub_cancel_left]
  exact hxy

lemma skew_row (A : Vertex → ℚ) (h : ∀ v : Vertex, A (v.2,v.1) = -A v)
    (r i : ℕ) (hi : i ≤ r) : A (r-i,r-(r-i)) = - A (i,r-i) := by
  rw [Nat.sub_sub_self hi]
  exact h (i,r-i)

lemma pairing (P : ℕ → Vertex → ℚ)
    (pt : ∀ j (v : Vertex), P j (v.2,v.1) = P j v)
    (F : ℕ → Vertex → ℚ) (N : ℕ) :
    (∑ j ∈ range (N+1), ∑ v ∈ Iic ((N,N) : Vertex),
      P j v * (F (N-j) v + F (N-j) (v.2,v.1))) =
    2 * ∑ j ∈ range (N+1), ∑ v ∈ Iic ((N,N) : Vertex), P j v * F (N-j) v := by
  have closed (v : Vertex) (h : v ∈ Iic ((N,N) : Vertex)) :
      (v.2,v.1) ∈ Iic ((N,N) : Vertex) := by
    have hv := mem_Iic.mp h
    exact mem_Iic.mpr ⟨hv.2,hv.1⟩
  simp only [mul_add, sum_add_distrib, two_mul]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  exact sum_bij' (fun v _ => (v.2,v.1)) (fun v _ => (v.2,v.1)) closed closed
    (fun _ _ => rfl) (fun _ _ => rfl) (fun v _ => by rw [pt])

lemma local_cross (a b c d x y z w : ℚ)
    (h : a + c = b + d) (k : z - w = -(x-y)) :
    (a-b)*(x-w) + (a-d)*(x-y) = (a*x + c*z) - (b*y + d*w) := by
  rw [show c = b+d-a by linarith, show z = w - (x-y) by linarith]
  ring

/-- A piece of the moment calculation common to the two orientations. -/
lemma forcing (P X Y : ℕ → Vertex → ℚ) (F G : Vertex → ℚ)
    (hx : ∀ n v, X (n+1) v = ((neighbors v).map (X n)).sum + F v * P (n+1) v)
    (hy : ∀ n v, Y (n+1) v = ((neighbors v).map (Y n)).sum + G v * P (n+1) v)
    (n : ℕ) (v : Vertex) :
    X (n+1) v - Y (n+1) v =
      ((neighbors v).map (fun w => X n w - Y n w)).sum + (F v - G v) * P (n+1) v := by
  rw [hx,hy,← HalfPlane.diff_sum]
  ring

lemma signed_difference (b c : Bool) :
    (b.toNat : ℚ) - c.toNat = 0 ∨ (b.toNat : ℚ) - c.toNat = 1 ∨
    (b.toNat : ℚ) - c.toNat = -1 := by
  cases b <;> cases c <;> norm_num

-- The walk recurrences and energy comparison use HalfPlane.polarized in the parent.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/363791
theorem main : H1 → H2 → OMA.R_mo_462058_R2_H2_R1.H2 := by
  intro extract separate f g hf hg agree fixed _ obs
  by_contra different
  let F : Vertex → ℚ := fun v => (f v).toNat
  let G : Vertex → ℚ := fun v => (g v).toNat
  let A := fun v : Vertex => F v - G v
  let B := fun v : Vertex => F v - G (v.2,v.1)
  have fold (v : Vertex) : F v + F (v.2,v.1) = G v + G (v.2,v.1) := by
    unfold F G
    exact_mod_cast agree v
  have askew (v : Vertex) : A (v.2,v.1) = -A v := by
    dsimp only [A]
    linarith [fold v]
  have bskew (v : Vertex) : B (v.2,v.1) = -B v := by
    dsimp only [B]
    linarith [fold v]
  have disj (v : Vertex) : A v = 0 ∨ B v = 0 := by
    have h := agree v
    cases a : f v <;> cases b : f (v.2,v.1) <;> cases c : g v <;>
      cases d : g (v.2,v.1) <;> simp [a,b,c,d,A,B,F,G] at h ⊢
  have af : {v | A v ≠ 0}.Finite := by
    refine (hf.union hg).subset ?_
    intro v hv
    by_contra h
    change ¬ (f v = true ∨ g v = true) at h
    exact hv (by simp [A,F,G,(not_or.mp h).1,(not_or.mp h).2])
  have bf : {v | B v ≠ 0}.Finite := by
    refine (hf.union (hg.image Prod.swap)).subset ?_
    intro v hv
    by_cases h : f v = true
    · exact Or.inl h
    right
    refine ⟨(v.2,v.1),?_,rfl⟩
    change g (v.2,v.1) = true
    by_contra he
    exact hv (by simp [B,F,G,h,he])
  have an : ∃ v, A v ≠ 0 := by
    by_contra! h
    apply different
    funext v
    have e := h v
    cases a : f v <;> cases b : g v <;> simp [A,F,G,a,b] at e ⊢
  obtain ⟨u,_,hu,hut,hg'⟩ := fixed
  have gu : g (u.2,u.1) = false := by
    have h := agree u
    cases e : g (u.2,u.1) <;> simp [hu,hut,hg',e] at h ⊢
  obtain ⟨r,ar,ra⟩ := outer_row A af an
  obtain ⟨s,bs,sb⟩ := outer_row B bf ⟨u,by norm_num [B,F,G,hu,gu]⟩
  apply separate r s (fun i => A (i,r-i)) (fun i => B (i,s-i))
    (fun _ _ => signed_difference _ _) (fun _ _ => signed_difference _ _)
    (skew_row A askew r) (skew_row B bskew s)
    (by rintro rfl i _; exact disj (i,r-i)) ra sb
  obtain ⟨V,W,readf,hz,hs,h₀,hm⟩ := counts f
  obtain ⟨U,Z,readg,gz,gs,g₀,gm⟩ := counts g
  let P := fun n v => W n 0 v
  let X := fun n v => V n 1 v
  let Y := fun n v => U n 1 v
  have P0 : ∀ v, P 0 v = if v=(0,0) then 1 else 0 := by
    intro v
    simp [P,hz]
  have Ps : ∀ n v, P (n+1) v = ((neighbors v).map (P n)).sum := by
    intro n v
    exact (hs n 0 v).trans (by rw [show V n 0 = P n from funext (h₀ n)])
  have pt := GridID.mirror P P0 Ps
  have hw : ∀ j v, Z j 0 v = P j v := by
    intro j
    induction j with
    | zero => intro v; simp [gz,P0]
    | succ j ih =>
      have hU : U j 0 = P j := funext fun v => (g₀ _ _).trans (ih _)
      intro v
      rw [gs,hU,Ps]
  have xs (n : ℕ) (v : Vertex) : X (n+1) v = ((neighbors v).map (X n)).sum +
      F v * P (n+1) v := by
    unfold X
    rw [hm _ 0,hs _ 1]
    cases e : f v <;> simp [F,e,P]
  have ys (n : ℕ) (v : Vertex) : Y (n+1) v = ((neighbors v).map (Y n)).sum +
      G v * P (n+1) v := by
    unfold Y
    rw [gm _ 0,gs _ 1,hw]
    cases e : g v <;> simp [G,e]
  have z (v : Vertex) : X 0 v = Y 0 v := by
    by_cases h : v = (0,0)
    · subst v
      simp [X,Y,hm,gm,hz,gz,HalfPlane.diag_eq agree (0,0) rfl]
    simp [X,Y,hm,gm,hz,gz,h]
  have zt (v : Vertex) : X 0 v = Y 0 (v.2,v.1) := by
    rw [z]
    obtain ⟨a,b⟩ := v
    by_cases h : (a,b) = ((0,0) : Vertex)
    · simp only [Prod.mk.injEq] at h
      rw [h.1,h.2]
    have h' : (b,a) ≠ ((0,0) : Vertex) := by simpa [and_comm] using h
    simp [Y,gm,gz,h,h']
  have yt (n : ℕ) (v : Vertex) : Y (n+1) (v.2,v.1) =
      ((neighbors v).map (fun w => Y n (w.2,w.1))).sum +
      G (v.2,v.1) * P (n+1) v := by rw [ys,HalfPlane.reflect_sum,pt]
  let R := fun n v => X n v - Y n v
  let T := fun n (v : Vertex) => X n v - Y n (v.2,v.1)
  have rs := forcing P X Y F G xs ys
  have ts := forcing P X (fun n (v : Vertex) => Y n (v.2,v.1)) F
    (fun v : Vertex => G (v.2,v.1)) xs yt
  have rz : ∀ v, R 0 v = 0 := fun v => sub_eq_zero.mpr (z v)
  have skew := HalfPlane.half_skew R (fun n v => A v * P n v) rz rs
    (by intro n v; rw [askew,pt,neg_mul])
  apply extract r s A B P R T ar bs askew bskew P0 Ps rz
    (fun v => sub_eq_zero.mpr (zt v)) rs ts
  intro N
  have same (i : ℕ) : V N i (0,0) = U N i (0,0) := by
    by_cases he : N%2=0
    · obtain ⟨m,hmul⟩ : ∃ m, N = 2*m := ⟨N/2,by omega⟩
      rw [hmul,readf,readg,obs]
    rw [(outside hz hs h₀ hm N i (0,0) (Or.inr he)).2,
      (outside gz gs g₀ gm N i (0,0) (Or.inr he)).2]
  let L := fun n v => if f v then X n v else 0
  let M := fun n v => if g v then Y n v else 0
  have eq :
      (∑ j ∈ range (N+1), ∑ v ∈ Iic ((N,N) : Vertex), P j v * L (N-j) v) =
      ∑ j ∈ range (N+1), ∑ v ∈ Iic ((N,N) : Vertex), P j v * M (N-j) v := by
    have eg := HalfPlane.energy g gz gs g₀ gm N
    simp only [hw] at eg
    exact (HalfPlane.energy f hz hs h₀ hm N).trans
      ((congrArg₂ (· + ·) (same 2) (same 1)).trans eg.symm)
  have lc (n : ℕ) (v : Vertex) :
      A v * T n v + B v * R n v =
      (L n v + L n (v.2,v.1)) - (M n v + M n (v.2,v.1)) := by
    have l (w : Vertex) : L n w = F w * X n w := by cases e : f w <;> simp [F,L,e]
    have m (w : Vertex) : M n w = G w * Y n w := by cases e : g w <;> simp [G,M,e]
    rw [l,l,m,m]
    exact local_cross _ _ _ _ _ _ _ _ (fold v) (skew n v)
  simp only [lc,mul_sub,sum_sub_distrib]
  rw [pairing P pt L N,pairing P pt M N,eq,sub_self]

end OMA.R_mo_462058_R2_H2_R1_H2_R1
