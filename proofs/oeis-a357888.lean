import OMAStatements.S_oeis_a357888

-- Problem: A357888, shortest sides in strictly convex lattice polygons of minimum area.
-- Upstream: statements/oeis-a357888.lean (OMA.S_oeis_a357888.main)
-- Credit: @NONO6202 (Codex, gpt-6)

/-
We work with the cyclically ordered set of primitive edge vectors. In these
coordinates a sum of pair costs gives the area, and relocating a few edges
with the same sum gives an inequality valid for every minimizer.

Fill non-unimodular gaps by inserting the common neighbour from the ear
lemma. Among minimizers use a secondary minimum on the number of large
gaps. The slides in the large-gap case force a cyclic family of fans on
a smaller balanced core. The one-extra-edge case is handled by merging a
pair away from the chosen short directions. This leaves only gaps of
determinant one and isolated gaps of determinant two (LowResult).

For that case, normalize a hexagon minimizing a sum of three widths in
the filled fan. The six positions give 65 admissible starting patterns.
An open sector is left unbounded. Its descendants split according to
the presence of the mediant and the two ways it can be missing.
To rule out a whole board, combine exact exchange, width and balance
inequalities. A linear bound at both ends of each open sector applies
to all possible unseen vectors inside it. The finite certificate below
is checked by kernel reduction and imposes no upper bound on n.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/273585 (via LTS Wiki)

-- Credit: @Deldor14. The boundary-shortening observation is due to
-- R. J. Simpson, Convex lattice polygons of minimum area (1990), Theorem 1.
namespace Grid.Ear
open OMA.S_oeis_a357888 Finset

theorem side_nonneg {n : ℕ} {p : ℕ → ℤ × ℤ} (hp : IsConvexGon n p)
    {i j : ℕ} (hi : i<n) (hj : j<n) :
    0 ≤ cross (p (i+1)-p i) (p j-p i) := by
  by_cases a : j=i
  · subst j; simp [cross]
  by_cases b : j=(i+1)%n
  · rw [b,hp.2.1.map_mod_nat]; simp [cross,mul_comm]
  exact (hp.2.2 i j hi hj a b).le

theorem cycle_cross (a b c : ℤ × ℤ) :
    cross (b-a) (c-a) = cross (c-b) (a-b) := by simp [cross]; ring

/-- All other vertices lie strictly beyond the ear diagonal. The positive
supporting functional at the tested vertex rules out an interior point
of the ear, using only the catalogue's side-by-side inequalities. -/
theorem beyond_ear {n : ℕ} {p : ℕ → ℤ × ℤ} (hp : IsConvexGon n p)
    {j : ℕ} (hj : j<n) (hm : 2<j) :
    0 < cross (p 2-p 0) (p j-p 0) := by
  have hn := hp.1
  let L (a : ℕ) := cross (p (j+1)-p j) (p a-p j)
  have l0 : 0 ≤ L 0 := side_nonneg hp hj (by omega)
  have l1 : 0 ≤ L 1 := side_nonneg hp hj (by omega)
  have l2 : 0 ≤ L 2 := side_nonneg hp hj (by omega)
  have strict : 0 < L 0 ∨ 0 < L 2 := by
    by_cases h : 0 = (j+1)%n
    · exact Or.inr (hp.2.2 j 2 hj (by omega) (by omega) (by omega))
    · exact Or.inl (hp.2.2 j 0 hj (by omega) (by omega) h)
  have hab := hp.2.2 0 j (by omega) hj (by omega) (by rw [Nat.mod_eq_of_lt (by omega : 0+1<n)]; omega)
  have hbc := hp.2.2 1 j (by omega) hj (by omega) (by rw [Nat.mod_eq_of_lt (by omega : 1+1<n)]; omega)
  have eq : cross (p 2-p 0) (p j-p 0)*L 1 =
      cross (p 1-p 0) (p j-p 0)*L 2 + cross (p 2-p 1) (p j-p 1)*L 0 := by
    dsimp [L,cross]; ring
  change 0 < cross (p 1-p 0) (p j-p 0) at hab
  change 0 < cross (p 2-p 1) (p j-p 1) at hbc
  have pos : 0 < cross (p 2-p 0) (p j-p 0)*L 1 := by
    rw [eq]
    exact strict.elim (fun h => add_pos_of_nonneg_of_pos (mul_nonneg hab.le l2) (mul_pos hbc h))
      (fun h => add_pos_of_pos_of_nonneg (mul_pos hab h) (mul_nonneg hbc.le l0))
  exact pos_of_mul_pos_left pos l1

theorem affine_eval (a b c q x y : ℤ × ℤ) (A B C M : ℤ)
    (mass : M=A+B+C)
    (hx : M*q.1=A*a.1+B*b.1+C*c.1) (hy : M*q.2=A*a.2+B*b.2+C*c.2) :
    M*cross (y-x) (q-x) = A*cross (y-x) (a-x)+B*cross (y-x) (b-x)+C*cross (y-x) (c-x) := by
  simp only [cross,Prod.fst_sub,Prod.snd_sub]
  linear_combination (y.1-x.1)*hy-(y.2-x.2)*hx+
    ((y.2-x.2)*x.1-(y.1-x.1)*x.2)*mass

/-- Move vertex 1 into its closed ear, retaining positive weight at vertex
1 and placing positive total weight on its neighbours. -/
theorem slide {n : ℕ} {p : ℕ → ℤ × ℤ} (hp : IsConvexGon n p)
    (q : ℤ × ℤ) {A B C M : ℤ} (ha : 0≤A) (hb : 0<B) (hc : 0≤C)
    (mass : M=A+B+C) (less : B<M)
    (hx : M*q.1=A*(p 0).1+B*(p 1).1+C*(p 2).1)
    (hy : M*q.2=A*(p 0).2+B*(p 1).2+C*(p 2).2) :
    ∃ r, IsConvexGon n r ∧ area2 n r < area2 n p := by
  have hn := hp.1
  have mpos : 0<M := by omega
  let r (i : ℕ) := if i%n=1 then q else p i
  have per : Function.Periodic r n := by
    intro i
    simp [r,hp.2.1 i]
  have at_i (i) (hi : i<n) : r i = if i=1 then q else p i := by
    simp [r,Nat.mod_eq_of_lt hi]
  have r0 : r 0 = p 0 := by simp [r]
  have r1 : r 1 = q := by simp [r,Nat.mod_eq_of_lt (by omega : 1<n)]
  have r2 : r 2 = p 2 := by simp [r,Nat.mod_eq_of_lt (by omega : 2<n)]
  have next (i) (hi : i<n) (h0 : i≠0) : r (i+1)=p (i+1) := by
    by_cases ok : i+1<n
    · simp [r,Nat.mod_eq_of_lt ok,h0]
    · simp [r,show i+1=n by omega]
  have F := affine_eval (p 0) (p 1) (p 2) q
  have lin (x y : ℤ × ℤ) := F x y A B C M mass hx hy
  have turn := hp.2.2 0 2 (by omega) (by omega) (by decide)
    (by rw [Nat.mod_eq_of_lt (by omega : 0+1<n)]; decide)
  change 0 < cross (p 1-p 0) (p 2-p 0) at turn
  refine ⟨r,⟨hn,per,?_⟩,?_⟩
  · intro i j hi hj ne ns
    by_cases iz : i=0
    · subst i
      change 0 < cross (r 1-r 0) (r j-r 0)
      have j1 : j≠1 := by simpa [Nat.mod_eq_of_lt (by omega : 0+1<n)] using ns
      rw [r1,r0,at_i j hj,if_neg j1,cycle_cross,cycle_cross]
      have h := lin (p j) (p 0)
      have b : 0 < cross (p 0-p j) (p 1-p j) := by
        rw [cycle_cross]; exact hp.2.2 0 j (by omega) hj ne ns
      have c : 0 ≤ cross (p 0-p j) (p 2-p j) := by
        rw [cycle_cross]; by_cases h2 : j=2
        · subst j; simp [cross,mul_comm]
        · exact (beyond_ear hp hj (by omega)).le
      have a : cross (p 0-p j) (p 0-p j) = 0 := by simp [cross,mul_comm]
      rw [a,mul_zero,zero_add] at h
      exact pos_of_mul_pos_right (h.symm ▸ add_pos_of_pos_of_nonneg (mul_pos hb b) (mul_nonneg hc c)) mpos.le
    by_cases io : i=1
    · subst i
      change 0 < cross (r 2-r 1) (r j-r 1)
      rw [r2,r1,at_i j hj,if_neg ne,cycle_cross]
      have h := lin (p 2) (p j)
      have b : 0 < cross (p j-p 2) (p 1-p 2) := by
        rw [←cycle_cross]; exact hp.2.2 1 j (by omega) hj ne ns
      have a : 0 ≤ cross (p j-p 2) (p 0-p 2) := by
        rw [←cycle_cross]
        by_cases z : j=0
        · subst j; simp [cross]
        · have j2 : j≠2 := by simpa [Nat.mod_eq_of_lt (by omega : 1+1<n)] using ns
          exact (beyond_ear hp hj (by omega)).le
      have c : cross (p j-p 2) (p 2-p 2)=0 := by simp [cross]
      rw [c,mul_zero,add_zero] at h
      exact pos_of_mul_pos_right (h.symm ▸ add_pos_of_nonneg_of_pos (mul_nonneg ha a) (mul_pos hb b)) mpos.le
    rw [next i hi iz,at_i i hi,if_neg io,at_i j hj]
    split_ifs with j1
    · subst j
      have h := lin (p i) (p (i+1))
      have b := hp.2.2 i 1 hi hj ne ns
      have a := side_nonneg hp hi (j:=0) (by omega)
      have c := side_nonneg hp hi (j:=2) (by omega)
      exact pos_of_mul_pos_right (h.symm ▸ add_pos_of_pos_of_nonneg
        (add_pos_of_nonneg_of_pos (mul_nonneg ha a) (mul_pos hb b)) (mul_nonneg hc c)) mpos.le
    · exact hp.2.2 i j hi hj ne ns
  · let gain (i : ℕ) := cross (p i) (p (i+1))-cross (r i) (r (i+1))
    have sum : area2 n p-area2 n r = gain 0+gain 1 := by
      unfold area2
      rw [← sum_sub_distrib]
      change ∑ i ∈ range n, gain i = _
      rw [← sum_subset (s₁:=({0,1}:Finset ℕ)) (s₂:=range n) (by
        intro i hi; simp at hi; rcases hi with rfl|rfl <;> simp [show 1<n by omega,show 0<n by omega]) (by
        intro i hi h
        have lt := mem_range.mp hi
        simp at h
        simp [gain,next i lt h.1,at_i i lt,h.2])]
      simp
    have loss : M*(gain 0+gain 1) = (M-B)*cross (p 1-p 0) (p 2-p 0) := by
      dsimp [gain]
      rw [r0,r1,r2]
      simp only [cross,Prod.fst_sub,Prod.snd_sub]
      linear_combination ((p 0).2-(p 2).2)*hx+((p 2).1-(p 0).1)*hy+
        ((p 0).1*(p 2).2-(p 0).2*(p 2).1)*mass
    have pos := mul_pos (sub_pos.mpr less) turn
    rw [← loss] at pos
    have := pos_of_mul_pos_right pos mpos.le
    omega

theorem translated_area (n : ℕ) {p : ℕ → ℤ × ℤ} (period : Function.Periodic p n) :
    area2 n p = ∑ i ∈ range n, cross (p (i+1)-p i) (p 0-p i) := by
  let f i := cross (p 0) (p i)
  have change' (i : ℕ) : cross (p i) (p (i+1)) - cross (p (i+1)-p i) (p 0-p i) =
      f (i+1)-f i := by simp [f,cross]; ring
  have hn : p n = p 0 := by simpa using period 0
  apply sub_eq_zero.mp
  unfold area2
  rw [← sum_sub_distrib]
  simp only [change',sum_range_sub]
  simp [f,hn]

theorem has_minimum {n : ℕ} (hn : 3≤n) :
    ∃ p, IsConvexGon n p ∧ ∀ q, IsConvexGon n q → area2 n p ≤ area2 n q := by
  let p (i : ℕ) : ℤ × ℤ := let x : ℤ := (i%n : ℕ); (x,x^2)
  have good : IsConvexGon n p := by
    refine ⟨hn,fun i => ?_,?_⟩
    · simp [p]
    intro i j hi hj ne ns
    by_cases h : i+1<n
    · rw [Nat.mod_eq_of_lt h] at ns
      simp only [p,cross,Prod.fst_sub,Prod.snd_sub,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj,
        Nat.mod_eq_of_lt h,Nat.cast_add,Nat.cast_one]
      rcases lt_or_gt_of_ne ne with a|a
      · have d : 0 < (i:ℤ)-j := by omega
        nlinarith [mul_pos d (by omega : 0 < (i:ℤ)+1-j)]
      · have d : 0 < (j:ℤ)-i-1 := by omega
        nlinarith [mul_pos d (by omega : 0 < (j:ℤ)-i)]
    · have hlast : i+1=n := by omega
      rw [hlast,Nat.mod_self] at ns
      simp only [p,cross,Prod.fst_sub,Prod.snd_sub,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj,
        hlast,Nat.mod_self,Nat.cast_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
        zero_sub]
      have x : 0 < (j:ℤ) := by omega
      have y : 0 < (i:ℤ)-j := by omega
      nlinarith [mul_pos (mul_pos (by omega : 0<(i:ℤ)) x) y]
  have nonneg (q) (hq : IsConvexGon n q) : 0 ≤ area2 n q := by
    rw [translated_area n hq.2.1]
    exact sum_nonneg (fun i hi => side_nonneg hq (mem_range.mp hi) (by omega))
  let P (k : ℕ) := ∃ q, IsConvexGon n q ∧ (area2 n q).toNat=k
  have someP : ∃ k, P k := ⟨_,p,good,rfl⟩
  classical
  obtain ⟨q,hq,hk⟩ := Nat.find_spec someP
  refine ⟨q,hq,fun r hr => ?_⟩
  have bound := Nat.find_min' someP (show P (area2 n r).toNat from ⟨r,hr,rfl⟩)
  rw [← hk] at bound
  have := nonneg q hq
  have := nonneg r hr
  omega

theorem rotate_min {n : ℕ} {p : ℕ → ℤ × ℤ} (hp : IsConvexGon n p)
    (t : ℕ) :
    IsConvexGon n (fun i => p (i+t)) ∧ area2 n (fun i => p (i+t)) = area2 n p := by
  have hn := hp.1
  have period := hp.2.1
  have norm (k : ℕ) : p (k%n+1) = p (k+1) := by
    rw [← period.map_mod_nat (k%n+1),Nat.mod_add_mod,period.map_mod_nat]
  constructor
  · refine ⟨hn,fun i => ?_,?_⟩
    · simpa only [Nat.add_right_comm] using period (i+t)
    intro i j hi hj ne ns
    have ne' : (j+t)%n ≠ (i+t)%n := by
      intro h
      exact ne ((Nat.ModEq.add_right_cancel (Nat.ModEq.refl t) (show j+t ≡ i+t [MOD n] from h)).eq_of_lt_of_lt hj hi)
    have ns' : (j+t)%n ≠ ((i+t)%n+1)%n := by
      rw [Nat.mod_add_mod,Nat.add_right_comm i t 1]
      intro h
      have eq := Nat.ModEq.add_right_cancel (Nat.ModEq.refl t) (show j+t ≡ (i+1)+t [MOD n] from h)
      exact ns ((Nat.mod_eq_of_lt hj).symm.trans eq)
    have side := hp.2.2 ((i+t)%n) ((j+t)%n) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) ne' ns'
    simpa only [norm,period.map_mod_nat,Nat.add_right_comm i 1 t] using side
  · let f (i : ℕ) := cross (p i) (p (i+1))
    have fp (i) : f (i+n)=f i := by
      simp only [f,Nat.add_right_comm i n 1,period i,period (i+1)]
    unfold area2
    simp_rw [Nat.add_right_comm _ 1 t]
    change ∑ i ∈ range n, f (i+t) = ∑ i ∈ range n, f i
    induction t with
    | zero => simp
    | succ t ih =>
      have eq := sum_range_succ' (fun i => f (i+t)) n
      rw [sum_range_succ] at eq
      simp only [Nat.zero_add,Nat.add_right_comm _ 1 t] at eq
      have ee : f (n+t)=f t := by rw [Nat.add_comm n t,fp]
      rw [ee] at eq
      simpa only [Nat.add_succ,← Nat.add_assoc] using (show (∑ i ∈ range n, f (i+t+1)) =
        ∑ i ∈ range n, f i by omega)

/-- For every pair of consecutive edges in a smallest-area polygon the
diagonal of their ear is its determinant times a primitive vector. Both
smaller determinants in this unimodular subdivision are exactly one. -/
theorem first_ear {n : ℕ} {p : ℕ → ℤ × ℤ} (hp : IsConvexGon n p)
    (hm : ∀ q, IsConvexGon n q → area2 n p ≤ area2 n q) :
    let u := p 1-p 0
    let v := p 2-p 1
    ∃ w : ℤ × ℤ, u+v = cross u v • w ∧ cross u w=1 ∧ cross w v=1 := by
  let u := p 1-p 0
  let s := p 2-p 0
  let D := cross u s
  have hn := hp.1
  have pos : 0 < D := hp.2.2 0 2 (by omega) (by omega) (by decide)
    (by rw [Nat.mod_eq_of_lt (by omega : 0+1<n)]; decide)
  have no (q : ℤ × ℤ) (A B C M : ℤ) (a : 0≤A) (b : 0<B) (c : 0≤C)
      (mass : M=A+B+C) (less : B<M)
      (hx : M*q.1=A*(p 0).1+B*(p 1).1+C*(p 2).1)
      (hy : M*q.2=A*(p 0).2+B*(p 1).2+C*(p 2).2) : False := by
    obtain ⟨r,hr,loss⟩ := slide hp q a b c mass less hx hy
    exact (not_lt_of_ge (hm _ hr)) loss
  let g := u.1.gcd u.2
  have nz : g ≠ 0 := by
    intro h
    obtain ⟨a,b⟩ := Int.gcd_eq_zero_iff.mp h
    change 0 < u.1*s.2-u.2*s.1 at pos
    simp [a,b] at pos
  have primitive : g=1 := by
    by_contra ng
    have big : 1<(g:ℤ) := by omega
    let q : ℤ × ℤ := ((p 0).1 + u.1 / g,(p 0).2 + u.2 / g)
    have X := Int.mul_ediv_cancel' (Int.gcd_dvd_left u.1 u.2)
    have Y := Int.mul_ediv_cancel' (Int.gcd_dvd_right u.1 u.2)
    apply no q (g-1) 1 0 g (by omega) (by decide) (by decide) (by omega) big
    · change (g:ℤ)*((p 0).1+u.1/g)=_
      rw [mul_add,show (g:ℤ)*(u.1/g)=u.1 from X]
      simp [u]; ring
    · change (g:ℤ)*((p 0).2+u.2/g)=_
      rw [mul_add,show (g:ℤ)*(u.2/g)=u.2 from Y]
      simp [u]; ring
  let z : ℤ × ℤ := (-u.1.gcdB u.2,u.1.gcdA u.2)
  have bz : cross u z=1 := by
    have e := Int.gcd_eq_gcd_ab u.1 u.2
    change (g:ℤ)=_ at e
    simpa [cross,z,primitive] using e.symm
  let h := cross s z
  have repr (x y : ℤ × ℤ) (uu : cross u z=1) (ex : x=s) (ey : y=u) :
      x.1 = h*y.1+D*z.1 ∧ x.2 = h*y.2+D*z.2 := by
    subst x; subst y
    dsimp [h,D,cross] at uu ⊢
    constructor
    · linear_combination -s.1*uu
    · linear_combination -s.2*uu
  obtain ⟨ex,ey⟩ := repr s u bz rfl rfl
  have div : D ∣ h := by
    by_contra nd
    let r := h%D
    let k := h/D
    have rp : 0<r := lt_of_le_of_ne (Int.emod_nonneg _ pos.ne') (by
      intro eq; apply nd; exact Int.dvd_of_emod_eq_zero eq.symm)
    have rl : r<D := Int.emod_lt_of_pos _ pos
    have rem : r+D*k=h := Int.emod_add_mul_ediv _ _
    let q : ℤ × ℤ := ((p 0).1+(k+1)*u.1+z.1,(p 0).2+(k+1)*u.2+z.2)
    apply no q (r-1) (D-r) 1 D (by omega) (by omega) (by decide) (by omega) (by omega)
    · dsimp only [q]
      have e : (p 2).1-(p 0).1=h*u.1+D*z.1 := ex
      have f : (p 1).1=(p 0).1+u.1 := by simp [u]
      rw [f]
      linear_combination u.1*rem-e
    · dsimp only [q]
      have e : (p 2).2-(p 0).2=h*u.2+D*z.2 := ey
      have f : (p 1).2=(p 0).2+u.2 := by simp [u]
      rw [f]
      linear_combination u.2*rem-e
  obtain ⟨k,hk⟩ := div
  let w : ℤ × ℤ := (k*u.1+z.1,k*u.2+z.2)
  have wx : s.1=D*w.1 := by dsimp [w]; rw [ex,hk]; ring
  have wy : s.2=D*w.2 := by dsimp [w]; rw [ey,hk]; ring
  have one : cross u w=1 := by dsimp [w,cross] at bz ⊢; linear_combination bz
  have two : cross w (s-u)=1 := by
    dsimp only [cross,Prod.fst_sub,Prod.snd_sub] at one ⊢
    rw [wx,wy]
    linear_combination one
  change ∃ w, u+(p 2-p 1)=cross u (p 2-p 1) • w ∧ cross u w=1 ∧ cross w (p 2-p 1)=1
  have hsub : p 2-p 1=s-u := by dsimp [s,u]; abel
  have det : cross u (s-u)=D := by simp [cross,D]; ring
  rw [hsub,det]
  refine ⟨w,?_,one,two⟩
  ext <;> simp [wx,wy]

theorem rigid_minimum {n : ℕ} {p : ℕ → ℤ × ℤ} (hp : IsConvexGon n p)
    (hm : ∀ q, IsConvexGon n q → area2 n p ≤ area2 n q) (i : ℕ) :
    let u := p (i+1)-p i
    let v := p (i+2)-p (i+1)
    ∃ w : ℤ × ℤ, u+v = cross u v • w ∧ cross u w=1 ∧ cross w v=1 := by
  obtain ⟨good,area⟩ := rotate_min hp i
  have local' := first_ear good (fun q hq => area ▸ hm q hq)
  simpa only [Nat.zero_add,Nat.add_comm 1 i,Nat.add_comm 2 i] using local'

end Grid.Ear

namespace Grid
open OMA.S_oeis_a357888 Finset

abbrev V := ℤ × ℤ
abbrev D := OMA.S_oeis_a357888.cross
variable {a b c u v w z : V}

@[simp] lemma dl0 (a : V) : D 0 a = 0 := by simp [D,cross]
@[simp] lemma dr0 (a : V) : D a 0 = 0 := by simp [D,cross]
@[simp] lemma ds (a : V) : D a a = 0 := by simp [D,cross,mul_comm]
lemma rev (a b : V) : D a b = - D b a := by unfold D cross; ring
lemma dl (a b c : V) : D (a+b) c = D a c + D b c := by simp [D,cross]; ring
lemma dr (a b c : V) : D a (b+c) = D a b + D a c := by simp [D,cross]; ring
lemma dsl (a b c : V) : D (a-b) c = D a c - D b c := by simp [D,cross]; ring
lemma dsr (a b c : V) : D a (b-c) = D a b - D a c := by simp [D,cross]; ring
@[simp] lemma dn (a b : V) : D (-a) b = -D a b := by simp [D,cross]; ring
@[simp] lemma dN (a b : V) : D a (-b) = -D a b := by simp [D,cross]; ring
@[simp] lemma dm (k : ℤ) (a b : V) : D (k • a) b = k * D a b := by simp [D,cross]; ring
@[simp] lemma dM (k : ℤ) (a b : V) : D a (k • b) = k * D a b := by simp [D,cross]; ring
lemma dsum {α : Type} (s : Finset α) (f : α → V) (a : V) :
    D a (∑ i ∈ s, f i) = ∑ i ∈ s, D a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih => simp [sum_insert hb, dr, ih]

lemma pl (a b c z : V) : D a b * D c z = D c b * D a z + D a c * D b z := by
  unfold D cross; ring
lemma decomp (a b z : V) : D a b • z = D z b • a + D a z • b := by
  ext <;> simp [D,cross] <;> ring
lemma basis (h : D a b = 1) (z : V) : D z b • a + D a z • b = z := by
  rw [← decomp,h,one_smul]
lemma pos_ne (h : 0 < D a b) : a ≠ 0 ∧ b ≠ 0 := by
  constructor <;> intro e <;> simp [e] at h

def Prim (a : V) : Prop := ∃ b, D a b = 1
lemma Prim.nz (h : Prim a) : a ≠ 0 := by
  obtain ⟨b,h⟩ := h
  exact (pos_ne (show 0 < D a b by omega)).1
lemma Prim.neg (h : Prim a) : Prim (-a) := by
  obtain ⟨b,h⟩ := h
  exact ⟨-b, by simp [h]⟩
lemma Prim.parallel (ha : Prim a) (hb : Prim b) (hz : D a b = 0) :
    b = a ∨ b = -a := by
  obtain ⟨c,hc⟩ := ha
  obtain ⟨d,hd⟩ := hb
  have e := basis hc b
  rw [hz, zero_smul, add_zero] at e
  rw [← e, dm] at hd
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one (show D b c ∣ (1:ℤ) from ⟨_,hd.symm⟩)) with k | k
  · left; simpa [k] using e.symm
  · right; simpa [k] using e.symm

def up (a : V) : Prop := 0 < a.2 ∨ a.2 = 0 ∧ 0 < a.1
instance upDec (a : V) : Decidable (up a) := by unfold up; infer_instance
def ang (a b : V) : Prop := (up a ∧ ¬up b) ∨ ((up a ↔ up b) ∧ 0 < D a b)
instance angDec (a b : V) : Decidable (ang a b) := by unfold ang; infer_instance
lemma upneg (ha : a ≠ 0) : up (-a) ↔ ¬up a := by
  have h : a.1 ≠ 0 ∨ a.2 ≠ 0 := by
    by_contra! k
    exact ha (Prod.ext k.1 k.2)
  simp only [up,Prod.snd_neg,Prod.fst_neg]; omega
lemma ang_irrefl (a : V) : ¬ang a a := by simp [ang]
lemma ang_asymm (h : ang a b) : ¬ang b a := by
  have := rev b a
  unfold ang at *
  grind
lemma ang_cmp (ha : Prim a) (hb : Prim b) (ne : a ≠ b) : ang a b ∨ ang b a := by
  by_cases h : D a b = 0
  · rcases ha.parallel hb h with u|u
    · exact (ne u.symm).elim
    subst b
    have k := upneg ha.nz
    unfold ang
    tauto
  have := rev b a
  unfold ang
  grind
lemma up_chain (ha : up a) (hb : up b) (hc : up c)
    (p : 0 < D a b) (q : 0 < D b c) : 0 < D a c := by
  have eq : b.2 * D a c = c.2 * D a b + a.2 * D b c := by unfold D cross; ring
  unfold up at *
  have h : 0 < a.2 ∨ 0 < c.2 := by
    by_contra! k
    have ca : a.2=0 := by omega
    have cc : c.2=0 := by omega
    have pc : 0 < c.1 := by omega
    simp only [D,cross,cc,mul_zero,zero_sub] at q
    have := mul_nonneg (by omega : 0 ≤ b.2) pc.le
    omega
  apply pos_of_mul_pos_right _ (show 0 ≤ b.2 by omega)
  rw [eq]
  rcases h with t | t
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (by omega) p.le) (mul_pos t q)
  · exact add_pos_of_pos_of_nonneg (mul_pos t p) (mul_nonneg (by omega) q.le)

lemma ang_trans (h : ang a b) (k : ang b c) : ang a c := by
  rcases h with h|h <;> rcases k with k|k
  · exact (h.2 k.1).elim
  · exact .inl ⟨h.1,fun p => h.2 (k.1.mpr p)⟩
  · exact .inl ⟨h.1.mpr k.1,k.2⟩
  refine .inr ⟨h.1.trans k.1,?_⟩
  by_cases t : up b
  · exact up_chain (h.1.mpr t) t (k.1.mp t) h.2 k.2
  have p := pos_ne h.2
  have q := pos_ne k.2
  simpa using up_chain ((upneg p.1).mpr (mt h.1.mp t)) ((upneg p.2).mpr t)
    ((upneg q.2).mpr (mt k.1.mpr t)) (by simpa using h.2) (by simpa using k.2)

def arc (a z b : V) : Prop := 0 < D a z ∧ 0 < D z b
instance arcDec (a z b : V) : Decidable (arc a z b) := by unfold arc; infer_instance
def W (a b : V) : ℤ := if ang a b then D a b else D b a
@[simp] lemma Wself (a : V) : W a a = 0 := by simp [W]
lemma Wsym (a b : V) : W a b = W b a := by
  by_cases h : ang a b
  · simp [W,h,ang_asymm h]
  by_cases k : ang b a
  · simp [W,h,k]
  have := rev a b
  unfold W; rw [if_neg h,if_neg k]; unfold ang at h k; grind

end Grid

namespace Grid
open OMA.S_oeis_a357888 Finset
variable {a b c x y u v w z : V}

def cyc (a b c : V) : Prop :=
  (ang a b ∧ ang b c) ∨ (ang b c ∧ ang c a) ∨ (ang c a ∧ ang a b)
lemma cyc.rot (h : cyc a b c) : cyc b c a := by unfold cyc at *; tauto
lemma cyc.excl (h : cyc a b c) : ¬cyc b a c := by
  have p := @ang_asymm a b
  have q := @ang_asymm b c
  have r := @ang_asymm c a
  unfold cyc at *
  tauto

lemma low_chain (ha : ¬up a) (hb : ¬up b) (hc : ¬up c)
    (p : 0 < D a b) (q : 0 < D b c) : 0 < D a c := by
  simpa using up_chain ((upneg (pos_ne p).1).mpr ha) ((upneg (pos_ne p).2).mpr hb)
    ((upneg (pos_ne q).2).mpr hc) (by simpa using p) (by simpa using q)

lemma arc_cyc (d : 0 < D a b) : arc a z b ↔ cyc a z b := by
  have ra := rev b a
  have rz := rev z a
  have rb := rev b z
  have ab := pos_ne d
  have a' := upneg ab.1
  have b' := upneg ab.2
  have uu : up a → up b → ¬up z → arc a z b → False := by
    intro ha hb hz h
    have p := up_chain hb ((upneg (pos_ne h.1).2).mpr hz) ha
      (show 0 < D b (-z) by rw [dN]; have := h.2; omega)
      (show 0 < D (-z) a by rw [dn]; have := h.1; omega)
    omega
  have ll : ¬up a → ¬up b → up z → arc a z b → False := by
    intro ha hb hz h
    have p := low_chain hb ((upneg (pos_ne h.1).2).not.mpr (not_not.mpr hz)) ha
      (show 0 < D b (-z) by rw [dN]; have := h.2; omega)
      (show 0 < D (-z) a by rw [dn]; have := h.1; omega)
    omega
  have lru : ¬up a → up b → up z → 0 < D z b → 0 < D a z := by
    intro ha hb hz p
    have q := up_chain hz hb (a'.mpr ha) p (by rw [dN]; omega)
    rw [dN] at q; omega
  have url : up a → ¬up b → ¬up z → 0 < D z b → 0 < D a z := by
    intro ha hb hz p
    have q := low_chain hz hb (a'.not.mpr (not_not.mpr ha)) p (by rw [dN]; omega)
    rw [dN] at q; omega
  have lur : ¬up a → up b → ¬up z → 0 < D a z → 0 < D z b := by
    intro ha hb hz p
    have q := low_chain (b'.not.mpr (not_not.mpr hb)) ha hz (by rw [dn]; omega) p
    rw [dn] at q; omega
  have ulr : up a → ¬up b → up z → 0 < D a z → 0 < D z b := by
    intro ha hb hz p
    have q := up_chain (b'.mpr hb) ha hz (by rw [dn]; omega) p
    rw [dn] at q; omega
  unfold arc at *
  unfold cyc ang
  grind

lemma ang_chain (d : 0 < D a b) (az : ang a z) (zb : ang z b) :
    arc a z b := (arc_cyc d).mpr (.inl ⟨az,zb⟩)

lemma arc_sub (h : 0 < D a b) (p : arc a z b) :
    (∀ {x}, arc a x z → arc a x b) ∧ (∀ {x}, arc z x b → arc a x b) := by
  have L := p.1
  have R := p.2
  constructor
  · intro x t
    refine ⟨t.1,?_⟩
    apply pos_of_mul_pos_right _ L.le
    rw [pl]
    exact add_pos (mul_pos t.2 h) (mul_pos t.1 R)
  · intro x t
    refine ⟨?_,t.2⟩
    apply pos_of_mul_pos_right _ R.le
    rw [pl,rev z a,rev b x,neg_mul_neg]
    exact add_pos (mul_pos h t.1) (mul_pos L t.2)

lemma ang_total (ab : ¬ang a b) (ba : ¬ang b a) : D a b = 0 := by
  have := rev a b
  unfold ang at *
  grind
lemma ang_weak (nz : b ≠ 0) (p : ¬ang a b) (q : ¬ang b c) : ¬ang a c := by
  intro h
  rcases h with h|h
  · unfold ang at *; tauto
  have ha := (pos_ne h.2).1
  have hc := (pos_ne h.2).2
  by_cases ab : ang b a
  · exact q (ang_trans ab (.inr h))
  by_cases bc : ang c b
  · exact p (ang_trans (.inr h) bc)
  have z := ang_total p ab
  have y := ang_total q bc
  have bb : b = 0 := by
    have e := decomp a c b
    rw [y,rev a b] at e
    have zz := rev a b
    rw [show D b a = 0 by omega, neg_zero,zero_smul,zero_smul,add_zero] at e
    exact (smul_eq_zero.mp e).resolve_left h.2.ne'
  exact nz bb

def lin (a x z : V) : ℤ := if ang a x then -D x z else D x z
lemma Wlin (az : 0 < D a z) (hx : ¬arc a x z) :
    W x z + (if ang z a then 2 * D x z else 0) = lin a x z := by
  rw [arc_cyc az] at hx
  have h := @ang_trans z a x
  have h' := @ang_trans x z a
  have q : ¬ang a x → ¬ang z a → ¬ang z x := by
    intro ax za zx
    by_cases xa : ang x a
    · exact za (ang_trans zx xa)
    by_cases bz : ang a z
    · have f := ang_trans bz zx
      contradiction
    have := ang_total bz za
    omega
  have := rev z x
  have k := @ang_total x z
  unfold cyc at hx
  unfold W lin
  split_ifs <;> grind

end Grid

namespace Grid
open OMA.S_oeis_a357888 Finset
variable {a b c x y u v w z : V}

lemma upsm {k : ℤ} (h : 0 < k) : up (k • a) ↔ up a := by
  simp [up,mul_pos_iff_of_pos_left h, h.ne']

def apart (a b : V) := ang a b ∨ ang b a
lemma apart.symm (h : apart a b) : apart b a := Or.symm h
lemma apart.ne (h : apart a b) : a ≠ b := by rintro rfl; simp [apart,ang_irrefl] at h
lemma apart.parallel (h : apart a b) (nz : a ≠ 0) (z : D a b = 0)
    (p : 0 < D b c) : 0 < D c a := by
  have e := decomp b c a
  rw [rev b a,z,neg_zero,zero_smul,add_zero] at e
  have notz : D a c ≠ 0 := by
    intro ee
    rw [ee,zero_smul] at e
    exact nz ((smul_eq_zero.mp e).resolve_left p.ne')
  have q := rev c a
  by_contra! k
  have l : 0 < D a c := by omega
  have f : up a ↔ up b := by rw [← upsm (a:=a) p,e,upsm l]
  have := rev b a
  rcases h with r|r
  · rcases r with r|r
    · exact r.2 (f.mp r.1)
    · omega
  · rcases r with r|r
    · exact r.2 (f.mpr r.1)
    · omega

lemma cyc.apart (h : cyc a b c) : apart a b := by
  rcases h with h|h|h
  · exact .inl h.1
  · exact .inr (ang_trans h.1 h.2)
  · exact .inl h.2

lemma cyc.pos (h : cyc a b c) (nz : a ≠ 0) : 0 < D a b ∨ 0 < D c a := by
  by_contra! k
  have d : 0 < D b c := by
    have g := h
    unfold cyc ang at g
    grind
  have ab := rev b a
  have ca := rev c a
  by_cases e : D a b = 0
  · exact (not_lt.mpr k.2) (h.apart.parallel nz e d)
  by_cases f : D c a = 0
  · have dp : 0 < D c (-b) := by rw [dN,rev c b];omega
    have v := h.rot.rot.apart.symm.parallel nz (by omega : D a c = 0) dp
    rw [dn,rev b a] at v
    omega
  have v := (arc_cyc (z:=a) d).mp ⟨by omega,by omega⟩
  exact h.excl v

structure Wheel (E : Finset V) : Prop where
  size : 3 ≤ E.card
  nz : ∀ x ∈ E, x ≠ 0
  diff : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → apart x y
  bal : ∑ x ∈ E, x = 0

variable {E : Finset V}

def rk (E : Finset V) (x : V) := (E.filter fun y => ang y x).card
lemma rk_lt (aE : a ∈ E) (h : ang a b) : rk E a < rk E b := by
  apply card_lt_card
  constructor
  · intro t ht
    rw [mem_filter] at ht ⊢
    exact ⟨ht.1,ang_trans ht.2 h⟩
  · intro f
    have g := f (mem_filter.mpr ⟨aE,h⟩)
    exact ang_irrefl a (mem_filter.mp g).2
lemma rk_mem (h : a ∈ E) : rk E a ∈ range E.card := by
  rw [mem_range]; apply card_lt_card
  refine ⟨filter_subset _ _, fun f => ?_⟩
  exact ang_irrefl a (mem_filter.mp (f h)).2
lemma Wheel.ranks (h : Wheel E) : E.image (rk E) = range E.card := by
  have inj : Set.InjOn (rk E) E := by
    intro a ha b hb he
    by_contra ne
    rcases h.diff a ha b hb ne with p|p
    · exact (rk_lt ha p).ne he
    · exact (rk_lt hb p).ne he.symm
  apply eq_of_subset_of_card_le
  · intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    exact rk_mem ha
  · rw [card_range, card_image_iff.mpr inj]
lemma Wheel.ordered (h : Wheel E) :
    ∃ f : ℕ → V, (range E.card).image f = E ∧
      (∀ i j : ℕ, i < j → j < E.card → ang (f i) (f j)) := by
  classical
  have s : ∀ i : ℕ, ∃ v : V, i < E.card → v ∈ E ∧ rk E v = i := by
    intro i
    by_cases p : i < E.card
    · have hmem : i ∈ E.image (rk E) := by rw [h.ranks]; exact mem_range.mpr p
      obtain ⟨v,hv,e⟩ := mem_image.mp hmem
      exact ⟨v,fun _ => ⟨hv,e⟩⟩
    · exact ⟨0,fun q => (p q).elim⟩
  choose f hf using s
  have cmp (i j : ℕ) (ij : i < j) (hj : j < E.card) : ang (f i) (f j) := by
    obtain ⟨a,ra⟩ := hf i (ij.trans hj)
    obtain ⟨b,rb⟩ := hf j hj
    rcases h.diff _ a _ b (by intro t; rw [t,rb] at ra;omega) with q|q
    · exact q
    have r := rk_lt b q
    omega
  refine ⟨f,?_,cmp⟩
  have inj : Set.InjOn f ↑(range E.card) := by
    intro i hi j hj t
    have u := (hf i (mem_range.mp hi)).2
    rw [t,(hf j (mem_range.mp hj)).2] at u;exact u.symm
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (hf i (mem_range.mp hi)).1
  · rw [card_image_iff.mpr inj,card_range]

def mid (i j k : ℕ) := i < j ∧ j < k ∨ j < k ∧ k < i ∨ k < i ∧ i < j
instance midDec (i j k : ℕ) : Decidable (mid i j k) := by unfold mid; infer_instance
lemma ordered_cyc {n : ℕ} {f : ℕ → V}
    (hf : ∀ i j : ℕ, i < j → j < n → ang (f i) (f j))
    {i j k : ℕ} (hi : i<n) (hj : j<n) (hk : k<n) (m : mid i j k) :
    cyc (f i) (f j) (f k) := by
  rcases m with m|m|m
  · exact .inl ⟨hf _ _ m.1 hj,hf _ _ m.2 hk⟩
  · exact .inr (.inl ⟨hf _ _ m.1 hk,hf _ _ m.2 hi⟩)
  · exact .inr (.inr ⟨hf _ _ m.1 hi,hf _ _ m.2 hj⟩)

end Grid

namespace Grid
open OMA.S_oeis_a357888 Finset
variable {a b c x y u v w z : V}
variable {n i j : ℕ} {p f : ℕ → V} {E : Finset V}

lemma truncSum {M : Type} [AddCommMonoid M] (f : ℕ → M) (hi : i ≤ n) :
    (∑ k ∈ range n, if k < i then f k else 0) = ∑ k ∈ range i, f k := by
  rw [← sum_filter]
  have e : (range n).filter (· < i) = range i := by ext; simp; omega
  rw [e]
def walk (n : ℕ) (f : ℕ → V) (i : ℕ) : V := ∑ k ∈ range (i%n), f k
def edge (p : ℕ → V) (i : ℕ) := p (i+1) - p i
def edges (n : ℕ) (p : ℕ → V) := (range n).image (edge p)
lemma walk_at (hb : ∑ k ∈ range n, f k = 0) (hi : i ≤ n) :
    walk n f i = ∑ k ∈ range i, f k := by
  rcases hi.eq_or_lt with rfl|hi
  · simp [walk,hb]
  · simp [walk,Nat.mod_eq_of_lt hi]
lemma walk_edge (hb : ∑ k ∈ range n, f k = 0) (hi : i<n) : edge (walk n f) i = f i := by
  rw [edge,walk_at hb hi,walk_at hb hi.le,sum_range_succ];abel
lemma midSum (hb : ∑ k ∈ range n, f k = 0) (hi : i<n) (hj : j<n) (ne : j≠i) :
    ∑ k ∈ (range n).filter (fun t => mid i t j), f k = walk n f j - walk n f (i+1) := by
  rw [walk_at hb hj.le,walk_at hb hi,← truncSum f hj.le,← truncSum f hi,← sum_sub_distrib,sum_filter]
  by_cases p : j < i
  · have e : ∀ v : V, v = v + ∑ k ∈ range n, f k := by simp [hb]
    conv_rhs => rw [e (∑ k ∈ range n, ((if k < j then f k else 0) - (if k < i + 1 then f k else 0))),← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    by_cases m : mid i k j <;> by_cases a : k < j <;> by_cases b : k < i + 1 <;>
      simp only [m,a,b,↓reduceIte] <;> first | (unfold mid at m; omega) | abel
  · apply sum_congr rfl
    intro k _
    by_cases m : mid i k j <;> by_cases a : k < j <;> by_cases b : k < i + 1 <;>
      simp only [m,a,b,↓reduceIte] <;> first | (unfold mid at m; omega) | abel

lemma forward (hn : 3≤n) (hnz : ∀ i, i<n → f i ≠ 0)
    (hf : ∀ i j : ℕ, i < j → j < n → ang (f i) (f j))
    (hb : ∑ k ∈ range n, f k = 0) (hi : i<n) (hj : j<n) (ne : j≠i)
    (nn : j ≠ (i+1)%n) :
    0 < ∑ k ∈ (range n).filter (fun t => mid i t j), D (f i) (f k) := by
  let P := fun t => mid i t j
  let A := (range n).filter P
  let B := (range n).filter fun t => ¬P t
  have sub : A.Nonempty := by
    refine ⟨(i+1)%n,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by omega)),?_⟩⟩
    unfold P mid
    by_cases e : i+1<n
    · rw [Nat.mod_eq_of_lt e] at nn ⊢;omega
    · rw [show i+1=n by omega,Nat.mod_self] at nn ⊢;omega
  by_cases p : ∀ k ∈ A, 0 < D (f i) (f k)
  · exact sum_pos p sub
  push Not at p
  obtain ⟨k,hk,le⟩ := p
  obtain ⟨hk,m⟩ := mem_filter.mp hk
  have neg (l : ℕ) (h : l ∈ B) (e : l≠i) : D (f i) (f l)<0 := by
    obtain ⟨hl,b⟩ := mem_filter.mp h
    have q : mid i k l := by unfold P mid at m b; unfold mid; omega
    have cmp := (ordered_cyc hf hi (mem_range.mp hk) (mem_range.mp hl) q).pos (hnz i hi)
    have := rev (f i) (f l)
    omega
  have q : ∑ k ∈ B, D (f i) (f k) < ∑ _k ∈ B, (0:ℤ) := by
    apply sum_lt_sum
    · intro l hl
      by_cases e : l=i
      · simp [e]
      exact (neg l hl e).le
    · have h : j ∈ B := mem_filter.mpr ⟨mem_range.mpr hj,by unfold P mid; omega⟩
      exact ⟨j,h,neg j h ne⟩
  have eq := sum_filter_add_sum_filter_not (range n) P (fun k => D (f i) (f k))
  rw [← dsum (range n) f,hb,dr0] at eq
  rw [sum_const_zero] at q
  change 0 < ∑ k ∈ A, D (f i) (f k)
  have est := eq_neg_of_add_eq_zero_left eq
  exact est.symm ▸ neg_pos.mpr q

lemma walk_convex (hn : 3≤n) (hnz : ∀ i, i<n → f i ≠ 0)
    (hf : ∀ i j : ℕ, i < j → j < n → ang (f i) (f j))
    (hb : ∑ k ∈ range n, f k = 0) : IsConvexGon n (walk n f) := by
  refine ⟨hn,fun i => by simp [walk],?_⟩
  intro i j hi hj ne nn
  have h := forward hn hnz hf hb hi hj ne nn
  rw [← dsum,midSum hb hi hj ne] at h
  change 0 < D (edge (walk n f) i) _
  rw [walk_edge hb hi]
  rw [show walk n f j - walk n f i = (walk n f j - walk n f (i+1)) + edge (walk n f) i by unfold edge; abel,
    dr,walk_edge hb hi,ds,add_zero]
  exact h

def cost (E : Finset V) : ℤ := ∑ x ∈ E, ∑ y ∈ E, W x y
lemma walk_area (hf : ∀ i j : ℕ, i < j → j < n → ang (f i) (f j))
    (hb : ∑ k ∈ range n, f k = 0) :
    cost ((range n).image f) = 2 * area2 n (walk n f) := by
  have inj : Set.InjOn f ↑(range n) := by
    intro i hi j hj h
    rcases lt_trichotomy i j with p|p|p
    · exact ((apart.ne (.inl (hf i j p (mem_range.mp hj)))) h).elim
    · exact p
    · exact ((apart.ne (.inl (hf j i p (mem_range.mp hi)))) h.symm).elim
  let c := fun i j => if j < i then D (f j) (f i) else 0
  have e : cost ((range n).image f) =
      ∑ i ∈ range n, ∑ j ∈ range n, (c i j+c j i) := by
    unfold cost
    rw [sum_image inj]
    apply sum_congr rfl;intro i hi
    rw [sum_image inj]
    apply sum_congr rfl;intro j hj
    rcases lt_trichotomy i j with p|rfl|p
    · simp [c,p,p.not_gt,W,hf _ _ p (mem_range.mp hj)]
    · simp [c]
    · simp [c,p,p.not_gt,W,ang_asymm (hf _ _ p (mem_range.mp hi))]
  rw [e]
  simp only [sum_add_distrib]
  rw [sum_comm (f:=fun i j => c j i),← two_mul]
  congr 1
  apply sum_congr rfl;intro i hi
  have h := mem_range.mp hi
  unfold c
  rw [truncSum _ h.le]
  change _ = D _ _
  have y : walk n f (i+1) = f i + walk n f i := by
    rw [walk_at hb h,walk_at hb h.le,sum_range_succ,add_comm]
  rw [y,dr,ds,add_zero,walk_at hb h.le,rev,dsum,← Finset.sum_neg_distrib]
  apply sum_congr rfl; intro j _; exact rev _ _

lemma Wheel.realize (h : Wheel E) :
    ∃ p, IsConvexGon E.card p ∧ edges E.card p = E ∧ cost E = 2 * area2 E.card p := by
  obtain ⟨f,he,hf⟩ := h.ordered
  have inj : Set.InjOn f ↑(range E.card) := card_image_iff.mp (by rw [he,card_range])
  have hb := h.bal
  have t : ∑ i ∈ range E.card, f i = 0 := by
    calc _ = ∑ x ∈ (range E.card).image f, x := (sum_image inj).symm
         _ = 0 := by rw [he,hb]
  refine ⟨walk E.card f,walk_convex h.size ?_ hf t,?_,?_⟩
  · intro i hi
    exact h.nz _ (he ▸ mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩)
  · exact (image_congr (fun i hi => walk_edge t (mem_range.mp hi))).trans he
  · exact (congrArg cost he.symm).trans (walk_area hf t)

end Grid

namespace Grid
open OMA.S_oeis_a357888 Finset
variable {a b c x y u v w z : V}
variable {n i j : ℕ} {p f : ℕ → V} {E : Finset V}
open Grid.Ear

structure Gap (E : Finset V) (a b : V) : Prop where
  left : a ∈ E
  right : b ∈ E
  pos : 0 < D a b
  clear : ∀ x ∈ E, ¬arc a x b

lemma gap_unique' (e : Gap E a b) (g : Gap E a c)
    (u : b ≠ c → apart b c) : b = c := by
  by_contra h
  rcases lt_trichotomy (D b c) 0 with t|t|t
  · exact e.clear c g.right ⟨g.pos,by rw [rev c b];omega⟩
  · have p := (u h).parallel (pos_ne e.pos).2 t
      (show 0 < D c (-a) by rw [dN,rev c a,neg_neg];exact g.pos)
    rw [dn] at p; have := e.pos;omega
  · exact g.clear b e.right ⟨e.pos,t⟩
lemma Gap.unique (e : Gap E a b) (g : Gap E a c) (s : Wheel E) : b = c :=
  gap_unique' e g (s.diff b e.right c g.right)
lemma Gap.symm_unique (e : Gap E a b) (g : Gap E c b) (s : Wheel E) : a = c := by
  by_contra h
  rcases lt_trichotomy (D a c) 0 with t|t|t
  · exact g.clear a e.left ⟨by rw [rev c a];omega,e.pos⟩
  · have p := (s.diff a e.left c g.left h).parallel (pos_ne e.pos).1 t g.pos
    rw [rev b a] at p;have := e.pos;omega
  · exact e.clear c g.left ⟨t,g.pos⟩

lemma edge_period (hp : IsConvexGon n p) : Function.Periodic (edge p) n := by
  intro t
  unfold edge
  rw [Nat.add_right_comm t n 1,hp.2.1 _,hp.2.1 _]
lemma edge_mem (hp : IsConvexGon n p) (i : ℕ) : edge p i ∈ edges n p := by
  exact mem_image.mpr ⟨i%n,mem_range.mpr (Nat.mod_lt _ (by have := hp.1;omega)),(edge_period hp).map_mod_nat i⟩
lemma side (hp : IsConvexGon n p) (i j : ℕ) : 0 ≤ D (edge p i) (p j-p i) := by
  have npos : 0<n := by have := hp.1;omega
  have t : 0 ≤ D (edge p (i%n)) (p (j%n)-p (i%n)) :=
    side_nonneg hp (Nat.mod_lt _ npos) (Nat.mod_lt _ npos)
  rwa [(edge_period hp).map_mod_nat,hp.2.1.map_mod_nat,hp.2.1.map_mod_nat] at t
lemma edge_gap (hp : IsConvexGon n p) (hi : i<n) : Gap (edges n p) (edge p i) (edge p (i+1)) := by
  have d : 0 < D (edge p i) (edge p (i+1)) := by
    have h := (rotate_min hp i).1.2.2 0 2 (by omega) (by have := hp.1;omega) (by decide)
      (by rw [Nat.mod_eq_of_lt (show 0+1<n by have := hp.1;omega)];decide)
    simp only [Nat.zero_add,Nat.add_comm 1 i,Nat.add_comm 2 i] at h
    change 0 < D (edge p i) (p (i+2)-p i) at h
    rw [show p (i+2)-p i = edge p (i+1)+edge p i by unfold edge;abel,dr,ds,add_zero] at h
    exact h
  refine ⟨edge_mem hp _,edge_mem hp _,d,?_⟩
  intro z hz r
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
  have a : k≠i := by rintro rfl; have := r.1; simp at this
  have b : k≠(i+1)%n := by
    intro e
    have t := r.2
    rw [e,(edge_period hp).map_mod_nat,ds] at t;omega
  have u : 0 < D (edge p i) (p k-p i) := hp.2.2 i k hi (mem_range.mp hk) a b
  have v := side hp (i+1) k
  have eq := pl (edge p i) (edge p (i+1)) (edge p k) (p k-p (i+1))
  have q : D (edge p i) (p k-p (i+1)) = D (edge p i) (p k-p i) := by
    rw [show p k-p (i+1) = p k-p i-edge p i by unfold edge;abel,dsr,ds,sub_zero]
  rw [q] at eq
  have y := side hp k (i+1)
  rw [← neg_sub (p k) _,dN] at y
  have bad := add_pos_of_pos_of_nonneg (mul_pos r.2 u) (mul_nonneg r.1.le v)
  rw [← eq] at bad
  exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos d.le (by omega))) bad

lemma Wheel.next (s : Wheel E) (aE : a ∈ E) : ∃ b, Gap E a b := by
  obtain ⟨p,hp,e,_⟩ := s.realize
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (show a ∈ edges E.card p by rwa [e])
  exact ⟨_,e ▸ edge_gap hp (mem_range.mp hi)⟩
lemma Wheel.prev (s : Wheel E) (aE : a ∈ E) : ∃ b, Gap E b a := by
  obtain ⟨p,hp,e,_⟩ := s.realize
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (show a ∈ edges E.card p by rwa [e])
  have n3 := s.size
  rcases i with _|i
  · have t := edge_gap hp (show E.card-1<E.card by omega)
    rw [Nat.sub_add_cancel (by omega),show edge p E.card = edge p 0 from by simpa using edge_period hp 0,e] at t
    exact ⟨_,t⟩
  · have t := edge_gap hp (show i<E.card by have := mem_range.mp hi;omega)
    rw [e] at t; exact ⟨_,t⟩

end Grid

namespace Grid
open OMA.S_oeis_a357888 Finset
variable {a b c x y u v w z : V}
variable {n i j : ℕ} {p f : ℕ → V} {E : Finset V}
open Grid.Ear

def Minimal (n : ℕ) (p : ℕ → V) := IsConvexGon n p ∧ ∀ q, IsConvexGon n q → area2 n p ≤ area2 n q
def Best (E : Finset V) := Wheel E ∧ ∀ F : Finset V, Wheel F → F.card=E.card → cost E ≤ cost F
def Rigid (E : Finset V) := ∀ a ∈ E, Prim a
lemma Rigid.diff (h : Rigid E) (ha : a ∈ E) (hb : b ∈ E) (e : a ≠ b) :
    apart a b := ang_cmp (h a ha) (h b hb) e
lemma edge_sum (hp : IsConvexGon n p) : ∑ i ∈ range n, edge p i = 0 := by
  have hn : p n = p 0 := by simpa using hp.2.1 0
  unfold edge;rw [sum_range_sub,hn,sub_self]
lemma edge_inj (hp : IsConvexGon n p) : Set.InjOn (edge p) ↑(range n) := by
  intro i hi j hj k
  replace hi := mem_range.mp hi
  replace hj := mem_range.mp hj
  by_contra ne
  have u := side hp j i
  rw [← k,← neg_sub (p j) (p i),dN] at u
  by_cases e : j = (i+1)%n
  · have t := (edge_gap hp hi).pos
    rw [e,(edge_period hp).map_mod_nat] at k
    rw [k,ds] at t;omega
  have q : 0 < D (edge p i) (p j-p i) := hp.2.2 i j hi hj (Ne.symm ne) e
  omega
lemma edge_card (hp : IsConvexGon n p) : (edges n p).card = n := by
  unfold edges; rw [card_image_iff.mpr (edge_inj hp),card_range]
lemma Minimal.rigid (h : Minimal n p) : Rigid (edges n p) := by
  intro a ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp ha
  obtain ⟨w,_,u,_⟩ := rigid_minimum h.1 h.2 j
  exact ⟨w,u⟩
lemma Minimal.wheel (h : Minimal n p) : Wheel (edges n p) := by
  refine ⟨by rw [edge_card h.1];exact h.1.1,fun x hx => (h.rigid x hx).nz,
    fun _ hx _ hy => h.rigid.diff hx hy,?_⟩
  rw [edges,sum_image (edge_inj h.1)]
  exact edge_sum h.1

lemma area_eq_edge {q : ℕ → V} (h : IsConvexGon n p) (k : IsConvexGon n q)
    (e : ∀ i, i<n → edge p i = edge q i) : area2 n p = area2 n q := by
  rw [translated_area _ h.2.1,translated_area _ k.2.1]
  apply sum_congr rfl
  intro i hi
  replace hi := mem_range.mp hi
  have t : ∑ j ∈ range i, edge p j = ∑ j ∈ range i, edge q j :=
    sum_congr rfl fun j hj => e j ((mem_range.mp hj).trans hi)
  unfold edge at t
  rw [sum_range_sub,sum_range_sub] at t
  change D (edge p i) _ = D (edge q i) _
  rw [e i hi,← neg_sub (p i),t,neg_sub]
lemma area_eq_set {q : ℕ → V} (h : IsConvexGon n p) (k : IsConvexGon n q)
    (ep : edges n p = E) (eq : edges n q = E) (s : Wheel E) : area2 n p = area2 n q := by
  have v : edge q 0 ∈ edges n p := by rw [ep,←eq]; exact edge_mem k _
  obtain ⟨t,_,start⟩ := mem_image.mp v
  obtain ⟨g,r⟩ := rotate_min h t
  rw [← r]
  apply area_eq_edge g k
  intro i hi
  have r0 : edge (fun j => p (j+t)) i = edge p (i+t) := by
    simp only [edge,Nat.add_right_comm i 1 t]
  rw [r0]
  clear r0
  induction i with
  | zero => simpa [edge] using start
  | succ i ih =>
    have he := ih (by omega)
    have a := edge_gap h (show (i+t)%n<n from Nat.mod_lt _ (by omega))
    rw [ep,(edge_period h).map_mod_nat] at a
    have e1 : edge p ((i+t)%n+1) = edge p (i+t+1) := by
      rw [← (edge_period h).map_mod_nat ((i+t)%n+1),Nat.mod_add_mod,(edge_period h).map_mod_nat]
    rw [e1,he] at a
    have b := edge_gap k (show i<n by omega)
    rw [eq] at b
    rw [Nat.add_right_comm i 1 t]
    exact a.unique b s
lemma exact_cost (h : IsConvexGon n p) (e : edges n p = E) (s : Wheel E) :
    cost E = 2 * area2 n p := by
  have u : E.card=n := by rw [←e,edge_card h]
  obtain ⟨q,k,g,f⟩ : ∃ q, IsConvexGon n q ∧ edges n q = E ∧ cost E = 2 * area2 n q :=
    u ▸ s.realize
  rw [f,area_eq_set k h g e s]
lemma Minimal.best (h : Minimal n p) : Best (edges n p) := by
  refine ⟨h.wheel,?_⟩
  intro F hf e
  rw [edge_card h.1] at e
  obtain ⟨q,k,_,c⟩ : ∃ q, IsConvexGon n q ∧ edges n q = F ∧ cost F = 2 * area2 n q :=
    e ▸ hf.realize
  rw [c,exact_cost h.1 rfl h.wheel]
  have := h.2 q k;omega
lemma best_exists (h : 3≤n) : ∃ E : Finset V, Best E ∧ E.card=n := by
  obtain ⟨p,hp,hm⟩ := has_minimum h
  exact ⟨_,Minimal.best (p:=p) ⟨hp,hm⟩,edge_card hp⟩
lemma Best.polygon (h : Best E) : ∃ p, Minimal E.card p ∧ edges E.card p = E := by
  obtain ⟨q,hq,hm⟩ := has_minimum h.1.size
  have g : Minimal E.card q := ⟨hq,hm⟩
  obtain ⟨p,hp,e,a⟩ := h.1.realize
  have v := h.2 _ g.wheel (edge_card hq)
  rw [a,exact_cost hq rfl g.wheel] at v
  exact ⟨p,⟨hp,fun r hr => le_trans (by omega : area2 E.card p ≤ area2 E.card q) (hm r hr)⟩,e⟩
lemma Best.rigid (h : Best E) : Rigid E := by
  obtain ⟨p,g,e⟩ := h.polygon
  exact e ▸ g.rigid
lemma Best.ear (s : Best E) (h : Gap E a b) : ∃ w : V, a+b=D a b • w ∧ D a w=1 ∧ D w b=1 := by
  obtain ⟨p,g,e⟩ := s.polygon
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (show a ∈ edges E.card p by rw [e];exact h.left)
  have t := edge_gap g.1 (mem_range.mp hi)
  rw [e] at t
  rw [h.unique t s.1]
  exact rigid_minimum g.1 g.2 i

end Grid

namespace Grid
open OMA.S_oeis_a357888 Finset
variable {a b c x y u v w z : V}
variable {E F X Y Z : Finset V}

def mix (K : V → V → ℤ) (E F : Finset V) := ∑ x ∈ E, ∑ y ∈ F, K x y
lemma mix_flip {K : V → V → ℤ} (h : ∀ x y, K x y = K y x) (E F : Finset V) :
    mix K E F = mix K F E := by
  unfold mix;rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => h x y
lemma mix_union {K : V → V → ℤ} (d : Disjoint E F) (G : Finset V) :
    mix K (E∪F) G = mix K E G + mix K F G := sum_union d
lemma mix_un {K : V → V → ℤ} (h : ∀ x y, K x y = K y x) (d : Disjoint E F) :
    mix K (E∪F) (E∪F) = mix K E E + mix K F F + 2 * mix K F E := by
  rw [mix_union d,mix_flip h E,mix_flip h F (E∪F),mix_union d,mix_union d,mix_flip h E F]
  ring
def trade (E X Y : Finset V) := Y ∪ (E \ X)
lemma trade_card (s : X ⊆ E) (d : Disjoint Y (E \ X)) :
    (trade E X Y).card = Y.card + (E.card-X.card) := by
  rw [trade,card_union_of_disjoint d,card_sdiff_of_subset s]
lemma trade_sum (s : X ⊆ E) (d : Disjoint Y (E \ X))
    (m : ∑ x ∈ X, x = ∑ y ∈ Y, y) : ∑ x ∈ trade E X Y, x = ∑ x ∈ E, x := by
  rw [trade,sum_union d,← m,← sum_union disjoint_sdiff_self_right,union_sdiff_of_subset s]
lemma Wheel.transfer (h : Wheel E) (s : X ⊆ E) (d : Disjoint Y (E \ X))
    (nz : ∀ y ∈ Y, y ≠ 0) (diff : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → apart x y)
    (external : ∀ x ∈ Y, ∀ z ∈ E \ X, apart x z) (m : ∑ x ∈ X, x = ∑ y ∈ Y, y)
    (count : 3 ≤ Y.card + (E.card-X.card)) : Wheel (trade E X Y) := by
  refine ⟨by rw [trade_card s d];exact count,?_,?_,(trade_sum s d m).trans h.bal⟩
  · intro a ha
    rcases mem_union.mp ha with ha|ha
    · exact nz _ ha
    exact h.nz _ (mem_sdiff.mp ha).1
  intro x hx y hy ne
  rcases mem_union.mp hx with xx|xx <;> rcases mem_union.mp hy with yy|yy
  · exact diff x xx y yy ne
  · exact external x xx y yy
  · exact (external y yy x xx).symm
  exact h.diff _ (mem_sdiff.mp xx).1 _ (mem_sdiff.mp yy).1 ne

lemma Best.transfer (h : Best E) (s : X ⊆ E) (r : Rigid Y) (d : Disjoint Y (E \ X))
    (m : ∑ x ∈ X, x = ∑ y ∈ Y, y) (eq : X.card=Y.card) :
    Wheel (trade E X Y) ∧ (trade E X Y).card=E.card := by
  have u := card_le_card s
  refine ⟨h.1.transfer s d (fun y hy => (r _ hy).nz) (fun _ hx _ hy => r.diff hx hy) ?_ m
    (by have := h.1.size;omega), by rw [trade_card s d];omega⟩
  intro x hx z hz
  exact ang_cmp (r _ hx) (h.rigid _ (mem_sdiff.mp hz).1) (fun e => disjoint_left.mp d hx (e.symm ▸ hz))
lemma Best.same (h : Best E) (f : Wheel F) (hc : F.card=E.card) (w : cost F ≤ cost E) :
    Best F := ⟨f,fun G g t => w.trans (h.2 G g (t.trans hc))⟩
lemma Best.equal (h : Best E) (f : Best F) (hc : F.card=E.card) : cost F = cost E :=
  le_antisymm (f.2 _ h.1 hc.symm) (h.2 _ f.1 hc)

lemma swap_formula (s : X ⊆ E) (d : Disjoint Y (E \ X)) :
    cost (trade E X Y) - cost E =
      cost Y + cost X - 2 * mix W X Y + 2 * (mix W E Y - mix W E X) := by
  have r : X ∪ (E \ X) = E := union_sdiff_of_subset s
  have t : Disjoint X (E \ X) := disjoint_sdiff_self_right
  have p := mix_un Wsym t
  have a := mix_union (K:=W) t Y
  have b := mix_union (K:=W) t X
  rw [r] at p a b
  change mix W (Y ∪ (E \ X)) (Y ∪ (E \ X)) - mix W E E = mix W Y Y + mix W X X - _ + _
  rw [mix_un Wsym d,a,b,p]; ring

lemma Best.compete (h : Best E) (s : X ⊆ E) (r : Rigid Y) (d : Disjoint Y (E \ X))
    (m : ∑ x ∈ X, x = ∑ y ∈ Y, y) (eq : X.card=Y.card) :
    0 ≤ cost Y + cost X - 2 * mix W X Y + 2 * (mix W E Y - mix W E X) := by
  obtain ⟨f,hf⟩ := h.transfer s r d m eq
  rw [← swap_formula s d]
  exact sub_nonneg.mpr (h.2 _ f hf)

end Grid

namespace Grid
open OMA.S_oeis_a357888 Finset
variable {a b c x y u v w z : V}
variable {E F X Y Z : Finset V}

def cone (a x b : V) := 0 ≤ D a x ∧ 0 ≤ D x b
lemma arc.le (u : arc a x b) : cone a x b := ⟨u.1.le,u.2.le⟩
lemma cone.first (p : 0 < D a b) : cone a a b := ⟨by simp,p.le⟩
lemma cone.last (p : 0 < D a b) : cone a b b := ⟨p.le,by simp⟩
lemma cone.add (u : cone a x b) (v : cone a y b) : cone a (x+y) b :=
  ⟨by rw [dr];exact add_nonneg u.1 v.1,by rw [dl];exact add_nonneg u.2 v.2⟩
lemma cone.start (h : 0 < D a b) (k : cone a x b) (u : x ≠ 0) (e : D a x = 0) :
    ¬apart a x := by
  intro r
  have p := r.symm.parallel u (by rw [rev x a,e,neg_zero]) h
  rw [rev] at p
  have := k.2;omega
lemma cone.stop (h : 0 < D a b) (k : cone a x b) (u : x ≠ 0) (e : D x b = 0) :
    ¬apart b x := by
  intro r
  have p := r.symm.parallel u e (show 0 < D b (-a) by rw [dN,rev b a,neg_neg];exact h)
  rw [dn] at p; have := k.1;omega
lemma cone.sub (h : 0 < D a b) (hx : cone a x b) (hy : cone a y b)
    (q : 0 < D x y) : 0 < D a y ∧ 0 < D x b := by
  have w := pl a b x y
  rw [rev b y, mul_neg,← sub_eq_add_neg] at w
  have t := mul_pos h q
  have f : 0 < D x b * D a y := by have := mul_nonneg hx.1 hy.2; omega
  exact ⟨pos_of_mul_pos_right f hx.2,pos_of_mul_pos_left f hy.1⟩
lemma cone.interior (h : 0 < D a b) (x' : cone a x b) (y' : cone a y b)
    (r : arc x z y) (p : 0 < D x y) : arc a z b := by
  have v := cone.sub h x' y' p
  constructor
  · apply pos_of_mul_pos_right _ p.le
    rw [pl,rev x a,rev y z,neg_mul_neg]
    exact add_pos_of_pos_of_nonneg (mul_pos v.1 r.1) (mul_nonneg x'.1 r.2.le)
  · apply pos_of_mul_pos_right _ p.le
    rw [pl]
    exact add_pos_of_pos_of_nonneg (mul_pos r.2 v.2) (mul_nonneg r.1.le y'.2)

def flag (a x : V) : ℤ := if ang x a then 2 else 0
def cut (a x y : V) : ℤ := W x y + (flag a y * D x y - flag a x * D x y)
lemma cutsym (a x y : V) : cut a x y = cut a y x := by
  unfold cut;rw [Wsym x y,rev y x];ring
lemma cutcost (a : V) (h : ∑ z ∈ E, z = 0) : mix (cut a) E E = cost E := by
  have u : ∑ x ∈ E, ∑ y ∈ E, flag a x * D x y = 0 := by
    apply sum_eq_zero
    intro z _
    rw [←mul_sum,←dsum E (fun i => i) z,h,dr0,mul_zero]
  have v : ∑ x ∈ E, ∑ y ∈ E, flag a y * D x y = 0 := by
    rw [sum_comm]
    simp_rw [show ∀ x y, flag a x * D y x = -(flag a x * D x y) from
      fun x y => by rw [rev y x,mul_neg],sum_neg_distrib,u,neg_zero]
  simp only [mix,cut,cost,sum_add_distrib,sum_sub_distrib,v,u,sub_zero,add_zero]

lemma cut_pos (h : 0 < D a b) (hx : cone a x b) (hy : cone a y b)
    (p : 0 < D x y) : cut a x y = D x y := by
  have ay := (cone.sub h hx hy p).1
  have xy : ang x y ∨ ang y x := by
    by_contra! k;have := ang_total k.1 k.2;omega
  have g : (¬ang x a ∧ ¬ang a x ∧ (ang y a ↔ ang y x)) ∨ cyc a x y := by
    rcases eq_or_lt_of_le hx.1 with t|t
    · have u := hx.start h (pos_ne p).1 t.symm
      have az := rev y a; have yz := rev y x
      unfold apart ang at u;left;unfold ang;grind
    · exact .inr ((arc_cyc ay).mp ⟨t,p⟩)
  have h1 := @ang_asymm x y
  have h2 := @ang_asymm a x
  have h3 := @ang_asymm a y
  have h4 := @ang_trans x y a
  have h5 := @ang_trans y x a
  have h6 := @ang_trans a x y
  have h7 := @ang_trans y a x
  unfold cyc at g
  have yx := rev y x
  unfold cut flag W
  split_ifs <;> grind
lemma cut_eq (h : 0 < D a b) (hx : cone a x b) (hy : cone a y b) :
    cut a x y = |D x y| := by
  rcases lt_trichotomy (D x y) 0 with t|t|t
  · have p : 0 < D y x := by rw [rev];omega
    rw [cutsym,cut_pos h hy hx p,abs_of_neg t,rev y x]
  · have r := rev y x
    unfold cut W;rw [r,t];simp
  · rw [cut_pos h hx hy t,abs_of_pos t]

lemma cut_ext (h : 0 < D a b) (hx : cone a x b) (nz : x ≠ 0) (out : ¬arc a z b) :
    cut a z x = (if ang a z then -1 else 1) * D z x - flag a z * D z x := by
  have e : W z x + flag a x * D z x = lin a z x := by
    rcases eq_or_lt_of_le hx.1 with e|e
    · have k := hx.start h nz e.symm
      have vz := @ang_weak x a z (pos_ne h).1
      have zv := @ang_weak a x z nz
      have vv := rev x z
      unfold W flag lin
      have g := @ang_total z x
      have r := @ang_asymm x z
      unfold apart at k
      split_ifs <;> grind
    · have r := Wlin e (fun k => out (cone.interior h (cone.first h) hx k e))
      unfold flag;rw [ite_mul,zero_mul];exact r
  rw [cut,← add_sub_assoc,e]
  unfold lin;split <;> ring

end Grid

namespace Grid
open OMA.S_oeis_a357888 Finset
variable {a b c x y u v w z : V}
variable {E F X Y Z : Finset V}

lemma apart_of_sep (h : x ≠ 0) (hx : 0 ≤ D a x) (hz : D a z < 0) : apart x z := by
  by_contra p
  have u : ¬ang x z := fun e => p (.inl e)
  have v : ¬ang z x := fun e => p (.inr e)
  have e := decomp a z x
  rw [ang_total u v,zero_smul,zero_add] at e
  have pos : 0 < D a x := by
    by_contra! t
    rw [show D a x = 0 by omega,zero_smul] at e
    exact h ((smul_eq_zero.mp e).resolve_left hz.ne)
  have eq : (-D a z) • (-x) = D a x • z := by rw [neg_smul,smul_neg,neg_neg,e]
  have zz : ¬up x ↔ up z := by rw [← upneg h,← upsm (a:=-x) (neg_pos.mpr hz),eq,upsm pos]
  unfold ang at u v
  tauto
lemma cone.outside (nz : x ≠ 0) (u : cone a x b) (v : ¬cone a z b) : apart x z := by
  by_cases e : D a z < 0
  · exact apart_of_sep nz u.1 e
  have f : D z b < 0 := lt_of_not_ge (fun g => v ⟨le_of_not_gt e,g⟩)
  apply apart_of_sep (a:=-b) nz <;> rw [dn,rev b,neg_neg]
  · exact u.2
  · exact f

structure Block (E : Finset V) (a b : V) (X : Finset V) : Prop where
  pos : 0 < D a b
  sub : X ⊆ E
  inside : ∀ x ∈ X, cone a x b
  outside : ∀ z ∈ E, cone a z b → z ∈ X

def localCost (X : Finset V) : ℤ := mix (fun u v => |D u v|) X X
lemma mix_in (h : 0 < D a b) (inX : ∀ x ∈ X, cone a x b) :
    mix (cut a) X X = localCost X := by
  exact sum_congr rfl fun x hx => sum_congr rfl fun y hy => cut_eq h (inX _ hx) (inX _ hy)
lemma mix_out (h : 0 < D a b) (inX : ∀ x ∈ X, cone a x b)
    (nx : ∀ x ∈ X, x ≠ 0) (out : ¬arc a z b) :
    ∑ x ∈ X, cut a z x = (if ang a z then -1 else 1) * D z (∑ x ∈ X, x) -
      flag a z * D z (∑ x ∈ X, x) := by
  rw [dsum,mul_sum,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun x hx => cut_ext h (inX _ hx) (nx x hx) out

lemma Block.replace (d : Block E a b X) (h : Wheel E) (iY : ∀ y ∈ Y, cone a y b)
    (ny : ∀ y ∈ Y, y ≠ 0) (diff : ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → apart y z)
    (m : ∑ x ∈ X, x = ∑ y ∈ Y, y) (count : 3 ≤ Y.card + (E.card-X.card)) :
    Wheel (trade E X Y) ∧ (trade E X Y).card=Y.card+(E.card-X.card) ∧
      cost (trade E X Y)-cost E = localCost Y - localCost X ∧ Block (trade E X Y) a b Y := by
  have o : ∀ z ∈ E \ X, ¬cone a z b := by
    intro z hz p
    obtain ⟨u,v⟩ := mem_sdiff.mp hz
    exact v (d.outside z u p)
  have dj : Disjoint Y (E \ X) := disjoint_left.mpr (fun x hy hz => o x hz (iY _ hy))
  have wh := h.transfer d.sub dj ny diff
    (fun y hy z hz => (iY y hy).outside (ny _ hy) (o _ hz)) m count
  refine ⟨wh,trade_card d.sub dj,?_,d.pos,subset_union_left,iY,?_⟩
  · have e : mix (cut a) (E \ X) X = mix (cut a) (E \ X) Y := by
      apply sum_congr rfl
      intro z hz
      have g : ¬arc a z b := fun u => o z hz u.le
      rw [mix_out d.pos d.inside (fun x hx => h.nz _ (d.sub hx)) g,mix_out d.pos iY ny g,m]
    have q := mix_un (cutsym a) (show Disjoint X (E \ X) from disjoint_sdiff_self_right)
    rw [union_sdiff_of_subset d.sub,cutcost a h.bal,mix_in d.pos d.inside,e] at q
    rw [← cutcost a wh.bal,trade,mix_un (cutsym a) dj,mix_in d.pos iY,q]
    ring
  · intro z hz e
    exact (mem_union.mp hz).resolve_right (fun f => o _ f e)

lemma Block.compare (d : Block E a b X) (h : Best E) (iY : ∀ y ∈ Y, cone a y b)
    (ny : ∀ y ∈ Y, y ≠ 0) (diff : ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → apart y z)
    (m : ∑ x ∈ X, x = ∑ y ∈ Y, y) (eq : X.card=Y.card) :
    localCost X ≤ localCost Y ∧ (localCost Y ≤ localCost X →
      Best (trade E X Y) ∧ (trade E X Y).card=E.card ∧ Block (trade E X Y) a b Y) := by
  have u := card_le_card d.sub
  have l := h.1.size
  obtain ⟨wh,hc,p,q⟩ := d.replace h.1 iY ny diff m (by omega)
  have c : (trade E X Y).card=E.card := by omega
  have v := h.2 _ wh c
  exact ⟨by omega,fun g => ⟨h.same wh c (by omega),c,q⟩⟩

end Grid

namespace Grid
open OMA.S_oeis_a357888 Finset
variable {a b c x y u v w z : V}
variable {E F X Y Z : Finset V}

def rise (a x : V) := max 0 (D a x)
lemma needRise (r : Rigid E) (m : ∑ x ∈ E, x = 0) (n : 7 ≤ E.card) (p : Prim a) :
    3 ≤ ∑ x ∈ E, rise a x := by
  let T : Finset V := {a,-a}
  have f : 5 ≤ (E \ T).card := by
    have u := le_card_sdiff T E
    have q : T.card ≤ 2 := by
      unfold T
      exact (card_insert_le _ _).trans (by simp)
    omega
  have t : ∑ x ∈ E, D a x = 0 := by rw [← dsum E (fun v => v) a,m,dr0]
  have u : (5 : ℤ) ≤ ∑ x ∈ E, (2 * rise a x - D a x) := by
    calc
      (5:ℤ) ≤ (E \ T).card := by omega
      _ = ∑ _x ∈ E \ T, (1 : ℤ) := by simp
      _ ≤ ∑ x ∈ E \ T, (2 * rise a x - D a x) := by
        apply sum_le_sum
        intro x hx
        obtain ⟨g,k⟩ := mem_sdiff.mp hx
        have nz : D a x ≠ 0 := by
          intro h
          have o := p.parallel (r _ g) h
          exact k (by simp [T,o])
        unfold rise;omega
      _ ≤ ∑ x ∈ E, (2 * rise a x - D a x) := by
        apply sum_le_sum_of_subset_of_nonneg sdiff_subset
        intro x _ _;unfold rise;omega
  rw [sum_sub_distrib,← mul_sum,t] at u;omega

lemma findRise (r : Rigid E) (m : ∑ x ∈ E, x = 0) (n : 7 ≤ E.card) (p : Prim a)
    (q : ∑ x ∈ X, rise a x ≤ 2) : ∃ z ∈ E, z ∉ X ∧ 0 < D a z := by
  by_contra! bad
  have e : ∑ x ∈ E, rise a x ≤ ∑ x ∈ X, rise a x := by
    calc
      _ = ∑ x ∈ E ∩ X, rise a x := by
        symm;apply sum_subset inter_subset_left
        intro x hx k
        have lm := bad x hx (fun h => k (mem_inter.mpr ⟨hx,h⟩))
        unfold rise;omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => le_max_left _ _)
  have := needRise r m n p;omega

lemma Gap.owns (g : Gap E a b) (r : Wheel E) (h : Gap E x y)
    (k : arc a z b) (p : arc x z y) : a = x ∧ b = y := by
  have e : a = x := by
    by_contra n
    rcases lt_trichotomy (D a x) 0 with t|t|t
    · exact h.clear a g.left ((arc_sub h.pos p).1 ⟨by rw [rev];omega,k.1⟩)
    · have v := (r.diff a g.left x h.left n).parallel (pos_ne k.1).1 t p.1
      rw [rev] at v; have := k.1;omega
    · exact g.clear x h.left ((arc_sub g.pos k).1 ⟨t,p.1⟩)
  subst x
  exact ⟨rfl,g.unique h r⟩

structure Hole (E : Finset V) (a x b : V) : Prop where
  gap : Gap E a b
  large : 1 < D a b
  left : D a x = 1
  right : D x b = 1
lemma Hole.eq (h : Hole E a x b) : D a b • x = a+b := by
  rw [decomp,h.left,h.right,one_smul,one_smul]
lemma Hole.arc (h : Hole E a x b) : arc a x b := ⟨by rw [h.left];decide,by rw [h.right];decide⟩
lemma Hole.missing (h : Hole E a x b) : x ∉ E := fun p => h.gap.clear _ p h.arc
lemma Hole.unique (h : Hole E a x b) (r : Hole E a y b) : x=y := by
  have e : D a b • (x-y) = 0 := by rw [smul_sub,h.eq,r.eq,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp e).resolve_left h.gap.pos.ne')
lemma Best.hole (h : Best E) (g : Gap E a b) (k : 1 < D a b) : ∃ x, Hole E a x b := by
  obtain ⟨x,_,u,v⟩ := h.ear g
  exact ⟨x,g,k,u,v⟩

noncomputable def fill (E : Finset V) : Finset V := by
  classical
  exact E ∪ (((E ×ˢ E).filter fun t => Gap E t.1 t.2 ∧ 1 < D t.1 t.2).image
    fun t => ((t.1.1+t.2.1)/D t.1 t.2,(t.1.2+t.2.2)/D t.1 t.2))
lemma fill_sub (E : Finset V) : E ⊆ fill E := subset_union_left
lemma fill_mem (r : Best E) : x ∈ fill E ↔ x ∈ E ∨ ∃ a b, Hole E a x b := by
  have t {a b v : V} (h : Hole E a v b) :
      ((a.1+b.1)/D a b,(a.2+b.2)/D a b) = v := by
    apply Prod.ext
    · change (a.1+b.1)/D a b = v.1
      have h1 := congrArg Prod.fst h.eq
      simp only [Prod.smul_fst,smul_eq_mul,Prod.fst_add] at h1
      rw [←h1,Int.mul_ediv_cancel_left _ h.gap.pos.ne']
    · change (a.2+b.2)/D a b = v.2
      have h1 := congrArg Prod.snd h.eq
      simp only [Prod.smul_snd,smul_eq_mul,Prod.snd_add] at h1
      rw [←h1,Int.mul_ediv_cancel_left _ h.gap.pos.ne']
  classical
  unfold fill
  rw [mem_union]
  apply or_congr_right
  constructor
  · intro hx
    obtain ⟨⟨a,b⟩,u,e⟩ := mem_image.mp hx
    obtain ⟨g,k⟩ := (mem_filter.mp u).2
    obtain ⟨v,hv⟩ := r.hole g k
    exact ⟨a,b,(show v=x from (t hv).symm.trans e) ▸ hv⟩
  · rintro ⟨a,b,h⟩
    exact mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨h.gap.left,h.gap.right⟩,
      h.gap,h.large⟩,t h⟩
lemma Hole.mem (h : Hole E a x b) (r : Best E) : x ∈ fill E := (fill_mem r).mpr (.inr ⟨a,b,h⟩)
lemma Best.filled (s : Best E) : Rigid (fill E) := by
  intro x hx
  rcases (fill_mem s).mp hx with g|⟨a,b,h⟩
  · exact s.rigid _ g
  exact ⟨b,h.right⟩

end Grid

namespace Grid
open OMA.S_oeis_a357888 Finset
variable {a b c x y u v w z : V}
variable {E F X Y Z : Finset V}
variable {R : Finset V}

lemma Gap.fills (h : Gap E a b) (s : Best E) (q : x ∈ fill E) (p : arc a x b) :
    Hole E a x b := by
  rcases (fill_mem s).mp q with u|⟨c,d,g⟩
  · exact (h.clear _ u p).elim
  obtain ⟨rfl,rfl⟩ := h.owns s.1 g.gap p g.arc
  exact g
lemma Gap.stays (h : Gap E a b) (s : Best E) (d : D a b=1) :
    Gap (fill E) a b := by
  refine ⟨fill_sub _ h.left,fill_sub _ h.right,h.pos,?_⟩
  intro t ht g
  have := (h.fills s ht g).large;omega
lemma Hole.first (h : Hole E a x b) (s : Best E) : Gap (fill E) a x := by
  refine ⟨fill_sub _ h.gap.left,h.mem s,h.arc.1,?_⟩
  intro z hz v
  have t := (arc_sub h.gap.pos h.arc).1 v
  have e := h.unique (h.gap.fills s hz t)
  have q := v.2
  rw [e,ds] at q;omega
lemma Hole.last (h : Hole E a x b) (s : Best E) : Gap (fill E) x b := by
  refine ⟨h.mem s,fill_sub _ h.gap.right,h.arc.2,?_⟩
  intro z hz v
  have t := (arc_sub h.gap.pos h.arc).2 v
  have e := h.unique (h.gap.fills s hz t)
  have q := v.1
  rw [e,ds] at q;omega

structure Smooth (R : Finset V) : Prop where
  rig : Rigid R
  next : ∀ a ∈ R, ∃ b, Gap R a b ∧ D a b = 1
  prev : ∀ a ∈ R, ∃ b, Gap R b a ∧ D b a = 1
lemma Smooth.one (s : Smooth R) (d : Gap R a b) : D a b = 1 := by
  obtain ⟨c,p,e⟩ := s.next a d.left
  rw [gap_unique' d p (s.rig.diff d.right p.right),e]
lemma Smooth.split (s : Smooth R) (xa : a ∈ R) (xb : b ∈ R) (d : 1 < D a b) :
    ∃ x ∈ R, arc a x b := by
  by_contra! g
  have r : Gap R a b := ⟨xa,xb,by omega,g⟩
  have := s.one r;omega
lemma Best.smooth (s : Best E) : Smooth (fill E) := by
  refine ⟨s.filled,?_,?_⟩
  · intro a ha
    rcases (fill_mem s).mp ha with u|⟨x,y,v⟩
    · obtain ⟨b,p⟩ := s.1.next u
      have q := p.pos
      rcases eq_or_lt_of_le (show 1 ≤ D a b by omega) with e|e
      · exact ⟨b,p.stays s e.symm,e.symm⟩
      obtain ⟨w,h⟩ := s.hole p e
      exact ⟨w,h.first s,h.left⟩
    · exact ⟨y,v.last s,v.right⟩
  · intro a ha
    rcases (fill_mem s).mp ha with u|⟨x,y,v⟩
    · obtain ⟨b,p⟩ := s.1.prev u
      have q := p.pos
      rcases eq_or_lt_of_le (show 1 ≤ D b a by omega) with e|e
      · exact ⟨b,p.stays s e.symm,e.symm⟩
      obtain ⟨w,h⟩ := s.hole p e
      exact ⟨w,h.last s,h.right⟩
    · exact ⟨x,v.first s,v.left⟩

lemma three (p : D a b=1) (q : D b c=1) : a+c=D a c • b := by
  rw [decomp,p,q,one_smul,one_smul]
lemma Gap.after (g : Gap R a b) (s : Rigid R) (hx : x ∈ R) (ne : x ≠ b)
    (p : 0 < D a x) : 0 < D b x := by
  have q := g.clear _ hx
  have t : D x b ≤ 0 := le_of_not_gt (fun h => q ⟨p,h⟩)
  rcases t.eq_or_lt with t|t
  · rcases (s _ hx).parallel (s _ g.right) t with e|e
    · exact (ne e.symm).elim
    have b := g.pos
    rw [e,dN] at b;omega
  rw [rev];omega
lemma Gap.before (g : Gap R a b) (s : Rigid R) (hx : x ∈ R) (ne : x ≠ a)
    (p : 0 < D x b) : 0 < D x a := by
  have q := g.clear _ hx
  have t : D a x ≤ 0 := le_of_not_gt (fun h => q ⟨h,p⟩)
  rcases t.eq_or_lt with t|t
  · rcases (s _ g.left).parallel (s _ hx) t with e|e
    · exact (ne e).elim
    rw [e,dn] at p;have := g.pos;omega
  rw [rev];omega

structure Wide (E R : Finset V) : Prop extends Smooth R where
  sub : E ⊆ R
  size : 7 ≤ E.card
  total : ∑ x ∈ E, x = 0
lemma Best.wide (s : Best E) (n : 7 ≤ E.card) : Wide E (fill E) :=
  ⟨s.smooth,fill_sub _,n,s.1.bal⟩
lemma Wide.rise (h : Wide E R) (p : a ∈ R) (c : ∑ x ∈ X, rise a x ≤ 2) :
    ∃ z ∈ R, z ∉ X ∧ 0 < D a z := by
  obtain ⟨z,hz,q⟩ := findRise (E:=E) (fun y hy => h.rig _ (h.sub hy))
    h.total h.size (h.rig _ p) c
  exact ⟨z,h.sub hz,q⟩
lemma Wide.positive (s : Wide E R) (p : Gap R a b) (q : Gap R b c) :
    0 < D a c := by
  have k := s.one p
  obtain ⟨z,hz,u,v⟩ := s.rise p.left (X:={b}) (by simp [Grid.rise,k])
  have l := p.after s.rig hz (by simpa using u) v
  have d := three k (s.one q)
  by_contra! t
  have m := congrArg (fun x => D z x) d
  simp only [dr,dM] at m
  have r1 := rev z a;have r2 := rev z b
  have r := mul_nonneg_of_nonpos_of_nonpos t (show D z b ≤ 0 by omega)
  exact q.clear z hz ⟨l,by omega⟩
lemma Wide.isolated (s : Wide E R) (p : Gap R a b) (q : Gap R b c) (r : Gap R c x)
    (d : D a c = 1) : 1 < D b x := by
  have m := s.positive q r
  by_contra! t
  have t1 := three (s.one p) (s.one q)
  have t2 := three (s.one q) (s.one r)
  rw [d,one_smul] at t1
  rw [show D b x = 1 by omega,one_smul,←t1] at t2
  have e : x = -a := by
    apply add_left_cancel (a:=a+c)
    rw [t2];abel
  have bc : b ≠ c := by intro h;have := q.pos;rw [h,ds] at this;omega
  obtain ⟨z,hz,u,v⟩ := s.rise p.left (X:={b,c}) (by simp [Grid.rise,bc,s.one p,d])
  simp only [mem_insert,mem_singleton,not_or] at u
  have l := q.after s.rig hz u.2 (p.after s.rig hz u.1 v)
  exact r.clear z hz ⟨l,by rw [e,dN,rev z a,neg_neg];exact v⟩

end Grid

namespace Grid
open OMA.S_oeis_a357888 Finset
variable {a b c x y u v w z : V}
variable {E F X Y Z : Finset V}
variable {R : Finset V}

lemma neq (p : 0 < D a b) : a ≠ b := by intro e;rw [e,ds] at p;omega
lemma apart_of_pos (p : 0 < D a b) : apart a b := by
  by_contra h
  have := ang_total (a:=a) (b:=b) (fun e => h (.inl e)) (fun e => h (.inr e));omega
lemma apart_det (p : D a b ≠ 0) : apart a b := by
  rcases p.lt_or_gt with q|q
  · exact (apart_of_pos (show 0 < D b a by rw [rev];omega)).symm
  · exact apart_of_pos q
lemma Gap.block (g : Gap E a b) (s : Wheel E) : Block E a b {a,b} := by
  refine ⟨g.pos,by simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,g.left,g.right],?_,?_⟩
  · simp only [mem_insert,mem_singleton]
    rintro x (rfl|rfl)
    · exact cone.first g.pos
    · exact cone.last g.pos
  intro z hz p
  by_contra h
  simp only [mem_insert,mem_singleton,not_or] at h
  have u := p.start g.pos (s.nz _ hz)
  have v := p.stop g.pos (s.nz _ hz)
  have l := p.1;have r := p.2
  exact g.clear z hz ⟨l.lt_of_ne (fun e => u e.symm (s.diff _ g.left _ hz (Ne.symm h.1))),
    r.lt_of_ne (fun e => v e.symm (s.diff _ g.right _ hz (Ne.symm h.2)))⟩

lemma cone.trio (p : 0 < D a b) (q : 0 < D b c) (r : 0 < D a c) :
    ∀ x ∈ ({a,b,c} : Finset V), cone a x c := by
  simp only [mem_insert,mem_singleton]
  rintro x (rfl|rfl|rfl)
  · exact cone.first r
  · exact (show arc _ _ _ from ⟨p,q⟩).le
  · exact cone.last r
lemma Gap.triple (g : Gap E a b) (k : Gap E b c) (s : Best E) (r : 0 < D a c) :
    Block E a c {a,b,c} := by
  refine ⟨r,by simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,g.left,g.right,k.right],cone.trio g.pos k.pos r,?_⟩
  intro z hz p
  by_contra h
  simp only [mem_insert,mem_singleton,not_or] at h
  have l := p.1;have u := p.2
  have e := l.lt_of_ne (fun e => p.start r (s.1.nz _ hz) e.symm (s.rigid.diff g.left hz (Ne.symm h.1)))
  have f := u.lt_of_ne (fun e => p.stop r (s.1.nz _ hz) e.symm (s.rigid.diff k.right hz (Ne.symm h.2.2)))
  exact k.clear z hz ⟨g.after s.rigid hz h.2.1 e,f⟩

lemma lc1 (a : V) : localCost {a} = 0 := by simp [localCost,mix]
lemma lc2 (p : 0 < D a b) : localCost {a,b} = 2*D a b := by
  simp [localCost,mix,neq p,rev b a,abs_of_pos p];ring
lemma lc3 (p : 0 < D a b) (q : 0 < D b c) (r : 0 < D a c) :
    localCost {a,b,c} = 2 * (D a b + D a c + D b c) := by
  simp [localCost,mix,neq p,neq q,neq r,rev b a,rev c a,rev c b,abs_of_pos p,abs_of_pos q,abs_of_pos r]
  ring
lemma trioOK (p : 0 < D a b) (q : 0 < D b c) (r : 0 < D a c) :
    (∀ y ∈ ({a,b,c} : Finset V), y ≠ 0) ∧
    ∀ y ∈ ({a,b,c} : Finset V), ∀ z ∈ ({a,b,c} : Finset V), y ≠ z → apart y z := by
  have ab := apart_of_pos p;have bc := apart_of_pos q;have ac := apart_of_pos r
  have u := pos_ne p;have v := pos_ne q
  simp only [mem_insert,mem_singleton]
  constructor
  · obtain ⟨_,_⟩ := u;obtain ⟨_,_⟩ := v
    rintro y (rfl|rfl|rfl) <;> assumption
  · rintro y (rfl|rfl|rfl) z (rfl|rfl|rfl) h <;>
      first | contradiction | exact ab | exact bc | exact ac | exact ab.symm | exact bc.symm | exact ac.symm
lemma Wheel.merge (s : Wheel E) (n : 4 ≤ E.card) (g : Gap E a b) :
    let F := trade E {a,b} {a+b}
    Wheel F ∧ F.card + 1 = E.card ∧ cost F + 2*D a b = cost E := by
  have d := g.block s
  have a1 := g.pos
  have c : ({a,b} : Finset V).card=2 := by simp [neq a1]
  have z : a+b ≠ 0 := (pos_ne (show 0 < D a (a+b) by simpa [dr] using a1)).2
  obtain ⟨v,r,t,_⟩ := d.replace (Y:={a+b}) s
    (by simpa using (cone.first a1).add (cone.last a1))
    (by simp [z]) (by simp) (by simp [neq a1])
    (by rw [card_singleton,c];omega)
  rw [lc1,lc2 a1] at t
  rw [c,card_singleton] at r
  exact ⟨v,by omega,by omega⟩

end Grid

namespace Grid
open OMA.S_oeis_a357888 Finset
variable {a b c x y u v w z : V}
variable {E F X Y Z : Finset V}
variable {R : Finset V}

def spare (E : Finset V) := ∃ F : Finset V, Wheel F ∧ F.card = E.card+1 ∧ cost F = cost E + 2
lemma Best.bigger (s : Best E) (h : Wheel F) (n : F.card=E.card+1) (g : Gap F a b) :
    cost E + 2 * D a b ≤ cost F := by
  have l := s.1.size
  obtain ⟨p,u,v⟩ := h.merge (by omega) g
  have := s.2 _ p (by omega)
  omega
lemma Best.spare_min (s : Best E) (h : Wheel F) (n : F.card=E.card+1)
    (c : cost F=cost E+2) : Best F ∧ ∀ {a b}, Gap F a b → D a b = 1 := by
  constructor
  · refine ⟨h,?_⟩
    intro X x e
    obtain ⟨u,hu⟩ := card_pos.mp (show 0<X.card by have := x.size;omega)
    obtain ⟨v,hv⟩ := x.next hu
    have := s.bigger x (e.trans n) hv
    have := hv.pos
    omega
  · intro u v g
    have := s.bigger h n g
    have := g.pos;omega
lemma Wheel.smooth_of_one (s : Wheel E) (r : Rigid E)
    (one : ∀ {a b}, Gap E a b → D a b = 1) : Smooth E := by
  refine ⟨r,?_,?_⟩
  · intro x hx
    obtain ⟨y,g⟩ := s.next hx
    exact ⟨y,g,one g⟩
  · intro x hx
    obtain ⟨y,g⟩ := s.prev hx
    exact ⟨y,g,one g⟩

lemma fan_between (s : Rigid R) (p : Gap R x b) (q : Gap R b y)
    (zR : z ∈ R) (u : arc x z y) : z = b := by
  by_contra ne
  exact q.clear z zR ⟨p.after s zR ne u.1,u.2⟩
lemma Best.split (s : Best E) (g : Hole E a x b) (r : Hole E b y c)
    (d : D x y = 1) : spare E := by
  have k : 0 < D x y := by omega
  have l := g.right;have v := r.left
  have h : x+y=b := by simpa only [d,one_smul] using three l v
  have u : Block E x y {b} := by
    refine ⟨k,singleton_subset_iff.mpr g.gap.right,?_,?_⟩
    · simpa using (show cone x b y from ⟨by omega,by omega⟩)
    intro t ht e
    have tv := fill_sub E ht
    have ta : t ≠ x := by rintro rfl;exact g.missing ht
    have tb : t ≠ y := by rintro rfl;exact r.missing ht
    have q := (s.rigid t ht).nz
    have t1 := e.1.lt_of_ne (fun p => e.start k q p.symm (s.filled.diff (g.mem s) tv ta.symm))
    have t2 := e.2.lt_of_ne (fun p => e.stop k q p.symm (s.filled.diff (r.mem s) tv tb.symm))
    exact mem_singleton.mpr (fan_between s.filled (g.last s) (r.first s) tv ⟨t1,t2⟩)
  have t := neq k
  have p := apart_of_pos k
  have two : ({x,y} : Finset V).card=2 := by simp [t]
  have da : ∀ u ∈ ({x,y} : Finset V), ∀ w ∈ ({x,y} : Finset V), u≠w → apart u w := by
    simp only [mem_insert,mem_singleton]
    rintro u (rfl|rfl) w (rfl|rfl) e <;> first | contradiction | exact p | exact p.symm
  have l3 := s.1.size
  obtain ⟨wh,card,diff,_⟩ := u.replace s.1
    (by simp [cone.first k,cone.last k]) (by simp [(pos_ne k).1,(pos_ne k).2]) da
    (by simp [t,h]) (by rw [two,card_singleton];omega)
  rw [lc2 k,lc1] at diff
  rw [two,card_singleton] at card
  exact ⟨_,wh,by omega,by omega⟩

end Grid

namespace Grid
open OMA.S_oeis_a357888 Finset
variable {a b c x y u v w z : V}
variable {E F X Y Z : Finset V}
variable {R : Finset V}

lemma lc3' (p : D a b ≠ 0) (q : D b c ≠ 0) (r : D a c ≠ 0) :
    localCost {a,b,c} = 2*(|D a b| + |D a c| + |D b c|) := by
  simp [localCost,mix,(apart_det p).ne,(apart_det q).ne,(apart_det r).ne,
    rev b a,rev c a,rev c b]
  ring
lemma trio' (p : 0 < D a b) (q : D b c ≠ 0) (r : 0 < D a c) :
    (∀ y ∈ ({a,b,c} : Finset V), y ≠ 0) ∧
    ∀ y ∈ ({a,b,c} : Finset V), ∀ z ∈ ({a,b,c} : Finset V), y ≠ z → apart y z := by
  have ab := apart_of_pos p; have bc := apart_det q; have ac := apart_of_pos r
  obtain ⟨_,_⟩ := pos_ne p;obtain ⟨_,_⟩ := pos_ne r
  simp only [mem_insert,mem_singleton]
  constructor
  · rintro y (rfl|rfl|rfl) <;> assumption
  · rintro y (rfl|rfl|rfl) z (rfl|rfl|rfl) h <;>
      first | contradiction | exact ab | exact bc | exact ac | exact ab.symm | exact bc.symm | exact ac.symm

lemma Best.force (s : Best E) (g : Hole E u w v) (p : Gap E v z) (t : ℤ)
    (tp : 0 < t) (ts : t < D u v) (k : 1 < D w z)
    (lo : D v z < (D u v-t)*D w z) (ne : D v z ≠ D u v-t) : False := by
  let x := t • w
  let y := u+z-x
  have l := g.left
  have r := g.right
  have d := g.gap.pos
  have c := p.pos
  have eq : D u z = D u v*D w z-D v z := by
    have h := pl u v w z
    rw [l,r,one_mul,one_mul] at h;omega
  have tx : D u x = t := by rw [show x=t • w by rfl,dM,l,mul_one]
  have xv : D x v = t := by unfold x;rw [dm,r,mul_one]
  have xz : D x z = t * D w z := dm _ _ _
  have ge : t < t * D w z := by nlinarith
  rw [sub_mul] at lo
  have uy : 0 < D u y := by unfold y;rw [dsr,dr,ds,tx];omega
  have yz : 0 < D y z := by unfold y;rw [dsl,dl,ds,xz];omega
  have xy : D x y = t * D w z-t := by unfold y;rw [dsr,dr,ds,rev x u,tx,xz];omega
  have vy : D v y = D v z-D u v+t := by unfold y;rw [dsr,dr,rev v u,rev v x,xv];omega
  have vt : 0 < D x v := by omega
  have xt : 0 < D x y := by omega
  have vv : D v y ≠ 0 := by omega
  have uz : 0 < D u z := by omega
  have iX := g.gap.triple p s uz
  have iY : ∀ a ∈ ({x,v,y} : Finset V), cone u a z := by
    have a : cone u x z := ⟨by omega,by omega⟩
    have b : cone u v z := ⟨d.le,c.le⟩
    have f : cone u y z := ⟨uy.le,yz.le⟩
    simp [a,b,f]
  have ok := trio' vt vv xt
  have n0 : v≠y := (apart_det vv).ne
  have m : ∑ a ∈ ({u,v,z} : Finset V), a = ∑ b ∈ ({x,v,y} : Finset V), b := by
    simp only [sum_insert,mem_insert,mem_singleton,neq d,neq c,neq uz,neq vt,neq xt,n0,
      or_self,not_false_eq_true,sum_singleton]
    unfold y;abel
  have h := (iX.compare s iY ok.1 ok.2 m (by
    simp [neq d,neq c,neq uz,neq vt,neq xt,n0])).1
  rw [lc3 d c uz,lc3' vt.ne' vv xt.ne',abs_of_pos vt,abs_of_pos xt] at h
  rcases le_total 0 (D v y) with m|m
  · rw [abs_of_nonneg m] at h;omega
  · rw [abs_of_nonpos m] at h;omega

lemma Best.force_next (s : Best E) (g : Hole E u w v) (p : Gap E v z)
    (k : 1 < D w z) (le : D v z < D w z) (go : 2 < D u v ∨ 1 < D v z) : False := by
  have d := g.large
  have c := p.pos
  by_cases q : D v z = D u v-1
  · have u : 1 ≤ D u v-2 := by omega
    apply s.force g p 2 (by decide) (by omega) k _ (by omega)
    exact le.trans_le (by simpa using mul_le_mul_of_nonneg_right u (show 0 ≤ D w z by omega))
  · apply s.force g p 1 (by decide) (by omega) k _ q
    exact le.trans_le (by simpa using mul_le_mul_of_nonneg_right (show 1 ≤ D u v-1 by omega) (show 0 ≤ D w z by omega))

lemma Best.noshare (s : Best E) (n : 7≤E.card) (nf : ¬spare E) (g : Hole E u w v)
    (r : Hole E v y z) : False := by
  have a := s.wide n
  have p := g.last s
  have q := r.first s
  have k := a.positive p q
  by_cases t : D w y = 1
  · exact nf (s.split g r t)
  have xx : D w v + D w z = D v z * D w y := by
    rw [← dr,← r.eq,dM]
  rw [g.right] at xx
  have l := r.large
  have u := mul_le_mul_of_nonneg_left (show 2 ≤ D w y by omega) r.gap.pos.le
  exact s.force_next g r.gap (by omega) (by omega) (.inr l)

end Grid

namespace Grid
open OMA.S_oeis_a357888 Finset
variable {a b c x y u v w z : V}
variable {E F X Y Z : Finset V}
variable {R : Finset V}

def sgn (x y : V) : ℤ := if ang x y then 1 else if ang y x then -1 else 0
lemma signW (x y : V) : W x y = sgn x y * D x y := by
  have k := rev y x
  have h := @ang_total x y
  unfold W sgn;split_ifs <;> grind
lemma neg_sign (x y : V) : sgn y x = -sgn x y := by
  have h := @ang_asymm x y
  unfold sgn;split_ifs <;> grind
lemma cyclic_sign (h : cyc a b c) : sgn a b + sgn b c + sgn c a = 1 := by
  have t {x y z : V} (p : ang x y) (q : ang y z) :
      sgn x y + sgn y z + sgn z x = 1 := by
    simp [sgn,p,q,ang_trans p q,ang_asymm (ang_trans p q)]
  rcases h with u|u|u
  · exact t u.1 u.2
  · have := t u.1 u.2;omega
  · have := t u.1 u.2;omega
lemma cyc_or (u : apart a b) (v : apart b c) (w : apart c a) :
    cyc a b c ∨ cyc a c b := by unfold cyc;unfold apart at *;tauto
lemma cyc_iff (s : Rigid E) (h : a ∈ E) (k : b ∈ E) (l : c ∈ E)
    (u : a ≠ b) (v : b ≠ c) (w : c ≠ a) :
    cyc a b c ↔ (0 < D a b ∨ 0 < D c a) ∧ (0 < D b c ∨ 0 < D a b) ∧
      (0 < D c a ∨ 0 < D b c) := by
  have a1 := (s _ h).nz;have b1 := (s _ k).nz;have c1 := (s _ l).nz
  constructor
  · intro t
    exact ⟨t.pos a1,t.rot.pos b1,t.rot.rot.pos c1⟩
  intro t
  rcases cyc_or (s.diff h k u) (s.diff k l v) (s.diff l h w) with r|r
  · exact r
  have := r.pos a1
  have := r.rot.pos c1
  have := r.rot.rot.pos b1
  have := rev a b;have := rev b c;have := rev c a
  omega

abbrev VL := V ≃ₗ[ℤ] V
structure Chart (f : VL) (d : ℤ) : Prop where
  sign : d=1 ∨ d= -1
  det : ∀ x y, D (f x) (f y) = d*D x y
variable {f : VL} {d : ℤ}
lemma Chart.sq (h : Chart f d) : d*d=1 := by rcases h.sign with rfl|rfl <;> norm_num
lemma Chart.inv (h : Chart f d) : Chart f.symm d := by
  refine ⟨h.sign,?_⟩
  intro x y
  have r := h.det (f.symm x) (f.symm y)
  rw [f.apply_symm_apply,f.apply_symm_apply] at r
  rw [r,← mul_assoc,h.sq,one_mul]
lemma Chart.prim (h : Chart f d) (p : Prim x) : Prim (f x) := by
  obtain ⟨a,t⟩ := p
  refine ⟨d • f a,?_⟩
  rw [dM,h.det,t,mul_one,h.sq]
lemma Chart.rigid (h : Chart f d) (s : Rigid E) : Rigid (E.image f) := by
  intro y hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  exact h.prim (s z hz)
lemma Chart.sign_cyc (h : Chart f d) (s : Rigid E)
    (u : a ∈ E) (v : b ∈ E) (w : c ∈ E) (k : cyc a b c) :
    d * (sgn (f a) (f b) + sgn (f b) (f c) + sgn (f c) (f a)) = 1 := by
  have x := k.apart.ne;have y := k.rot.apart.ne;have z := k.rot.rot.apart.ne
  have l := (cyc_iff s u v w x y z).mp k
  have i := mem_image_of_mem f u;have j := mem_image_of_mem f v;have m := mem_image_of_mem f w
  have X := f.injective.ne x;have Y := f.injective.ne y;have Z := f.injective.ne z
  rcases h.sign with t|t
  · have q : cyc (f a) (f b) (f c) := by
      apply (cyc_iff (h.rigid s) i j m X Y Z).mpr
      simpa only [h.det,t,one_mul] using l
    rw [t,one_mul,cyclic_sign q]
  · have q : cyc (f b) (f a) (f c) := by
      apply (cyc_iff (h.rigid s) j i m X.symm Z.symm Y.symm).mpr
      simp only [h.det,t,neg_one_mul,rev b a,rev a c,rev c b,neg_neg]
      tauto
    have q' := cyclic_sign q
    rw [neg_sign (f a) (f b),neg_sign (f c) (f a),neg_sign (f b) (f c)] at q'
    rw [t]; omega

lemma Chart.delta (h : Chart f d) (s : Rigid E)
    (u : a ∈ E) (v : x ∈ E) (w : y ∈ E) :
    d * sgn (f x) (f y) - sgn x y =
    (d * sgn (f a) (f y) - sgn a y) - (d * sgn (f a) (f x) - sgn a x) := by
  by_cases xa : x=a
  · subst x;simp [sgn,ang_irrefl]
  by_cases ya : y=a
  · subst y;rw [neg_sign (f a) (f x),neg_sign a x]
    simp [show ∀ p, sgn p p=0 by simp [sgn,ang_irrefl]]; ring
  by_cases xy : x=y
  · subst x;simp [sgn,ang_irrefl]
  rcases cyc_or (s.diff u v (Ne.symm xa)) (s.diff v w xy) (s.diff w u ya) with k|k
  · have q := h.sign_cyc s u v w k
    have e := cyclic_sign k
    rw [neg_sign (f a) (f y)] at q
    rw [neg_sign a y] at e
    linear_combination q - e
  · have q := h.sign_cyc s u w v k
    have e := cyclic_sign k
    rw [neg_sign (f a) (f x),neg_sign (f x) (f y)] at q
    rw [neg_sign a x,neg_sign x y] at e
    linear_combination e - q

lemma Chart.cost (h : Chart f d) (s : Rigid E) (u : Wheel E) :
    Grid.cost (E.image f) = Grid.cost E := by
  obtain ⟨a,ha⟩ := card_pos.mp (show E.card>0 by have := u.size; omega)
  let t := fun x => d * sgn (f a) (f x) - sgn a x
  have e : ∀ x ∈ E, ∀ y ∈ E, W (f x) (f y) =
      W x y + (t y * D x y - t x * D x y) := by
    intro x hx y hy
    rw [signW,signW,h.det]
    unfold t
    linear_combination D x y * h.delta s ha hx hy
  have q : ∑ x ∈ E, ∑ y ∈ E, t x * D x y = 0 := by
    apply sum_eq_zero
    intro z _
    rw [←mul_sum,←dsum E (fun i => i) z,u.bal,dr0,mul_zero]
  have q' : ∑ x ∈ E, ∑ y ∈ E, t y * D x y = 0 := by
    rw [sum_comm]
    simp_rw [show ∀ x y, t x * D y x = -(t x * D x y) from
      fun x y => by rw [rev y x,mul_neg],sum_neg_distrib,q,neg_zero]
  unfold Grid.cost
  simp_rw [sum_image f.injective.injOn]
  rw [show ∑ x ∈ E, ∑ y ∈ E, W (f x) (f y) =
    ∑ x ∈ E, ∑ y ∈ E, (W x y + (t y * D x y - t x * D x y)) from
      sum_congr rfl fun x hx => sum_congr rfl fun y hy => e x hx y hy]
  simp only [sum_add_distrib,sum_sub_distrib,q,q',sub_zero,add_zero]

end Grid

namespace Grid
open OMA.S_oeis_a357888 Finset
variable {a b c x y u v w z : V}
variable {E F X Y Z : Finset V}
variable {R : Finset V}
variable {f : VL} {d : ℤ}

lemma map_card (f : VL) (E : Finset V) : (E.image f).card=E.card :=
  card_image_iff.mpr f.injective.injOn
lemma Chart.wheel (h : Chart f d) (r : Rigid E) (s : Wheel E) : Wheel (E.image f) := by
  have v := h.rigid r
  refine ⟨by rw [map_card];exact s.size,fun y hy => (v _ hy).nz, fun _ hx _ hy => v.diff hx hy,?_⟩
  rw [sum_image f.injective.injOn]
  calc
    _ = f (∑ x ∈ E, x) := (map_sum f (fun x => x) E).symm
    _ = 0 := by rw [s.bal,map_zero]
lemma Chart.best (h : Chart f d) (s : Best E) : Best (E.image f) := by
  obtain ⟨B,u,k⟩ := best_exists s.1.size
  refine ⟨h.wheel s.rigid s.1,?_⟩
  intro G v l
  rw [map_card] at l
  have a := s.2 _ (h.inv.wheel u.rigid u.1) ((map_card _ _).trans k)
  rw [h.inv.cost u.rigid u.1] at a
  rw [h.cost s.rigid s.1]
  exact a.trans (u.2 G v (l.trans k.symm))
lemma Chart.spare (h : Chart f d) (s : Best E) (p : Grid.spare E) :
    Grid.spare (E.image f) := by
  obtain ⟨F,r,g,k⟩ := p
  have t := (s.spare_min r g k).1
  exact ⟨_,h.wheel t.rigid r,by rw [map_card,map_card,g],by rw [h.cost t.rigid r,h.cost s.rigid s.1,k]⟩
lemma map_mem (f : VL) (E : Finset V) (a : V) : f a ∈ E.image f ↔ a ∈ E :=
  ⟨fun p => by
    obtain ⟨b,hb,t⟩ := mem_image.mp p
    exact f.injective t ▸ hb,mem_image_of_mem f⟩
lemma Chart.gap (h : Chart f 1) (g : Gap E a b) : Gap (E.image f) (f a) (f b) := by
  refine ⟨mem_image_of_mem _ g.left,mem_image_of_mem _ g.right,by rw [h.det,one_mul];exact g.pos,?_⟩
  intro y hy q
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  exact g.clear z hz (by simpa only [arc,h.det,one_mul] using q)
lemma Chart.turn (h : Chart f (-1)) (x y : V) : D (f y) (f x) = D x y := by
  rw [h.det,rev y x];ring
lemma Chart.revGap (h : Chart f (-1)) (g : Gap E a b) : Gap (E.image f) (f b) (f a) := by
  refine ⟨mem_image_of_mem _ g.right,mem_image_of_mem _ g.left,by rw [h.turn];exact g.pos,?_⟩
  intro y hy q
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  unfold arc at q
  rw [h.turn,h.turn] at q
  exact g.clear z hz ⟨q.2,q.1⟩
lemma Chart.hole (h : Chart f 1) (g : Hole E a x b) :
    Hole (E.image f) (f a) (f x) (f b) :=
  ⟨h.gap g.gap,by simpa only [h.det,one_mul] using g.large,
    by rw [h.det,one_mul,g.left],by rw [h.det,one_mul,g.right]⟩
lemma Chart.revHole (h : Chart f (-1)) (g : Hole E a x b) :
    Hole (E.image f) (f b) (f x) (f a) :=
  ⟨h.revGap g.gap,by rw [h.turn];exact g.large,by rw [h.turn,g.right],by rw [h.turn,g.left]⟩
lemma Chart.fill (h : Chart f d) (s : Best E) (t : x ∈ Grid.fill E) :
    f x ∈ Grid.fill (E.image f) := by
  rcases (fill_mem s).mp t with p|⟨a,b,g⟩
  · exact fill_sub _ (mem_image_of_mem _ p)
  rcases h.sign with rfl|rfl
  · exact (h.hole g).mem (h.best s)
  · exact (h.revHole g).mem (h.best s)

def mirror : VL := LinearEquiv.prodComm ℤ ℤ ℤ
lemma mir : Chart mirror (-1) := by
  refine ⟨.inr rfl,?_⟩
  intro x y
  change D (x.2,x.1) (y.2,y.1) = _
  simp [D,cross]
def base (h : D a b=1) : VL where
  toFun x := x.1 • a + x.2 • b
  invFun x := (D x b,D a x)
  left_inv x := by
    simp only [dl,dr,dm,dM,ds,h,mul_one,mul_zero,add_zero,zero_add]
  right_inv x := basis h x
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,add_smul];abel
  map_smul' k x := by
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply]
    ext <;> simp <;> ring
lemma base_chart (h : D a b=1) : Chart (base h) 1 := by
  refine ⟨.inl rfl,?_⟩
  intro x y
  change D (x.1 • a + x.2 • b) (y.1 • a + y.2 • b) = _
  rw [dl,dm,dm,dr,dr,dM,dM,dM,dM,rev b a,ds,ds,h]
  unfold D cross;ring

lemma Best.leaf_r (s : Best E) (n : 7 ≤ E.card) (nf : ¬spare E)
    (g : Hole E u w v) (k : 2 < D u v) (p : Gap E v b) : D v b = 1 ∧ D w b = 1 ∧ w+b=v := by
  have one : D v b = 1 := by
    have l := p.pos
    by_contra e
    obtain ⟨z,r⟩ := s.hole p (by omega)
    exact s.noshare n nf g r
  have a := (s.wide n).positive (g.last s) (p.stays s one)
  have t : D w b = 1 := by
    by_contra e
    exact s.force_next g p (by omega) (by omega) (.inl k)
  exact ⟨one,t,by simpa only [t,one_smul] using three g.right one⟩
lemma Best.leaf_l (s : Best E) (n : 7 ≤ E.card) (nf : ¬spare E)
    (g : Hole E u w v) (k : 2 < D u v) (p : Gap E a u) : D a u = 1 ∧ D a w = 1 ∧ a+w=u := by
  have t : ¬spare (E.image mirror) := by
    intro q
    have f := mir.inv.spare (mir.best s) q
    rw [image_image] at f
    apply nf
    simpa only [Function.comp_def,LinearEquiv.symm_apply_apply,image_id'] using f
  have v := (mir.best s).leaf_r (by rw [map_card];exact n) t (mir.revHole g)
    (by rw [mir.turn];exact k) (mir.revGap p)
  rw [mir.turn,mir.turn,← map_add] at v
  exact ⟨v.1,v.2.1, (add_comm _ _).trans (mirror.injective v.2.2)⟩

end Grid

namespace Grid
open OMA.S_oeis_a357888 Finset
variable {a b c x y u v w z : V}
variable {E F X Y Z : Finset V}
variable {R : Finset V}

noncomputable def heavy (E : Finset V) : Finset V := by
  classical
  exact E.filter (fun a => ∃ b, Gap E a b ∧ 2 < D a b)
lemma heavy_mem : a ∈ heavy E ↔ ∃ b, Gap E a b ∧ 2 < D a b := by
  classical
  rw [heavy,mem_filter,and_iff_right_of_imp]
  rintro ⟨b,g,_⟩
  exact g.left
structure Clean (E : Finset V) : Prop where
  best : Best E
  big : 8 ≤ E.card
  nf : ¬spare E
  few : ∀ X : Finset V, Best X → X.card=E.card → (heavy E).card ≤ (heavy X).card
lemma choose_clean {n : ℕ} (hn : 8≤n) : ∃ E : Finset V, Best E ∧ E.card=n ∧ (spare E ∨ Clean E) := by
  classical
  let p (k : ℕ) := ∃ E : Finset V, Best E ∧ E.card=n ∧ (heavy E).card=k
  obtain ⟨A,q,r⟩ := best_exists (show 3≤n by omega)
  have g : ∃ k, p k := ⟨_,A,q,r,rfl⟩
  obtain ⟨B,u,t,v⟩ := Nat.find_spec g
  refine ⟨B,u,t,or_iff_not_imp_left.mpr fun h => ⟨u,by omega,h,?_⟩⟩
  intro X s e
  rw [v]
  exact Nat.find_min' g (show p (heavy X).card from ⟨X,s,e.trans t,rfl⟩)
lemma Clean.keep (s : Clean E) (h : Best F) (n : F.card=E.card)
    (e : (heavy F).card ≤ (heavy E).card) : Clean F := by
  refine ⟨h,by rw [n];exact s.big,?_,fun X g u => e.trans (s.few X g (u.trans n))⟩
  rintro ⟨G,p,l,q⟩
  rw [s.best.equal h n] at q
  exact s.nf ⟨G,p,l.trans (by rw [n]),q⟩
lemma Clean.wide (s : Clean E) : Wide E (fill E) := s.best.wide (by have := s.big;omega)

lemma beyond (s : Best E) (n : 7≤E.card) (p : Gap E a b) (one : D a b = 1)
    (q : Gap E b c) : 0 < D a c := by
  have z := s.wide n
  by_cases k : D b c=1
  · exact z.positive (p.stays s one) (q.stays s k)
  obtain ⟨y,h⟩ := s.hole q (by have := q.pos;omega)
  have u := z.positive (p.stays s one) (h.first s)
  have m := congrArg (fun v => D a v) h.eq
  simp only [dM,dr,one] at m
  have t := mul_le_mul_of_nonneg_left (show 1 ≤ D a y by omega) q.pos.le
  have := h.large;omega

lemma Clean.right (s : Clean E) (g : Hole E u w v) (k : 2 < D u v) (p : Gap E v b) :
    D v b = 1 ∧ D w b = 1 ∧ w+b=v :=
  s.best.leaf_r s.wide.size s.nf g k p
lemma Clean.left (s : Clean E) (g : Hole E u w v) (k : 2 < D u v) (p : Gap E a u) :
    D a u = 1 ∧ D a w = 1 ∧ a+w=u :=
  s.best.leaf_l s.wide.size s.nf g k p

lemma Clean.span (s : Clean E) (g : Hole E u w v) (k : 2 < D u v)
    (p : Gap E v b) (q : Gap E b z) : 0 < D w z := by
  obtain ⟨l,m,t⟩ := s.right g k p
  have f := p.stays s.best l
  by_cases e : D b z=1
  · have h := s.wide.isolated (g.last s.best) f (q.stays s.best e) m
    rw [← t,dl,e] at h;omega
  obtain ⟨y,h⟩ := s.best.hole q (by have := q.pos;omega)
  have v1 := s.wide.isolated (g.last s.best) f (h.first s.best) m
  rw [←t,dl,h.left] at v1
  have r := congrArg (fun x => D w x) h.eq
  simp only [dr,dM,m] at r
  have y1 := mul_le_mul_of_nonneg_left (show 1 ≤ D w y by omega) q.pos.le
  have := h.large;omega

def slid (E : Finset V) (v w b z : V) := trade E {v,b,z} {w,b,b+z}

lemma Clean.slide (s : Clean E) (g : Hole E u w v) (k : 2 < D u v)
    (p : Gap E v b) (q : Gap E b z) :
    D b z = 1 ∧ Best (slid E v w b z) ∧ (slid E v w b z).card=E.card ∧
      Block (slid E v w b z) w z {w,b,b+z} := by
  obtain ⟨one,wb,t⟩ := s.right g k p
  have d := s.span g k p q
  have c := q.pos
  have vz : D v z = D w z + D b z := by rw [←t,dl]
  have vz' : 0 < D v z := by omega
  have wb' : 0 < D w b := by omega
  have wv : 0 < D w v := g.arc.2
  have vb := p.pos
  have block : Block E w z {v,b,z} := by
    refine ⟨d,by simp [insert_subset_iff,singleton_subset_iff,p.left,p.right,q.right],?_,?_⟩
    · have a : cone w v z := ⟨wv.le,vz'.le⟩
      have b1 : cone w b z := ⟨wb'.le,c.le⟩
      simp [a,b1,cone.last d]
    intro y hy h
    by_contra e
    simp only [mem_insert,mem_singleton,not_or] at e
    have f := fill_sub E hy
    have x0 : w ≠ y := fun j => g.missing (j.symm ▸ hy)
    have e0 := (s.best.rigid y hy).nz
    have e1 := h.1.lt_of_ne (fun j => h.start d e0 j.symm
      (s.best.filled.diff (g.mem s.best) f x0))
    have e2 := h.2.lt_of_ne (fun j => h.stop d e0 j.symm (s.best.rigid.diff q.right hy (Ne.symm e.2.2)))
    have e3 := p.before s.best.rigid hy e.1 (q.before s.best.rigid hy e.2.1 e2)
    exact (g.last s.best).clear y f ⟨e1,e3⟩
  have bq : 0 < D b (b+z) := by rw [dr,ds,zero_add];exact c
  have wq : 0 < D w (b+z) := by rw [dr];omega
  have ok := trioOK wb' bq wq
  have iY : ∀ a ∈ ({w,b,b+z} : Finset V), cone w a z := by
    have h : cone w b z := ⟨wb'.le,c.le⟩
    simp [cone.first d,h,h.add (cone.last d)]
  have m : ∑ x ∈ ({v,b,z} : Finset V), x = ∑ x ∈ ({w,b,b+z} : Finset V), x := by
    simp [neq wb',neq bq,neq wq,neq vb,neq c,neq vz']
    rw [←t];abel
  have res := block.compare s.best iY ok.1 ok.2 m
    (by simp [neq wb',neq bq,neq wq,neq vb,neq c,neq vz'])
  rw [lc3 vb c vz',lc3 wb' bq wq,dr,dr,ds] at res
  exact ⟨by omega,res.2 (by omega)⟩

end Grid

namespace Grid
open OMA.S_oeis_a357888 Finset
variable {a b c x y u v w z : V}
variable {E F X Y Z : Finset V}
variable {R : Finset V}

structure Shift (E : Finset V) (u w v b z : V) : Prop where
  s : Clean E
  g : Hole E u w v
  k : 2 < D u v
  p : Gap E v b
  q : Gap E b z
  one : D b z = 1
  opt : Best (slid E v w b z)
  card : (slid E v w b z).card = E.card
  blk : Block (slid E v w b z) w z {w,b,b+z}
lemma Clean.move (s : Clean E) (g : Hole E u w v) (k : 2 < D u v)
    (p : Gap E v b) (q : Gap E b z) : Shift E u w v b z := by
  obtain ⟨a,r,t,l⟩ := s.slide g k p q
  exact ⟨s,g,k,p,q,a,r,t,l⟩

namespace Shift
variable (r : Shift E u w v b z)
include r
lemma wb : D w b = 1 := (r.s.right r.g r.k r.p).2.1
lemma front : w+b=v := (r.s.right r.g r.k r.p).2.2
lemma wz : 0 < D w z := r.blk.pos
lemma vz : 0 < D v z := by rw [←r.front,dl];exact add_pos r.wz r.q.pos
lemma uz : 0 < D u z := by
  have e := congrArg (fun x => D x z) r.g.eq
  simp only [dm,dl] at e
  rw [show D v z = D w z + 1 by rw [←r.front,dl,r.one]] at e
  have h := mul_le_mul_of_nonneg_right (show 3≤D u v by have := r.k;omega) r.wz.le
  have := r.wz;omega
lemma outU : u ∉ ({v,b,z}:Finset V) := by
  have vb := r.p.pos
  have t := r.k
  rw [←r.front,dr,r.g.left] at t
  simp [neq r.g.gap.pos,neq r.uz,neq (show 0 < D u b by omega)]
omit r in
lemma inF (ha : a ∈ E) (p : a ∉ ({v,b,z}:Finset V)) : a ∈ slid E v w b z :=
  mem_union_right _ (mem_sdiff.mpr ⟨ha,p⟩)
lemma inserted : w ∈ slid E v w b z ∧ b ∈ slid E v w b z ∧ b+z ∈ slid E v w b z :=
  ⟨r.blk.sub (by simp),r.blk.sub (by simp),r.blk.sub (by simp)⟩
lemma stay (d : Gap E a c) (p : a ∉ ({v,b,z}:Finset V)) (q : c ∉ ({v,b,z}:Finset V)) :
    Gap (slid E v w b z) a c := by
  refine ⟨inF d.left p,inF d.right q,d.pos,?_⟩
  intro y hy arc
  rcases mem_union.mp hy with t|t
  · simp only [mem_insert,mem_singleton] at t
    rcases t with rfl|rfl|e
    · have m := d.owns r.s.best.1 r.g.gap arc r.g.arc
      exact q (by simp [m.2])
    · exact d.clear _ r.p.right arc
    · subst y
      have m := d.owns r.s.best.1 r.q arc
        ⟨by rw [dr,ds,zero_add];exact r.q.pos,by rw [dl,ds,add_zero];exact r.q.pos⟩
      exact p (by simp [m.1])
  · exact d.clear _ (mem_sdiff.mp t).1 arc

lemma leftGap : Gap (slid E v w b z) u w := by
  refine ⟨inF r.g.gap.left r.outU,r.inserted.1,r.g.arc.1,?_⟩
  intro y hy h
  have hx := (arc_sub r.g.gap.pos r.g.arc).1 h
  rcases mem_union.mp hy with t|t
  · simp only [mem_insert,mem_singleton] at t
    rcases t with e|e|e
    · have := h.2;rw [e,ds] at this;omega
    · exact r.g.gap.clear _ (e.symm ▸ r.p.right) hx
    · have g := h.2
      rw [e,rev,dr,r.wb] at g;have := r.wz;omega
  · exact r.g.gap.clear _ (mem_sdiff.mp t).1 hx
lemma midGap : Gap (slid E v w b z) w b := by
  have t : 0 < D w b := by rw [r.wb];decide
  refine ⟨r.inserted.1,r.inserted.2.1,t,?_⟩
  intro y hy h
  have k := r.blk.outside y hy ((arc_sub r.wz (show arc w b z from ⟨t,r.q.pos⟩)).1 h).le
  simp only [mem_insert,mem_singleton] at k
  obtain ⟨l,u⟩ := h
  rcases k with e|e|e
  · rw [e,ds] at l;omega
  · rw [e,ds] at u;omega
  · rw [e,dl,ds,rev z b,r.one] at u;omega
lemma midGap2 : Gap (slid E v w b z) b (b+z) := by
  have t : 0 < D b (b+z) := by rw [dr,ds,r.one];decide
  refine ⟨r.inserted.2.1,r.inserted.2.2,t,?_⟩
  intro y hy h
  rcases mem_union.mp hy with q|q
  · simp only [mem_insert,mem_singleton] at q
    obtain ⟨l,u⟩ := h
    rcases q with e|e|e
    · rw [e,rev,r.wb] at l;omega
    · rw [e,ds] at l;omega
    · rw [e,ds] at u;omega
  · exact r.q.clear _ (mem_sdiff.mp q).1
      ((arc_sub r.q.pos (show arc b (b+z) z from ⟨t,by rw [dl,ds,r.one];decide⟩)).1 h)
end Shift

end Grid

namespace Grid
open OMA.S_oeis_a357888 Finset
variable {a b c x y u v w z : V}
variable {E F X Y Z : Finset V}
variable {R : Finset V}

lemma Gap.not_heavy (g : Gap E a b) (s : Wheel E) (d : D a b ≤ 2) : a ∉ heavy E := by
  intro h
  obtain ⟨x,t,k⟩ := heavy_mem.mp h
  rw [g.unique t s] at d
  omega

namespace Shift
variable (r : Shift E u w v b z)
include r
lemma subhigh (aH : a ∈ heavy (slid E v w b z)) (n : a ≠ b+z) : a ∈ (heavy E).erase u := by
  let F := slid E v w b z
  have f := r.opt.1
  have ne : a ≠ u := by
    intro e;subst a;exact r.leftGap.not_heavy f (by rw [r.g.left];decide) aH
  obtain ⟨y,p,k⟩ := heavy_mem.mp aH
  have out : a ∈ E \ ({v,b,z} : Finset V) := by
    rcases mem_union.mp p.left with t|t
    · simp only [mem_insert,mem_singleton] at t
      rcases t with e|e|e
      · subst a;exact (r.midGap.not_heavy f (by rw [r.wb];decide) aH).elim
      · subst a;exact (r.midGap2.not_heavy f (by rw [dr,ds,r.one];decide) aH).elim
      · exact (n e).elim
    · exact t
  obtain ⟨ha,ta⟩ := mem_sdiff.mp out
  obtain ⟨t,h⟩ := r.s.best.1.next ha
  have tt : t ∉ ({v,b,z} : Finset V) := by
    simp only [mem_insert,mem_singleton,not_or]
    refine ⟨?_,?_,?_⟩
    · intro e;subst t;exact ne (h.symm_unique r.g.gap r.s.best.1)
    · intro e;subst t;exact ta (by simp [h.symm_unique r.p r.s.best.1])
    · intro e;subst t;exact ta (by simp [h.symm_unique r.q r.s.best.1])
  have v := p.unique (r.stay h ta tt) f
  rw [v] at k
  exact mem_erase.mpr ⟨ne,heavy_mem.mpr ⟨t,h,k⟩⟩

lemma continues : Clean (slid E v w b z) ∧ b+z ∈ heavy (slid E v w b z) := by
  let F := slid E v w b z
  let G := (heavy E).erase u
  have m : u ∈ heavy E := heavy_mem.mpr ⟨v,r.g.gap,r.k⟩
  have e : G.card < (heavy E).card := card_erase_lt_of_mem m
  have sub : heavy F ⊆ insert (b+z) G := by
    intro a ha
    exact mem_insert.mpr (or_iff_not_imp_left.mpr (fun n => r.subhigh ha n))
  have p := card_le_card sub
  have t := card_insert_le (b+z) G
  have q : (heavy E).card ≤ (heavy F).card := r.s.few _ r.opt r.card
  refine ⟨r.s.keep r.opt r.card (by change (heavy F).card ≤ _;omega),?_⟩
  by_contra h
  have g : heavy F ⊆ G := fun a ha => r.subhigh ha (fun u => h (u ▸ ha))
  have := card_le_card g
  omega

lemma outX (p : Gap E z x) : x ∉ ({v,b,z} : Finset V) := by
  have h := p.pos
  have vp := r.vz
  have bp := r.q.pos
  simp only [mem_insert,mem_singleton,not_or]
  refine ⟨?_,?_,(neq p.pos).symm⟩
  · intro e;rw [e,rev z v] at h;omega
  · intro e;rw [e,rev z b] at h;omega

lemma rightGap (p : Gap E z x) : Gap (slid E v w b z) (b+z) x := by
  have t := beyond r.s.best r.s.wide.size r.q r.one p
  refine ⟨r.inserted.2.2,inF p.right (r.outX p),by rw [dl];exact add_pos t p.pos,?_⟩
  intro y hy h
  have c := h.1
  rcases mem_union.mp hy with m|m
  · simp only [mem_insert,mem_singleton] at m
    rcases m with e|e|e
    · rw [e,rev,dr,r.wb] at c;have := r.wz;omega
    · rw [e,dl,ds,rev z b,r.one] at c;omega
    · rw [e,ds] at c;omega
  · obtain ⟨f,l⟩ := mem_sdiff.mp m
    have ne : y ≠ z := fun e => l (by simp [e])
    have yb := p.before r.s.best.rigid f ne h.2
    rw [dl,rev z y] at c
    exact r.q.clear y f ⟨by omega,yb⟩

lemma nextHole (p : Gap E z x) :
    D z x = 1 ∧ Hole (slid E v w b z) (b+z) z x ∧ 2 < D (b+z) x := by
  have g := r.rightGap p
  obtain ⟨y,q,t⟩ := heavy_mem.mp r.continues.2
  rw [← g.unique q r.opt.1] at t
  obtain ⟨w',h⟩ := r.opt.hole g (by omega)
  have eq := congrArg (fun y => D y z) h.eq
  change D (D (b+z) x • w') z = D (b+z+x) z at eq
  rw [dm,dl (b+z) x z,dl b z z,ds,r.one] at eq
  rw [rev x z] at eq
  have k := beyond r.s.best r.s.wide.size r.q r.one p
  have e : D z x=1 := by
    have d := p.pos
    by_contra e
    have l : D w' z < 0 := neg_of_mul_neg_right (by omega : D (b+z) x*D w' z < 0) g.pos.le
    have mult := mul_le_mul_of_nonneg_left (show D w' z ≤ -1 by omega) g.pos.le
    have f := dl b z x
    omega
  exact ⟨e,⟨g,by omega,by rw [dl,r.one,ds,add_zero],e⟩,t⟩
end Shift

end Grid

namespace Grid
open OMA.S_oeis_a357888 Finset
variable {a b c x y u v w z : V}
variable {E F X Y Z : Finset V}
variable {R : Finset V}

variable {L M : List V}

lemma no_repeat (h : L.toFinset.card=L.length) : L.Nodup := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have u := List.toFinset_card_le (l:=L)
    rw [List.toFinset_cons,List.length_cons] at h
    by_cases t : x ∈ L.toFinset
    · rw [insert_eq_of_mem t] at h;omega
    rw [card_insert_of_notMem t] at h
    exact List.nodup_cons.mpr ⟨by simpa using t,ih (by omega)⟩
lemma sum_list {A : Type} [AddCommMonoid A] (g : V → A) (t : L.Nodup) :
    ∑ i ∈ L.toFinset, g i = (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.nodup_cons] at t
    simp [t.1,ih t.2]
lemma map_chain {R P : V → V → Prop} (p : L.IsChain R)
    (h : ∀ x ∈ L, ∀ y ∈ L, R x y → P x y) : L.IsChain P := by
  rw [List.isChain_iff_getElem] at p ⊢
  intro i hi
  exact h _ (List.getElem_mem _) _ (List.getElem_mem _) (p _ hi)

lemma Wheel.tour (s : Wheel E) (t : a ∈ E) :
    ∃ L : List V, (a::L).toFinset=E ∧ (a::L).Nodup ∧
      ((a::L)++[a]).IsChain (Gap E) := by
  obtain ⟨p,hp,he,_⟩ := s.realize
  obtain ⟨j,hj,start⟩ := mem_image.mp (show a ∈ edges E.card p by rwa [he])
  let q := fun i => p (i+j)
  have hq : IsConvexGon E.card q := (Grid.Ear.rotate_min hp j).1
  have g (i : ℕ) : edge q i = edge p (i+j) := by simp only [q,edge,Nat.add_right_comm i 1 j]
  have z : edge q 0 = a := by rw [g,zero_add,start]
  have e : edges E.card q=E := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨k,_,rfl⟩ := mem_image.mp hx
      rw [g]
      have h := edge_mem hp (k+j)
      rw [he] at h;exact h
    · rw [edge_card hq]
  let l := (List.range E.card).map (edge q)
  have set : l.toFinset=E := by
    ext x
    change x ∈ ((List.range E.card).map (edge q)).toFinset ↔ _
    conv_rhs => rw [←e]
    simp [edges]
  have m : l.toFinset.card=l.length := by rw [set];simp [l]
  have h : (l++[a]).IsChain (Gap E) := by
    have eq : l++[a] = (List.range (E.card+1)).map (edge q) := by
      have y : edge q E.card=a := by
        have t := edge_period hq 0
        rw [zero_add,z] at t;exact t
      simp [l,List.range_succ,y]
    rw [eq,List.isChain_iff_getElem]
    intro i hi
    simp only [List.length_map,List.length_range] at hi
    simp only [List.getElem_map,List.getElem_range]
    have p := edge_gap hq (show i<E.card by omega)
    rw [e] at p;exact p
  have nz : 0<E.card := by have := s.size;omega
  have head : l[0]?=some a := by simp [l,nz,z]
  obtain ⟨L,c⟩ : ∃ t, l=a::t := by
    cases de : l with
    | nil => simp [de] at head
    | cons b M =>
      have g : b=a := by simpa [de] using head
      exact ⟨M,by rw [g]⟩
  exact ⟨L,by rw [←c,set],by rw [←c];exact no_repeat m,by rw [←c];exact h⟩

structure Run (E : Finset V) (a w b : V) (L : List V) : Prop where
  clean : Clean E
  gap : Hole E (a+w) w (w+b)
  high : 2 < D (a+w) (w+b)
  l : Gap E a (a+w)
  r : Gap E (w+b) b
  around : ((b::L)++[a]).IsChain (Gap E)
  covers : (a::(a+w)::(w+b)::b::L).toFinset=E
  nd : (a::(a+w)::(w+b)::b::L).Nodup
lemma Run.size (h : Run E a w b L) : E.card=L.length+4 := by
  rw [← h.covers,List.toFinset_card_of_nodup h.nd];simp
lemma Run.long (h : Run E a w b L) : 4 ≤ L.length := by
  have := h.size;have := h.clean.big;omega

lemma Clean.run (s : Clean E) (g : Hole E u w v) (k : 2 < D u v) :
    ∃ a b L, Run E a w b L := by
  obtain ⟨a,p⟩ := s.best.1.prev g.gap.left
  obtain ⟨b,q⟩ := s.best.1.next g.gap.right
  have h1 := (s.left g k p).2.2
  have h2 := (s.right g k q).2.2
  subst u;subst v
  obtain ⟨L,e,d,h⟩ := s.best.1.tour p.left
  have l : 7≤L.length := by
    have t := s.big
    rw [←e,List.toFinset_card_of_nodup d,List.length_cons] at t;omega
  match L with
  | [] | [_] | [_,_] => simp at l
  | u::v::x::t =>
    simp only [List.cons_append,List.isChain_cons_cons] at h
    obtain ⟨i,j,f,o⟩ := h
    have hu := i.unique p s.best.1
    subst u
    have hv := j.unique g.gap s.best.1
    subst v
    have hx := f.unique q s.best.1
    subst x
    exact ⟨a,b,t,s,g,k,p,q,o,e,d⟩

end Grid

namespace Grid
open OMA.S_oeis_a357888 Finset
variable {a b c x y u v w z : V}
variable {E F X Y Z : Finset V}
variable {R : Finset V}
variable {L M : List V}

lemma Run.step (h : Run E a w b (z::x::c::L)) :
    x=z+c ∧ ∃ F, Run F b z c (L++[a,a+w,w]) ∧ F.card=E.card := by
  have chain := h.around
  simp only [List.cons_append,List.isChain_cons_cons] at chain
  obtain ⟨p,q,r,t⟩ := chain
  have k := h.clean.move h.gap h.high h.r p
  obtain ⟨one,g',d'⟩ := k.nextHole q
  let U := ({w+b,b,z}:Finset V)
  have dis (y : V) (hy : y ∈ (x::c::L)++[a,a+w]) : y ∉ U := by
    intro e
    have hm : y ∈ [w+b,b,z] := by simpa [U] using e
    have v0 := List.nodup_append.mp
      (show ([a,a+w] ++ [w+b,b,z] ++ (x::c::L)).Nodup from h.nd)
    rcases List.mem_append.mp hy with f|f
    · exact v0.2.2 _ (List.mem_append.mpr (.inr hm)) _ f rfl
    · exact (List.nodup_append.mp v0.1).2.2 _ f _ hm rfl
  have r' := k.stay r (dis x (by simp)) (dis c (by simp))
  have S := k.continues.1
  have H := (S.right g' d' r').2.2
  refine ⟨H.symm,?_⟩
  subst x
  let F := slid E (w+b) w b z
  let B := (b::(b+z)::(z+c)::c::(L++[a,a+w,w]))
  have card : F.card=B.length := by
    rw [show F.card=E.card from k.card,h.size]
    simp [B]
  have set : B.toFinset=F := by
    symm;apply eq_of_subset_of_card_le _ (by rw [card];exact List.toFinset_card_le B)
    intro y hy
    change y ∈ ({w,b,b+z}:Finset V) ∪ (E \ {w+b,b,z}) at hy
    rw [← h.covers] at hy
    simp only [mem_union,mem_insert,mem_singleton,mem_sdiff,List.mem_toFinset,
      List.mem_cons,not_or] at hy
    simp only [B,List.mem_toFinset,List.mem_cons,List.mem_append,List.not_mem_nil,or_false]
    clear * - hy
    tauto
  refine ⟨F,⟨S,g',d',k.midGap2,r',?_,set,no_repeat (by rw [set,card])⟩,k.card⟩
  have m : ((c::L)++[a]).IsChain (Gap F) := by
    refine map_chain t ?_
    intro y hy v hv d
    exact k.stay d (dis _ (by simp at hy ⊢;tauto)) (dis _ (by simp at hv ⊢;tauto))
  have u := k.stay h.l (dis _ (by simp)) (dis _ (by simp))
  have j : ([a]++[a+w,w,b]).IsChain (Gap F) := by
    simp only [List.cons_append,List.nil_append,List.isChain_cons_cons]
    exact ⟨u,k.leftGap,k.midGap,by simp⟩
  have out := m.append_overlap j (by simp)
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using out

lemma Run.det (h : Run E a w b L) :
    D a w=1 ∧ D w b=1 ∧ 0 < D a b := by
  have p := h.gap.left;have q := h.gap.right
  rw [dl,ds,add_zero] at p
  rw [dr,ds,zero_add] at q
  have k := h.high
  rw [dl,dr,dr,ds,p,q] at k
  exact ⟨p,q,by omega⟩
lemma Run.next3 (h : Run E a w b L) : ∃ z c M,
    L=z::(z+c)::c::M ∧ ∃ F, Run F b z c (M++[a,a+w,w]) ∧ F.card=E.card := by
  have size := h.long
  match L with
  | [] | [_] | [_,_] => simp at size
  | z::x::c::M =>
    obtain ⟨e,f⟩ := h.step
    exact ⟨z,c,M,by rw [e],f⟩

end Grid

namespace Grid
open OMA.S_oeis_a357888 Finset
variable {a b c x y u v w z : V}
variable {E F X Y Z : Finset V}
variable {R : Finset V}
variable {L M : List V}

abbrev Pairs := List (V × V)
def star (p : V × V) := [p.1,p.1+p.2,p.2]
def pairPts (p : V × V) := [p.1,p.2]
lemma Run.bad_one (h : Run E a w b (z::x::(x+y)::y::L)) (d : D x y=1) : False := by
  have e := h.step.1
  have n : z = -y := by
    calc
      z = z+(x+y)-x-y := by abel
      _ = -y := by rw [← e];abel
  subst z
  have c := h.around
  simp only [List.cons_append,List.isChain_cons_cons] at c
  obtain ⟨_,p,q,r,_⟩ := c
  have m : D (-y) x = 1 := by rw [dn,rev y x,neg_neg,d]
  have v : D x (x+y)=1 := by rw [dr,ds,d];decide
  have t : D (x+y) y=1 := by rw [dl,ds,d];decide
  have f : D (-y) (x+y) = 1 := by rw [dr,m,dn,ds];decide
  have g := h.clean.wide.isolated (p.stays h.clean.best m) (q.stays h.clean.best v)
      (r.stays h.clean.best t) f
  omega
lemma Run.bad_two (h : Run E a w b (u::v::x::(x+y)::y::L))
    (d : 0 < D x (L.headD a)) : False := by
  obtain ⟨_,F,t,_⟩ := h.step
  have e : y=x+y+L.headD a := by
    cases L with
    | nil => exact t.step.1
    | cons z L => exact t.step.1
  have p := congrArg (fun t => D x t) e
  simp only [dr,ds] at p;omega

lemma Run.strip {E : Finset V} {a w b : V} {L M : List V} (d : D x y=1) (p : 0 < D x (M.headD a))
    (h : Run E a w b (L ++ (x::(x+y)::y::M))) : ∃ P : Pairs, L=P.flatMap star := by
  match L with
  | [] => exact ⟨[],rfl⟩
  | [z] => exact (Run.bad_one h d).elim
  | [u,v] => exact (Run.bad_two h p).elim
  | u::v::c::L =>
    obtain ⟨eq,F,g,_⟩ := Run.step (L:=L++(x::(x+y)::y::M)) h
    have t : Run F b u c (L++(x::(x+y)::y::(M++[a,a+w,w]))) := by
      simpa only [List.append_assoc,List.cons_append] using g
    have th : 0 < D x ((M++[a,a+w,w]).headD b) := by
      cases M <;> exact p
    obtain ⟨P,r⟩ := Run.strip (L:=L) d th t
    refine ⟨(u,c)::P,?_⟩
    rw [eq,r];rfl
termination_by L.length

lemma Run.groups (h : Run E a w b L) : ∃ P : Pairs, L=P.flatMap star := by
  obtain ⟨z,c,M,e,F,hf,_⟩ := h.next3
  obtain ⟨P,r⟩ := Run.strip (L:=M) (M:=[]) h.det.1 h.det.2.2 hf
  exact ⟨(z,c)::P,by rw [e,r];rfl⟩

variable {P : Pairs}
abbrev Mode (E : Finset V) (a w b : V) (P : Pairs) := Run E a w b (P.flatMap star)
def spine (a w b : V) (P : Pairs) := a :: w :: b :: (P.flatMap pairPts)
lemma star_len (P : Pairs) : (P.flatMap star).length=P.length*3 := by
  induction P with
  | nil => rfl
  | cons a P ih => simp [star] at *;omega
lemma spine_len (a w b : V) (P : Pairs) : (spine a w b P).length=P.length*2+3 := by
  have t : (P.flatMap pairPts).length=P.length*2 := by
    induction P with
    | nil => rfl
    | cons a P ih => simp [pairPts] at *;omega
  simp [spine,t]
lemma Mode.next (h : Mode E a w b ((x,y)::P)) : ∃ F, Mode F b x y (P++[(a,w)]) ∧ F.card=E.card := by
  obtain ⟨_,F,t,e⟩ := Run.step (L:=P.flatMap star) h
  refine ⟨F,?_,e⟩
  unfold Mode;rw [List.flatMap_append]
  exact t

end Grid

namespace Grid
open OMA.S_oeis_a357888 Finset
variable {a b c x y u v w z : V}
variable {E F X Y Z : Finset V}
variable {R : Finset V}
variable {L M : List V}
variable {P Q : Pairs}

def core (a w b : V) (P : Pairs) := (spine a w b P).toFinset
lemma unzip_sub (P : Pairs) : (P.flatMap pairPts).Sublist (P.flatMap star) := by
  induction P with
  | nil => exact List.Sublist.refl _
  | cons p P ih => exact ((ih.cons_cons p.2).cons (p.1+p.2)).cons_cons p.1
lemma unzip_sum (P : Pairs) :
    (P.flatMap star).sum = (P.flatMap pairPts).sum + (P.flatMap pairPts).sum := by
  induction P with
  | nil => simp
  | cons p P ih =>
    simp only [List.flatMap_cons,star,pairPts,List.cons_append,List.nil_append,List.sum_cons,ih]
    abel
namespace Mode
variable (h : Mode E a w b P)
include h
lemma actual (t : z ∈ core a w b P) (g : z ≠ w) : z ∈ E := by
  have e := h.covers
  have u : z ∈ (a :: (a+w) :: (w+b) :: b :: P.flatMap star) := by
    simp only [core,spine,List.mem_toFinset,List.mem_cons] at t
    simp only [List.mem_cons]
    rcases t with r|r|r|r
    · exact .inl r
    · exact (g r).elim
    · exact .inr (.inr (.inr (.inl r)))
    · exact .inr (.inr (.inr (.inr ((unzip_sub P).subset r))))
  rw [←e];exact List.mem_toFinset.mpr u
lemma contained : core a w b P ⊆ fill E := by
  intro x hx
  by_cases p : x=w
  · subst x;exact h.gap.mem h.clean.best
  · exact fill_sub _ (actual h hx p)

lemma unique : (spine a w b P).Nodup := by
  have q := (show (a::b::P.flatMap pairPts).Sublist (a::(a+w)::(w+b)::b::P.flatMap star)
    from ((((unzip_sub P).cons_cons b).cons (w+b)).cons (a+w)).cons_cons a).nodup h.nd
  have m : w ∉ a::b::P.flatMap pairPts := by
    intro f
    have v := (show (a::b::P.flatMap pairPts).Sublist (a::(a+w)::(w+b)::b::P.flatMap star)
      from ((((unzip_sub P).cons_cons b).cons (w+b)).cons (a+w)).cons_cons a).subset f
    exact h.gap.missing (by rw [←h.covers];exact List.mem_toFinset.mpr v)
  simp only [spine,List.nodup_cons,List.mem_cons,not_or] at q m ⊢
  exact ⟨⟨Ne.symm m.1,q.1⟩,m.2,q.2⟩

lemma size : (core a w b P).card=P.length*2+3 := by
  rw [core,List.toFinset_card_of_nodup (unique h),spine_len]
lemma count : E.card=P.length*3+4 := by rw [Run.size h,star_len]
lemma length : 2≤P.length := by
  have n := h.long;rw [star_len] at n;omega
lemma balanced : ∑ x ∈ core a w b P, x = 0 := by
  have e := h.clean.best.1.bal
  rw [← h.covers,sum_list _ h.nd] at e
  change ((a::(a+w)::(w+b)::b::P.flatMap star).map id).sum = 0 at e
  simp only [List.map_id,List.sum_cons,unzip_sum] at e
  rw [core,sum_list _ (unique h)]
  change ((spine a w b P).map id).sum = 0
  simp only [spine,List.map_id,List.sum_cons]
  apply (show ∀ v : V, v+v=0 → v=0 by
    intro v p
    have r := congrArg Prod.fst p;have t := congrArg Prod.snd p
    simp only [Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero] at r t
    exact Prod.ext (by change v.1=0;omega) (by change v.2=0;omega))
  convert e using 1
  abel

lemma absent : a+w ∉ core a w b P ∧ w+b ∉ core a w b P := by
  have d := h.nd
  simp only [List.nodup_cons,List.mem_cons,not_or] at d
  have l := neq h.gap.arc.1
  have r := neq h.gap.arc.2
  have z := (unzip_sub P).subset
  simp only [core,spine,List.mem_toFinset,List.mem_cons,not_or]
  exact ⟨⟨Ne.symm d.1.1,l,d.2.1.2.1,fun v => d.2.1.2.2 (z v)⟩,
    ⟨Ne.symm d.1.2.1,Ne.symm r,d.2.2.1.1,fun v => d.2.2.1.2 (z v)⟩⟩
lemma gaps : Gap (core a w b P) a w ∧ Gap (core a w b P) w b := by
  have av : a ∈ core a w b P := by simp [core,spine]
  have wv : w ∈ core a w b P := by simp [core,spine]
  have bv : b ∈ core a w b P := by simp [core,spine]
  have p := h.det.1;have q := h.det.2.1
  have l := h.l.stays h.clean.best (by rw [dr,ds,p];decide)
  have r := h.r.stays h.clean.best (by rw [dl,ds,q];decide)
  refine ⟨⟨av,wv,by omega,?_⟩,⟨wv,bv,by omega,?_⟩⟩
  · intro z hz e
    have v := fan_between h.clean.best.filled l (h.gap.first h.clean.best)
      (contained h hz) e
    exact (absent h).1 (v ▸ hz)
  · intro z hz e
    have v := fan_between h.clean.best.filled (h.gap.last h.clean.best) r
      (contained h hz) e
    exact (absent h).2 (v ▸ hz)
end Mode

lemma spin2 (a w b x y : V) (P : Pairs) :
    (spine a w b ((x,y)::P)).rotate 2 = spine b x y (P++[(a,w)]) := by
  rw [show spine a w b ((x,y)::P) = [a,w] ++ (b::x::y::P.flatMap pairPts) by rfl]
  rw [show (2:ℕ)=[a,w].length by rfl,List.rotate_append_length_eq]
  simp [spine,pairPts]
lemma shift_core (a w b x y : V) (P : Pairs) :
    core b x y (P++[(a,w)]) = core a w b ((x,y)::P) := by
  unfold core
  rw [← spin2]
  ext;simp

lemma Mode.spin (h : Mode E a w b P) (i : ℕ) :
    ∃ F x y z Q, Mode F x y z Q ∧ F.card=E.card ∧
      spine x y z Q=(spine a w b P).rotate (2*i) := by
  induction i with
  | zero => exact ⟨E,a,w,b,P,h,rfl,by simp⟩
  | succ i ih =>
    obtain ⟨G,u,v,t,R,g,k,m⟩ := ih
    cases R with
    | nil => have := Mode.length g;simp at this
    | cons p R =>
      obtain ⟨x,y⟩ := p
      obtain ⟨F,g',f⟩ := Mode.next g
      refine ⟨F,t,x,y,_,g',f.trans k,?_⟩
      rw [← spin2,m,List.rotate_rotate,Nat.mul_succ]
lemma Mode.center (h : Mode E a w b P) (u : z ∈ core a w b P) :
    ∃ F x y Q, Mode F x z y Q ∧ F.card=E.card ∧ core x z y Q=core a w b P := by
  let S := spine a w b P
  obtain ⟨j,hj,k⟩ := List.getElem_of_mem (show z ∈ S from List.mem_toFinset.mp u)
  have n : S.length=P.length*2+3 := spine_len _ _ _ _
  obtain ⟨i,d⟩ : ∃ i, (1+2*i)%S.length=j := by
    by_cases r : j%2=1
    · exact ⟨j/2,by rw [show 1+2*(j/2)=j by omega,Nat.mod_eq_of_lt hj]⟩
    · exact ⟨(j+S.length)/2,by rw [show 1+2*((j+S.length)/2)=j+S.length by omega,
        Nat.add_mod_right,Nat.mod_eq_of_lt hj]⟩
  obtain ⟨F,x,t,y,Q,g,f,e⟩ := Mode.spin h i
  have t0 : (spine x t y Q)[1]? = some t := by rfl
  change spine x t y Q = S.rotate (2*i) at e
  rw [e,List.getElem?_rotate (by omega : 1<S.length),d,List.getElem?_eq_getElem hj,k] at t0
  have w0 := Option.some.inj t0
  subst t
  refine ⟨F,x,y,Q,g,f,?_⟩
  change (spine x z y Q).toFinset=S.toFinset
  rw [e];ext;simp

end Grid

namespace Grid
open OMA.S_oeis_a357888 Finset
variable {a b c x y u v w z : V}
variable {E F X Y Z : Finset V}
variable {R : Finset V}
variable {L M : List V}
variable {P Q : Pairs}

structure Family (R : Finset V) (n : ℕ) : Prop where
  wide : Wide R R
  atEach : ∀ z ∈ R, ∃ F x y Q, Mode F x z y Q ∧ F.card=n ∧ core x z y Q=R

lemma Mode.family (h : Mode E a w b P) : Family (core a w b P) E.card := by
  let S := core a w b P
  have smooth : Smooth S := by
    refine ⟨fun x hx => h.clean.best.filled _ (Mode.contained h hx),?_,?_⟩
    · intro x hx
      obtain ⟨F,u,v,Q,g,_,m⟩ := h.center hx
      exact ⟨v,by unfold S;rw [← m];exact (Mode.gaps g).2,g.det.2.1⟩
    · intro x hx
      obtain ⟨F,u,v,Q,g,_,m⟩ := h.center hx
      exact ⟨u,by unfold S;rw [← m];exact (Mode.gaps g).1,g.det.1⟩
  exact ⟨⟨smooth,Subset.rfl,by rw [Mode.size h];have := Mode.length h;omega,
    Mode.balanced h⟩,fun _ hx => h.center hx⟩

variable {n : ℕ}
lemma Clean.family (s : Clean E) (g : Hole E u w v) (d : 2 < D u v) :
    ∃ R, Family R E.card := by
  obtain ⟨a,b,L,r⟩ := s.run g d
  obtain ⟨P,e⟩ := r.groups
  subst L
  exact ⟨_,Mode.family r⟩
lemma Family.spot (h : Family R n) (yR : y ∈ R) :
    ∃ F : Finset V, Best F ∧ F.card=n ∧ R.erase y ⊆ F := by
  obtain ⟨F,u,v,Q,g,m,e⟩ := h.atEach y yR
  refine ⟨F,g.clean.best,m,?_⟩
  intro t ht
  obtain ⟨p,q⟩ := mem_erase.mp ht
  exact Mode.actual g (by rwa [e]) p

lemma Mode.four (h : Mode E a w b ((x,y)::P)) :
    Gap (core a w b ((x,y)::P)) b x ∧ Gap (core a w b ((x,y)::P)) x y ∧ x+y ∈ E := by
  obtain ⟨F,hf,_⟩ := Mode.next h
  have q := Mode.gaps hf
  rw [shift_core] at q
  refine ⟨q.1,q.2,?_⟩
  rw [←h.covers];simp [star]
lemma Family.corner (h : Family R n) (p : Gap R w b) (q : Gap R b x) (r : Gap R x y) :
    ∃ F : Finset V, Best F ∧ F.card=n ∧ R.erase w ⊆ F ∧ x+y ∈ F := by
  obtain ⟨F,a,v,Q,g,m,e⟩ := h.atEach w p.left
  have one := (Mode.gaps g).2
  rw [e] at one
  have t := gap_unique' p one (h.wide.rig.diff p.right one.right)
  subst v
  have u := Mode.length g
  cases Q with
  | nil => simp at u
  | cons k Q =>
    obtain ⟨z,t⟩ := k
    obtain ⟨b1,b2,b3⟩ := Mode.four g
    rw [e] at b1 b2
    have eq := gap_unique' q b1 (h.wide.rig.diff q.right b1.right)
    subst z
    have eq2 := gap_unique' r b2 (h.wide.rig.diff r.right b2.right)
    subst t
    refine ⟨F,g.clean.best,m,?_,b3⟩
    intro i hi
    obtain ⟨nl,hm⟩ := mem_erase.mp hi
    exact Mode.actual g (by rwa [e]) nl

end Grid

namespace Grid
open OMA.S_oeis_a357888 Finset
variable {a b c x y u v w z : V}
variable {E F X Y Z : Finset V}
variable {R : Finset V}

lemma chart_det (h : D a b=1) (x y : V) :
    D x y = D x a * D y b - D x b * D y a := by
  have p := pl a b x y
  rw [h,one_mul,rev a y,rev a x,rev b y] at p
  linarith
lemma Wide.someRise (s : Wide E R) (h : Prim a) (p : ∑ x ∈ X, Grid.rise a x ≤ 2) :
    ∃ z ∈ R, z ∉ X ∧ 0 < D a z := by
  obtain ⟨z,hz,k⟩ := findRise (E:=E) (fun x hx => s.rig _ (s.sub hx)) s.total s.size h p
  exact ⟨z,s.sub hz,k⟩
lemma Wide.locate (s : Wide E R) (h : Prim a) (m : a ∉ R) :
    ∃ x y, Gap R x y ∧ arc x a y := by
  obtain ⟨z,hz,_,t⟩ := s.someRise h.neg (X:=∅) (by simp)
  rw [dn,rev a z,neg_neg] at t
  obtain ⟨u,hu⟩ := h
  let T := R.filter (fun v => 0 < D v a)
  let f (v : V) := (D v u : ℚ) / (D v a : ℚ)
  obtain ⟨x,hx,l⟩ := exists_max_image T f ⟨z,mem_filter.mpr ⟨hz,t⟩⟩
  obtain ⟨g,k⟩ := mem_filter.mp hx
  obtain ⟨y,q,r⟩ := s.next x g
  refine ⟨x,y,q,k,?_⟩
  have d := rev a y
  rcases lt_trichotomy (D y a) 0 with e|e|e
  · omega
  · rcases (s.rig _ q.right).parallel (show Prim a from ⟨u,hu⟩) e with p|p
    · exact (m (p.symm ▸ q.right)).elim
    rw [p,dN,r] at k;omega
  have v := l y (mem_filter.mpr ⟨q.right,e⟩)
  have b := (div_le_div_iff₀ (show (0:ℚ)<D y a by exact_mod_cast e)
    (show (0:ℚ)<D x a by exact_mod_cast k)).mp v
  have ge : D y u * D x a ≤ D x u * D y a := by exact_mod_cast b
  have eq := chart_det hu x y
  nlinarith

lemma Wide.hit (s : Wide E R) (d : D a b=1)
    (uR : u ∈ R) (vR : v ∈ R) (pu : 0 < D u b) (pv : 0 < D v b)
    (nu : D a u < 0) (nv : 0 < D a v) : a ∈ R := by
  by_contra h
  obtain ⟨x,y,g,p⟩ := s.locate ⟨b,d⟩ h
  have r := p.1;have t := p.2
  have ux : 0 < D u a := by rw [rev];omega
  have va := rev v a
  have ya := rev y a
  have l : 0 < D x b := by
    by_contra! z
    have e : 0 < D x u := by
      rw [chart_det d]
      exact sub_pos.mpr (lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg z ux.le) (mul_pos r pu))
    exact g.clear u uR ((arc_sub g.pos p).1 ⟨e,ux⟩)
  have m : 0 < D y b := by
    by_contra! z
    have e : 0 < D v y := by
      rw [chart_det d]
      exact sub_pos.mpr (lt_of_lt_of_le (mul_neg_of_pos_of_neg pv (by omega)) (mul_nonneg_of_nonpos_of_nonpos (by omega) z))
    exact g.clear v vR ((arc_sub g.pos p).2 ⟨nv,e⟩)
  have e := s.one g
  rw [chart_det d] at e
  have := mul_pos r m
  have := mul_neg_of_pos_of_neg l (show D y a < 0 by omega)
  omega

lemma Wide.opposite (s : Wide E R) : ∃ a ∈ R, -a ∈ R := by
  obtain ⟨u,hu⟩ := card_pos.mp (show 0<E.card by have := s.size;omega)
  have r := s.sub hu
  by_cases k : -u ∈ R
  · exact ⟨u,r,k⟩
  obtain ⟨x,y,g,p⟩ := s.locate (s.rig _ r).neg k
  have d := s.one g
  obtain ⟨z,hz,l,t⟩ := s.rise g.left (X:={y}) (by simp [Grid.rise,d])
  have b := g.after s.rig hz (by simpa using l) t
  obtain ⟨q,f⟩ := p
  refine ⟨x,g.left,s.hit (b:=-y) (by rw [dn,dN,neg_neg,d]) hz r ?_ ?_ ?_ ?_⟩
  · rw [dN,rev z y,neg_neg];exact b
  · rw [dN];rwa [dn] at f
  · rw [dn];omega
  · rw [dn];rwa [dN] at q

lemma Wide.mediant (s : Wide E R) (d : D a b=1) (zR : z ∈ R) (h : arc a z b)
    (ha : a ∈ R) (hb : b ∈ R) : a+b ∈ R := by
  have p : D (a+b) b = 1 := by rw [dl,d,ds,add_zero]
  have q : D a (a+b) = 1 := by rw [dr,d,ds,zero_add]
  rcases lt_trichotomy (D (a+b) z) 0 with t|t|t
  · apply s.hit (b:=-a) (by rw [dN,rev (a+b) a,neg_neg,q]) zR hb
    · rw [dN,rev z a,neg_neg];exact h.1
    · rw [dN,rev b a,neg_neg,d];decide
    · exact t
    · omega
  · rcases (show Prim (a+b) from ⟨b,p⟩).parallel (s.rig _ zR) t with g|g
    · rwa [←g]
    have e := h.1
    rw [g,dN,q] at e;omega
  · apply s.hit p ha zR (by omega) h.2 _ t
    rw [rev (a+b) a,q];decide

end Grid

namespace Grid
open OMA.S_oeis_a357888 Finset
variable {a b c x y u v w z : V}
variable {E F X Y Z : Finset V}
variable {R : Finset V}

def both (S : Finset V) (x : V) := x ∈ S ∧ -x ∈ S
lemma both.neg (h : both R x) : both R (-x) := ⟨h.2,by rw [neg_neg];exact h.1⟩
lemma both.mono (e : E ⊆ R) (h : both E a) : both R a := ⟨e h.1,e h.2⟩
structure Hex (R : Finset V) (a b : V) : Prop where
  det : D a b = 1
  fst : both R a
  snd : both R b
  diag : both R (a+b)
lemma Hex.mono (h : Hex E a b) (e : E ⊆ R) : Hex R a b :=
  ⟨h.det,both.mono e h.fst,both.mono e h.snd,both.mono e h.diag⟩

def Fits (E : Finset V) : Prop := ∃ a b, D a b=1 ∧ both E a ∧ both E b ∧
  (12 ≤ E.card → both E (a+b) ∧ both E (a-b))
def Win (n : ℕ) : Prop := ∃ E : Finset V, Best E ∧ E.card=n ∧ Fits E
lemma Hex.fits (h : Hex E a b) (p : both E (a-b)) : Fits E :=
  ⟨a,b,h.det,h.fst,h.snd,fun _ => ⟨h.diag,p⟩⟩

lemma Wide.room (s : Wide E R) (p : Gap R a x) (q : Gap R y (-a)) : 0 < D x y := by
  have d := s.one p
  have k := q.pos
  rw [dN,rev y a,neg_neg] at k
  by_cases e : y=x
  · subst y
    obtain ⟨z,hz,m,v⟩ := s.rise p.left (X:={x}) (by simp [Grid.rise,d])
    exact (q.clear z hz ⟨p.after s.rig hz (by simpa using m) v,by rw [dN,rev z a,neg_neg];exact v⟩).elim
  exact p.after s.rig q.left e k

lemma Wide.band (s : Wide E R) (hx : x ∈ R) (hy : y ∈ R)
    (da : D a x=1) (db : D a y=1) (dt : D a z=1) (u : 0 ≤ D x z) (v : 0 ≤ D z y) :
    z ∈ R := by
  have g : Prim z := ⟨-a,by rw [dN,rev z a,neg_neg,dt]⟩
  rcases u.eq_or_lt with u|u
  · rcases (s.rig _ hx).parallel g u.symm with e|e
    · rwa [e]
    rw [e,dN,da] at dt;omega
  rcases v.eq_or_lt with v|v
  · rcases g.parallel (s.rig _ hy) v.symm with e|e
    · rwa [←e]
    rw [e,dN,dt] at db;omega
  apply s.hit (b:=-a) (by rw [dN,rev z a,neg_neg,dt]) hx hy
  · rw [dN,rev x a,neg_neg,da];decide
  · rw [dN,rev y a,neg_neg,db];decide
  · rw [rev z x];omega
  · exact v
lemma Wide.slots (s : Wide E R) (p : Gap R a x) (q : Gap R y (-a))
    (t : D a z = 1) (l : 0 ≤ D x z) (r : 0 < D z y) :
    z ∈ R ∧ z-a ∈ R := by
  have e := s.one p
  have d := s.one q
  rw [dN,rev y a,neg_neg] at d
  refine ⟨s.band p.right q.left e d t l r.le,s.band p.right q.left e d ?_ ?_ ?_⟩
  · rw [dsr,t,ds,sub_zero]
  · rw [dsr,rev x a,e];omega
  · rw [dsl,d];omega
lemma Wide.hex (s : Wide E R) : ∃ a b, Hex R a b := by
  obtain ⟨a,h,k⟩ := s.opposite
  obtain ⟨x,p,e⟩ := s.next a h
  obtain ⟨y,q,d⟩ := s.prev (-a) k
  obtain ⟨u,g,t⟩ := s.next (-a) k
  obtain ⟨v,f,l⟩ := s.prev a h
  have f' : Gap R v (- -a) := by rwa [neg_neg]
  obtain ⟨z,tz,r1,r2⟩ : ∃ z, D a z=1 ∧ (z ∈ R ∧ z-a ∈ R) ∧ (-z ∈ R ∧ -z- -a ∈ R) := by
    rcases le_total 0 (D x (-u)) with h|h
    · have dt : D a (-u)=1 := by rwa [dN,←dn]
      have dy : 0 < D (-u) y := by rw [dn,rev u y,neg_neg];exact s.positive q g
      refine ⟨-u,dt,s.slots p q dt h dy,?_⟩
      rw [neg_neg]
      exact s.slots g f' t (by rw [ds]) (s.room g f')
    · have dt : D (-a) (-x)=1 := by simp [e]
      have dy : 0 < D (-x) v := by rw [dn,rev x v,neg_neg];exact s.positive f p
      have k : 0 ≤ D u (-x) := by rw [dN,rev u x];rw [dN] at h;omega
      exact ⟨x,e,s.slots p q e (by rw [ds]) (s.room p q),s.slots g f' dt k dy⟩
  refine ⟨a,z-a,by rw [dsr,tz,ds,sub_zero],⟨h,k⟩,⟨r1.2,?_⟩,?_⟩
  · rw [show -(z-a)= -z- -a by abel];exact r2.2
  · rw [show a+(z-a)=z by abel];exact ⟨r1.1,r2.1⟩

end Grid

namespace Grid
open OMA.S_oeis_a357888 Finset
variable {a b c x y u v w z : V}
variable {E F X Y Z : Finset V}
variable {R : Finset V}
variable {L M : List V}
variable {P Q : Pairs}

def six (a b : V) : Finset V := {a,-a,b,-b,a+b,-(a+b)}
def eight (a b : V) : Finset V := insert (a-b) (insert (-(a-b)) (six a b))
def stdX : V := (1,0)
def stdY : V := (0,1)
lemma stdDet : D stdX stdY = 1 := by decide
lemma baseX (h : D a b=1) : base h stdX=a := by
  change (1:ℤ) • a + (0:ℤ) • b = a
  simp
lemma baseY (h : D a b=1) : base h stdY=b := by
  change (0:ℤ) • a + (1:ℤ) • b = b
  simp
lemma six_map (f : VL) (a b : V) : (six a b).image f=six (f a) (f b) := by
  simp [six]
lemma eight_map (f : VL) (a b : V) : (eight a b).image f=eight (f a) (f b) := by
  simp [eight,six_map]
lemma six_size (d : D a b=1) : (six a b).card=6 := by
  have m := map_card (base d) (six stdX stdY)
  rw [six_map,baseX,baseY] at m
  exact m.trans (by decide)
lemma eight_size (d : D a b=1) : (eight a b).card=8 := by
  have m := map_card (base d) (eight stdX stdY)
  rw [eight_map,baseX,baseY] at m
  exact m.trans (by decide)
lemma six_sum (d : D a b=1) : ∑ x ∈ six a b, x = 0 := by
  let S := six stdX stdY
  have z : ∑ x ∈ S, x = 0 := by decide
  have m : S.image (base d) = six a b := by rw [show S=six stdX stdY by rfl,six_map,baseX,baseY]
  rw [←m,sum_image (base d).injective.injOn]
  exact (map_sum (base d) (fun x => x) S).symm.trans (by rw [z,map_zero])

lemma Hex.sub (h : Hex R a b) : six a b ⊆ R := by
  simp only [six,insert_subset_iff,singleton_subset_iff]
  exact ⟨h.fst.1,h.fst.2,h.snd.1,h.snd.2,h.diag.1,h.diag.2⟩
lemma six_hex (d : D a b=1) (h : six a b ⊆ R) : Hex R a b := by
  simp only [six,insert_subset_iff,singleton_subset_iff] at h
  exact ⟨d,⟨h.1,h.2.1⟩,⟨h.2.2.1,h.2.2.2.1⟩,h.2.2.2.2⟩
lemma eight_fits (d : D a b=1) (h : eight a b ⊆ R) : Fits R := by
  simp only [eight,insert_subset_iff] at h
  exact (six_hex d h.2.2).fits ⟨h.1,h.2.1⟩
lemma Hex.rot (h : Hex R a b) : Hex R (a+b) (-a) := by
  refine ⟨by rw [dN,dl,ds,rev b a,h.det];decide,h.diag,h.fst.neg,?_⟩
  rw [show a+b+ -a=b by abel];exact h.snd
lemma Hex.swap (h : Hex R a b) : Hex R b (-(a+b)) := by
  refine ⟨by rw [dN,dr,ds,rev b a,h.det];decide,h.snd,h.diag.neg,?_⟩
  rw [show b+ -(a+b)= -a by abel];exact h.fst.neg
lemma Hex.neg (h : Hex R a b) : Hex R (-a) (-b) := by
  exact ⟨by simp [h.det],h.fst.neg,h.snd.neg,by rw [←neg_add];exact h.diag.neg⟩

lemma sectors (r : Rigid R) (h : Hex R a b) (p : z ∈ R) (m : z ∉ six a b) :
    arc a z (a+b) ∨ arc (a+b) z b ∨ arc b z (-a) ∨
    arc (-a) z (-(a+b)) ∨ arc (-(a+b)) z (-b) ∨ arc (-b) z a := by
  have q (u : V) (hv : u ∈ R) (l : z ≠ u) (k : z ≠ -u) : D u z ≠ 0 := by
    intro t
    exact ((r _ hv).parallel (r _ p) t).elim l k
  simp only [six,mem_insert,mem_singleton,not_or] at m
  have t := q a h.fst.1 m.1 m.2.1
  have u := q b h.snd.1 m.2.2.1 m.2.2.2.1
  have v := q (a+b) h.diag.1 m.2.2.2.2.1 m.2.2.2.2.2
  rw [dl] at v
  simp only [arc,dn,dN,dl,dr,rev z a,rev z b]
  omega

lemma outside_six (h : Hex R a b) (g : arc a z (a+b)) : z ∉ six a b := by
  simp only [six,mem_insert,mem_singleton]
  rintro (e|e|e|e|e|e) <;> rw [e] at g <;>
    simp [arc,dN,dn,dl,dr,rev b a,h.det] at g

lemma Wide.active (s : Wide R R) (h : Hex R a b) :
    ∃ x y, Hex R x y ∧ x+(x+y) ∈ R := by
  obtain ⟨z,p,m⟩ : ∃ z ∈ R, z ∉ six a b := by
    by_contra! e
    have := card_le_card (show R ⊆ six a b from e)
    rw [six_size h.det] at this;have := s.size;omega
  have act {u v : V} (t : Hex R u v) (k : arc u z (u+v)) :
      ∃ x y, Hex R x y ∧ x+(x+y) ∈ R :=
    ⟨u,v,t,s.mediant (by rw [dr,ds,t.det];decide) p k t.fst.1 t.diag.1⟩
  rcases sectors s.rig h p m with e|e|e|e|e|e
  · exact act h e
  · apply act h.rot;rw [show a+b+ -a=b by abel];exact e
  · apply act h.swap;rw [show b+ -(a+b)= -a by abel];exact e
  · apply act h.neg;rw [←neg_add];exact e
  · apply act h.rot.neg;rw [show -(a+b)+ - -a= -b by abel];exact e
  · apply act h.swap.neg;rw [show -b+ - -(a+b)=a by abel];exact e

end Grid

namespace Grid
open OMA.S_oeis_a357888 Finset
variable {a b c x y u v w z : V}
variable {E F X Y Z : Finset V}
variable {R : Finset V}
variable {L M : List V}
variable {P Q : Pairs}
variable {n : ℕ}

def Lone (R : Finset V) := ∀ ⦃a b⦄, Hex R a b → a+(a+b) ∈ R → -(a+(a+b)) ∉ R
lemma Family.odd (s : Family R n) : ∃ k, R.card=k*2+3 := by
  obtain ⟨z,hz⟩ := card_pos.mp (show 0<R.card by have := s.wide.size;omega)
  obtain ⟨F,x,y,Q,h,_,e⟩ := s.atEach z hz
  exact ⟨Q.length,by rw [←e,Mode.size h]⟩
lemma Family.open_frame (s : Family R n) (d : D a b=1) (h : eight a b ⊆ R) :
    Win n := by
  obtain ⟨k,m⟩ := s.odd
  obtain ⟨z,hz,u⟩ : ∃ z ∈ R, z ∉ eight a b := by
    by_contra! e
    have y := Subset.antisymm (show R ⊆ eight a b from e) h
    rw [y,eight_size d] at m;omega
  obtain ⟨F,t,v,k⟩ := s.spot hz
  refine ⟨F,t,v,eight_fits d ?_⟩
  intro x hx
  exact k (mem_erase.mpr ⟨fun e => u (e ▸ hx),h hx⟩)
lemma Family.lone (s : Family R n) (nw : ¬Win n) : Lone R := by
  intro a b h r t
  apply nw
  refine s.open_frame (a:=a) (b:=a+b) (by rw [dr,ds,h.det];decide) ?_
  rw [eight,show a-(a+b)= -b by abel,neg_neg]
  simp only [six,insert_subset_iff,singleton_subset_iff]
  exact ⟨h.snd.2,h.snd.1,h.fst.1,h.fst.2,h.diag.1,h.diag.2,r,t⟩

lemma turn_sign (bal : ∑ x ∈ E, x=0) (g : b ∈ E) (t : 0 < D a b) :
    ∃ x ∈ E, D a x < 0 := by
  by_contra! u
  have q := sum_pos' u ⟨b,g,t⟩
  rw [← dsum E (fun x => x) a,bal,dr0] at q;omega
lemma Wide.opposite_missing (s : Wide R R) (h : Hex R a b) (r : a+(a+b) ∈ R) (q : Lone R) :
    Gap R (-a) (-(a+b)) := by
  have d : D (-a) (-(a+b)) = 1 := by simp [dr,h.det]
  refine ⟨h.fst.2,h.diag.2,by omega,?_⟩
  intro z hz p
  have t := s.mediant d hz p h.fst.2 h.diag.2
  rw [←neg_add] at t
  exact q h r t

lemma Wide.third (s : Wide R R) (h : Hex R a b) (r : a+(a+b) ∈ R) (q : Lone R) :
    -(a+b)+ -b ∈ R := by
  have d : D a (a+b)=1 := by rw [dr,ds,h.det];decide
  let U := R \ six a b
  have g : a+(a+b) ∈ U := mem_sdiff.mpr ⟨r,outside_six h
    ⟨by rw [dr,ds,d];decide,by rw [dl,d,ds];decide⟩⟩
  have bal : ∑ x ∈ U, x = 0 := by
    rw [show U=R \ six a b from rfl,sum_sdiff_eq_sub h.sub,s.total,six_sum h.det,sub_zero]
  by_contra no
  have d1 : D (-(a+b)) (-b)=1 := by simp [dl,h.det]
  have gap : Gap R (-(a+b)) (-b) :=
    ⟨h.diag.2,h.snd.2,by omega,fun _ hv p => no (s.mediant d1 hv p h.diag.2 h.snd.2)⟩
  have avo {t} (k : t ∈ U) : arc a t (a+b) ∨ arc (a+b) t b ∨ arc b t (-a) ∨ arc (-b) t a := by
    obtain ⟨tr,m⟩ := mem_sdiff.mp k
    have e := sectors s.rig h tr m
    have m1 := (s.opposite_missing h r q).clear t tr
    have m2 := gap.clear t tr
    tauto
  obtain ⟨x,hx,xt⟩ := turn_sign bal g (a:=a) (by rw [dr,ds,d];decide)
  obtain ⟨y,hy,yt⟩ := turn_sign bal g (a:=-b) (by rw [dn,dr,dr,ds,rev b a,h.det];decide)
  have ux := avo hx
  have uy := avo hy
  have ax : arc (-b) x a := by
    simp only [arc,dl,dr,dn,dN,rev x a,rev x b] at ux ⊢;omega
  have ay : arc b y (-a) := by
    simp only [arc,dl,dr,dn,dN,rev y a,rev y b] at uy yt ⊢;omega
  have x0 := s.mediant (show D (-b) a=1 by rw [dn,rev b a,h.det];decide)
    (mem_sdiff.mp hx).1 ax h.snd.2 h.fst.1
  have y0 := s.mediant (show D b (-a)=1 by rw [dN,rev b a,h.det];decide)
    (mem_sdiff.mp hy).1 ay h.snd.1 h.fst.2
  apply q h.swap
  · rwa [show b+ -(a+b)= -a by abel]
  · rwa [show -(b+(b+ -(a+b)))= -b+a by abel]

lemma Wide.empty_next (s : Wide R R) (h : Hex R a b) (r : a+(a+b) ∈ R) (q : Lone R) :
    Gap R (a+b) b := by
  have g := s.third h r q
  have k := s.opposite_missing h.rot.neg
    (by rw [show -(a+b)+ - -a= -b by abel];exact g) q
  rw [neg_neg,show -(-(a+b)+ - -a)=b by abel] at k
  exact k

end Grid

namespace Grid
open OMA.S_oeis_a357888 Finset
variable {a b c x y u v w z : V}
variable {E F X Y Z : Finset V}
variable {R : Finset V}
variable {L M : List V}
variable {P Q : Pairs}
variable {n : ℕ}

lemma Family.single (s : Family R n) (nw : ¬Win n) (h : Hex R a b) (r : a+(a+b)∈R) :
    Gap R a (a+(a+b)) ∧ Gap R (a+(a+b)) (a+b) := by
  have u := s.wide
  have d : D a (a+b) = 1 := by rw [dr,ds,h.det];decide
  have m := u.third h r (s.lone nw)
  have k := u.empty_next h r (s.lone nw)
  obtain ⟨y,t,_⟩ := u.prev _ h.diag.1
  have y0 : y ≠ a := by
    intro e;subst y
    exact t.clear _ r ⟨by rw [dr,ds,d];decide,by rw [dl,ds,d];decide⟩
  have ay : 0 < D a y := t.before u.rig h.fst.1 y0.symm (by omega)
  obtain ⟨x,p,_⟩ := u.prev _ t.left
  by_cases e : x=a
  · subst x
    have y1 := fan_between u.rig p t r
      (show arc a (a+(a+b)) (a+b) from ⟨by rw [dr,ds,d];decide,by rw [dl,ds,d];decide⟩)
    subst y
    exact ⟨p,t⟩
  have ax := p.before u.rig h.fst.1 (Ne.symm e) ay
  have ar : arc a x (a+b) := ⟨ax,u.positive p t⟩
  have ne := outside_six h ar
  obtain ⟨F,v,siz,sub,g⟩ := s.corner p t k
  have hf : Hex F a b := by
    apply six_hex h.det
    intro j hj
    exact sub (mem_erase.mpr ⟨fun e => ne (e ▸ hj),h.sub hj⟩)
  have j : -(a+b)+ -b ≠ x := by
    intro e
    rw [←e,dr,dN,dN,d,h.det] at ax;omega
  exfalso;apply nw
  refine ⟨F,v,siz,a+b,b,?_,hf.diag,hf.snd,?_⟩
  · rw [dl,h.det,ds,add_zero]
  · intro _
    refine ⟨⟨g,?_⟩,?_⟩
    · rw [neg_add]
      exact sub (mem_erase.mpr ⟨j,m⟩)
    rw [show a+b-b=a by abel];exact hf.fst

def nine (a b : V) : Finset V :=
  insert (a+(a+b)) (insert (b+ -a) (insert (-(a+b)+ -b) (six a b)))
lemma nine_map (f : VL) (a b : V) : (nine a b).image f=nine (f a) (f b) := by
  simp [nine,six_map]
lemma nine_size (d : D a b=1) : (nine a b).card=9 := by
  have m := map_card (base d) (nine stdX stdY)
  rw [nine_map,baseX,baseY] at m
  exact m.trans (by decide)

structure Nine (R : Finset V) (a b : V) : Prop where
  h : Hex R a b
  g0 : Gap R a (a+(a+b))
  g1 : Gap R (a+(a+b)) (a+b)
  g2 : Gap R (a+b) b
  g3 : Gap R b (b+ -a)
  g4 : Gap R (b+ -a) (-a)
  g5 : Gap R (-a) (-(a+b))
  g6 : Gap R (-(a+b)) (-(a+b)+ -b)
  g7 : Gap R (-(a+b)+ -b) (-b)
  g8 : Gap R (-b) a

lemma Family.nine (s : Family R n) (nw : ¬Win n) : ∃ a b, Nine R a b := by
  obtain ⟨u,v,k⟩ := s.wide.hex
  obtain ⟨x,y,h,r⟩ := s.wide.active k
  have q := s.lone nw
  obtain ⟨g0,g1⟩ := s.single nw h r
  have g2 := s.wide.empty_next h r q
  have g5 := s.wide.opposite_missing h r q
  have m := s.wide.third h r q
  have eq : -(x+y)+ - -x= -y := by abel
  have n1 := h.rot.neg
  have t : -(x+y)+(-(x+y)+ - -x) ∈ R := by rwa [eq]
  obtain ⟨g6,g7⟩ := s.single nw n1 t
  have g8 := s.wide.empty_next n1 t q
  have p := s.wide.third n1 t q
  rw [eq] at g6 g7 g8 p
  rw [neg_neg] at g8
  rw [neg_neg,neg_neg] at p
  have o : y+ -(x+y)= -x := by abel
  obtain ⟨g3,g4⟩ := s.single nw h.swap (by rw [o];exact p)
  rw [o] at g3 g4
  exact ⟨x,y,h,g0,g1,g2,g3,g4,g5,g6,g7,g8⟩

lemma Nine.exact (h : Nine R a b) (s : Rigid R) : R=nine a b := by
  apply Subset.antisymm
  · intro z hz
    by_cases p : z ∈ six a b
    · simp [nine,p]
    rcases sectors s h.h hz p with g|g|g|g|g|g
    · simp [nine,fan_between s h.g0 h.g1 hz g]
    · exact (h.g2.clear z hz g).elim
    · simp [nine,fan_between s h.g3 h.g4 hz g]
    · exact (h.g5.clear z hz g).elim
    · simp [nine,fan_between s h.g6 h.g7 hz g]
    · exact (h.g8.clear z hz g).elim
  simp only [nine,insert_subset_iff]
  exact ⟨h.g0.right,h.g3.right,h.g6.right,h.h.sub⟩

end Grid

namespace Grid
open OMA.S_oeis_a357888 Finset
variable {a b c x y u v w z : V}
variable {E F X Y Z : Finset V}
variable {R : Finset V}
variable {L M : List V}
variable {P Q : Pairs}
variable {n : ℕ}

lemma Mode.next_pair (h : Mode E a w b ((x,y)::P)) (s : Smooth R)
    (e : core a w b ((x,y)::P)=R) (g : Gap R b u) (q : Gap R u v) : x=u ∧ y=v := by
  obtain ⟨p,r,_⟩ := Mode.four h
  rw [e] at p r
  have i := gap_unique' p g (s.rig.diff p.right g.right)
  subst x
  exact ⟨rfl,gap_unique' r q (s.rig.diff r.right q.right)⟩

def isolated13 (a b : V) : Finset V :=
  let w := a+(a+b)
  let c := a+b
  let L : Pairs := [(b,b+ -a),(-a,-c),(-c+ -b,-b)]
  (a::(a+w)::(w+c)::c::(L.flatMap star)).toFinset
def smaller13 : Finset V :=
  {(2,1),(1,1),(1,2),(0,1),(-1,1),(-1,0),(-3,-1),(-2,-1),(-1,-1),(0,-1),(1,-1),(2,-1),(1,0)}
lemma isolated_map (f : VL) (a b : V) :
    (isolated13 a b).image f=isolated13 (f a) (f b) := by
  simp [isolated13,star]
lemma checkWheel (E : Finset V) (p : 3≤E.card ∧ (∀ x ∈ E, x≠0) ∧
    (∀ x ∈ E, ∀ y ∈ E, x≠y → ang x y ∨ ang y x) ∧ (∑ x ∈ E, x=0)) : Wheel E :=
  ⟨p.1,p.2.1,p.2.2.1,p.2.2.2⟩

set_option maxHeartbeats 800000 in
lemma std_ex : ¬Best (isolated13 stdX stdY) := by
  intro h
  have s : Wheel smaller13 := checkWheel _ (by decide +kernel)
  have m := h.2 smaller13 s (by decide +kernel)
  exact (not_lt.mpr m) (by decide +kernel)
lemma not_ex (d : D a b=1) : ¬Best (isolated13 a b) := by
  intro h
  have t := (base_chart d).inv.best h
  have l := isolated_map (base d) stdX stdY
  rw [baseX,baseY] at l
  rw [←l,image_image] at t
  apply std_ex
  simpa only [Function.comp_def,LinearEquiv.symm_apply_apply,image_id'] using t

lemma pairs_three (P : Pairs) (plen : P.length=3) : ∃ u v j l r t, P=[(u,v),(j,l),(r,t)] := by
  rcases P with _|⟨⟨u,v⟩,_|⟨⟨j,l⟩,_|⟨⟨r,t⟩,_|⟨_,_⟩⟩⟩⟩ <;> simp at plen
  exact ⟨u,v,j,l,r,t,rfl⟩

set_option maxHeartbeats 600000 in
lemma Family.win (s : Family R n) : Win n := by
  by_contra nw
  obtain ⟨a,b,k⟩ := s.nine nw
  obtain ⟨E,x,y,P,h,_,e⟩ := s.atEach _ k.g0.right
  have m : R.card=9 := by rw [k.exact s.wide.rig,nine_size k.h.det]
  have length_eq := Mode.size h
  rw [e] at length_eq
  have plen : P.length=3 := by omega
  obtain ⟨u,v,j,l,r,t,rfl⟩ := pairs_three P plen
  obtain ⟨ga,gb⟩ := Mode.gaps h
  rw [e] at ga gb
  have S := s.wide.toSmooth
  have a1 := gap_unique' gb k.g1 (S.rig.diff gb.right k.g1.right)
  have a0 := ga.symm_unique k.g0 (show Wheel R from
    ⟨by omega,fun z hz => (S.rig z hz).nz,fun _ hx _ hy => S.rig.diff hx hy,s.wide.total⟩)
  subst x;subst y
  obtain ⟨eu,ev⟩ := Mode.next_pair h S e k.g2 k.g3
  subst u;subst v
  obtain ⟨F,p,_⟩ := Mode.next h
  have oe := shift_core a (a+(a+b)) (a+b) b (b+ -a) [(j,l),(r,t)]
  have fo := oe.trans e
  obtain ⟨ej,el⟩ := Mode.next_pair p S fo k.g4 k.g5
  subst j;subst l
  obtain ⟨G,q,_⟩ := Mode.next p
  have oq := shift_core (a+b) b (b+ -a) (-a) (-(a+b)) [(r,t),(a,a+(a+b))]
  obtain ⟨er,et⟩ := Mode.next_pair q S (oq.trans fo) k.g6 k.g7
  subst r;subst t
  have eq : isolated13 a b=E := h.covers
  apply not_ex k.h.det
  rw [eq];exact h.clean.best

end Grid

namespace Grid
open OMA.S_oeis_a357888 Finset
variable {a b c x y u v w z : V}
variable {E F X Y Z : Finset V}
variable {R : Finset V}
variable {L M : List V}
variable {P Q : Pairs}
variable {n : ℕ}

def four (a b : V) : Finset V := {a,-a,b,-b}
lemma four_size (d : D a b=1) : (four a b).card=4 := by
  have m := map_card (base d) (four stdX stdY)
  rw [show (four stdX stdY).image (base d)=four a b by simp [four,baseX,baseY]] at m
  exact m.trans (by decide)
lemma four_fits (n : E.card<12) (d : D a b=1) (t : four a b ⊆ E) : Fits E := by
  simp only [four,insert_subset_iff,singleton_subset_iff] at t
  exact ⟨a,b,d,⟨t.1,t.2.1⟩,t.2.2,fun g => (not_le.mpr n g).elim⟩
def Detach (F : Finset V) (A : Finset V) := ∃ x y, Gap F x y ∧ x ∉ A ∧ y ∉ A
lemma Wheel.outside (s : Wheel F) (h : X ⊆ F) (n : 2*X.card < F.card) :
    Detach F X := by
  by_contra p
  unfold Detach at p
  push Not at p
  have q : ∀ x : V, ∃ y, x ∈ F \ X → Gap F x y := by
    intro x
    by_cases e : x ∈ F \ X
    · obtain ⟨y,g⟩ := s.next (mem_sdiff.mp e).1
      exact ⟨y,fun _ => g⟩
    exact ⟨0,fun t => (e t).elim⟩
  choose f hf using q
  have t : (F \ X).card ≤ X.card := by
    apply card_le_card_of_injOn f
    · intro x hx
      exact p x (f x) (hf _ hx) (mem_sdiff.mp hx).2
    · intro x hx y hy eq
      have g := hf _ hx;rw [eq] at g
      exact g.symm_unique (hf _ hy) s
  rw [card_sdiff_of_subset h] at t;omega

def box := eight stdX stdY
def outer : Finset V := {(2,1),(1,2),(-1,2),(-2,1),(-2,-1),(-1,-2),(1,-2),(2,-1)}
def ax1 (x : V) : V :=
  if x.1.natAbs=2 then (1,0) else if x.1*x.2>0 then (1,1) else (1,-1)
def ax2 (x : V) : V :=
  if x.1.natAbs=1 then (0,1) else if x.1*x.2>0 then (1,1) else (-1,1)
def alternate (x : V) := eight (ax1 x) (ax2 x)

def freePair (y z : V) : Prop := 0 < D y z ∧ ∀ v ∈ box ∪ outer, ¬arc y v z
instance freePairDec (y z : V) : Decidable (freePair y z) := by unfold freePair;infer_instance
def unlocked (x y : V) : Prop := y ∉ alternate x ∧
    ∃ z ∈ box, z ∉ alternate x ∧ (freePair z y ∨ freePair y z)
instance unlockedDec (x y : V) : Decidable (unlocked x y) := by unfold unlocked;infer_instance
lemma around_box : ∀ x ∈ box, ∀ y ∈ box, 0 < D x y →
    (∀ v ∈ box, ¬arc x v y) → D x y=1 ∧ x+y ∈ outer := by decide +kernel
set_option maxHeartbeats 1200000 in
lemma box_others : ∀ x ∈ outer, D (ax1 x) (ax2 x)=1 ∧
    alternate x ⊆ insert x (insert (-x) box) ∧
    (outer.filter (fun y => ¬unlocked x y)).card ≤ 4 := by decide +kernel

lemma Smooth.halo (s : Smooth F) (p : Wide F F)
    (h : box ⊆ F) (t : ¬Detach F box) : F \ box ⊆ outer := by
  intro x hx
  obtain ⟨g,k⟩ := mem_sdiff.mp hx
  obtain ⟨y,a,d⟩ := s.prev x g
  obtain ⟨z,b,e⟩ := s.next x g
  have i : y∈box := by by_contra m;exact t ⟨y,x,a,m,k⟩
  have j : z∈box := by by_contra m;exact t ⟨x,z,b,k,m⟩
  have q : ∀ v ∈ box, ¬arc y v z := by
    intro v hv r
    exact k (fan_between s.rig a b (h hv) r ▸ hv)
  obtain ⟨f,l⟩ := around_box _ i _ j (p.positive a b) q
  have w := three d e
  rw [f,one_smul] at w
  rwa [← w]

end Grid

namespace Grid
open OMA.S_oeis_a357888 Finset
variable {a b c x y u v w z : V}
variable {E F X Y Z : Finset V}
variable {R : Finset V}
variable {L M : List V}
variable {P Q : Pairs}
variable {n : ℕ}

lemma box_detach (h : Wide F F) (n : 13 ≤ F.card) (b : box ⊆ F) :
    ∃ a b, D a b=1 ∧ eight a b ⊆ F ∧ Detach F (eight a b) := by
  by_cases q : Detach F box
  · exact ⟨_,_,stdDet,b,q⟩
  let Y := F \ box
  have size : 5 ≤ Y.card := by
    unfold Y;rw [card_sdiff_of_subset b,show box.card=8 by decide];omega
  have l : Y ⊆ outer := h.toSmooth.halo h b q
  have all : F ⊆ box ∪ outer := by
    intro v hv
    exact mem_union.mpr (or_iff_not_imp_left.mpr fun ne => l (mem_sdiff.mpr ⟨hv,ne⟩))
  obtain ⟨x,hx,px⟩ : ∃ x ∈ Y, -x ∈ Y := by
    by_contra! no
    have d : Disjoint Y (Y.image Neg.neg) := by
      apply disjoint_left.mpr
      intro z hz he
      obtain ⟨v,hv,rfl⟩ := mem_image.mp he
      exact no v hv hz
    have sub : Y ∪ Y.image Neg.neg ⊆ outer := by
      apply union_subset l
      intro z hz
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
      exact (show ∀ v ∈ outer, -v ∈ outer by decide) _ (l hv)
    have m := card_le_card sub
    rw [card_union_of_disjoint d,card_image_of_injective _ neg_injective,show outer.card=8 by decide] at m
    omega
  obtain ⟨d,e,k⟩ := box_others _ (l hx)
  obtain ⟨y,hy,ne,z,hz,j,g⟩ : ∃ y ∈ Y, unlocked x y := by
    by_contra! bad
    have u : Y ⊆ outer.filter (fun y => ¬unlocked x y) := fun v hv => mem_filter.mpr ⟨l hv,bad v hv⟩
    have := card_le_card u;omega
  have t : alternate x ⊆ F := by
    refine e.trans ?_
    simp only [insert_subset_iff]
    exact ⟨(mem_sdiff.mp hx).1,(mem_sdiff.mp px).1,b⟩
  refine ⟨_,_,d,t,?_⟩
  have mk {u v : V} (hu : u∈F) (hv : v∈F) (g : freePair u v) : Gap F u v :=
    ⟨hu,hv,g.1,fun i hi => g.2 _ (all hi)⟩
  have ya := (mem_sdiff.mp hy).1
  rcases g with g|g
  · exact ⟨_,_,mk (b hz) ya g,j,ne⟩
  · exact ⟨_,_,mk ya (b hz) g,ne,j⟩

lemma Fits.to_box (h : Fits E) (n : 12 ≤ E.card) : ∃ f : VL, Chart f 1 ∧ box ⊆ E.image f := by
  obtain ⟨a,b,d,g,k,m⟩ := h
  obtain ⟨l,r⟩ := m n
  have e : box.image (base d) ⊆ E := by
    rw [box,eight_map,baseX,baseY]
    simp only [eight,six,insert_subset_iff,singleton_subset_iff]
    exact ⟨r.1,r.2,g.1,g.2,k.1,k.2,l.1,l.2⟩
  refine ⟨_,(base_chart d).inv,?_⟩
  intro x hx
  exact mem_image.mpr ⟨_,e (mem_image_of_mem _ hx),(base d).symm_apply_apply x⟩

lemma Best.reduce_extra (s : Best E) (h : Wheel F) (n : F.card=E.card+1)
    (c : cost F=cost E+2) (s1 : X ⊆ F) (d : Detach F X) :
    ∃ G : Finset V, Best G ∧ G.card=E.card ∧ X ⊆ G := by
  obtain ⟨u,v,g,i,j⟩ := d
  have m := (s.spare_min h n c).2 g
  obtain ⟨t,y,k⟩ := h.merge (by have := s.1.size;omega) g
  have size : (trade F {u,v} {u+v}).card=E.card := by omega
  refine ⟨_,s.same t size (by omega),size,?_⟩
  intro x hx
  refine mem_union_right _ (mem_sdiff.mpr ⟨s1 hx,?_⟩)
  simp only [mem_insert,mem_singleton]
  rintro (rfl|rfl)
  · exact i hx
  · exact j hx

def Low (R : Finset V) := ∀ ⦃a b⦄, Gap R a b →
  D a b ≤ 2 ∧ ∀ ⦃c⦄, Gap R b c → D a b=1 ∨ D b c=1
def LowResult := ∀ E : Finset V, Best E → 8 ≤ E.card → Low E → Fits E

lemma Best.spare_win (H : LowResult) (s : Best E) (n : 8≤E.card) (p : spare E) :
    Win E.card := by
  obtain ⟨F,f,q,c⟩ := p
  obtain ⟨g,m⟩ := s.spare_min f q c
  have fit := H F g (by omega) (by
    intro x y d
    exact ⟨by rw [m d];decide,fun _ _ => .inl (m d)⟩)
  by_cases k : E.card<12
  · obtain ⟨a,b,d,t,u,_⟩ := fit
    have z : four a b ⊆ F := by
      simp only [four,insert_subset_iff,singleton_subset_iff]
      exact ⟨t.1,t.2,u.1,u.2⟩
    obtain ⟨G,y,l,j⟩ := s.reduce_extra f q c z (f.outside z (by rw [four_size d];omega))
    exact ⟨G,y,l,four_fits (by omega) d j⟩
  obtain ⟨u,t,b⟩ := fit.to_box (by omega)
  have v := t.best g
  have z : (F.image u).card=E.card+1 := (map_card _ _).trans q
  have w : cost (F.image u)=cost E+2 := (t.cost g.rigid f).trans c
  have smooth := v.1.smooth_of_one v.rigid (s.spare_min v.1 z w).2
  have wide : Wide (F.image u) (F.image u) := ⟨smooth,Subset.rfl,by omega,v.1.bal⟩
  obtain ⟨a,b,d,e,r⟩ := box_detach wide (by omega) b
  obtain ⟨G,j,l,sub⟩ := s.reduce_extra v.1 z w e r
  exact ⟨G,j,l,eight_fits d sub⟩

lemma conditional_win (H : LowResult) (h : 8≤n) : Win n := by
  obtain ⟨E,g,r,p|s⟩ := choose_clean h
  · rw [←r];exact g.spare_win H (by omega) p
  rw [←r]
  by_cases t : ∃ a b, Gap E a b ∧ 2 < D a b
  · obtain ⟨a,b,q,l⟩ := t
    obtain ⟨w,k⟩ := g.hole q (by omega)
    obtain ⟨R,u⟩ := s.family k l
    exact u.win
  push Not at t
  refine ⟨E,g,rfl,H E g s.big ?_⟩
  intro a b q
  refine ⟨t _ _ q,?_⟩
  intro c p
  by_contra! ne
  obtain ⟨u,l⟩ := g.hole q (by have := q.pos;omega)
  obtain ⟨v,m⟩ := g.hole p (by have := p.pos;omega)
  exact g.noshare s.wide.size s.nf l m

end Grid

namespace Grid
open OMA.S_oeis_a357888 Finset
variable {a b c x y u v w z : V}
variable {E F X Y Z : Finset V}
variable {R : Finset V}
variable {L M : List V}
variable {P Q : Pairs}
variable {n : ℕ}

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/141690 (via LTS Wiki)
-- Credit: @Venkat-RJ, direction counting in A357888.R1.
def units := four stdX stdY
def diags := four (stdX+stdY) (stdX-stdY)
lemma shortest (z : V) :
    (sqLen z = 1 ↔ z ∈ units) ∧ (sqLen z = 2 ↔ z ∈ diags) := by
  obtain ⟨x,y⟩ := z
  by_cases h : x^2+y^2 ≤ 2
  · have l : -1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1 := by
      constructor
      · nlinarith [sq_nonneg (x+1),sq_nonneg y]
      refine ⟨?_,?_,?_⟩ <;> nlinarith [sq_nonneg (x-1),sq_nonneg x,sq_nonneg y,sq_nonneg (y+1),sq_nonneg (y-1)]
    obtain ⟨lx,rx,ly,ry⟩ := l
    interval_cases x <;> interval_cases y <;> decide
  have h1 : (x,y) ∉ units := by
    intro t
    have l := (show ∀ v ∈ units, sqLen v=1 by decide) _ t
    change x^2+y^2=1 at l;omega
  have h2 : (x,y) ∉ diags := by
    intro t
    have l := (show ∀ v ∈ diags, sqLen v=2 by decide) _ t
    change x^2+y^2=2 at l;omega
  simp only [h1,h2,sqLen,iff_false];omega
lemma sides {p : ℕ → V} (hp : IsConvexGon n p) {k : ℤ} (X : Finset V)
    (desc : ∀ x, sqLen x=k ↔ x∈X) (sub : X ⊆ edges n p) : numSides n p k = X.card := by
  let l := (range n).filter (fun i => sqLen (edge p i) = k)
  have u : l.image (edge p)=X := by
    ext x;constructor
    · intro r;obtain ⟨i,h,rfl⟩ := mem_image.mp r
      exact (desc _).mp (mem_filter.mp h).2
    · intro r
      obtain ⟨i,h,rfl⟩ := mem_image.mp (sub r)
      exact mem_image.mpr ⟨_,mem_filter.mpr ⟨h,(desc _).mpr r⟩,rfl⟩
  change l.card=X.card
  rw [←u]
  exact (card_image_of_injOn ((edge_inj hp).mono (fun _ h => (mem_filter.mp h).1))).symm

lemma Win.target (w : Win n) : ∃ p : ℕ → V, IsConvexGon n p ∧
    (∀ q, IsConvexGon n q → area2 n p ≤ area2 n q) ∧
    numSides n p 1=4 ∧ (12≤n → numSides n p 2=4) := by
  obtain ⟨E,s,m,a,b,d,t,u,h⟩ := w
  let f := (base d).symm
  have e : f a=stdX := (base d).symm_apply_eq.mpr (baseX d).symm
  have g : f b=stdY := (base d).symm_apply_eq.mpr (baseY d).symm
  obtain ⟨p,hp,l⟩ := ((base_chart d).inv.best s).polygon
  change Minimal (E.image f).card p at hp
  change edges (E.image f).card p=E.image f at l
  rw [map_card,m] at hp l
  refine ⟨p,hp.1,hp.2,(sides hp.1 units (fun x => (shortest x).1) ?_).trans (by decide),?_⟩
  · have k : four a b ⊆ E := by
      simp only [four,insert_subset_iff,singleton_subset_iff]
      exact ⟨t.1,t.2,u.1,u.2⟩
    have r := image_subset_image (f:=f) k
    rw [l];simpa [four,units,e,g] using r
  · intro q
    obtain ⟨v,z⟩ := h (by omega)
    refine (sides hp.1 diags (fun x => (shortest x).2) ?_).trans (by decide)
    have k : four (a+b) (a-b) ⊆ E := by
      simp only [four,insert_subset_iff,singleton_subset_iff]
      exact ⟨v.1,v.2,z.1,z.2⟩
    have r := image_subset_image (f:=f) k
    rw [l];simpa [four,diags,e,g] using r

end Grid

namespace Grid
open OMA.S_oeis_a357888 Finset
variable {a b c x y u v w z : V}
variable {E F X Y Z : Finset V}
variable {R : Finset V}
variable {f : VL} {d : ℤ}

def wt (a b z : V) : ℤ := |D a z| + |D b z| + |D (a+b) z|
def score (E : Finset V) (a b : V) : ℤ := ∑ z ∈ E, wt a b z
lemma score_nn (E : Finset V) (a b : V) : 0 ≤ score E a b :=
  sum_nonneg fun _ _ => by unfold wt;positivity
lemma score_swap (E : Finset V) (a b : V) : score E a b=score E b a := by
  apply sum_congr rfl;intro x _;unfold wt;rw [add_comm a b,add_comm |D a x|]
lemma score_rot (E : Finset V) (a b : V) : score E (a+b) (-a)=score E a b := by
  apply sum_congr rfl;intro x _;unfold wt
  rw [show a+b+ -a=b by abel,dn,abs_neg];ring
lemma Chart.val (h : Chart f d) (a x : V) : |D (f a) (f x)|=|D a x| := by
  rw [h.det]
  rcases h.sign with rfl|rfl <;> simp
lemma Chart.score (h : Chart f d) (E : Finset V) (a b : V) :
    Grid.score (E.image f) (f a) (f b)=Grid.score E a b := by
  unfold Grid.score
  rw [sum_image f.injective.injOn]
  apply sum_congr rfl
  intro z _
  rw [wt,wt,← map_add,h.val,h.val,h.val]
lemma Chart.both (_h : Chart f d) (u : Grid.both E a) : Grid.both (E.image f) (f a) := by
  exact ⟨mem_image_of_mem f u.1,by rw [←map_neg];exact mem_image_of_mem f u.2⟩
lemma Chart.fits (h : Chart f d) (t : Fits E) : Fits (E.image f) := by
  obtain ⟨x,y,p,u,v,q⟩ := t
  rcases h.sign with rfl|rfl
  · refine ⟨_,_,by rw [h.det,p,one_mul],h.both u,h.both v,?_⟩
    rw [map_card];intro n
    rw [←map_add,←map_sub]
    exact ⟨h.both (q n).1,h.both (q n).2⟩
  · refine ⟨_,_,by rw [h.turn,p],h.both v,h.both u,?_⟩
    rw [map_card];intro n
    rw [add_comm,←map_add,←map_sub,←neg_sub]
    exact ⟨h.both (q n).1,h.both (q n).2.neg⟩
lemma undo (E : Finset V) (f : VL) : (E.image f).image f.symm=E := by
  rw [image_image];simp only [Function.comp_def,LinearEquiv.symm_apply_apply,image_id']
lemma Chart.low (h : Chart f d) (l : Low E) : Low (E.image f) := by
  intro x y g
  have e : (E.image f).image f.symm=E := undo E f
  rcases h.sign with rfl|rfl
  · have u := h.inv.gap g;rw [e] at u
    have w := l u
    rw [h.inv.det,one_mul] at w
    refine ⟨w.1,?_⟩
    intro z hz
    have t := h.inv.gap hz;rw [e] at t
    simpa only [h.inv.det,one_mul] using w.2 t
  · have u := h.inv.revGap g;rw [e] at u
    refine ⟨by simpa only [h.inv.turn] using (l u).1,?_⟩
    intro z hz
    have t := h.inv.revGap hz;rw [e] at t
    have w := (l t).2 u
    rw [h.inv.turn,h.inv.turn] at w
    exact w.symm

structure Bad (E : Finset V) : Prop where
  best : Best E
  size : 8≤E.card
  low : Low E
  miss : ¬Fits E
structure Center (E : Finset V) (a b : V) : Prop extends Hex (fill E) a b where
  least : ∀ x y, Hex (fill E) x y → score E a b ≤ score E x y
structure Model (E : Finset V) : Prop extends Bad E where
  center : Center E stdX stdY

lemma Bad.wide (h : Bad E) : Wide E (fill E) := h.best.wide (by have := h.size;omega)
lemma Bad.transform (h : Bad E) (t : Chart f d) : Bad (E.image f) := by
  refine ⟨t.best h.best,by rw [map_card];exact h.size,t.low h.low,?_⟩
  intro g
  apply h.miss
  have q := t.inv.fits g
  rwa [undo] at q
lemma Bad.choose (h : Bad E) : ∃ a b, Center E a b := by
  classical
  obtain ⟨x,y,m⟩ := h.wide.hex
  let P := fun i : ℕ => ∃ u v, Hex (fill E) u v ∧ (score E u v).toNat=i
  have u : ∃ i, P i := ⟨_,x,y,m,rfl⟩
  obtain ⟨a,b,g,t⟩ := Nat.find_spec u
  refine ⟨a,b,g,?_⟩
  intro r s k
  have ge := Nat.find_min' u (show P (score E r s).toNat from ⟨r,s,k,rfl⟩)
  have := score_nn E r s
  omega

lemma Chart.pair (h : Chart f d) (g : Best E) (p : Grid.both (Grid.fill E) a) :
    Grid.both (Grid.fill (E.image f)) (f a) :=
  ⟨h.fill g p.1,by rw [← map_neg];exact h.fill g p.2⟩
lemma Chart.hex (h : Chart f 1) (g : Best E) (p : Hex (Grid.fill E) a b) :
    Hex (Grid.fill (E.image f)) (f a) (f b) :=
  ⟨by rw [h.det,p.det,mul_one],h.pair g p.fst,h.pair g p.snd,
    by rw [←map_add];exact h.pair g p.diag⟩
lemma Chart.revHex (h : Chart f (-1)) (g : Best E) (p : Hex (Grid.fill E) a b) :
    Hex (Grid.fill (E.image f)) (f b) (f a) :=
  ⟨by rw [h.turn,p.det],h.pair g p.snd,h.pair g p.fst,
    by rw [add_comm,←map_add];exact h.pair g p.diag⟩
lemma Center.transform (s : Center E a b) (g : Best E) (h : Chart f 1) :
    Center (E.image f) (f a) (f b) := by
  refine ⟨h.hex g s.toHex,?_⟩
  intro x y t
  have u := h.inv.hex (h.best g) t
  rw [undo] at u
  have v := s.least (f.symm x) (f.symm y) (by simpa using u)
  rw [h.score]
  have l := h.score E (f.symm x) (f.symm y)
  rw [f.apply_symm_apply,f.apply_symm_apply] at l
  rwa [l]
lemma Center.revTransform (s : Center E a b) (g : Best E) (h : Chart f (-1)) :
    Center (E.image f) (f b) (f a) := by
  refine ⟨h.revHex g s.toHex,?_⟩
  intro x y t
  have u := h.inv.revHex (h.best g) t
  rw [undo] at u
  have v := s.least (f.symm y) (f.symm x) (by simpa using u)
  rw [score_swap _ (f b),h.score]
  have l := h.score E (f.symm y) (f.symm x)
  rw [f.apply_symm_apply,f.apply_symm_apply] at l
  rwa [score_swap _ x,l]
lemma Bad.normal (h : Bad E) : ∃ F, Model F := by
  obtain ⟨a,b,k⟩ := h.choose
  have d := (base_chart k.det).inv
  refine ⟨_,h.transform d,?_⟩
  have t := k.transform h.best d
  rw [(base k.det).symm_apply_eq.mpr (baseX k.det).symm,
      (base k.det).symm_apply_eq.mpr (baseY k.det).symm] at t
  exact t

end Grid

namespace Grid
open OMA.S_oeis_a357888 Finset
variable {a b c x y u v w z : V}
variable {E F X Y Z : Finset V}
variable {R : Finset V}

lemma Bad.hidden (s : Bad E) (ha : a ∈ fill E) (hb : b ∈ fill E) (p : D a b=1)
    (t : x=a+b) (m : x ∈ fill E) (k : x ∉ E) :
    Hole E (a+x) x b ∨ Hole E a x (x+b) := by
  obtain ⟨u,v,h⟩ := ((fill_mem s.best).mp m).resolve_left k
  have l := h.first s.best
  have r := h.last s.best
  have d := h.large
  have h2 := (s.low h.gap).1
  have f := h.eq
  rw [show D u v=2 by omega,two_smul] at f
  have c : D a x=1 := by rw [t,dr,ds,p];decide
  have e : D x b=1 := by rw [t,dl,ds,p];decide
  have g := s.best.filled
  have i : 0 ≤ D a u := by
    by_cases eq : a=u
    · rw [eq,ds]
    exact (l.before g ha eq (by omega)).le
  have j : 0 ≤ D v b := by
    by_cases eq : b=v
    · rw [eq,ds]
    exact (r.after g hb eq (by omega)).le
  have y := congrArg (fun w => D a w) f
  have y' := h.right
  simp only [dr,c] at y
  rw [t,dl,rev b v] at y'
  have u0 := basis c u
  rw [h.left,one_smul] at u0
  have v0 := basis e v
  rw [h.right,one_smul] at v0
  by_cases b0 : D a u=0
  · rw [b0,zero_smul,add_zero] at u0
    rw [show D v b=1 by omega,one_smul] at v0
    right;rw [u0,v0];exact h
  · rw [show D a u=1 by omega,one_smul] at u0
    rw [show D v b=0 by omega,zero_smul,zero_add] at v0
    left;rw [u0,v0];exact h

lemma Bad.options (s : Bad E) (ha : a ∈ E) (hb : b ∈ E) (p : D a b=1) :
    Gap E a b ∨ a+b ∈ E ∨ Hole E (a+(a+b)) (a+b) b ∨ Hole E a (a+b) (a+b+b) := by
  by_cases h : a+b ∈ fill E
  · exact .inr (or_iff_not_imp_left.mpr (s.hidden (fill_sub _ ha) (fill_sub _ hb) p rfl h))
  · exact .inl ⟨ha,hb,by omega,fun _ hz u => h
      (s.wide.mediant p (fill_sub _ hz) u (fill_sub _ ha) (fill_sub _ hb))⟩

lemma Gap.common (p : Gap R a b) (q : Gap R u v) (s : Rigid R)
    (i : arc a z b) (j : arc u z v) : u=a ∧ v=b := by
  have e : u=a := by
    by_contra ne
    rcases lt_trichotomy (D a u) 0 with t|t|t
    · exact q.clear _ p.left ((arc_sub q.pos j).1 ⟨by rw [rev u a];omega,i.1⟩)
    · rcases (s _ p.left).parallel (s _ q.left) t with l|l
      · exact ne l
      have d := j.1;rw [l,dn] at d;have := i.1;omega
    · exact p.clear _ q.left ((arc_sub p.pos i).1 ⟨t,j.1⟩)
  subst u
  exact ⟨rfl,gap_unique' q p (s.diff q.right p.right)⟩
lemma arc.split (s : Prim x) (v : arc a x b) (p : Prim z) (q : arc a z b) :
    z=x ∨ arc a z x ∨ arc x z b := by
  rcases lt_trichotomy (D z x) 0 with t|t|t
  · exact .inr (.inr ⟨by rw [rev];omega,q.2⟩)
  · rcases p.parallel s t with g|g
    · exact .inl g.symm
    have f := v.1; rw [g,dN] at f;have := q.1;omega
  exact .inr (.inl ⟨q.1,t⟩)

abbrev Gate := V × V
abbrev EmptySide := V × V × V
def Between (g : Gate) (x : V) := arc g.1 x g.2
instance btwDec (g : Gate) (x : V) : Decidable (Between g x) := by unfold Between;infer_instance

structure Board where
  pts : List V
  gates : List Gate
  holes : List EmptySide

def Guard (E : Finset V) (g : Gate) := Gap E g.1 g.2 ∧ D g.1 g.2=1
def Skipped (E : Finset V) (t : EmptySide) := Hole E t.1 t.2.1 t.2.2
structure Holds (E : Finset V) (B : Board) : Prop where
  sub : ∀ a ∈ B.pts, a ∈ E
  nd : B.pts.Nodup
  openSide : ∀ g ∈ B.gates, Guard B.pts.toFinset g
  closed : ∀ t ∈ B.holes, Skipped E t
  cover : ∀ a ∈ E, a ∉ B.pts → ∃ g ∈ B.gates, Between g a

end Grid

namespace Grid
open OMA.S_oeis_a357888 Finset
variable {a b c x y u v w z : V}
variable {E F X Y Z : Finset V}
variable {R : Finset V}
variable {B : Board} {g : Gate}

def remG (B : Board) (g : Gate) := B.gates.filter (fun e => e != g)
lemma remG_mem {k : Gate} : k ∈ remG B g ↔ k ∈ B.gates ∧ k≠g := by simp [remG]
def shut (B : Board) (g : Gate) : Board := ⟨B.pts,remG B g,B.holes⟩
def push (B : Board) (g : Gate) (x : V) (L : List Gate) (H : List EmptySide) : Board :=
  ⟨x::B.pts,L++remG B g,H++B.holes⟩
def fork (B : Board) (g : Gate) :=
  let z := g.1+g.2
  push B g z [(g.1,z),(z,g.2)] []
def skipL (B : Board) (g : Gate) :=
  let m := g.1+g.2
  let z := g.1+m
  push B g z [(g.1,z)] [(z,m,g.2)]
def skipR (B : Board) (g : Gate) :=
  let m := g.1+g.2
  let z := m+g.2
  push B g z [(z,g.2)] [(g.1,m,z)]

lemma Gap.put (p : Gap R a b) (u : arc a x b) :
    Gap (insert x R) a x ∧ Gap (insert x R) x b := by
  refine ⟨⟨mem_insert_of_mem p.left,mem_insert_self _ _,u.1,?_⟩,
    ⟨mem_insert_self _ _,mem_insert_of_mem p.right,u.2,?_⟩⟩
  · intro z hz e
    rcases mem_insert.mp hz with rfl|t
    · have := e.2;simp at this
    exact p.clear z t ((arc_sub p.pos u).1 e)
  · intro z hz e
    rcases mem_insert.mp hz with rfl|t
    · have := e.1;simp at this
    exact p.clear z t ((arc_sub p.pos u).2 e)

lemma Holds.contains (h : Holds E B) : B.pts.toFinset ⊆ E :=
  fun _ ht => h.sub _ (List.mem_toFinset.mp ht)
lemma Holds.shut (h : Holds E B) (t : Gap E g.1 g.2) : Holds E (Grid.shut B g) := by
  refine ⟨h.sub,h.nd,fun j hj => h.openSide j (remG_mem.mp hj).1,h.closed,?_⟩
  intro x hx p
  obtain ⟨k,hk,d⟩ := h.cover x hx p
  exact ⟨k,remG_mem.mpr ⟨hk,by rintro rfl;exact t.clear x hx d⟩,d⟩

lemma Holds.push (h : Holds E B) (s : Rigid E) (hg : g ∈ B.gates) (p : Between g x)
    (k : x ∈ E) {L : List Gate} {H : List EmptySide}
    (o : ∀ j ∈ L, Guard (insert x B.pts.toFinset) j)
    (r : ∀ t ∈ H, Skipped E t)
    (t : ∀ z ∈ E, Between g z → z=x ∨ ∃ j ∈ L, Between j z) : Holds E (Grid.push B g x L H) := by
  have q := (h.openSide g hg).1
  have u : x ∉ B.pts := fun e => q.clear x (List.mem_toFinset.mpr e) p
  refine ⟨?_,List.nodup_cons.mpr ⟨u,h.nd⟩,?_,?_,?_⟩
  · intro y hy
    rcases List.mem_cons.mp hy with e|e
    · rwa [e]
    exact h.sub y e
  · intro j hj
    change Guard (x::B.pts).toFinset j
    rw [List.toFinset_cons]
    rcases List.mem_append.mp hj with e|e
    · exact o j e
    obtain ⟨e,ne⟩ := remG_mem.mp e
    obtain ⟨d,l⟩ := h.openSide j e
    refine ⟨⟨mem_insert_of_mem d.left,mem_insert_of_mem d.right,d.pos,?_⟩,l⟩
    intro z hz a
    rcases mem_insert.mp hz with e|e
    · subst z
      obtain ⟨q1,q2⟩ := q.common d (fun _ hj => s _ (h.contains hj)) p a
      exact ne (Prod.ext q1 q2)
    exact d.clear _ e a
  · intro v hv
    exact (List.mem_append.mp hv).elim (r _) (h.closed _)
  intro z hz b
  change z ∉ x::B.pts at b
  simp only [List.mem_cons,not_or] at b
  obtain ⟨j,hj,arc⟩ := h.cover z hz b.2
  by_cases e : j=g
  · subst j
    obtain ⟨i,hi,w⟩ := (t _ hz arc).resolve_left b.1
    exact ⟨i,List.mem_append.mpr (.inl hi),w⟩
  exact ⟨j,List.mem_append.mpr (.inr (remG_mem.mpr ⟨hj,e⟩)),arc⟩

lemma Holds.cases (h : Holds E B) (s : Bad E) (hg : g ∈ B.gates) :
    Holds E (Grid.shut B g) ∨ Holds E (fork B g) ∨ Holds E (skipL B g) ∨ Holds E (skipR B g) := by
  obtain ⟨a,b⟩ := g
  obtain ⟨l,d⟩ := h.openSide _ hg
  change Gap _ a b at l
  change D a b=1 at d
  have p : D a (a+b)=1 := by rw [dr,ds,d];decide
  have q : D (a+b) b=1 := by rw [dl,ds,d];decide
  have s1 := s.best.rigid
  rcases s.options (h.contains l.left) (h.contains l.right) d with r|r|r|r
  · exact .inl (h.shut r)
  · have w : arc a (a+b) b := ⟨by omega,by omega⟩
    refine .inr (.inl (h.push s1 hg w r ?_ (by simp) ?_))
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro j (rfl|rfl)
      · exact ⟨(l.put w).1,p⟩
      exact ⟨(l.put w).2,q⟩
    · intro z hz t
      rcases arc.split (s1 _ r) w (s1 _ hz) t with e|e|e
      · exact .inl e
      · exact .inr ⟨(a,a+b),by simp,e⟩
      · exact .inr ⟨(a+b,b),by simp,e⟩
  · have m : D a (a+(a+b))=1 := by rw [dr,ds,p];decide
    have w : arc a (a+(a+b)) b := ⟨by omega,r.gap.pos⟩
    refine .inr (.inr (.inl (h.push s1 hg w r.gap.left ?_ ?_ ?_)))
    · simpa only [List.mem_singleton,forall_eq] using
        (show Guard (insert (a+(a+b)) B.pts.toFinset) (a,a+(a+b)) from ⟨(l.put w).1,m⟩)
    · simpa only [List.mem_singleton,forall_eq,Skipped] using r
    · intro z hz t
      refine (arc.split (s1 _ r.gap.left) w (s1 _ hz) t).imp_right ?_
      intro k
      exact ⟨_,List.mem_singleton_self _,k.resolve_right (r.gap.clear _ hz)⟩
  · have m : D (a+b+b) b=1 := by rw [dl,ds,q];decide
    have w : arc a (a+b+b) b := ⟨r.gap.pos,by omega⟩
    refine .inr (.inr (.inr (h.push s1 hg w r.gap.right ?_ ?_ ?_)))
    · simpa only [List.mem_singleton,forall_eq] using
        (show Guard (insert (a+b+b) B.pts.toFinset) (a+b+b,b) from ⟨(l.put w).2,m⟩)
    · simpa only [List.mem_singleton,forall_eq,Skipped] using r
    · intro z hz t
      refine (arc.split (s1 _ r.gap.right) w (s1 _ hz) t).imp_right ?_
      intro k
      exact ⟨_,List.mem_singleton_self _,k.resolve_left (r.gap.clear _ hz)⟩

end Grid

namespace Grid
open OMA.S_oeis_a357888 Finset
variable {a b c x y u v w z : V}
variable {E F X Y Z : Finset V}
variable {R : Finset V}
variable {B : Board} {g : Gate}

def Flat (g : Gate) (f : V → ℤ) := ∀ z, Between g z →
    f z ≤ D z g.2 * f g.1 + D g.1 z * f g.2
structure Row where
  c : ℤ
  f : V → ℤ
def Row.plus (l r : Row) : Row := ⟨l.c+r.c,fun x => l.f x+r.f x⟩
def Row.mul (k : ℤ) (l : Row) : Row := ⟨k*l.c,fun x => k*l.f x⟩
def axisRow (p : V) : Row := ⟨0,fun x => D p x⟩
structure Sound (E : Finset V) (B : Board) (r : Row) : Prop where
  nonneg : 0 ≤ r.c + ∑ x ∈ E, r.f x
  bound : ∀ g ∈ B.gates, Flat g r.f
variable {l r : Row}
lemma Sound.plus (hl : Sound E B l) (hr : Sound E B r) : Sound E B (l.plus r) := by
  constructor
  · simp only [Row.plus,sum_add_distrib]; linarith [hl.nonneg,hr.nonneg]
  intro g hg z t
  simp only [Row.plus,mul_add]
  linarith [hl.bound _ hg z t,hr.bound _ hg z t]
lemma Sound.mul (k : ℤ) (p : 0≤k) (h : Sound E B r) : Sound E B (r.mul k) := by
  constructor
  · simp only [Row.mul,←mul_sum,← mul_add];exact mul_nonneg p h.nonneg
  intro g hg z t
  simp only [Row.mul]
  apply le_trans (mul_le_mul_of_nonneg_left (h.bound _ hg z t) p)
  exact le_of_eq (by ring)
lemma affineD (d : D a b=1) (x z : V) : D x z = D z b*D x a + D a z*D x b := by
  conv_lhs => rw [← basis d z,dr,dM,dM]
lemma axis_sound (s : Wheel E) (h : Holds E B) (x : V) : Sound E B (axisRow x) := by
  constructor
  · simp only [axisRow,zero_add];rw [← dsum E (fun i=>i) x,s.bal,dr0]
  intro g hg z _
  exact (affineD (h.openSide g hg).2 x z).le

variable {L M : List V}
def charge (L : List V) (z : V) : ℤ := (L.map (fun x => W x z)).sum
def straight (a : V) (L : List V) (z : V) : ℤ := (L.map (fun x => lin a x z)).sum
lemma lin_at (a x : V) : W x a=lin a x a := by
  rw [Wsym,W,lin]
  split
  · exact rev a x
  rfl

lemma charge_eq (d : 0 < D a b) (u : ∀ x ∈ L, ¬arc a x b)
    (t : z=a ∨ z=b ∨ arc a z b) :
    charge L z + flag a z* D L.sum z = straight a L z := by
  have k (x : V) (hx : x ∈ L) : W x z + flag a z * D x z = lin a x z := by
    rcases t with e|e|e
    · subst z;simp [flag,ang_irrefl,lin_at]
    · subst z;unfold flag;rw [ite_mul,zero_mul];exact Wlin d (u x hx)
    · unfold flag;rw [ite_mul,zero_mul]
      exact Wlin e.1 (fun p => u x hx ((arc_sub d e).1 p))
  clear t u d
  induction L with
  | nil => simp [charge,straight]
  | cons x L ih =>
    have w := ih (fun y hy => k y (List.mem_cons_of_mem _ hy))
    have m := k x List.mem_cons_self
    change W x z + charge L z + flag a z*D (x+L.sum) z = lin a x z + straight a L z
    rw [dl,mul_add];omega
lemma straight_eq (d : D a b=1) (z : V) (L : List V) :
    straight a L z = D z b * straight a L a + D a z * straight a L b := by
  induction L with
  | nil => simp [straight]
  | cons x L ih =>
    have q : lin a x z = D z b * lin a x a + D a z * lin a x b := by
      unfold lin;rw [affineD d x z];split <;> ring
    change lin a x z + straight a L z =
      D z b * (lin a x a + straight a L a) + D a z * (lin a x b + straight a L b)
    rw [q,ih];ring
lemma charge_flat {L M : List V} (d : D a b=1)
    (p : ∀ x ∈ L, ¬arc a x b) (q : ∀ x ∈ M, ¬arc a x b) (e : L.sum=M.sum) :
    Flat (a,b) (fun z => charge L z - charge M z) := by
  have k (z : V) (h : z=a ∨ z=b ∨ arc a z b) :
      charge L z - charge M z = straight a L z - straight a M z := by
    rw [←charge_eq (by omega : 0 < D a b) p h,← charge_eq (by omega : 0 < D a b) q h,e]
    ring
  intro z h
  change charge L z - charge M z ≤ D z b * (charge L a-charge M a) + D a z * (charge L b-charge M b)
  rw [k z (.inr (.inr h)),k a (.inl rfl),k b (.inr (.inl rfl)), straight_eq d z L,straight_eq d z M]
  exact le_of_eq (by ring)

end Grid

namespace Grid
open OMA.S_oeis_a357888 Finset
variable {a b c x y u v w z : V}
variable {E F X Y Z : Finset V}
variable {R : Finset V}
variable {B : Board} {g : Gate}
variable {L M : List V}

def pairSum : List V → ℤ
  | [] => 0
  | x :: L => charge L x + pairSum L
lemma list_cost (p : L.Nodup) : cost L.toFinset = 2*pairSum L := by
  induction L with
  | nil => simp [cost,pairSum]
  | cons x L ih =>
    obtain ⟨u,v⟩ := List.nodup_cons.mp p
    have d : Disjoint ({x}:Finset V) L.toFinset := by simpa using u
    rw [List.toFinset_cons,insert_eq]
    change mix W _ _ = _
    rw [mix_un Wsym d]
    have k : mix W L.toFinset {x} = charge L x := by
      simp only [mix,sum_singleton,charge]
      exact sum_list _ v
    have l : mix W {x} {x}=0 := by simp [mix]
    have m : mix W L.toFinset L.toFinset = _ := ih v
    rw [l,k,m,pairSum];ring
lemma list_total (p : L.Nodup) : ∑ x ∈ L.toFinset, x = L.sum := by
  simpa using sum_list id p
lemma charge_mix (p : L.Nodup) (E : Finset V) :
    ∑ x ∈ E, charge L x = mix W E L.toFinset := by
  apply sum_congr rfl
  intro x _
  unfold charge
  rw [← sum_list _ p]
  exact sum_congr rfl fun y _ => Wsym y x
lemma primGcd (p : x.1.gcd x.2=1) : Prim x := by
  have e := Int.gcd_eq_gcd_ab x.1 x.2
  rw [p,Nat.cast_one] at e
  exact ⟨(-x.1.gcdB x.2,x.1.gcdA x.2),by simp [D,cross];linarith⟩

def MoveOK (B : Board) (L M : List V) :=
  L.Nodup ∧ M.Nodup ∧ L.length=M.length ∧ L.sum=M.sum ∧
  (∀ x ∈ L, x ∈ B.pts) ∧
  (∀ y ∈ M, y.1.gcd y.2=1 ∧ y ∉ B.pts ∧ ∀ g ∈ B.gates, ¬Between g y)
instance moveDec (B : Board) (L M : List V) : Decidable (MoveOK B L M) := by
  unfold MoveOK;infer_instance
def moveRow (L M : List V) : Row :=
  ⟨pairSum L + pairSum M - (L.map (charge M)).sum,fun z => charge M z - charge L z⟩

lemma move_valid (h : Holds E B) (s : Best E) (ok : MoveOK B L M) :
    Sound E B (moveRow L M) := by
  obtain ⟨u,v,c,t,m,z⟩ := ok
  constructor
  · have g : L.toFinset ⊆ E := fun x hx => h.sub _ (m x (List.mem_toFinset.mp hx))
    have r : Rigid M.toFinset := by
      intro x hx
      exact primGcd (z x (List.mem_toFinset.mp hx)).1
    have d : Disjoint M.toFinset (E \ L.toFinset) := by
      apply disjoint_left.mpr
      intro y hy q
      obtain ⟨_,n,w⟩ := z y (List.mem_toFinset.mp hy)
      obtain ⟨j,hj,a⟩ := h.cover y (mem_sdiff.mp q).1 n
      exact w j hj a
    have o := s.compete g r d (by rw [list_total u,list_total v,t])
      (by rw [List.toFinset_card_of_nodup u,List.toFinset_card_of_nodup v,c])
    rw [list_cost v,list_cost u,← charge_mix v, sum_list _ u] at o
    simp only [moveRow,sum_sub_distrib]
    rw [charge_mix v,charge_mix u]
    omega
  intro g hg
  obtain ⟨p,q⟩ := h.openSide g hg
  exact charge_flat q (fun x hx => (z x hx).2.2 g hg)
    (fun x hx => p.clear _ (List.mem_toFinset.mpr (m x hx))) t.symm

end Grid

namespace Grid
open OMA.S_oeis_a357888 Finset
variable {a b c x y u v w z : V}
variable {E F X Y Z : Finset V}
variable {R : Finset V}
variable {B : Board} {g : Gate}

def sameSide (t : V) (g : Gate) :=
  (0 ≤ D t g.1 ∧ 0 ≤ D t g.2) ∨ (D t g.1 ≤ 0 ∧ D t g.2 ≤ 0)
instance sideDec (t : V) (g : Gate) : Decidable (sameSide t g) := by unfold sameSide;infer_instance

lemma abs_line {t : V} (p : 0≤D z b) (q : 0≤D a z) (d : D a b=1)
    (h : sameSide t (a,b)) : |D t z| = D z b * |D t a| + D a z * |D t b| := by
  rw [affineD d]
  rcases h with ⟨r,s⟩|⟨r,s⟩
  · rw [abs_of_nonneg r,abs_of_nonneg s,abs_of_nonneg (add_nonneg (mul_nonneg p r) (mul_nonneg q s))]
  · rw [abs_of_nonpos r,abs_of_nonpos s,
      abs_of_nonpos (add_nonpos (mul_nonpos_of_nonneg_of_nonpos p r) (mul_nonpos_of_nonneg_of_nonpos q s))]
    ring
lemma abs_le_line (p : 0≤D z b) (q : 0≤D a z) (d : D a b=1)
    (t : V) : |D t z| ≤ D z b * |D t a| + D a z * |D t b| := by
  rw [affineD d]
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul,abs_mul,abs_of_nonneg p,abs_of_nonneg q])
def ready (B : Board) (x : V) := x ∈ B.pts ∨ ∃ t ∈ B.holes, t.2.1=x
instance readyDec (B : Board) (x : V) : Decidable (ready B x) := by unfold ready;infer_instance
def WeighOK (B : Board) (u v : V) :=
  D u v=1 ∧ ready B u ∧ ready B (-u) ∧ ready B v ∧ ready B (-v) ∧ ready B (u+v) ∧ ready B (-(u+v)) ∧
    ∀ g ∈ B.gates, sameSide stdX g ∧ sameSide stdY g ∧ sameSide (stdX+stdY) g
instance weighDec (B : Board) (u v : V) : Decidable (WeighOK B u v) := by unfold WeighOK;infer_instance
def weightRow (u v : V) : Row := ⟨0,fun z => wt u v z - wt stdX stdY z⟩
lemma Holds.ready (h : Holds E B) (s : Best E) (p : Grid.ready B x) : x ∈ fill E := by
  rcases p with t|⟨j,hj,rfl⟩
  · exact fill_sub _ (h.sub _ t)
  · exact (Hole.mem (h.closed _ hj) s)
lemma weight_valid (h : Holds E B) (s : Model E) (p : WeighOK B u v) :
    Sound E B (weightRow u v) := by
  obtain ⟨d,u1,u2,v1,v2,w1,w2,all⟩ := p
  constructor
  · have m := s.center.least u v ⟨d,⟨h.ready s.best u1,h.ready s.best u2⟩,
      ⟨h.ready s.best v1,h.ready s.best v2⟩,h.ready s.best w1,h.ready s.best w2⟩
    simp only [weightRow,sum_sub_distrib,zero_add]
    exact sub_nonneg.mpr m
  intro g hg z k
  have t := (h.openSide _ hg).2
  obtain ⟨a,b,c⟩ := all _ hg
  have pos := k.1.le;have q := k.2.le
  have l := abs_le_line q pos t
  simp only [weightRow,wt]
  have ea := abs_line q pos t a
  have eb := abs_line q pos t b
  have ec := abs_line q pos t c
  linarith only [l u,l v,l (u+v),ea,eb,ec]

end Grid

namespace Grid
open OMA.S_oeis_a357888 Finset
variable {a b c x y u v w z : V}
variable {E F X Y Z : Finset V}
variable {R : Finset V}
variable {B : Board} {g : Gate}

def Corner (B : Board) (a b : V) :=
  D a b=1 ∧ a∈B.pts ∧ -a∈B.pts ∧ b∈B.pts ∧ -b∈B.pts
instance cornerDec (B : Board) (a b : V) : Decidable (Corner B a b) := by unfold Corner;infer_instance
def Four (B : Board) := ∃ a ∈ B.pts, ∃ b ∈ B.pts, Corner B a b
instance fourDec (B : Board) : Decidable (Four B) := by unfold Four;infer_instance
def Need (B : Board) :=
  max (if B.pts.sum=0 then 0 else 1) ((if Four B then 12 else 8)-B.pts.length)
def Full (B : Board) (a b : V) := Corner B a b ∧ a+b ∈ B.pts ∧ -(a+b) ∈ B.pts ∧
    a-b ∈ B.pts ∧ -(a-b) ∈ B.pts
instance fullDec (B : Board) (a b : V) : Decidable (Full B a b) := by unfold Full;infer_instance
lemma Holds.frame (h : Holds E B) (s : Model E) (t : Full B a b) : False := by
  obtain ⟨⟨d,u,v,w,x⟩,i,j,k,l⟩ := t
  exact s.miss ⟨a,b,d,⟨h.sub _ u,h.sub _ v⟩,⟨h.sub _ w,h.sub _ x⟩,
    fun _ => ⟨⟨h.sub _ i,h.sub _ j⟩,h.sub _ k,h.sub _ l⟩⟩
lemma Holds.need (h : Holds E B) (s : Model E) :
    Need B ≤ (E \ B.pts.toFinset).card := by
  have e := card_le_card h.contains
  rw [Need,card_sdiff_of_subset h.contains]
  apply max_le
  · split
    · omega
    next n =>
      have lt : B.pts.toFinset.card ≠ E.card := by
        intro t
        have q := eq_of_subset_of_card_le h.contains t.ge
        have v := list_total h.nd
        rw [q,s.best.1.bal] at v
        exact n v.symm
      omega
  rw [List.toFinset_card_of_nodup h.nd]
  split
  next k =>
    obtain ⟨a,_,b,_,d,i,j,k,l⟩ := k
    by_contra! bad
    exact s.miss ⟨a,b,d,⟨h.sub _ i,h.sub _ j⟩,⟨h.sub _ k,h.sub _ l⟩,fun f => by omega⟩
  next => have := s.size;omega

def DoubleHole (B : Board) := ∃ x ∈ B.holes, ∃ y ∈ B.holes, x.2.2=y.1
instance doubleDec (B : Board) : Decidable (DoubleHole B) := by unfold DoubleHole;infer_instance
lemma Holds.no_double (h : Holds E B) (s : Bad E) (d : DoubleHole B) : False := by
  obtain ⟨x,hx,y,hy,e⟩ := d
  have p : Hole E x.1 x.2.1 x.2.2 := h.closed x hx
  have q : Hole E y.1 y.2.1 y.2.2 := h.closed y hy
  have pg := p.gap; have pl := p.large
  rw [e] at pg pl
  have := (s.low pg).2 q.gap
  have := q.large;omega

def Stops (B : Board) (r : Row) (k : ℕ) :=
  (∀ g ∈ B.gates, r.f g.1 ≤ 0 ∧ r.f g.2 ≤ 0 ∧ r.f g.1 + r.f g.2 ≤ -(k : ℤ)) ∧
  r.c + (B.pts.map r.f).sum < if k=0 then 0 else (k:ℤ)*Need B
instance stopsDec (B : Board) (r : Row) (k : ℕ) : Decidable (Stops B r k) := by
  unfold Stops;infer_instance
lemma Sound.stop {r : Row} {k : ℕ} (hr : Sound E B r) (h : Holds E B) (s : Model E)
    (w : Stops B r k) : False := by
  have le (z : V) (t : z ∈ E \ B.pts.toFinset) : r.f z ≤ -(k:ℤ) := by
    obtain ⟨u,v⟩ := mem_sdiff.mp t
    obtain ⟨g,p,q⟩ := h.cover z u (by simpa using v)
    obtain ⟨m,n,o⟩ := w.1 g p
    have l := mul_le_mul_of_nonpos_right (show 1 ≤ D z g.2 by exact q.2) m
    have j := mul_le_mul_of_nonpos_right (show 1 ≤ D g.1 z by exact q.1) n
    simp only [one_mul] at l j
    exact (hr.bound g p z q).trans ((add_le_add l j).trans o)
  have a := sum_le_sum le
  rw [sum_const,nsmul_eq_mul] at a
  have b := hr.nonneg
  have e : ∑ x ∈ E, r.f x = (B.pts.map r.f).sum + ∑ x ∈ E \ B.pts.toFinset, r.f x := by
    rw [← sum_list _ h.nd,← sum_union disjoint_sdiff_self_right,union_sdiff_of_subset h.contains]
  rw [e] at b
  have l := w.2
  rw [show (if k=0 then (0:ℤ) else (k:ℤ)*Need B) = k*(Need B:ℤ) by by_cases q : k=0 <;> simp [q]] at l
  have u := h.need s
  have t := mul_le_mul_of_nonneg_left (show (Need B:ℤ)≤(E \ B.pts.toFinset).card by exact_mod_cast u)
    (Int.natCast_nonneg k)
  linarith only [a,b,l,t]

end Grid

namespace Grid
open OMA.S_oeis_a357888 Finset
variable {a b c x y u v w z : V}
variable {E F X Y Z : Finset V}
variable {R : Finset V}
variable {B : Board} {g : Gate}

def oct (n : ℕ) : V := ((n%64:ℕ)- (32:ℤ),(n/64%64:ℕ)- (32:ℤ))
def atVec (n i : ℕ) : V := oct (n / (4096 ^ i))
def ruleL (n : ℕ) := if n%4=1 then [atVec n 1,atVec n 2] else [atVec n 1,atVec n 2,atVec n 3]
def ruleR (n : ℕ) := if n%4=1 then [atVec n 3,atVec n 4] else [atVec n 4,atVec n 5,atVec n 6]
def ruleRow (n : ℕ) : Row :=
  let k : ℤ := ((n/4%1024:ℕ) : ℤ)
  if n%4=0 then (weightRow (atVec n 1) (atVec n 2)).mul k
  else (moveRow (ruleL n) (ruleR n)).mul k
def ruleCheck (B : Board) (n : ℕ) : Bool :=
  if n%4=0 then decide (WeighOK B (atVec n 1) (atVec n 2))
  else decide (MoveOK B (ruleL n) (ruleR n))
lemma rule_sound {n : ℕ} (h : Holds E B) (s : Model E)
    (p : ruleCheck B n=true) : Sound E B (ruleRow n) := by
  unfold ruleCheck at p;unfold ruleRow;dsimp only
  split_ifs at p ⊢
  · exact Sound.mul _ (by positivity) (weight_valid h s (of_decide_eq_true p))
  · exact Sound.mul _ (by positivity) (move_valid h s.best (of_decide_eq_true p))

def totalRow (v : V) (rules : List ℕ) :=
  rules.foldr (fun n q => (ruleRow n).plus q) (axisRow v)
lemma total_ok {rules : List ℕ} (v : V) (h : Holds E B) (s : Model E)
    (p : rules.all (ruleCheck B) = true) : Sound E B (totalRow v rules) := by
  induction rules with
  | nil => exact axis_sound s.best.1 h v
  | cons t L ih =>
    rw [List.all_cons,Bool.and_eq_true] at p
    exact (rule_sound h s p.1).plus (ih p.2)

def axisCode (n : ℕ) : V :=
  (((n / 4096 % 4096 : ℕ) : ℤ) - 2048,((n / 16777216 % 4096 : ℕ) : ℤ) - 2048)
def checkEnd (B : Board) (n : ℕ) (rules : List ℕ) : Bool :=
  if n=0 then decide (DoubleHole B)
  else if n%2=1 then decide (Full B (oct (n / 2)) (oct (n / 8192)))
  else (rules.all (ruleCheck B)) &&
    decide (Stops B (totalRow (axisCode n) rules) (n/2%2048-1))

def Reject (B : Board) : Prop := ∀ E : Finset V, Model E → Holds E B → False
lemma checkEnd_ok {n : ℕ} {rules : List ℕ} (p : checkEnd B n rules = true) : Reject B := by
  intro E s h
  unfold checkEnd at p;split_ifs at p
  · exact h.no_double s.toBad (of_decide_eq_true p)
  · exact h.frame s (of_decide_eq_true p)
  rw [Bool.and_eq_true] at p
  exact (total_ok _ h s p.1).stop h s (of_decide_eq_true p.2)

inductive Decision where
  | e (n : ℕ) (w : List ℕ)
  | b (i : ℕ) (t0 t1 t2 t3 : Decision)

def check : Decision → Board → Bool
  | .e n l,B => checkEnd B n l
  | .b i t₀ t₁ t₂ t₃,B =>
    match B.gates[i]? with
    | none => false
    | some g => check t₀ (shut B g) && check t₁ (fork B g) &&
        check t₂ (skipL B g) && check t₃ (skipR B g)
lemma certify {t : Decision} (p : check t B=true) : Reject B := by
  induction t generalizing B with
  | e n w => exact checkEnd_ok (n:=n) (rules:=w) p
  | b i t0 t1 t2 t3 a b c d =>
    intro E s h
    rw [check] at p
    split at p
    · contradiction
    next g eg =>
      simp only [Bool.and_eq_true] at p
      rcases h.cases s.toBad (List.mem_of_getElem? eg) with u|u|u|u
      · exact a p.1.1.1 E s u
      · exact b p.1.1.2 E s u
      · exact c p.1.2 E s u
      · exact d p.2 E s u

end Grid

namespace Grid
open OMA.S_oeis_a357888 Finset
variable {a b c x y u v w z : V}
variable {E F X Y Z : Finset V}
variable {R : Finset V}
variable {B : Board} {g : Gate}

variable {C : Board} {f : VL} {d : ℤ}
def mapGate (f : VL) (d : ℤ) (g : Gate) : Gate :=
  if d=1 then (f g.1,f g.2) else (f g.2,f g.1)
def mapHole (f : VL) (d : ℤ) (t : EmptySide) : EmptySide :=
  if d=1 then (f t.1, f t.2.1, f t.2.2) else (f t.2.2,f t.2.1,f t.1)
def moveBoard (f : VL) (d : ℤ) (B : Board) : Board :=
  ⟨B.pts.map f,B.gates.map (mapGate f d),B.holes.map (mapHole f d)⟩

lemma Holds.map (h : Holds E B) (t : Chart f d) : Holds (E.image f) (moveBoard f d B) := by
  have e : (B.pts.map f).toFinset=B.pts.toFinset.image f := by ext;simp
  refine ⟨?_,h.nd.map f.injective,?_,?_,?_⟩
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    exact mem_image_of_mem f (h.sub _ hx)
  · intro j hj
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
    obtain ⟨u,v⟩ := h.openSide k hk
    simp only [Guard,moveBoard,e]
    rcases t.sign with rfl|rfl
    · simp only [mapGate,↓reduceIte,t.det,one_mul,v,and_true];exact t.gap u
    · have q := t.revGap u
      have l := t.turn k.1 k.2
      simpa [mapGate,l,v] using (show Gap _ (f k.2) (f k.1) ∧ D (f k.2) (f k.1)=1 from ⟨q,l.trans v⟩)
  · intro j hj
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
    have u := h.closed k hk
    rcases t.sign with rfl|rfl
    · exact t.hole u
    · exact t.revHole u
  intro y hy ny
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨j,hj,p⟩ := h.cover x hx (fun m => ny (List.mem_map.mpr ⟨x,m,rfl⟩))
  refine ⟨_,List.mem_map.mpr ⟨j,hj,rfl⟩,?_⟩
  rcases t.sign with rfl|rfl
  · simpa [mapGate,Between,arc,t.det] using p
  · change 0 < D (f j.2) (f x) ∧ 0 < D (f x) (f j.1)
    rw [t.turn,t.turn];exact ⟨p.2,p.1⟩

def rotation : VL := base (show D (stdX+stdY) (-stdX)=1 by decide)
lemma rot_chart : Chart rotation 1 := base_chart _
lemma Model.rotate (h : Model E) : Model (E.image rotation) := by
  have cx : rotation (-stdY) = stdX := by decide +kernel
  have cy : rotation (stdX+stdY)=stdY := by decide +kernel
  have e : Center E (-stdY) (stdX+stdY) := by
    have u := h.center.toHex.swap.neg
    rw [neg_neg] at u
    refine ⟨u,?_⟩
    intro a b v
    have t := score_rot E (-stdY) (stdX+stdY)
    rw [neg_neg,show -stdY+(stdX+stdY)=stdX by abel] at t
    rw [←t]
    exact h.center.least _ _ v
  have k := e.transform h.best rot_chart
  rw [cx,cy] at k
  exact ⟨h.toBad.transform rot_chart,k⟩
lemma Model.swap (h : Model E) : Model (E.image mirror) :=
  ⟨h.toBad.transform mir,h.center.revTransform h.best mir⟩

def cycleBoard : ℕ → Board → Board
  | 0,B => B
  | k+1,B => cycleBoard k (moveBoard rotation 1 B)
def act (n : ℕ) (B : Board) :=
  cycleBoard (n%6) (if n<6 then B else moveBoard mirror (-1) B)
lemma Reject.cycle {k : ℕ} (p : Reject (cycleBoard k B)) : Reject B := by
  induction k generalizing B with
  | zero => exact p
  | succ k ih =>
    intro E s h
    exact ih p _ s.rotate (h.map rot_chart)
lemma Reject.act {k : ℕ} (p : Reject (Grid.act k B)) : Reject B := by
  unfold Grid.act at p
  have g := p.cycle
  split at g
  · exact g
  intro E s h
  exact g _ s.swap (h.map mir)

def agrees (B C : Board) := B.pts.Perm C.pts ∧ B.gates.Perm C.gates ∧ B.holes.Perm C.holes
instance agreesDec (B C : Board) : Decidable (agrees B C) := by unfold agrees;infer_instance
lemma Reject.perm (s : Reject C) (e : agrees B C) : Reject B := by
  intro E m h
  obtain ⟨a,b,c⟩ := e
  have eq : B.pts.toFinset=C.pts.toFinset := by ext;simp only [List.mem_toFinset,a.mem_iff]
  refine s E m ⟨fun _ hx => h.sub _ (a.mem_iff.mpr hx),a.nodup_iff.mp h.nd,?_,
    fun _ hx => h.closed _ (c.mem_iff.mpr hx),?_⟩
  · intro g hg;rw [←eq]
    exact h.openSide _ (b.mem_iff.mpr hg)
  · intro x hx t
    obtain ⟨g,i,j⟩ := h.cover _ hx (fun q => t (a.mem_iff.mp q))
    exact ⟨g,b.mem_iff.mp i,j⟩
lemma viaSym {B C : Board} (i : ℕ) (s : Reject C)
    (q : agrees (act i B) C) : Reject B := (s.perm q).act

end Grid

namespace Grid
open OMA.S_oeis_a357888 Finset
variable {a b c x y u v w z : V}
variable {E F X Y Z : Finset V}
variable {R : Finset V}
variable {B : Board} {g : Gate}

abbrev Digit := Fin 3
abbrev Mark := V × List EmptySide
abbrev Keys := Digit × Digit × Digit × Digit × Digit × Digit
def paint (a b : V) (i : Digit) : Mark :=
  if i=0 then (a+b,[])
  else if i=1 then (a+(a+b),[(a+(a+b),a+b,b)])
  else (a+b+b,[(a,a+b,a+b+b)])
def HoldsMark (E : Finset V) (x : Mark) := x.1∈E ∧ ∀ h ∈ x.2, Skipped E h
lemma Bad.mark (h : Bad E) (p : a ∈ fill E) (q : b ∈ fill E) (t : x ∈ fill E)
    (d : D a b=1) (l : x=a+b) : ∃ i, HoldsMark E (paint a b i) := by
  subst x
  by_cases r : a+b ∈ E
  · exact ⟨0,r,by simp [paint]⟩
  rcases h.hidden p q d rfl t r with s|s
  · exact ⟨1,s.gap.left,by simp [paint,Skipped,s]⟩
  · exact ⟨2,s.gap.right,by simp [paint,Skipped,s]⟩
lemma mark_ne {i : Digit} (p : HoldsMark E (paint a b i)) (k : i≠0) : a+b ∉ E := by
  have h := p.2
  by_cases m : i=1
  · simp [paint,m,Skipped] at h
    exact h.missing
  · simp [paint,k,m,Skipped] at h
    exact h.missing
lemma Bad.separate (s : Bad E) {i j : Digit} (p : HoldsMark E (paint a b i))
    (q : HoldsMark E (paint x y j)) (u : a+b=x) (v : x+y=b) : i=0 ∨ j=0 := by
  by_contra! r
  have m := mark_ne p r.1
  have n := mark_ne q r.2
  have k := p.2;have o := q.2
  by_cases t : i=1
  · simp [paint,t,Skipped] at k
    exact n (v.symm ▸ k.gap.right)
  by_cases t2 : j=1
  · simp [paint,r.1,t,t2,Skipped] at k o
    have g := o.gap;have d := o.large
    rw [v,←u] at g d
    have := (s.low k.gap).2 g
    have := k.large;omega
  · simp [paint,r.2,t2,Skipped] at o
    exact m (u.symm ▸ o.gap.left)

def marks : Keys → List Mark
  | (i,j,k,l,m,n) =>
    let a := stdX
    let b := stdY
    let c := a+b
    [paint (-b) c i,paint a b j,paint c (-a) k,paint b (-c) l,paint (-a) (-b) m,paint (-c) a n]
def admissible : Keys → Prop
  | (i,j,k,l,m,n) => (i=0 ∨ j=0) ∧ (j=0 ∨ k=0) ∧ (k=0 ∨ l=0) ∧ (l=0 ∨ m=0) ∧
    (m=0 ∨ n=0) ∧ (n=0 ∨ i=0)
instance admissibleDec (t : Keys) : Decidable (admissible t) := by
  obtain ⟨i,j,k,l,m,n⟩ := t
  unfold admissible;dsimp only;infer_instance
lemma Model.labels (s : Model E) :
    ∃ t : Keys, admissible t ∧ ∀ x ∈ marks t, HoldsMark E x := by
  have p := s.center.fst
  have q := s.center.snd
  have r := s.center.diag
  obtain ⟨i,h⟩ := s.toBad.mark q.2 r.1 p.1 (by decide) (by decide)
  obtain ⟨j,u⟩ := s.toBad.mark p.1 q.1 r.1 (by decide) rfl
  obtain ⟨k,v⟩ := s.toBad.mark r.1 p.2 q.1 (by decide) (by decide)
  obtain ⟨l,w⟩ := s.toBad.mark q.1 r.2 p.2 (by decide) (by decide)
  obtain ⟨m,x⟩ := s.toBad.mark p.2 q.2 r.2 (by decide) (by decide)
  obtain ⟨n,y⟩ := s.toBad.mark r.2 p.1 q.2 (by decide) (by decide)
  refine ⟨(i,j,k,l,m,n),⟨s.toBad.separate h u (by decide) (by decide),
    s.toBad.separate u v (by decide) (by decide),s.toBad.separate v w (by decide) (by decide),
    s.toBad.separate w x (by decide) (by decide),s.toBad.separate x y (by decide) (by decide),
    s.toBad.separate y h (by decide) (by decide)⟩,?_⟩
  simp only [marks,List.forall_mem_cons,List.not_mem_nil]
  exact ⟨h,u,v,w,x,y,fun _ f => f.elim⟩
def initial (t : Keys) : Board :=
  let M := marks t
  let S := M.map Prod.fst
  ⟨S,(S.zip (S.drop 1 ++ S.take 1)).filter (fun g => D g.1 g.2 == 1),M.flatMap Prod.snd⟩

end Grid

namespace Grid
open OMA.S_oeis_a357888 Finset
variable {a b c x y u v w z : V}
variable {E F X Y Z : Finset V}
variable {R : Finset V}
variable {B : Board} {g : Gate}

instance coneDec (a x b : V) : Decidable (cone a x b) := by unfold cone;infer_instance
def basic (B : Board) (a b : V) := (a,b) ∈ B.gates ∨
    ∃ t ∈ B.holes, cone t.1 a t.2.2 ∧ cone t.1 b t.2.2
instance basicDec (B : Board) (a b : V) : Decidable (basic B a b) := by
  unfold basic;infer_instance
def sector (B : Board) (a b : V) := D a b=1 ∧
  (basic B a b ∨ a+b ∈ B.pts ∧ basic B a (a+b) ∧ basic B (a+b) b)
instance sectorDec (B : Board) (a b : V) : Decidable (sector B a b) := by
  unfold sector;infer_instance
def legal (B : Board) :=
  let a:=stdX
  let b:=stdY
  B.pts.Nodup ∧
    (∀ g ∈ B.gates, g.1 ∈ B.pts ∧ g.2 ∈ B.pts ∧ D g.1 g.2=1 ∧ ∀ z ∈ B.pts, ¬Between g z) ∧
    (∀ z ∈ six a b, ready B z) ∧
    sector B a (a+b) ∧ sector B (a+b) b ∧ sector B b (-a) ∧ sector B (-a) (-(a+b)) ∧
    sector B (-(a+b)) (-b) ∧ sector B (-b) a
instance legalDec (B : Board) : Decidable (legal B) := by
  unfold legal;dsimp only;infer_instance

lemma initial_valid {t : Keys} (s : Model E) (m : ∀ x ∈ marks t, HoldsMark E x)
    (k : legal (initial t)) : Holds E (initial t) := by
  let B := initial t
  have sub (a : V) (h : a ∈ B.pts) : a∈E := by
    obtain ⟨x,p,rfl⟩ := List.mem_map.mp h
    exact (m x p).1
  have cl (u : EmptySide) (h : u ∈ B.holes) : Hole E u.1 u.2.1 u.2.2 := by
    obtain ⟨x,p,w⟩ := List.mem_flatMap.mp h
    exact (m x p).2 _ w
  obtain ⟨nd,g,cs,s0,s1,s2,s3,s4,s5⟩ := k
  refine ⟨sub,nd,?_,cl,?_⟩
  · intro v hv
    obtain ⟨a,b,d,q⟩ := g _ hv
    exact ⟨⟨List.mem_toFinset.mpr a,List.mem_toFinset.mpr b,by omega,
      fun _ h => q _ (List.mem_toFinset.mp h)⟩,d⟩
  intro z hz no
  have m0 : z ∉ six stdX stdY := by
    intro p
    rcases cs z p with h|⟨u,hu,e⟩
    · exact no h
    exact (cl _ hu).missing (e.symm ▸ hz)
  have b0 {x y : V} (p : 0 < D x y) (r : basic B x y) (d : arc x z y) :
      ∃ v ∈ B.gates, Between v z := by
    rcases r with h|⟨u,hu,x1,y1⟩
    · exact ⟨_,h,d⟩
    have l := (cl _ hu).gap
    exact (l.clear z hz (cone.interior l.pos x1 y1 d p)).elim
  have b1 {x y : V} (r : sector B x y) (d : arc x z y) :
      ∃ v ∈ B.gates, Between v z := by
    rcases r with ⟨k,r|⟨u,v,w⟩⟩
    · exact b0 (by omega : 0<D x y) r d
    have m : arc x (x+y) y :=
      ⟨by rw [dr,ds,k];decide,by rw [dl,ds,k];decide⟩
    rcases arc.split (s.best.rigid _ (sub _ u)) m (s.best.rigid _ hz) d with e|e|e
    · exact (no (e.symm ▸ u)).elim
    · exact b0 m.1 v e
    · exact b0 m.2 w e
  rcases sectors s.best.filled s.center.toHex (fill_sub E hz) m0 with p|p|p|p|p|p
  · exact b1 s0 p
  · exact b1 s1 p
  · exact b1 s2 p
  · exact b1 s3 p
  · exact b1 s4 p
  · exact b1 s5 p

def SolvesKey (t : Keys) := legal (initial t) ∧ Reject (initial t)
def Includes (U : List Keys) :=
  ∀ i j k l m n : Digit, admissible (i,j,k,l,m,n) → (i,j,k,l,m,n) ∈ U
instance incDec (U : List Keys) : Decidable (Includes U) := by unfold Includes;infer_instance
theorem table_low {U : List Keys} (keys : Includes U) (wins : ∀ t ∈ U, SolvesKey t) : LowResult := by
  intro E s h l
  by_contra nw
  obtain ⟨F,m⟩ := Bad.normal (E:=E) ⟨s,h,l,nw⟩
  obtain ⟨⟨i,j,k,p,q,r⟩,t,y⟩ := m.labels
  obtain ⟨a,b⟩ := wins _ (keys _ _ _ _ _ _ t)
  exact b F m (initial_valid m y a)

end Grid

namespace Grid
open OMA.S_oeis_a357888 Finset
variable {a b c x y u v w z : V}
variable {E F X Y Z : Finset V}
variable {R : Finset V}
variable {B : Board} {g : Gate}

def child (B : Board) (i j : ℕ) : Board :=
  let g := B.gates[i]?.getD (0,0)
  if j=0 then shut B g else if j=1 then fork B g else if j=2 then skipL B g else skipR B g
lemma divide {B : Board} (i : ℕ) (u : i < B.gates.length)
    (t0 : Reject (child B i 0)) (t1 : Reject (child B i 1))
    (t2 : Reject (child B i 2)) (t3 : Reject (child B i 3)) : Reject B := by
  intro E s h
  simp only [child,List.getElem?_eq_getElem u,Option.getD_some] at t0 t1 t2 t3
  rcases h.cases s.toBad (List.getElem_mem u) with p|p|p|p
  · exact t0 E s p
  · exact t1 E s p
  · exact t2 E s p
  · exact t3 E s p
lemma collect {u : Keys} {U : List Keys} (h : legal (initial u)) (t : Reject (initial u))
    (s : ∀ x ∈ U, SolvesKey x) : ∀ x ∈ u::U, SolvesKey x := by
  rw [List.forall_mem_cons];exact ⟨⟨h,t⟩,s⟩
lemma exhausted : ∀ x ∈ ([] : List Keys), SolvesKey x := by simp

end Grid

namespace Grid
-- PLift packages checked subtrees as data, so Lean can process them in sequence.
def s0 := initial (0,0,0,0,0,0)
def s1 := child s0 0 0
def s2 := child s1 0 0
def s8 := child s2 0 1
def s9 := child s8 2 0
def s10 := child s9 2 0
def s13 := child s10 2 2
def t13 : PLift (Reject s13) := ⟨certify (t:=(.b 1 (.e 34351353858 []) (.e 34334572546 [35962097668]) (.e 34334572546 [35962097668]) (.e 34334576642 []))) (by decide +kernel)⟩
def t10 : PLift (Reject s10) := ⟨divide 2 (by decide +kernel) (certify (t:=(.e 34351349762 [])) (by decide +kernel)) (certify (t:=(.e 17567811 [])) (by decide +kernel)) t13.down (viaSym 9 t13.down (by decide +kernel))⟩
def s19 := child s9 2 1
def s20 := child s19 4 0
def t20 : PLift (Reject s20) := ⟨certify (t:=(.e 34351349762 [])) (by decide +kernel)⟩
def s21 := child s19 4 1
def t21 : PLift (Reject s21) := ⟨certify (t:=(.e 17567811 [])) (by decide +kernel)⟩
def s22 := child s19 4 2
def t22 : PLift (Reject s22) := ⟨certify (t:=(.b 3 (.e 34334576642 []) (.e 34334572546 [35962097668]) (.e 34334572546 [35962097668]) (.e 34334576642 []))) (by decide +kernel)⟩
def s27 := child s19 4 3
set_option maxHeartbeats 1400000 in
def t27 : PLift (Reject s27) := ⟨certify (t:=(.b 0 (.b 2 (.e 34351353858 []) (.e 34351349762 []) (.e 34351349762 []) (.e 34351349762 [])) (.e 34368126978 [567869271044648965]) (.e 34368126978 [550422219495174149]) (.e 0 []))) (by decide +kernel)⟩
def t19 : PLift (Reject s19) := ⟨divide 4 (by decide +kernel) t20.down t21.down t22.down t27.down⟩
def s36 := child s9 2 2
def s37 := child s36 3 0
def t37 : PLift (Reject s37) := ⟨certify (t:=(.e 34351349762 [])) (by decide +kernel)⟩
def s38 := child s36 3 1
def t38 : PLift (Reject s38) := ⟨certify (t:=(.e 17567811 [])) (by decide +kernel)⟩
def s39 := child s36 3 2
def t39 : PLift (Reject s39) := ⟨certify (t:=(.e 34334580738 [567873460702154757])) (by decide +kernel)⟩
def t36 : PLift (Reject s36) := ⟨divide 3 (by decide +kernel) t37.down t38.down t39.down (certify (t:=(.e 0 [])) (by decide +kernel))⟩
def s41 := child s9 2 3
def s42 := child s41 3 0
def t42 : PLift (Reject s42) := ⟨certify (t:=(.e 34351349762 [])) (by decide +kernel)⟩
def s43 := child s41 3 1
def t43 : PLift (Reject s43) := ⟨certify (t:=(.e 17567811 [])) (by decide +kernel)⟩
def s45 := child s41 3 3
def t45 : PLift (Reject s45) := ⟨certify (t:=(.b 0 (.e 34334580738 [567869131391635461]) (.e 34368126978 [567864872997875717]) (.e 34368126978 [550422219495174149]) (.e 0 []))) (by decide +kernel)⟩
def t41 : PLift (Reject s41) := ⟨divide 3 (by decide +kernel) t42.down t43.down (certify (t:=(.e 34334580738 [567869131391635461])) (by decide +kernel)) t45.down⟩
def t9 : PLift (Reject s9) := ⟨divide 2 (by decide +kernel) t10.down t19.down t36.down t41.down⟩
def s50 := child s8 2 1
def s51 := child s50 4 0
def s54 := child s51 4 2
def t54 : PLift (Reject s54) := ⟨certify (t:=(.e 34334572546 [35962097668])) (by decide +kernel)⟩
def s55 := child s51 4 3
def s57 := child s55 0 1
def s58 := child s57 3 0
def s59 := child s58 0 0
def s61 := child s59 0 1
def s62 := child s61 0 0
def s64 := child s62 1 1
def s65 := child s64 1 0
def s67 := child s65 0 1
def s68 := child s67 1 0
def s70 := child s68 0 1
def s71 := child s70 1 0
set_option maxHeartbeats 1400000 in
def t71 : PLift (Reject s71) := ⟨certify (t:=(.b 0 (.e 34368110594 [35962097672,567882533921222661]) (.b 2 (.e 34351349762 []) (.b 5 (.b 4 (.e 34368131074 []) (.b 0 (.b 0 (.e 34368131074 []) (.e 34368126978 [601940731058053125]) (.e 34368126978 [601668052174884869]) (.e 34368126978 [601945060385345541])) (.e 34368126978 [602222206034767877]) (.e 34368126978 [602508010338775045]) (.e 34368126978 [602512339666067461])) (.e 34368126978 [602222206034767877]) (.e 34368126978 [601940731058053125])) (.e 34368110594 [35962097672,567882533937995781]) (.e 34368110594 [35962097672,567886863265288197]) (.e 34368126978 [35962097668,567882259009753093])) (.e 34368126978 [550422219562266629]) (.e 34368126978 [568999569048600581])) (.e 34368126978 [567873188038283269]) (.e 34368126978 [567868583849840645]))) (by decide +kernel)⟩
def t70 : PLift (Reject s70) := ⟨divide 1 (by decide +kernel) t71.down (certify (t:=(.e 34368126978 [567868721288802309])) (by decide +kernel)) (certify (t:=(.e 34368126978 [547602385442512901])) (by decide +kernel)) (certify (t:=(.e 34368126978 [548728422872199173])) (by decide +kernel))⟩
def t68 : PLift (Reject s68) := ⟨divide 0 (by decide +kernel) (certify (t:=(.e 34368110594 [35962097672,567882533921222661])) (by decide +kernel)) t70.down (certify (t:=(.e 34368126978 [567873256757764101])) (by decide +kernel)) (certify (t:=(.e 34368126978 [567868721288802309])) (by decide +kernel))⟩
def t67 : PLift (Reject s67) := ⟨divide 1 (by decide +kernel) t68.down (certify (t:=(.e 34368126978 [567868858727763973])) (by decide +kernel)) (certify (t:=(.e 34368126978 [548165472851677189])) (by decide +kernel)) (certify (t:=(.e 34368126978 [548728560294387717])) (by decide +kernel))⟩
def t65 : PLift (Reject s65) := ⟨divide 0 (by decide +kernel) (certify (t:=(.e 34368110594 [567882533921222661,35962097672])) (by decide +kernel)) t67.down (certify (t:=(.e 34368126978 [567873325477244933])) (by decide +kernel)) (certify (t:=(.e 34368126978 [567868858727763973])) (by decide +kernel))⟩
def t64 : PLift (Reject s64) := ⟨divide 1 (by decide +kernel) t65.down (certify (t:=(.e 34368126978 [567868996166725637])) (by decide +kernel)) (certify (t:=(.e 34368126978 [549291510247817221])) (by decide +kernel)) (certify (t:=(.e 34368126978 [567864460680990725])) (by decide +kernel))⟩
def t62 : PLift (Reject s62) := ⟨divide 1 (by decide +kernel) (certify (t:=(.e 34368126978 [35962097668])) (by decide +kernel)) t64.down (certify (t:=(.e 34368126978 [567873394196725765])) (by decide +kernel)) (certify (t:=(.e 34368126978 [567868996166725637])) (by decide +kernel))⟩
def t61 : PLift (Reject s61) := ⟨divide 0 (by decide +kernel) t62.down (certify (t:=(.e 34368126978 [550985169482149893])) (by decide +kernel)) (certify (t:=(.e 34368126978 [533533719902674949])) (by decide +kernel)) (certify (t:=(.e 34368126978 [551543857821380613])) (by decide +kernel))⟩
def t59 : PLift (Reject s59) := ⟨divide 0 (by decide +kernel) (certify (t:=(.e 34317787150 [])) (by decide +kernel)) t61.down (certify (t:=(.e 34368126978 [550985169482149893])) (by decide +kernel)) (certify (t:=(.e 34368126978 [568718094055112709])) (by decide +kernel))⟩
def t58 : PLift (Reject s58) := ⟨divide 0 (by decide +kernel) t59.down (certify (t:=(.e 34368126978 [550422219495174149])) (by decide +kernel)) (certify (t:=(.e 34368126978 [532689294922211333])) (by decide +kernel)) (certify (t:=(.e 0 [])) (by decide +kernel))⟩
def t57 : PLift (Reject s57) := ⟨divide 3 (by decide +kernel) t58.down (certify (t:=(.e 34368126978 [567869133605687301])) (by decide +kernel)) (certify (t:=(.e 34368126978 [567864529383698437])) (by decide +kernel)) (certify (t:=(.e 34368126978 [567864666839433221])) (by decide +kernel))⟩
def t55 : PLift (Reject s55) := ⟨divide 0 (by decide +kernel) (certify (t:=(.e 34351349762 [])) (by decide +kernel)) t57.down (certify (t:=(.e 34368126978 [550422219495174149])) (by decide +kernel)) (certify (t:=(.e 0 [])) (by decide +kernel))⟩
def t51 : PLift (Reject s51) := ⟨divide 4 (by decide +kernel) (certify (t:=(.e 34351349762 [])) (by decide +kernel)) (viaSym 6 t21.down (by decide +kernel)) t54.down t55.down⟩
def s124 := child s50 4 1
def s125 := child s124 6 0
def t125 : PLift (Reject s125) := ⟨certify (t:=(.e 34351349762 [])) (by decide +kernel)⟩
def s127 := child s124 6 2
def t127 : PLift (Reject s127) := ⟨certify (t:=(.e 34334572546 [35962097668])) (by decide +kernel)⟩
def s128 := child s124 6 3
def t128 : PLift (Reject s128) := ⟨certify (t:=(.b 0 (.e 34351349762 []) (.e 34368126978 [567869271044648965]) (.e 34368126978 [568436618004918277,35962097668]) (.e 0 []))) (by decide +kernel)⟩
def t124 : PLift (Reject s124) := ⟨divide 6 (by decide +kernel) t125.down (certify (t:=(.e 17567811 [])) (by decide +kernel)) t127.down t128.down⟩
def s133 := child s50 4 2
def s134 := child s133 5 0
def t134 : PLift (Reject s134) := ⟨certify (t:=(.e 34351349762 [])) (by decide +kernel)⟩
def s135 := child s133 5 1
def t135 : PLift (Reject s135) := ⟨certify (t:=(.e 17567811 [])) (by decide +kernel)⟩
def s136 := child s133 5 2
def t136 : PLift (Reject s136) := ⟨certify (t:=(.e 34334572546 [35962097668])) (by decide +kernel)⟩
def t133 : PLift (Reject s133) := ⟨divide 5 (by decide +kernel) t134.down t135.down t136.down (certify (t:=(.e 0 [])) (by decide +kernel))⟩
def s138 := child s50 4 3
def s139 := child s138 5 0
def t139 : PLift (Reject s139) := ⟨certify (t:=(.e 34351349762 [])) (by decide +kernel)⟩
def s140 := child s138 5 1
def t140 : PLift (Reject s140) := ⟨certify (t:=(.e 17567811 [])) (by decide +kernel)⟩
def s142 := child s138 5 3
def t142 : PLift (Reject s142) := ⟨certify (t:=(.b 1 (.e 34368135170 [567869131391635461]) (.e 34368126978 [549287315088728069]) (.e 0 []) (.e 0 []))) (by decide +kernel)⟩
def t138 : PLift (Reject s138) := ⟨divide 5 (by decide +kernel) t139.down t140.down (certify (t:=(.e 34334572546 [35962097668])) (by decide +kernel)) t142.down⟩
def t50 : PLift (Reject s50) := ⟨divide 4 (by decide +kernel) t51.down t124.down t133.down t138.down⟩
def s147 := child s8 2 2
def s148 := child s147 3 0
def s149 := child s148 3 0
def t149 : PLift (Reject s149) := ⟨certify (t:=(.e 34351349762 [])) (by decide +kernel)⟩
def s151 := child s148 3 2
def t151 : PLift (Reject s151) := ⟨certify (t:=(.e 34334572546 [35962097668])) (by decide +kernel)⟩
def t148 : PLift (Reject s148) := ⟨divide 3 (by decide +kernel) t149.down (viaSym 6 t43.down (by decide +kernel)) t151.down (certify (t:=(.e 34368126978 [567873462916206597])) (by decide +kernel))⟩
def s153 := child s147 3 1
def s154 := child s153 5 0
def t154 : PLift (Reject s154) := ⟨certify (t:=(.e 34351349762 [])) (by decide +kernel)⟩
def s156 := child s153 5 2
def t156 : PLift (Reject s156) := ⟨certify (t:=(.e 34334572546 [35962097668])) (by decide +kernel)⟩
def t153 : PLift (Reject s153) := ⟨divide 5 (by decide +kernel) t154.down (viaSym 6 t140.down (by decide +kernel)) t156.down (certify (t:=(.e 34368126978 [567873462916206597])) (by decide +kernel))⟩
def s158 := child s147 3 2
def s159 := child s158 4 0
def t159 : PLift (Reject s159) := ⟨certify (t:=(.e 34351349762 [])) (by decide +kernel)⟩
def s160 := child s158 4 1
def t160 : PLift (Reject s160) := ⟨certify (t:=(.e 17567811 [])) (by decide +kernel)⟩
def t158 : PLift (Reject s158) := ⟨divide 4 (by decide +kernel) t159.down t160.down (certify (t:=(.e 34334572546 [35962097668])) (by decide +kernel)) (certify (t:=(.e 0 [])) (by decide +kernel))⟩
def t147 : PLift (Reject s147) := ⟨divide 3 (by decide +kernel) t148.down t153.down t158.down (certify (t:=(.e 0 [])) (by decide +kernel))⟩
def s164 := child s8 2 3
def s165 := child s164 3 0
def s166 := child s165 3 0
def t166 : PLift (Reject s166) := ⟨certify (t:=(.e 34351349762 [])) (by decide +kernel)⟩
def s168 := child s165 3 2
def t168 : PLift (Reject s168) := ⟨certify (t:=(.e 34334572546 [35962097668])) (by decide +kernel)⟩
def s169 := child s165 3 3
def t169 : PLift (Reject s169) := ⟨certify (t:=(.b 1 (.e 34368126978 [549859064406462469]) (.e 34368126978 [567028967018983429]) (.e 34368135170 [530437286568267781]) (.e 0 []))) (by decide +kernel)⟩
def t165 : PLift (Reject s165) := ⟨divide 3 (by decide +kernel) t166.down (viaSym 6 t38.down (by decide +kernel)) t168.down t169.down⟩
def s174 := child s164 3 1
def s177 := child s174 5 2
def t177 : PLift (Reject s177) := ⟨certify (t:=(.e 34334572546 [35962097668])) (by decide +kernel)⟩
def s178 := child s174 5 3
def t178 : PLift (Reject s178) := ⟨certify (t:=(.b 3 (.e 34368126978 [549859064406462469]) (.e 34368126978 [567028967018983429]) (.e 34368135170 [530437286568267781]) (.e 0 []))) (by decide +kernel)⟩
def t174 : PLift (Reject s174) := ⟨divide 5 (by decide +kernel) (viaSym 11 t154.down (by decide +kernel)) (viaSym 6 t135.down (by decide +kernel)) t177.down t178.down⟩
def s184 := child s164 3 3
def s185 := child s184 4 0
def t185 : PLift (Reject s185) := ⟨certify (t:=(.e 34351349762 [])) (by decide +kernel)⟩
def t184 : PLift (Reject s184) := ⟨divide 4 (by decide +kernel) t185.down (viaSym 6 t160.down (by decide +kernel)) (certify (t:=(.e 34334572546 [35962097668])) (by decide +kernel)) (certify (t:=(.e 34368126978 [567873460718927877,549859064406462473])) (by decide +kernel))⟩
def t164 : PLift (Reject s164) := ⟨divide 3 (by decide +kernel) t165.down t174.down (certify (t:=(.e 34368126978 [549296114419486725,549296112238981125])) (by decide +kernel)) t184.down⟩
def t8 : PLift (Reject s8) := ⟨divide 2 (by decide +kernel) t9.down t50.down t147.down t164.down⟩
def s189 := child s2 0 2
def s190 := child s189 1 0
def s191 := child s190 1 0
def t191 : PLift (Reject s191) := ⟨divide 1 (by decide +kernel) (certify (t:=(.e 34351349762 [])) (by decide +kernel)) (viaSym 3 t13.down (by decide +kernel)) (certify (t:=(.e 34334580738 [567882327678914565])) (by decide +kernel)) (certify (t:=(.e 34401677314 [])) (by decide +kernel))⟩
def s196 := child s190 1 1
def s199 := child s196 3 2
def t199 : PLift (Reject s199) := ⟨certify (t:=(.e 34334580738 [567882327678914565])) (by decide +kernel)⟩
def s200 := child s196 3 3
def t200 : PLift (Reject s200) := ⟨certify (t:=(.b 0 (.e 34334580738 [567882327678914565]) (.e 34368126978 [567869271044648965]) (.e 34468667394 [568436618004918277,35962097696,567882601583996949]) (.e 0 []))) (by decide +kernel)⟩
def t196 : PLift (Reject s196) := ⟨divide 3 (by decide +kernel) (viaSym 11 t42.down (by decide +kernel)) (viaSym 6 t55.down (by decide +kernel)) t199.down t200.down⟩
def s205 := child s190 1 2
def s206 := child s205 2 0
def t206 : PLift (Reject s206) := ⟨certify (t:=(.e 34351349762 [])) (by decide +kernel)⟩
def t205 : PLift (Reject s205) := ⟨divide 2 (by decide +kernel) t206.down (viaSym 6 t169.down (by decide +kernel)) (certify (t:=(.e 34334580738 [567873460702154757])) (by decide +kernel)) (certify (t:=(.e 0 [])) (by decide +kernel))⟩
def t190 : PLift (Reject s190) := ⟨divide 1 (by decide +kernel) t191.down t196.down t205.down (certify (t:=(.e 34368126978 [549304977068781573])) (by decide +kernel))⟩
def s211 := child s189 1 1
def s212 := child s211 3 0
def s215 := child s212 3 2
def t215 : PLift (Reject s215) := ⟨certify (t:=(.e 34334572546 [35962097668])) (by decide +kernel)⟩
def t212 : PLift (Reject s212) := ⟨divide 3 (by decide +kernel) (viaSym 10 t166.down (by decide +kernel)) (viaSym 6 t27.down (by decide +kernel)) t215.down (viaSym 6 t200.down (by decide +kernel))⟩
def s217 := child s211 3 1
def s220 := child s217 5 2
def t220 : PLift (Reject s220) := ⟨certify (t:=(.e 34334572546 [35962097668])) (by decide +kernel)⟩
def s221 := child s217 5 3
def t221 : PLift (Reject s221) := ⟨certify (t:=(.b 5 (.e 34368131074 []) (.e 34368126978 [603066699751485445]) (.e 0 []) (.e 34368126978 [603075427125551109]))) (by decide +kernel)⟩
def t217 : PLift (Reject s217) := ⟨divide 5 (by decide +kernel) (viaSym 11 t139.down (by decide +kernel)) (viaSym 6 t128.down (by decide +kernel)) t220.down t221.down⟩
def s226 := child s211 3 2
def s227 := child s226 4 0
def t227 : PLift (Reject s227) := ⟨certify (t:=(.e 34351349762 [])) (by decide +kernel)⟩
def s229 := child s226 4 2
def t229 : PLift (Reject s229) := ⟨certify (t:=(.e 34334572546 [35962097668])) (by decide +kernel)⟩
def t226 : PLift (Reject s226) := ⟨divide 4 (by decide +kernel) t227.down (viaSym 6 t178.down (by decide +kernel)) t229.down (certify (t:=(.e 0 [])) (by decide +kernel))⟩
def t211 : PLift (Reject s211) := ⟨divide 3 (by decide +kernel) t212.down t217.down t226.down (certify (t:=(.e 34368126978 [549304977068781573])) (by decide +kernel))⟩
def s232 := child s189 1 2
def s233 := child s232 2 0
def s236 := child s233 2 2
def t236 : PLift (Reject s236) := ⟨certify (t:=(.e 34334572546 [35962097668])) (by decide +kernel)⟩
def t233 : PLift (Reject s233) := ⟨divide 2 (by decide +kernel) (certify (t:=(.e 34351349762 [])) (by decide +kernel)) (viaSym 6 t45.down (by decide +kernel)) t236.down (certify (t:=(.e 34368126978 [567873462916206597])) (by decide +kernel))⟩
def s238 := child s232 2 1
def s241 := child s238 4 2
def t241 : PLift (Reject s241) := ⟨certify (t:=(.e 34334572546 [35962097668])) (by decide +kernel)⟩
def t238 : PLift (Reject s238) := ⟨divide 4 (by decide +kernel) (viaSym 11 t185.down (by decide +kernel)) (viaSym 6 t142.down (by decide +kernel)) t241.down (certify (t:=(.e 34368126978 [567873462916206597])) (by decide +kernel))⟩
def t232 : PLift (Reject s232) := ⟨divide 2 (by decide +kernel) t233.down t238.down (certify (t:=(.e 34368135170 [549304979182194693,549304908332527625])) (by decide +kernel)) (certify (t:=(.e 0 [])) (by decide +kernel))⟩
def t189 : PLift (Reject s189) := ⟨divide 1 (by decide +kernel) t190.down t211.down t232.down (certify (t:=(.e 0 [])) (by decide +kernel))⟩
def s246 := child s2 0 3
def s247 := child s246 1 0
def s249 := child s247 1 1
def s252 := child s249 3 2
def t252 : PLift (Reject s252) := ⟨certify (t:=(.e 34334576642 [])) (by decide +kernel)⟩
def t249 : PLift (Reject s249) := ⟨divide 3 (by decide +kernel) (viaSym 11 t37.down (by decide +kernel)) (viaSym 6 t54.down (by decide +kernel)) t252.down (viaSym 6 t215.down (by decide +kernel))⟩
def s255 := child s247 1 3
def t255 : PLift (Reject s255) := ⟨divide 2 (by decide +kernel) (viaSym 11 t206.down (by decide +kernel)) (viaSym 6 t151.down (by decide +kernel)) (certify (t:=(.e 34334576642 [])) (by decide +kernel)) (viaSym 6 t236.down (by decide +kernel))⟩
def t247 : PLift (Reject s247) := ⟨divide 1 (by decide +kernel) (viaSym 9 t191.down (by decide +kernel)) t249.down (certify (t:=(.e 34368135170 [531290578542264325])) (by decide +kernel)) t255.down⟩
def s260 := child s246 1 1
def s261 := child s260 3 0
def t261 : PLift (Reject s261) := ⟨divide 3 (by decide +kernel) (viaSym 10 t149.down (by decide +kernel)) (viaSym 6 t22.down (by decide +kernel)) (viaSym 6 t252.down (by decide +kernel)) (viaSym 6 t199.down (by decide +kernel))⟩
def s266 := child s260 3 1
def s269 := child s266 5 2
def t269 : PLift (Reject s269) := ⟨certify (t:=(.e 34334576642 [])) (by decide +kernel)⟩
def t266 : PLift (Reject s266) := ⟨divide 5 (by decide +kernel) (viaSym 11 t134.down (by decide +kernel)) (viaSym 6 t127.down (by decide +kernel)) t269.down (viaSym 6 t220.down (by decide +kernel))⟩
def s272 := child s260 3 3
def t272 : PLift (Reject s272) := ⟨divide 4 (by decide +kernel) (viaSym 11 t227.down (by decide +kernel)) (viaSym 6 t156.down (by decide +kernel)) (certify (t:=(.e 34334576642 [])) (by decide +kernel)) (viaSym 6 t241.down (by decide +kernel))⟩
def t260 : PLift (Reject s260) := ⟨divide 3 (by decide +kernel) t261.down t266.down (certify (t:=(.e 34368135170 [531290578542264325])) (by decide +kernel)) t272.down⟩
def s278 := child s246 1 3
def s279 := child s278 2 0
def t279 : PLift (Reject s279) := ⟨certify (t:=(.e 34368143362 [549304978108715013])) (by decide +kernel)⟩
def s280 := child s278 2 1
def t280 : PLift (Reject s280) := ⟨divide 4 (by decide +kernel) (viaSym 11 t159.down (by decide +kernel)) (viaSym 6 t136.down (by decide +kernel)) (certify (t:=(.e 34334576642 [])) (by decide +kernel)) (viaSym 6 t229.down (by decide +kernel))⟩
def t278 : PLift (Reject s278) := ⟨divide 2 (by decide +kernel) t279.down t280.down (certify (t:=(.e 34368143362 [549304978108715013])) (by decide +kernel)) (certify (t:=(.e 34368143362 [549304978108715013])) (by decide +kernel))⟩
def t246 : PLift (Reject s246) := ⟨divide 1 (by decide +kernel) t247.down t260.down (certify (t:=(.e 34368135170 [567037902715224069])) (by decide +kernel)) t278.down⟩
def t2 : PLift (Reject s2) := ⟨divide 0 (by decide +kernel) (certify (t:=(.b 0 (.e 34384912388 []) (.e 34368131074 []) (.e 34368131074 []) (.e 34368131074 []))) (by decide +kernel)) t8.down t189.down t246.down⟩
def s287 := child s1 0 1
def s288 := child s287 2 0
def s290 := child s288 2 1
def s291 := child s290 4 0
def s293 := child s291 4 1
def s294 := child s293 1 0
def s300 := child s294 0 1
def s301 := child s300 3 0
def s302 := child s301 1 0
def s304 := child s302 1 1
set_option maxHeartbeats 1400000 in
def t304 : PLift (Reject s304) := ⟨certify (t:=(.b 1 (.b 3 (.b 1 (.e 34334556162 [9215512022220306305110022]) (.b 0 (.b 0 (.e 34368126978 [9531985443282478914457606]) (.e 34368126978 [513825933765763077]) (.e 34368126978 [459782735032864773]) (.e 34368126978 [496088541336293381])) (.e 34368126978 [531277383378784261]) (.e 34368126978 [513262983795560453]) (.e 34368126978 [495807066342805509])) (.e 34368126978 [531277383378784261]) (.e 34368126978 [531835865509253125])) (.b 2 (.e 34334580738 [549304979182194701]) (.e 34368126978 [603066699717939205]) (.e 34368126978 [602785224724451333]) (.e 34368126978 [566193476644507653])) (.e 34368126978 [603075633267220485]) (.e 34368126978 [603352572758200325])) (.e 34368126978 [549291646596526085]) (.e 34368126978 [530995635671105541]) (.e 34368126978 [548179077061283845]))) (by decide +kernel)⟩
set_option maxHeartbeats 1400000 in
def t302 : PLift (Reject s302) := ⟨divide 1 (by decide +kernel) (certify (t:=(.e 34384904194 [])) (by decide +kernel)) t304.down (certify (t:=(.b 0 (.e 34368126978 [531009105762828293]) (.e 34368126978 [549296044643299333]) (.e 0 []) (.e 34368126978 [530155746226696197]))) (by decide +kernel)) (certify (t:=(.e 34368126978 [566756426631483397])) (by decide +kernel))⟩
def s335 := child s301 1 1
def s336 := child s335 4 0
def s337 := child s336 1 0
def s338 := child s337 0 0
set_option maxHeartbeats 1400000 in
def t338 : PLift (Reject s338) := ⟨certify (t:=(.b 2 (.e 34368131074 []) (.b 0 (.b 2 (.e 34384904194 []) (.b 2 (.e 34368131074 []) (.e 34368126978 [603352572758200325]) (.e 34368126978 [603084429360766981]) (.e 34368126978 [603356970804973573])) (.e 34368126978 [603066699717939205]) (.e 34368126978 [566756426631483397])) (.e 34435235842 [568172802810978309]) (.e 34368126978 [603365973073735685]) (.e 34368126978 [676259205694492677])) (.e 34368126978 [603357108260708357]) (.b 2 (.e 34384904194 []) (.e 34368126978 [603352572758200325]) (.e 34368126978 [603071097764712453]) (.e 34368126978 [566756426631483397])))) (by decide +kernel)⟩
def s359 := child s337 0 1
set_option maxHeartbeats 1400000 in
def t359 : PLift (Reject s359) := ⟨certify (t:=(.b 4 (.e 34368131074 []) (.b 0 (.b 0 (.e 34368131074 []) (.b 5 (.e 34384904194 []) (.e 34368126978 [603352572758200325]) (.e 34368126978 [603066699717939205]) (.e 34368126978 [566756426631483397])) (.e 34368126978 [621375904817225733]) (.e 34502336514 [568164004587245573])) (.e 34502336514 [568164073306726405]) (.e 34368126978 [603365973073735685]) (.e 34368126978 [676259205694492677])) (.e 34368126978 [603357108260708357]) (.e 34401681410 [514411011408793605]))) (by decide +kernel)⟩
def t337 : PLift (Reject s337) := ⟨divide 0 (by decide +kernel) t338.down t359.down (certify (t:=(.e 34435244034 [568142080942673925])) (by decide +kernel)) (certify (t:=(.e 34435244034 [550409156352937989])) (by decide +kernel))⟩
def s378 := child s336 1 1
set_option maxHeartbeats 1400000 in
def t378 : PLift (Reject s378) := ⟨certify (t:=(.b 1 (.b 4 (.e 34368131074 []) (.b 0 (.b 0 (.e 34368131074 []) (.e 34468782082 [568164005660725253]) (.e 34368126978 [621375904817225733]) (.e 34468782082 [9532430544158101039091718])) (.e 34468782082 [568168472426979333]) (.e 34368126978 [603365973073735685]) (.e 34368126978 [676259205694492677])) (.e 34368126978 [603357108260708357]) (.e 34468782082 [568164005660725253])) (.e 34435244034 [568150879183179781]) (.e 34401689602 [532671902452682757]) (.e 34435244034 [568146548799180805]))) (by decide +kernel)⟩
def t336 : PLift (Reject s336) := ⟨divide 1 (by decide +kernel) t337.down t378.down (certify (t:=(.e 34435244034 [568423555936161797])) (by decide +kernel)) (certify (t:=(.e 34435244034 [568150879183179781])) (by decide +kernel))⟩
def t335 : PLift (Reject s335) := ⟨divide 4 (by decide +kernel) t336.down (certify (t:=(.e 34435235842 [568164006717431813])) (by decide +kernel)) (certify (t:=(.e 34435235842 [568168473483685893])) (by decide +kernel)) (certify (t:=(.e 34468773890 [604192872456400901])) (by decide +kernel))⟩
def t301 : PLift (Reject s301) := ⟨divide 1 (by decide +kernel) t302.down t335.down (certify (t:=(.e 34401689602 [568146412400152581])) (by decide +kernel)) (certify (t:=(.e 34368126978 [532121808342474757])) (by decide +kernel))⟩
def s402 := child s300 3 1
def s403 := child s402 1 0
def s404 := child s403 1 0
set_option maxHeartbeats 1400000 in
def t404 : PLift (Reject s404) := ⟨certify (t:=(.b 0 (.b 0 (.e 34334564354 [9215512022215908191768582]) (.b 3 (.b 0 (.b 0 (.e 34368135170 [568150606418669581,549304978108715017]) (.e 34368126978 [513825934856015877]) (.e 34368126978 [496088747528282117]) (.e 34368126978 [496093010266279941])) (.e 34368126978 [495811535272792069]) (.e 34368126978 [531827273460736005]) (.e 34368126978 [496084348408029189])) (.e 34435235842 [568164006717431813]) (.e 34435235842 [568168473483685893]) (.e 34468773890 [604192872456400901])) (.e 34368126978 [495811535272792069]) (.e 34368126978 [513825934856015877])) (.b 2 (.e 34300993538 [549309651100504069]) (.e 34368126978 [531835730217250821]) (.e 34368126978 [496088406044291077]) (.e 34368126978 [532121808342474757])) (.e 34368126978 [531272712601047045]) (.e 34368126978 [512695432857354245]))) (by decide +kernel)⟩
def t403 : PLift (Reject s403) := ⟨divide 1 (by decide +kernel) t404.down (certify (t:=(.e 34368126978 [531277384452263941])) (by decide +kernel)) (certify (t:=(.e 34368126978 [513262984869040133])) (by decide +kernel)) (certify (t:=(.e 34368126978 [513825933765763077])) (by decide +kernel))⟩
def t402 : PLift (Reject s402) := ⟨divide 1 (by decide +kernel) t403.down (certify (t:=(.e 34368126978 [549287317269233669])) (by decide +kernel)) (certify (t:=(.e 34368126978 [531268314554273797])) (by decide +kernel)) (certify (t:=(.e 34368126978 [549282850502979589])) (by decide +kernel))⟩
def t300 : PLift (Reject s300) := ⟨divide 3 (by decide +kernel) t301.down t402.down (certify (t:=(.e 34368126978 [531277248086781957])) (by decide +kernel)) (certify (t:=(.e 34368126978 [549287317269233669])) (by decide +kernel))⟩
def s437 := child s294 0 2
def s438 := child s437 2 0
set_option maxHeartbeats 1400000 in
def t438 : PLift (Reject s438) := ⟨certify (t:=(.b 3 (.b 0 (.b 1 (.e 34368131074 []) (.e 34401665026 [549305251980251141]) (.e 34401665026 [549314185512759301]) (.e 34418458626 [568172802794205189])) (.b 2 (.e 34401685506 []) (.e 34368126978 [531277383378784261]) (.e 34368126978 [549287315122274309]) (.e 34368126978 [566756426631483397])) (.e 0 []) (.e 34435244034 [532121942544224261])) (.b 3 (.e 34384904194 []) (.b 4 (.e 34334560262 []) (.e 34368126978 [531277383378784261]) (.e 0 []) (.e 34435244034 [532121942544224261])) (.e 34368126978 [603066699717939205]) (.e 34368126978 [566756426631483397])) (.e 34368126978 [603357108260708357]) (.e 34401681410 [549876860588265477]))) (by decide +kernel)⟩
def t437 : PLift (Reject s437) := ⟨divide 2 (by decide +kernel) t438.down (certify (t:=(.e 34368126978 [531277384452263941])) (by decide +kernel)) (certify (t:=(.e 34368126978 [513262848503558149])) (by decide +kernel)) (certify (t:=(.e 34368126978 [531272917686009861])) (by decide +kernel))⟩
def t294 : PLift (Reject s294) := ⟨divide 0 (by decide +kernel) (certify (t:=(.b 2 (.e 34317787140 []) (.e 34351345666 []) (.e 34351345666 []) (.e 34351345666 []))) (by decide +kernel)) t300.down t437.down (certify (t:=(.e 34368126978 [549854732932210693])) (by decide +kernel))⟩
def s467 := child s293 1 1
def s468 := child s467 5 0
def s470 := child s468 5 1
def s471 := child s470 0 0
def s472 := child s471 4 0
def s473 := child s472 2 0
def s474 := child s473 1 0
set_option maxHeartbeats 1400000 in
def t474 : PLift (Reject s474) := ⟨certify (t:=(.b 2 (.e 34384904194 []) (.b 0 (.b 2 (.e 34334474242 [9215808323047058918215710]) (.b 2 (.e 34384904194 []) (.e 34368126978 [549287317269233669]) (.e 34368126978 [530164676404580357]) (.e 34368126978 [549282850502979589])) (.e 34368126978 [531277384452263941]) (.e 34368126978 [549854732932210693])) (.e 34368126978 [566756425558003717]) (.e 34368126978 [548179075987804165]) (.e 34368126978 [530164607668326405])) (.e 34368126978 [566756425558003717]) (.b 2 (.e 34317791234 []) (.e 34368126978 [549287317269233669]) (.e 34368126978 [531272917686009861]) (.e 34368126978 [549854732932210693])))) (by decide +kernel)⟩
def s495 := child s473 1 1
set_option maxHeartbeats 1400000 in
def t495 : PLift (Reject s495) := ⟨certify (t:=(.b 0 (.b 0 (.b 0 (.e 34384912386 []) (.b 0 (.b 0 (.e 34435211266 [603348586055471109]) (.b 3 (.e 34384904194 []) (.e 34368126978 [603352571684720645]) (.e 34368126978 [566756425558003717]) (.e 34368126978 [603066697570979845])) (.e 34368126978 [639394701373743109]) (.e 34435211266 [640221601846661125])) (.e 34435211266 [658517475333120005]) (.e 34368126978 [621389167677026309]) (.e 34368126978 [712296802027966469])) (.e 34368126978 [621375904817225733]) (.e 34401681410 [568458608205238277])) (.e 34435227650 [568726956721180677]) (.e 34468798466 [568999770946670597]) (.e 34435219458 [550994100867698693])) (.e 34435227650 [568445481727692805]) (.e 34401673218 [532698158628212741]) (.e 34468798466 [568999702210416645]))) (by decide +kernel)⟩
def t473 : PLift (Reject s473) := ⟨divide 1 (by decide +kernel) t474.down t495.down (certify (t:=(.e 34435227650 [568445481727692805])) (by decide +kernel)) (certify (t:=(.e 34435219458 [568445550463946757])) (by decide +kernel))⟩
def s522 := child s472 2 1
set_option maxHeartbeats 1400000 in
def t522 : PLift (Reject s522) := ⟨certify (t:=(.b 1 (.b 0 (.b 0 (.e 34384912386 []) (.b 0 (.b 0 (.e 34451955714 [9215962814528746113077258]) (.e 34401656834 [640221602920140805]) (.e 34368126978 [639394701373743109]) (.e 34401656834 [11341024273055580138115078])) (.e 34401656834 [676531874916343813]) (.e 34368126978 [621389167677026309]) (.e 34368126978 [712296802027966469])) (.e 34368126978 [621375904817225733]) (.e 34401656834 [640221602920140805])) (.e 34401673218 [568726957794660357]) (.e 34435211266 [568727094193688581]) (.e 34435203074 [568727162929942533])) (.e 34401648642 [604192874636906501]) (.e 34401665026 [569012899571175429]) (.e 34401640450 [604192943373160453]))) (by decide +kernel)⟩
def t472 : PLift (Reject s472) := ⟨divide 2 (by decide +kernel) t473.down t522.down (certify (t:=(.e 34401665026 [568449949584199685])) (by decide +kernel)) (certify (t:=(.e 34401648642 [604192874636906501])) (by decide +kernel))⟩
set_option maxHeartbeats 1400000 in
def t471 : PLift (Reject s471) := ⟨divide 4 (by decide +kernel) t472.down (certify (t:=(.b 2 (.e 34384908294 [603348380920188933]) (.e 34368126978 [603352572758200325]) (.e 34368126978 [603084429360766981]) (.e 34368126978 [603356970804973573]))) (by decide +kernel)) (certify (t:=(.e 34368126978 [603066699717939205])) (by decide +kernel)) (certify (t:=(.e 34368126978 [566756426631483397])) (by decide +kernel))⟩
def t470 : PLift (Reject s470) := ⟨divide 0 (by decide +kernel) t471.down (certify (t:=(.e 34401665026 [640221602903367685])) (by decide +kernel)) (certify (t:=(.e 34368126978 [603365973073735685])) (by decide +kernel)) (certify (t:=(.e 34368126978 [676259205694492677])) (by decide +kernel))⟩
set_option maxHeartbeats 1400000 in
def t468 : PLift (Reject s468) := ⟨divide 5 (by decide +kernel) (certify (t:=(.e 34368131074 [])) (by decide +kernel)) t470.down (certify (t:=(.e 34368126978 [603357108260708357])) (by decide +kernel)) (certify (t:=(.b 0 (.e 34401673218 [603352847703216133]) (.e 34401665026 [639940127926652933]) (.e 34368126978 [712287935051206661]) (.e 0 []))) (by decide +kernel))⟩
def s561 := child s467 5 1
def s562 := child s561 0 0
def s563 := child s562 2 0
def s564 := child s563 0 0
def s565 := child s564 0 0
def s566 := child s565 1 0
set_option maxHeartbeats 1400000 in
def t566 : PLift (Reject s566) := ⟨certify (t:=(.b 1 (.e 34384904194 []) (.b 2 (.e 34334552068 [549305185424502789]) (.b 3 (.b 0 (.b 1 (.e 34384904194 []) (.e 34435203074 [9215511984784203054428170,9215658443246992154828822]) (.e 34368126978 [530991306343813125]) (.e 34368126978 [530164676387807237])) (.e 34368126978 [531277384452263941]) (.e 34368126978 [513262984869040133]) (.e 34368126978 [513825933765763077])) (.e 34368126978 [549287317269233669]) (.e 34368126978 [531272782410780677]) (.e 34368126978 [549282850502979589])) (.e 34368126978 [531277384452263941]) (.e 34368126978 [549854732932210693])) (.e 34368126978 [549291647670005765]) (.b 1 (.e 34133237762 [549309375065235477]) (.e 34368126978 [549287317269233669]) (.e 34368126978 [531272917686009861]) (.e 34368126978 [549854732932210693])))) (by decide +kernel)⟩
def s591 := child s565 1 1
set_option maxHeartbeats 1400000 in
def t591 : PLift (Reject s591) := ⟨certify (t:=(.b 4 (.e 34401705996 [603348380903415821]) (.b 1 (.b 1 (.b 0 (.e 34368126978 [10122576474733986402148358]) (.b 0 (.b 0 (.e 34368126978 [10122576474733989639360518]) (.e 34368126978 [639390303310196741]) (.e 34368126978 [621402430520053765]) (.e 34368126978 [639403566169997317])) (.e 34368126978 [621375904800452613]) (.e 34368126978 [603374769150509061]) (.e 34368126978 [712578346831187973])) (.e 34368126978 [603084498080247813]) (.e 34368126978 [639390303310196741])) (.e 34368126978 [603066699717939205]) (.e 34368126978 [603066699701166085]) (.e 34368126978 [566479349667995653])) (.e 34368126978 [603352572758200325]) (.e 34368126978 [603365904354254853]) (.e 34368126978 [603356970804973573])) (.e 34368126978 [603075633267220485]) (.e 34368126978 [603352572758200325]))) (by decide +kernel)⟩
def t565 : PLift (Reject s565) := ⟨divide 1 (by decide +kernel) t566.down t591.down (certify (t:=(.b 3 (.e 34334580738 [566765361254244373]) (.e 34368126978 [603066699717939205]) (.e 34368126978 [603356970788200453]) (.e 34368126978 [603071097764712453]))) (by decide +kernel)) (certify (t:=(.e 34368126978 [566756426631483397])) (by decide +kernel))⟩
def s622 := child s564 0 1
def s623 := child s622 0 0
def s624 := child s623 0 0
def s626 := child s624 3 1
def s627 := child s626 0 0
set_option maxHeartbeats 1400000 in
def t627 : PLift (Reject s627) := ⟨certify (t:=(.b 0 (.e 34401689602 [603348380903415813]) (.b 0 (.b 2 (.b 1 (.e 34368110594 [549881397181026309]) (.b 3 (.e 34384904194 []) (.b 4 (.e 34384912386 []) (.e 34368126978 [603352571684720645]) (.e 34368126978 [712296799864233989]) (.e 34368126978 [603356969731493893])) (.e 34368126978 [566756425558003717]) (.e 34368126978 [549287317269233669])) (.e 34368110594 [549881397181026309]) (.e 34368126978 [549854732932210693])) (.e 34368126978 [603352572758200325]) (.e 34368126978 [603066699717939205]) (.e 34368126978 [566756426631483397])) (.e 34435211266 [658517475333120005]) (.e 34368126978 [730592674440945669]) (.e 34368126978 [712296802027966469])) (.e 34368126978 [621375904817225733]) (.e 34401681410 [568458608205238277]))) (by decide +kernel)⟩
def t626 : PLift (Reject s626) := ⟨divide 0 (by decide +kernel) t627.down (certify (t:=(.e 34435211266 [622488678313631749])) (by decide +kernel)) (certify (t:=(.e 34368126978 [603365973073735685])) (by decide +kernel)) (certify (t:=(.e 34435211266 [676813348819578885])) (by decide +kernel))⟩
def t624 : PLift (Reject s624) := ⟨divide 3 (by decide +kernel) (certify (t:=(.e 34401697794 [603066905909927941])) (by decide +kernel)) t626.down (certify (t:=(.e 34368126978 [603357108260708357])) (by decide +kernel)) (certify (t:=(.e 34401681410 [568454210158465029])) (by decide +kernel))⟩
def t623 : PLift (Reject s623) := ⟨divide 0 (by decide +kernel) t624.down (certify (t:=(.e 34435219458 [568445619183427589])) (by decide +kernel)) (certify (t:=(.e 34468806658 [569281245923385349])) (by decide +kernel)) (certify (t:=(.e 34435235842 [551556982101647365])) (by decide +kernel))⟩
def t622 : PLift (Reject s622) := ⟨divide 0 (by decide +kernel) t623.down (certify (t:=(.e 34435227650 [568445550447173637])) (by decide +kernel)) (certify (t:=(.e 34435235842 [550994032114671621])) (by decide +kernel)) (certify (t:=(.e 34468806658 [568999770929897477])) (by decide +kernel))⟩
def t564 : PLift (Reject s564) := ⟨divide 0 (by decide +kernel) t565.down t622.down (certify (t:=(.e 34435227650 [568445550447173637])) (by decide +kernel)) (certify (t:=(.e 34435219458 [568445619183427589])) (by decide +kernel))⟩
def s665 := child s563 0 1
def s666 := child s665 0 0
def s667 := child s666 0 0
def s668 := child s667 0 0
def s670 := child s668 0 1
def s671 := child s670 1 0
set_option maxHeartbeats 1400000 in
def t671 : PLift (Reject s671) := ⟨certify (t:=(.b 3 (.e 34401681410 [639940127893106693]) (.b 2 (.e 34334547970 [549305185424502789]) (.b 5 (.b 1 (.b 3 (.e 34384904194 []) (.b 2 (.e 34351341570 []) (.e 34368126978 [531277383378784261]) (.e 34368126978 [513262983795560453]) (.e 34502344706 [532135274123505669])) (.e 34368126978 [603066699717939205]) (.e 34368126978 [603352571651174405])) (.e 34502352898 [568445479547187205]) (.e 34535923714 [568432350922682373]) (.e 34502352898 [532698155374227461])) (.e 34368126978 [531277384452263941]) (.e 34368126978 [549282849429499909]) (.e 34368126978 [531272917686009861])) (.e 34401681410 [531866996490776581]) (.e 34502352898 [568445479547187205])) (.e 34368126978 [603357108260708357]) (.e 34401681410 [639940127893106693]))) (by decide +kernel)⟩
def t670 : PLift (Reject s670) := ⟨divide 1 (by decide +kernel) t671.down (certify (t:=(.e 34468773890 [604192872456400901])) (by decide +kernel)) (certify (t:=(.e 34502344706 [568445548283441157])) (by decide +kernel)) (certify (t:=(.e 34468790274 [568449947403694085])) (by decide +kernel))⟩
def t668 : PLift (Reject s668) := ⟨divide 0 (by decide +kernel) (certify (t:=(.e 34334547970 [549305185424502789])) (by decide +kernel)) t670.down (certify (t:=(.e 34401681410 [549881396074000389])) (by decide +kernel)) (certify (t:=(.e 34468773890 [604192872456400901])) (by decide +kernel))⟩
def t667 : PLift (Reject s667) := ⟨divide 0 (by decide +kernel) t668.down (certify (t:=(.e 34435211266 [622488747033112581])) (by decide +kernel)) (certify (t:=(.e 34468757506 [604474416186142725])) (by decide +kernel)) (certify (t:=(.e 34468749314 [604474484922396677])) (by decide +kernel))⟩
def t666 : PLift (Reject s666) := ⟨divide 0 (by decide +kernel) t667.down (certify (t:=(.e 34401665026 [676813349876285445])) (by decide +kernel)) (certify (t:=(.e 34368126978 [731151297281134597])) (by decide +kernel)) (certify (t:=(.e 34401665026 [713123621872488453])) (by decide +kernel))⟩
def t665 : PLift (Reject s665) := ⟨divide 0 (by decide +kernel) t666.down (certify (t:=(.e 34401665026 [695109223362744325])) (by decide +kernel)) (certify (t:=(.e 34368126978 [713136897697910789])) (by decide +kernel)) (certify (t:=(.e 34368126978 [731155765137641477])) (by decide +kernel))⟩
def t563 : PLift (Reject s563) := ⟨divide 0 (by decide +kernel) t564.down t665.down (certify (t:=(.e 34401665026 [695109223362744325])) (by decide +kernel)) (certify (t:=(.e 34401665026 [676813349876285445])) (by decide +kernel))⟩
def t562 : PLift (Reject s562) := ⟨divide 2 (by decide +kernel) t563.down (certify (t:=(.e 34401656834 [604192874620133381])) (by decide +kernel)) (certify (t:=(.e 34401665026 [568445551537426437])) (by decide +kernel)) (certify (t:=(.e 34401648642 [604192943356387333])) (by decide +kernel))⟩
def t561 : PLift (Reject s561) := ⟨divide 0 (by decide +kernel) t562.down (certify (t:=(.e 34401665026 [622488679370338309])) (by decide +kernel)) (certify (t:=(.e 34401665026 [640784552856797189])) (by decide +kernel)) (certify (t:=(.e 34401665026 [676813418595766277])) (by decide +kernel))⟩
def t467 : PLift (Reject s467) := ⟨divide 5 (by decide +kernel) t468.down t561.down (certify (t:=(.e 34401665026 [622488679370338309])) (by decide +kernel)) (certify (t:=(.e 34401673218 [640221602886594565])) (by decide +kernel))⟩
def s721 := child s293 1 3
def s722 := child s721 4 0
def s723 := child s722 1 0
set_option maxHeartbeats 1400000 in
def t723 : PLift (Reject s723) := ⟨certify (t:=(.b 1 (.b 0 (.b 1 (.e 34368131074 []) (.e 34368118786 [568172804974710789]) (.e 34368126978 [603357108260708357]) (.e 34300903426 [603352985175724045])) (.b 3 (.e 34368131074 []) (.e 34401648642 [604192874636906501]) (.e 34368126978 [603357108260708357]) (.e 34401648642 [622488679403884549])) (.e 34368126978 [568150882453938181]) (.e 0 [])) (.b 4 (.e 34368131074 []) (.b 4 (.e 34317787142 []) (.e 34401648642 [604192874636906501]) (.e 34368126978 [568150882453938181]) (.e 0 [])) (.e 34368126978 [603075633267220485]) (.e 34368126978 [603352572758200325])) (.e 34368126978 [568154869190213637]) (.e 34368126978 [566756426631483397]))) (by decide +kernel)⟩
def s748 := child s722 1 1
set_option maxHeartbeats 1400000 in
def t748 : PLift (Reject s748) := ⟨certify (t:=(.b 2 (.b 4 (.e 34368131074 []) (.e 34368118786 [568172804974710789]) (.e 34368126978 [603357108260708357]) (.e 34368110594 [9215958202842727618580486])) (.e 34368126978 [568150883477098501]) (.e 34368126978 [568150882453938181]) (.e 0 []))) (by decide +kernel)⟩
def t722 : PLift (Reject s722) := ⟨divide 1 (by decide +kernel) t723.down t748.down (certify (t:=(.e 0 [])) (by decide +kernel)) (certify (t:=(.e 34368126978 [549854732932210693])) (by decide +kernel))⟩
def t721 : PLift (Reject s721) := ⟨divide 4 (by decide +kernel) t722.down (certify (t:=(.e 34401656834 [604192874620133381])) (by decide +kernel)) (certify (t:=(.e 34401656834 [622488748106592261])) (by decide +kernel)) (certify (t:=(.e 34401656834 [640784552873570309])) (by decide +kernel))⟩
def t293 : PLift (Reject s293) := ⟨divide 1 (by decide +kernel) t294.down t467.down (certify (t:=(.e 34401673218 [568164007807684613])) (by decide +kernel)) t721.down⟩
def s762 := child s291 4 2
def s764 := child s762 0 1
set_option maxHeartbeats 1400000 in
def t764 : PLift (Reject s764) := ⟨certify (t:=(.b 4 (.b 3 (.b 1 (.b 2 (.e 34368131074 []) (.b 0 (.b 2 (.e 34384904194 []) (.e 34317799426 [549304979182194693]) (.e 34368126978 [603066699717939205]) (.e 34368126978 [566756426631483397])) (.e 34435235842 [567891327817490437]) (.e 34368126978 [603365973073735685]) (.e 34368126978 [676259205694492677])) (.e 34368126978 [603357108260708357]) (.e 34401681410 [567891260171489285])) (.e 34401689602 [567864937406664709]) (.e 0 []) (.e 34435244034 [567860605949186053])) (.e 34368126978 [531277384452263941]) (.e 34368126978 [513262848503558149]) (.e 34368126978 [531272917686009861])) (.e 34435235842 [567882531723943941]) (.e 34435235842 [567886998490198021]) (.e 34435244034 [568172802794205189]))) (by decide +kernel)⟩
def t762 : PLift (Reject s762) := ⟨divide 0 (by decide +kernel) (certify (t:=(.e 34300989446 [549309651100504069])) (by decide +kernel)) t764.down (certify (t:=(.e 0 [])) (by decide +kernel)) (certify (t:=(.e 34401689602 [567864937406664709])) (by decide +kernel))⟩
def t291 : PLift (Reject s291) := ⟨divide 4 (by decide +kernel) (viaSym 1 t20.down (by decide +kernel)) t293.down t762.down (viaSym 9 t762.down (by decide +kernel))⟩
def s793 := child s290 4 2
def s795 := child s793 5 1
def s796 := child s795 2 0
def s797 := child s796 3 0
def s798 := child s797 3 0
set_option maxHeartbeats 1400000 in
def t798 : PLift (Reject s798) := ⟨certify (t:=(.b 2 (.e 34384908296 [8913355506361022298591238]) (.b 1 (.b 0 (.e 34368126978 [549304979182194701,548742233257021449]) (.e 34368126978 [549291508033765381]) (.e 34368126978 [9215657289476460560125958]) (.e 34368126978 [566193476644507653])) (.e 34368126978 [530432822032838661]) (.e 34368126978 [548719624547827717]) (.e 34368126978 [548179077061283845])) (.e 34368126978 [549291508033765381]) (.e 34368126978 [566756426631483397]))) (by decide +kernel)⟩
def s811 := child s797 3 1
def s812 := child s811 0 0
def s813 := child s812 0 0
set_option maxHeartbeats 1400000 in
def t813 : PLift (Reject s813) := ⟨certify (t:=(.b 3 (.e 34384908292 [548746700023275525]) (.b 4 (.e 34384904194 []) (.b 3 (.b 2 (.e 34368126978 [548746700023275541,549304979182194705]) (.e 34368126978 [549318308631289861]) (.e 34368126978 [621375904800452613]) (.e 34368126978 [639390303310196741])) (.e 34368126978 [603352572758200325]) (.e 34368126978 [603084429360766981]) (.e 34368126978 [603356970804973573])) (.e 34368126978 [603066699717939205]) (.e 34535858178 [549296045716779045,566756631766765585])) (.e 34368126978 [603357108260708357]) (.e 34368126978 [548746700023275525,531299512074772493]))) (by decide +kernel)⟩
def s830 := child s812 0 1
set_option maxHeartbeats 1400000 in
def t830 : PLift (Reject s830) := ⟨certify (t:=(.b 3 (.b 2 (.e 34351341570 []) (.b 2 (.b 2 (.e 34435235842 [603348378739683333]) (.e 34435227650 [658517475299573765]) (.e 34368126978 [731151297281134597]) (.e 34535899138 [35979137032,603366108365737997])) (.e 34435227650 [658521942065827845]) (.e 34368126978 [713136897697910789]) (.e 34368126978 [731155765137641477])) (.e 34401681410 [549881396074000389]) (.e 0 [])) (.e 34502328322 [549305185424502789,603348378739683341,35979137036]) (.e 34435211266 [622488747033112581]) (.e 34368126978 [568146210535628805]))) (by decide +kernel)⟩
def t812 : PLift (Reject s812) := ⟨divide 0 (by decide +kernel) t813.down t830.down (certify (t:=(.e 34368126978 [549331708930052101])) (by decide +kernel)) (certify (t:=(.e 34401673218 [676531874882797573])) (by decide +kernel))⟩
def s849 := child s811 0 1
set_option maxHeartbeats 1400000 in
def t849 : PLift (Reject s849) := ⟨certify (t:=(.b 4 (.b 4 (.e 34384904194 []) (.b 1 (.b 0 (.e 34368126978 [549304979182194693]) (.e 34368126978 [549291508033765381]) (.e 34368126978 [603352572724654085]) (.e 34368126978 [602785223617425413])) (.e 34368126978 [530432822032838661]) (.e 34368126978 [548719624547827717]) (.e 34368126978 [548179077061283845])) (.e 34368126978 [549291508033765381]) (.e 34368126978 [530432822032838661])) (.e 34401665026 [622488679370338309]) (.e 34435211266 [604192942266134533]) (.e 34401656834 [622488748106592261]))) (by decide +kernel)⟩
def t811 : PLift (Reject s811) := ⟨divide 0 (by decide +kernel) t812.down t849.down (certify (t:=(.e 34368126978 [549318446070251525])) (by decide +kernel)) (certify (t:=(.e 34401673218 [658521943139307525])) (by decide +kernel))⟩
def t797 : PLift (Reject s797) := ⟨divide 3 (by decide +kernel) t798.down t811.down (certify (t:=(.e 34368126978 [549313979303997445])) (by decide +kernel)) (certify (t:=(.e 34401673218 [640221602886594565])) (by decide +kernel))⟩
def s870 := child s796 3 1
def s871 := child s870 5 0
def s877 := child s871 2 1
def s878 := child s877 0 0
set_option maxHeartbeats 1400000 in
def t878 : PLift (Reject s878) := ⟨certify (t:=(.b 0 (.b 2 (.e 34334568450 []) (.b 0 (.b 0 (.e 34267422722 [549305185424502797,549304978108715017]) (.b 0 (.b 0 (.e 34334556162 [531290786931531781]) (.e 34368126978 [550417685066145797]) (.e 34368126978 [550980633996414981]) (.e 34368126978 [568709160522604549])) (.e 34368126978 [550417684009439237]) (.e 34368126978 [532966234413191173]) (.e 34368126978 [550413491097948165])) (.e 34368126978 [550417684009439237]) (.e 34368126978 [550417685066145797])) (.e 34368126978 [532121810489434117]) (.e 34368126978 [532121809432727557]) (.e 34368126978 [550413284889186309])) (.e 34368126978 [532121810489434117]) (.e 34368126978 [568146210535628805])) (.e 34368126978 [513825935912722437]) (.e 34368126978 [495811535272792069]) (.e 34368126978 [532121808342474757]))) (by decide +kernel)⟩
def t877 : PLift (Reject s877) := ⟨divide 0 (by decide +kernel) t878.down (certify (t:=(.e 34368126978 [531277384452263941])) (by decide +kernel)) (certify (t:=(.e 34368126978 [513262984869040133])) (by decide +kernel)) (certify (t:=(.e 0 [])) (by decide +kernel))⟩
set_option maxHeartbeats 1400000 in
def t871 : PLift (Reject s871) := ⟨divide 2 (by decide +kernel) (certify (t:=(.b 2 (.e 34334568450 []) (.e 34368126978 [549854735079170053]) (.e 34368126978 [549854734022463493]) (.e 34368126978 [568146210535628805]))) (by decide +kernel)) t877.down (certify (t:=(.e 34368126978 [531277384452263941])) (by decide +kernel)) (certify (t:=(.e 0 [])) (by decide +kernel))⟩
def s908 := child s870 5 1
def s914 := child s908 4 1
def s915 := child s914 0 0
set_option maxHeartbeats 1400000 in
def t915 : PLift (Reject s915) := ⟨certify (t:=(.b 0 (.b 4 (.e 34334556162 [549305184334249989]) (.b 2 (.b 2 (.b 0 (.b 0 (.e 34267422722 [549305185424502797,549304978108715017]) (.e 34401656834 [604192874620133381]) (.e 34368126978 [550417684009439237]) (.e 34368126978 [550417685066145797])) (.e 34368126978 [532121810489434117]) (.e 34368126978 [532121809432727557]) (.e 34368126978 [550413284889186309])) (.e 34602893314 [549305185424502817,603348378739683349]) (.e 34368126978 [603366040702963717]) (.e 34435227650 [658517475299573765])) (.e 34401665026 [622488679370338309]) (.e 34368126978 [549318446070251525]) (.e 34435227650 [658517544019054597])) (.e 34401673218 [568164007807684613]) (.e 34401656834 [604192874620133381])) (.e 34368126978 [513825935912722437]) (.e 34368126978 [495811535272792069]) (.e 34368126978 [532121808342474757]))) (by decide +kernel)⟩
def t914 : PLift (Reject s914) := ⟨divide 0 (by decide +kernel) t915.down (certify (t:=(.e 34368126978 [531277384452263941])) (by decide +kernel)) (certify (t:=(.e 34368126978 [513262984869040133])) (by decide +kernel)) (certify (t:=(.e 0 [])) (by decide +kernel))⟩
set_option maxHeartbeats 1400000 in
def t908 : PLift (Reject s908) := ⟨divide 4 (by decide +kernel) (certify (t:=(.b 4 (.e 34351345666 []) (.e 34368126978 [549854735079170053]) (.e 34368126978 [549854734022463493]) (.e 34401656834 [604192874620133381]))) (by decide +kernel)) t914.down (certify (t:=(.e 34368126978 [531277384452263941])) (by decide +kernel)) (certify (t:=(.e 0 [])) (by decide +kernel))⟩
def t870 : PLift (Reject s870) := ⟨divide 5 (by decide +kernel) t871.down t908.down (certify (t:=(.e 34368126978 [549313979303997445])) (by decide +kernel)) (certify (t:=(.e 34401673218 [640221602886594565])) (by decide +kernel))⟩
def t796 : PLift (Reject s796) := ⟨divide 3 (by decide +kernel) t797.down t870.down (certify (t:=(.e 34368126978 [549291647670005765])) (by decide +kernel)) (certify (t:=(.e 34368126978 [549291645472727045])) (by decide +kernel))⟩
def t795 : PLift (Reject s795) := ⟨divide 2 (by decide +kernel) t796.down (certify (t:=(.e 34368126978 [531277386599223301])) (by decide +kernel)) (certify (t:=(.e 0 [])) (by decide +kernel)) (certify (t:=(.e 34368135170 [549278446988169221])) (by decide +kernel))⟩
def s952 := child s793 5 2
def s953 := child s952 1 0
set_option maxHeartbeats 1400000 in
def t953 : PLift (Reject s953) := ⟨certify (t:=(.b 0 (.e 34334552068 [549305184334249989]) (.b 4 (.b 3 (.b 1 (.b 1 (.e 34435235842 [567869131425181701]) (.b 2 (.e 34368126978 [567869131425181701]) (.e 34368126978 [531277383378784261]) (.e 34368126978 [513262983795560453]) (.e 0 [])) (.e 34368126978 [549291508033765381]) (.e 34368126978 [530432822032838661])) (.e 34401689602 [567864937406664709]) (.e 0 []) (.e 34435244034 [567860605949186053])) (.e 34368126978 [531277384452263941]) (.e 34368126978 [513262848503558149]) (.e 34368126978 [549291645472727045])) (.e 34569486338 [567869131425181717,567882325515182093]) (.e 34368126978 [549313979303997445]) (.e 34703679490 [603348378739683349,567869131425181713,35979137044])) (.e 0 []) (.e 0 []))) (by decide +kernel)⟩
def t952 : PLift (Reject s952) := ⟨divide 1 (by decide +kernel) t953.down (certify (t:=(.e 34368126978 [513262987015999493])) (by decide +kernel)) (certify (t:=(.e 0 [])) (by decide +kernel)) (certify (t:=(.e 34301026306 [549278446988169237,512713437361332233])) (by decide +kernel))⟩
def t793 : PLift (Reject s793) := ⟨divide 5 (by decide +kernel) (viaSym 1 t22.down (by decide +kernel)) t795.down t952.down (certify (t:=(.e 0 [])) (by decide +kernel))⟩
def s982 := child s290 4 3
def s986 := child s982 5 3
def t986 : PLift (Reject s986) := ⟨certify (t:=(.b 1 (.e 34368135170 [567869131391635461]) (.e 34368126978 [549287315088728069]) (.e 0 []) (.e 0 []))) (by decide +kernel)⟩
def t982 : PLift (Reject s982) := ⟨divide 5 (by decide +kernel) (viaSym 1 t27.down (by decide +kernel)) (viaSym 7 t795.down (by decide +kernel)) (certify (t:=(.e 34368135170 [567869131391635461,567869132498661381])) (by decide +kernel)) t986.down⟩
def t290 : PLift (Reject s290) := ⟨divide 4 (by decide +kernel) t291.down (certify (t:=(.e 17567939 [])) (by decide +kernel)) t793.down t982.down⟩
def s991 := child s288 2 2
def s992 := child s991 3 0
def s995 := child s992 3 2
def t995 : PLift (Reject s995) := ⟨certify (t:=(.b 1 (.e 34384908292 [549304979182194693]) (.e 34368126978 [549296113362780165]) (.e 0 []) (.e 34368126978 [549291509157564421]))) (by decide +kernel)⟩
def t992 : PLift (Reject s992) := ⟨divide 3 (by decide +kernel) (viaSym 1 t37.down (by decide +kernel)) (viaSym 2 t762.down (by decide +kernel)) t995.down (certify (t:=(.e 34368126978 [567873462916206597])) (by decide +kernel))⟩
def s1002 := child s991 3 2
def s1005 := child s1002 4 2
def t1005 : PLift (Reject s1005) := ⟨certify (t:=(.e 34401689602 [567873460702154757,567868995059699721])) (by decide +kernel)⟩
def t1002 : PLift (Reject s1002) := ⟨divide 4 (by decide +kernel) (viaSym 1 t39.down (by decide +kernel)) (viaSym 7 t986.down (by decide +kernel)) t1005.down (certify (t:=(.e 0 [])) (by decide +kernel))⟩
def t991 : PLift (Reject s991) := ⟨divide 3 (by decide +kernel) t992.down (certify (t:=(.e 17567939 [])) (by decide +kernel)) t1002.down (certify (t:=(.e 0 [])) (by decide +kernel))⟩
def s1008 := child s288 2 3
def s1009 := child s1008 3 0
def t1009 : PLift (Reject s1009) := ⟨divide 3 (by decide +kernel) (viaSym 1 t42.down (by decide +kernel)) (viaSym 7 t762.down (by decide +kernel)) (certify (t:=(.b 1 (.e 34401685508 [549304978108715013]) (.e 34368126978 [549287317269233669]) (.e 34368126978 [531268314554273797]) (.e 0 []))) (by decide +kernel)) (viaSym 7 t995.down (by decide +kernel))⟩
def s1020 := child s1008 3 3
def t1020 : PLift (Reject s1020) := ⟨divide 4 (by decide +kernel) (viaSym 1 t45.down (by decide +kernel)) (viaSym 7 t952.down (by decide +kernel)) (certify (t:=(.e 34368135170 [567869132498661381,567869131391635461])) (by decide +kernel)) (viaSym 7 t1005.down (by decide +kernel))⟩
def t1008 : PLift (Reject s1008) := ⟨divide 3 (by decide +kernel) t1009.down (certify (t:=(.e 17567939 [])) (by decide +kernel)) (certify (t:=(.e 34368126978 [549296114419486725,549296112238981125])) (by decide +kernel)) t1020.down⟩
def t288 : PLift (Reject s288) := ⟨divide 2 (by decide +kernel) (viaSym 8 t9.down (by decide +kernel)) t290.down t991.down t1008.down⟩
def s1025 := child s287 2 1
def s1026 := child s1025 4 0
def s1029 := child s1026 4 2
def s1032 := child s1029 5 2
def t1032 : PLift (Reject s1032) := ⟨certify (t:=(.b 1 (.e 34401689602 [567873460702154757]) (.e 34368126978 [513262987015999493]) (.e 0 []) (.e 34368126978 [458656841533337605]))) (by decide +kernel)⟩
def t1029 : PLift (Reject s1029) := ⟨divide 5 (by decide +kernel) (viaSym 1 t54.down (by decide +kernel)) (certify (t:=(.e 17567811 [])) (by decide +kernel)) t1032.down (certify (t:=(.e 0 [])) (by decide +kernel))⟩
def s1038 := child s1026 4 3
def t1038 : PLift (Reject s1038) := ⟨divide 5 (by decide +kernel) (viaSym 1 t55.down (by decide +kernel)) (certify (t:=(.e 17567811 [])) (by decide +kernel)) (certify (t:=(.e 34368135170 [567869131391635461,567869132498661381])) (by decide +kernel)) (viaSym 8 t1032.down (by decide +kernel))⟩
def t1026 : PLift (Reject s1026) := ⟨divide 4 (by decide +kernel) (viaSym 9 t51.down (by decide +kernel)) (certify (t:=(.e 17567939 [])) (by decide +kernel)) t1029.down t1038.down⟩
def s1043 := child s1025 4 1
def s1044 := child s1043 6 0
def s1047 := child s1044 6 2
def s1049 := child s1047 0 1
def s1050 := child s1049 6 0
def s1051 := child s1050 3 0
def s1052 := child s1051 1 0
def s1054 := child s1052 0 1
def s1055 := child s1054 2 0
def s1056 := child s1055 1 0
def s1058 := child s1056 3 1
def s1059 := child s1058 0 0
def s1061 := child s1059 0 1
def s1062 := child s1061 0 0
set_option maxHeartbeats 1400000 in
def t1062 : PLift (Reject s1062) := ⟨certify (t:=(.b 0 (.e 34401681410 [35962097672,567869130351702021]) (.b 0 (.b 0 (.e 34401681410 [35962097672,567869130351702021]) (.b 2 (.e 34368122882 []) (.b 4 (.b 4 (.e 34384904194 []) (.e 34334564354 [8913355524375626966753286,35962097680]) (.e 34368126978 [621371372535156741]) (.e 34368126978 [621371371461677061])) (.e 34435235842 [35962097672,567869129278222341]) (.e 34468790274 [567886724685754393,37036097540]) (.e 34468782082 [8913355524366830874255366,567869130351702025,35962097696])) (.e 34368135170 [567856071503384581]) (.e 34535907330 [567864933112745989])) (.e 34435235842 [567917716098129925]) (.e 34401681410 [567904454311809029])) (.e 34435235842 [567908920004583429]) (.e 34468782082 [712287990872158213]) (.e 34368126978 [748325602267893765])) (.e 34435235842 [567908920004583429]) (.e 34401681410 [567900056265035781]))) (by decide +kernel)⟩
def t1061 : PLift (Reject s1061) := ⟨divide 0 (by decide +kernel) t1062.down (certify (t:=(.e 34435235842 [567900123911036933])) (by decide +kernel)) (certify (t:=(.e 34502336514 [676250396685643781])) (by decide +kernel)) (certify (t:=(.e 34368126978 [712296802027966469])) (by decide +kernel))⟩
def t1059 : PLift (Reject s1059) := ⟨divide 0 (by decide +kernel) (certify (t:=(.e 34401681410 [35962097672,567869130351702021])) (by decide +kernel)) t1061.down (certify (t:=(.e 34435235842 [567900123911036933])) (by decide +kernel)) (certify (t:=(.e 34401681410 [567895658218262533])) (by decide +kernel))⟩
def t1058 : PLift (Reject s1058) := ⟨divide 0 (by decide +kernel) t1059.down (certify (t:=(.e 34435235842 [567891327817490437])) (by decide +kernel)) (certify (t:=(.e 34468790274 [567895793510264837])) (by decide +kernel)) (certify (t:=(.e 34368126978 [676259205694492677])) (by decide +kernel))⟩
def t1056 : PLift (Reject s1056) := ⟨divide 3 (by decide +kernel) (certify (t:=(.e 34401681410 [35962097672,567869130351702021])) (by decide +kernel)) t1058.down (certify (t:=(.e 34435235842 [567891327817490437])) (by decide +kernel)) (certify (t:=(.e 34401681410 [567891260171489285])) (by decide +kernel))⟩
def t1055 : PLift (Reject s1055) := ⟨divide 1 (by decide +kernel) t1056.down (certify (t:=(.e 34401689602 [567856139166158853])) (by decide +kernel)) (certify (t:=(.e 34401689602 [532100016752693253])) (by decide +kernel)) (certify (t:=(.e 34435244034 [532108813919719429])) (by decide +kernel))⟩
def t1054 : PLift (Reject s1054) := ⟨divide 2 (by decide +kernel) t1055.down (certify (t:=(.e 34368126978 [531277383378784261])) (by decide +kernel)) (certify (t:=(.e 34368126978 [549287315122274309])) (by decide +kernel)) (certify (t:=(.e 34368126978 [549282848356020229])) (by decide +kernel))⟩
def t1052 : PLift (Reject s1052) := ⟨divide 0 (by decide +kernel) (certify (t:=(.e 34368126978 [567869131425181701])) (by decide +kernel)) t1054.down (certify (t:=(.e 34368135170 [567860470623637509])) (by decide +kernel)) (certify (t:=(.e 34401689602 [567856139166158853])) (by decide +kernel))⟩
def t1051 : PLift (Reject s1051) := ⟨divide 1 (by decide +kernel) t1052.down (certify (t:=(.e 34401689602 [567864937406664709])) (by decide +kernel)) (certify (t:=(.e 0 [])) (by decide +kernel)) (certify (t:=(.e 34435244034 [567860605949186053])) (by decide +kernel))⟩
def t1050 : PLift (Reject s1050) := ⟨divide 3 (by decide +kernel) t1051.down (certify (t:=(.e 34368126978 [531277384452263941])) (by decide +kernel)) (certify (t:=(.e 34368126978 [513262848503558149])) (by decide +kernel)) (certify (t:=(.e 34368126978 [531272917686009861])) (by decide +kernel))⟩
def t1049 : PLift (Reject s1049) := ⟨divide 6 (by decide +kernel) t1050.down (certify (t:=(.e 34435235842 [567882531723943941])) (by decide +kernel)) (certify (t:=(.e 34435235842 [567886998490198021])) (by decide +kernel)) (certify (t:=(.e 34435244034 [568172802794205189])) (by decide +kernel))⟩
def t1047 : PLift (Reject s1047) := ⟨divide 0 (by decide +kernel) (certify (t:=(.e 34351345666 [])) (by decide +kernel)) t1049.down (certify (t:=(.e 0 [])) (by decide +kernel)) (certify (t:=(.e 34368126978 [531835934228733957])) (by decide +kernel))⟩
def t1044 : PLift (Reject s1044) := ⟨divide 6 (by decide +kernel) (viaSym 1 t125.down (by decide +kernel)) (certify (t:=(.e 17567811 [])) (by decide +kernel)) t1047.down (viaSym 9 t1047.down (by decide +kernel))⟩
def s1118 := child s1043 6 2
def s1121 := child s1118 7 2
def s1122 := child s1121 1 0
set_option maxHeartbeats 1400000 in
def t1122 : PLift (Reject s1122) := ⟨certify (t:=(.b 0 (.e 34300993538 [549309651100504069]) (.b 6 (.b 3 (.b 1 (.b 0 (.e 34368126978 [567869131425181701]) (.b 2 (.e 34401689602 [9527263112542329203986438,35962097668,567869130351702021]) (.e 34368126978 [531277383378784261]) (.e 34368126978 [549291508033765381]) (.e 34368126978 [513262847430078469])) (.e 34368135170 [567860470623637509]) (.e 0 [])) (.e 34401689602 [567864937406664709]) (.e 0 []) (.e 34435244034 [567860605949186053])) (.e 34368126978 [531277384452263941]) (.e 34368126978 [513262848503558149]) (.e 34368126978 [549291645472727045])) (.e 34435235842 [567882531723943941]) (.e 34368126978 [549313979303997445]) (.e 34435244034 [568172802794205189])) (.e 0 []) (.e 0 []))) (by decide +kernel)⟩
def t1121 : PLift (Reject s1121) := ⟨divide 1 (by decide +kernel) t1122.down (certify (t:=(.e 34368126978 [513262987015999493])) (by decide +kernel)) (certify (t:=(.e 0 [])) (by decide +kernel)) (certify (t:=(.e 34301026306 [549278446988169237,512713437361332233])) (by decide +kernel))⟩
def t1118 : PLift (Reject s1118) := ⟨divide 7 (by decide +kernel) (viaSym 1 t127.down (by decide +kernel)) (certify (t:=(.e 17567811 [])) (by decide +kernel)) t1121.down (certify (t:=(.e 0 [])) (by decide +kernel))⟩
def s1151 := child s1043 6 3
def s1155 := child s1151 7 3
def t1155 : PLift (Reject s1155) := ⟨certify (t:=(.b 1 (.e 34368135170 [567869131391635461]) (.e 34368126978 [549287315088728069]) (.e 0 []) (.e 0 []))) (by decide +kernel)⟩
def t1151 : PLift (Reject s1151) := ⟨divide 7 (by decide +kernel) (viaSym 1 t128.down (by decide +kernel)) (certify (t:=(.e 17567811 [])) (by decide +kernel)) (certify (t:=(.e 34368135170 [567869132498661381,567869131391635461])) (by decide +kernel)) t1155.down⟩
def t1043 : PLift (Reject s1043) := ⟨divide 6 (by decide +kernel) t1044.down (certify (t:=(.e 17567939 [])) (by decide +kernel)) t1118.down t1151.down⟩
def s1160 := child s1025 4 2
def s1161 := child s1160 5 0
def s1164 := child s1161 5 2
def s1165 := child s1164 1 0
set_option maxHeartbeats 1400000 in
def t1165 : PLift (Reject s1165) := ⟨certify (t:=(.b 2 (.e 34435244034 [567868995059699725,567886588253179909]) (.b 1 (.e 34401689602 [567868995059699721,567882190206406661]) (.b 3 (.e 34351345666 []) (.b 6 (.b 0 (.b 0 (.e 34334568450 []) (.e 34670067714 [35962097748,567864662528741417]) (.e 0 []) (.e 34368126978 [496097337429839877])) (.e 34368126978 [531277383378784261]) (.e 34368126978 [513262983795560453]) (.e 34368126978 [513825931618803717])) (.e 34435235842 [567882531723943941]) (.e 34435235842 [567886998490198021]) (.e 34435244034 [568172802794205189])) (.e 0 []) (.e 34368126978 [531844661602799621])) (.e 34368126978 [567037765276262405]) (.e 34368126978 [567037765276262405])) (.e 34401689602 [567882189200019465,567882190206406661]) (.e 34368126978 [567037833995743237]))) (by decide +kernel)⟩
def t1164 : PLift (Reject s1164) := ⟨divide 1 (by decide +kernel) t1165.down (certify (t:=(.e 34368126978 [549296113362780165])) (by decide +kernel)) (certify (t:=(.e 0 [])) (by decide +kernel)) (certify (t:=(.e 34368126978 [530437289922891781])) (by decide +kernel))⟩
def t1161 : PLift (Reject s1161) := ⟨divide 5 (by decide +kernel) (viaSym 1 t134.down (by decide +kernel)) (certify (t:=(.e 17567811 [])) (by decide +kernel)) t1164.down (certify (t:=(.e 34368126978 [567873462916206597])) (by decide +kernel))⟩
def s1195 := child s1160 5 2
def t1195 : PLift (Reject s1195) := ⟨divide 6 (by decide +kernel) (viaSym 1 t136.down (by decide +kernel)) (certify (t:=(.e 17567811 [])) (by decide +kernel)) (certify (t:=(.e 34401689602 [567873460702154757,567868995059699721])) (by decide +kernel)) (certify (t:=(.e 0 [])) (by decide +kernel))⟩
def t1160 : PLift (Reject s1160) := ⟨divide 5 (by decide +kernel) t1161.down (certify (t:=(.e 17567939 [])) (by decide +kernel)) t1195.down (certify (t:=(.e 0 [])) (by decide +kernel))⟩
def s1201 := child s1025 4 3
def s1202 := child s1201 5 0
def s1205 := child s1202 5 2
def t1205 : PLift (Reject s1205) := ⟨certify (t:=(.b 0 (.e 34351345666 []) (.e 34368126978 [531277384452263941]) (.e 0 []) (.e 34368126978 [513821466999508997]))) (by decide +kernel)⟩
def s1210 := child s1202 5 3
def t1210 : PLift (Reject s1210) := ⟨certify (t:=(.b 1 (.e 34368126978 [549859064406462469]) (.e 34368126978 [567028967018983429]) (.e 34435235842 [530437286568267789,567038177677012997]) (.e 0 []))) (by decide +kernel)⟩
def t1202 : PLift (Reject s1202) := ⟨divide 5 (by decide +kernel) (viaSym 1 t139.down (by decide +kernel)) (certify (t:=(.e 17567811 [])) (by decide +kernel)) t1205.down t1210.down⟩
def s1217 := child s1201 5 3
def t1217 : PLift (Reject s1217) := ⟨divide 6 (by decide +kernel) (viaSym 1 t142.down (by decide +kernel)) (certify (t:=(.e 17567811 [])) (by decide +kernel)) (certify (t:=(.e 34368135170 [567869132498661381,567869131391635461])) (by decide +kernel)) (certify (t:=(.e 34368126978 [567873460718927877,549859064406462473])) (by decide +kernel))⟩
def t1201 : PLift (Reject s1201) := ⟨divide 5 (by decide +kernel) t1202.down (certify (t:=(.e 17567939 [])) (by decide +kernel)) (certify (t:=(.e 34368126978 [549296114419486725,549296112238981125])) (by decide +kernel)) t1217.down⟩
def t1025 : PLift (Reject s1025) := ⟨divide 4 (by decide +kernel) t1026.down t1043.down t1160.down t1201.down⟩
def s1222 := child s287 2 2
def s1223 := child s1222 3 0
def s1226 := child s1223 3 2
def s1228 := child s1226 4 1
def t1228 : PLift (Reject s1228) := ⟨certify (t:=(.b 2 (.e 34368126978 [549304908332527621]) (.e 34368126978 [531277386599223301]) (.e 0 []) (.e 34368126978 [512704292202344453]))) (by decide +kernel)⟩
def s1233 := child s1226 4 2
def t1233 : PLift (Reject s1233) := ⟨certify (t:=(.e 34401681410 [35962097668,567882326638981129])) (by decide +kernel)⟩
def t1226 : PLift (Reject s1226) := ⟨divide 4 (by decide +kernel) (viaSym 1 t151.down (by decide +kernel)) t1228.down t1233.down (certify (t:=(.e 0 [])) (by decide +kernel))⟩
def t1223 : PLift (Reject s1223) := ⟨divide 3 (by decide +kernel) (viaSym 9 t261.down (by decide +kernel)) (certify (t:=(.e 17567939 [])) (by decide +kernel)) t1226.down (certify (t:=(.e 34368126978 [549304977068781573])) (by decide +kernel))⟩
def s1236 := child s1222 3 1
def s1237 := child s1236 5 0
def s1241 := child s1237 5 3
def s1242 := child s1241 3 0
def s1244 := child s1242 0 1
set_option maxHeartbeats 1400000 in
def t1244 : PLift (Reject s1244) := ⟨certify (t:=(.b 4 (.b 3 (.b 0 (.b 1 (.e 34384904194 []) (.b 1 (.b 2 (.e 34368159746 [567886588253179909]) (.e 34384891906 [603348380920188933]) (.e 34368126978 [603357111497920517]) (.e 34368126978 [603357111497920517])) (.e 34368126978 [567868996166725637]) (.e 34368126978 [548728560260841477]) (.e 34368126978 [548179077061283845])) (.e 34368126978 [567873394196725765]) (.e 0 [])) (.e 34401656834 [35962097668,567882601583996933]) (.e 34401656834 [35962097668,550431151987748869]) (.e 0 [])) (.e 34368126978 [567869133605687301]) (.e 34401665026 [549313981518049301,548742027048259621]) (.e 34368126978 [567864666839433221])) (.e 34401656834 [604192874620133381]) (.e 34368126978 [603366045030428677]) (.e 34401656834 [640784552873570309]))) (by decide +kernel)⟩
def t1242 : PLift (Reject s1242) := ⟨divide 0 (by decide +kernel) (certify (t:=(.e 34351345666 [])) (by decide +kernel)) t1244.down (certify (t:=(.e 34435186690 [35962097668,567882601583996937])) (by decide +kernel)) (certify (t:=(.e 0 [])) (by decide +kernel))⟩
def t1241 : PLift (Reject s1241) := ⟨divide 3 (by decide +kernel) t1242.down (certify (t:=(.e 34368126978 [603066699751485445])) (by decide +kernel)) (certify (t:=(.e 0 [])) (by decide +kernel)) (certify (t:=(.e 34368126978 [603075427125551109])) (by decide +kernel))⟩
def t1237 : PLift (Reject s1237) := ⟨divide 5 (by decide +kernel) (viaSym 1 t154.down (by decide +kernel)) (viaSym 2 t795.down (by decide +kernel)) (certify (t:=(.e 34401681410 [35962097668,567882326638981129])) (by decide +kernel)) t1241.down⟩
def s1275 := child s1236 5 2
def s1277 := child s1275 6 1
def t1277 : PLift (Reject s1277) := ⟨certify (t:=(.b 2 (.e 34368126978 [549304908332527621]) (.e 34368126978 [531277386599223301]) (.e 0 []) (.e 34368126978 [476121478761934853]))) (by decide +kernel)⟩
def t1275 : PLift (Reject s1275) := ⟨divide 6 (by decide +kernel) (viaSym 1 t156.down (by decide +kernel)) t1277.down (certify (t:=(.e 34401681410 [35962097668,567882326638981129])) (by decide +kernel)) (certify (t:=(.e 0 [])) (by decide +kernel))⟩
def t1236 : PLift (Reject s1236) := ⟨divide 5 (by decide +kernel) t1237.down (certify (t:=(.e 17567939 [])) (by decide +kernel)) t1275.down (certify (t:=(.e 34368126978 [549304977068781573])) (by decide +kernel))⟩
def s1285 := child s1222 3 2
def s1286 := child s1285 4 0
def t1286 : PLift (Reject s1286) := ⟨divide 4 (by decide +kernel) (viaSym 1 t159.down (by decide +kernel)) (viaSym 2 t952.down (by decide +kernel)) (certify (t:=(.e 34334588930 [567882326638981133,567038107867279365,549304979182194705])) (by decide +kernel)) (certify (t:=(.e 34368126978 [567873462916206597])) (by decide +kernel))⟩
def t1285 : PLift (Reject s1285) := ⟨divide 4 (by decide +kernel) t1286.down (certify (t:=(.e 17567939 [])) (by decide +kernel)) (certify (t:=(.e 34368135170 [549304908332527625,549304979182194693])) (by decide +kernel)) (certify (t:=(.e 0 [])) (by decide +kernel))⟩
def t1222 : PLift (Reject s1222) := ⟨divide 3 (by decide +kernel) t1223.down t1236.down t1285.down (certify (t:=(.e 0 [])) (by decide +kernel))⟩
def s1295 := child s287 2 3
def s1296 := child s1295 3 0
def s1299 := child s1296 3 2
def s1306 := child s1299 4 2
def t1306 : PLift (Reject s1306) := ⟨certify (t:=(.e 34468814850 [8913355506365624356298778,567869132498661393,567873460702154773])) (by decide +kernel)⟩
def t1299 : PLift (Reject s1299) := ⟨divide 4 (by decide +kernel) (viaSym 1 t168.down (by decide +kernel)) (certify (t:=(.b 3 (.e 34368126978 [8913355524384420912291846]) (.e 34368126978 [603352574905159685]) (.e 34368126978 [620799626454634501]) (.e 0 []))) (by decide +kernel)) t1306.down (certify (t:=(.e 0 [])) (by decide +kernel))⟩
def s1308 := child s1296 3 3
def t1308 : PLift (Reject s1308) := ⟨divide 4 (by decide +kernel) (viaSym 1 t169.down (by decide +kernel)) (viaSym 11 t1228.down (by decide +kernel)) (certify (t:=(.e 34368135170 [567869132498661381,567869131391635461])) (by decide +kernel)) (certify (t:=(.e 34384904194 [567882327729233929,549867927022211077])) (by decide +kernel))⟩
def t1296 : PLift (Reject s1296) := ⟨divide 3 (by decide +kernel) (viaSym 9 t212.down (by decide +kernel)) (certify (t:=(.e 17567939 [])) (by decide +kernel)) t1299.down t1308.down⟩
def s1313 := child s1295 3 1
def s1316 := child s1313 5 2
def s1318 := child s1316 6 1
def s1319 := child s1318 5 0
def s1320 := child s1319 2 0
set_option maxHeartbeats 1400000 in
def t1320 : PLift (Reject s1320) := ⟨certify (t:=(.b 4 (.b 1 (.b 1 (.e 34368126978 [9215658442397966307549190]) (.b 4 (.e 34351353858 []) (.e 34368126978 [9215808340207964764639238]) (.e 0 []) (.e 34368126978 [603352572758200325])) (.e 34368126978 [549291508033765381]) (.e 34368126978 [566756426631483397])) (.b 2 (.e 34368126978 [549854735079170053]) (.e 34368126978 [8913355506365624356298758]) (.e 34368126978 [549854735079170053]) (.e 0 [])) (.e 34401673218 [568164007807684613]) (.e 34368126978 [568163802722721797])) (.b 6 (.e 34368126978 [603357110407667717]) (.e 34368126978 [9215808340207964764639238]) (.e 0 []) (.e 34368126978 [603357110407667717])) (.e 34368126978 [621371577636892677]) (.e 34401673218 [640221602886594565]))) (by decide +kernel)⟩
def t1319 : PLift (Reject s1319) := ⟨divide 2 (by decide +kernel) t1320.down (certify (t:=(.e 34368126978 [531277386599223301])) (by decide +kernel)) (certify (t:=(.e 0 [])) (by decide +kernel)) (certify (t:=(.e 34368135170 [549278446988169221])) (by decide +kernel))⟩
def t1318 : PLift (Reject s1318) := ⟨divide 5 (by decide +kernel) t1319.down (certify (t:=(.e 34368126978 [603352574905159685])) (by decide +kernel)) (certify (t:=(.e 34368126978 [620799626454634501])) (by decide +kernel)) (certify (t:=(.e 0 [])) (by decide +kernel))⟩
def t1316 : PLift (Reject s1316) := ⟨divide 6 (by decide +kernel) (viaSym 1 t177.down (by decide +kernel)) t1318.down (certify (t:=(.e 34368126978 [531290578542264325,8913355506365624356298758])) (by decide +kernel)) (certify (t:=(.e 0 [])) (by decide +kernel))⟩
def s1353 := child s1313 5 3
def t1353 : PLift (Reject s1353) := ⟨divide 6 (by decide +kernel) (viaSym 1 t178.down (by decide +kernel)) (viaSym 11 t1277.down (by decide +kernel)) (certify (t:=(.e 34368135170 [567869132498661381,567869131391635461])) (by decide +kernel)) (certify (t:=(.e 34368118786 [35962097668,567882327729233929])) (by decide +kernel))⟩
def t1313 : PLift (Reject s1313) := ⟨divide 5 (by decide +kernel) (viaSym 9 t1237.down (by decide +kernel)) (certify (t:=(.e 17567939 [])) (by decide +kernel)) t1316.down t1353.down⟩
def s1359 := child s1295 3 3
def s1360 := child s1359 4 0
def s1363 := child s1360 4 2
def t1363 : PLift (Reject s1363) := ⟨certify (t:=(.e 34435244034 [8913428140420415644622854,9527263149138679291318290,567037902748770345])) (by decide +kernel)⟩
def t1360 : PLift (Reject s1360) := ⟨divide 4 (by decide +kernel) (viaSym 1 t185.down (by decide +kernel)) (viaSym 2 t986.down (by decide +kernel)) t1363.down (certify (t:=(.e 34368126978 [567882327729233937,549872188669956101])) (by decide +kernel))⟩
def t1359 : PLift (Reject s1359) := ⟨divide 4 (by decide +kernel) t1360.down (certify (t:=(.e 17567939 [])) (by decide +kernel)) (certify (t:=(.e 34368126978 [549296114419486725,549296112238981125])) (by decide +kernel)) (certify (t:=(.e 34368126978 [549304978108715013,531009103582322697])) (by decide +kernel))⟩
def t1295 : PLift (Reject s1295) := ⟨divide 3 (by decide +kernel) t1296.down t1313.down (certify (t:=(.e 34368126978 [567037902748770309,567037902715224069])) (by decide +kernel)) t1359.down⟩
def t287 : PLift (Reject s287) := ⟨divide 2 (by decide +kernel) t288.down t1025.down t1222.down t1295.down⟩
def s1368 := child s1 0 2
def s1369 := child s1368 1 0
def s1371 := child s1369 1 1
def s1373 := child s1371 3 1
def t1373 : PLift (Reject s1373) := ⟨divide 5 (by decide +kernel) (viaSym 11 t55.down (by decide +kernel)) (viaSym 4 t1047.down (by decide +kernel)) (viaSym 4 t1164.down (by decide +kernel)) (viaSym 4 t1205.down (by decide +kernel))⟩
def s1379 := child s1371 3 3
def t1379 : PLift (Reject s1379) := ⟨divide 4 (by decide +kernel) (viaSym 1 t200.down (by decide +kernel)) (viaSym 11 t1241.down (by decide +kernel)) (certify (t:=(.e 34368135170 [567869132498661381,567869131391635461])) (by decide +kernel)) (viaSym 4 t1363.down (by decide +kernel))⟩
def t1371 : PLift (Reject s1371) := ⟨divide 3 (by decide +kernel) (viaSym 9 t1009.down (by decide +kernel)) t1373.down (certify (t:=(.e 34435252226 [37069656068,549309512537743377])) (by decide +kernel)) t1379.down⟩
def s1384 := child s1369 1 2
def s1385 := child s1384 2 0
def t1385 : PLift (Reject s1385) := ⟨divide 2 (by decide +kernel) (viaSym 1 t206.down (by decide +kernel)) (viaSym 2 t995.down (by decide +kernel)) (certify (t:=(.e 34435244034 [9527335801770819059589134])) (by decide +kernel)) (certify (t:=(.e 34368126978 [567873462916206597])) (by decide +kernel))⟩
def s1390 := child s1384 2 1
def s1393 := child s1390 4 2
def t1393 : PLift (Reject s1393) := ⟨certify (t:=(.e 34569486338 [9527335801770819059589150,567868995059699741])) (by decide +kernel)⟩
def t1390 : PLift (Reject s1390) := ⟨divide 4 (by decide +kernel) (viaSym 11 t169.down (by decide +kernel)) (viaSym 11 t1210.down (by decide +kernel)) t1393.down (certify (t:=(.e 34368126978 [567873462916206597])) (by decide +kernel))⟩
def t1384 : PLift (Reject s1384) := ⟨divide 2 (by decide +kernel) t1385.down t1390.down (certify (t:=(.e 34368135170 [549309512537743369,549304979182194693])) (by decide +kernel)) (certify (t:=(.e 0 [])) (by decide +kernel))⟩
def t1369 : PLift (Reject s1369) := ⟨divide 1 (by decide +kernel) (viaSym 8 t247.down (by decide +kernel)) t1371.down t1384.down (certify (t:=(.e 34368126978 [567042437127479301])) (by decide +kernel))⟩
def s1398 := child s1368 1 1
def s1400 := child s1398 3 1
def s1402 := child s1400 5 1
def s1405 := child s1402 7 2
def t1405 : PLift (Reject s1405) := ⟨certify (t:=(.b 7 (.e 34401689602 [568168337101430789]) (.e 34368126978 [639944459350585349]) (.e 0 []) (.e 34368126978 [639957790929866757]))) (by decide +kernel)⟩
def t1402 : PLift (Reject s1402) := ⟨divide 7 (by decide +kernel) (viaSym 11 t128.down (by decide +kernel)) (certify (t:=(.e 17567811 [])) (by decide +kernel)) t1405.down (certify (t:=(.b 7 (.e 34368135170 [9527265491577902277206022]) (.e 34368126978 [639944459350585349]) (.e 0 []) (.e 34368126978 [639957790929866757]))) (by decide +kernel))⟩
def s1416 := child s1400 5 3
def s1420 := child s1416 6 3
def t1420 : PLift (Reject s1420) := ⟨certify (t:=(.e 34368151554 [9527263168283443433709574,9215884415866364060639250,567869131391635497])) (by decide +kernel)⟩
def t1416 : PLift (Reject s1416) := ⟨divide 6 (by decide +kernel) (viaSym 1 t221.down (by decide +kernel)) (certify (t:=(.e 17567811 [])) (by decide +kernel)) (certify (t:=(.e 34368135170 [567869132498661381,567869131391635461])) (by decide +kernel)) t1420.down⟩
def t1400 : PLift (Reject s1400) := ⟨divide 5 (by decide +kernel) (viaSym 9 t1202.down (by decide +kernel)) t1402.down (certify (t:=(.e 34435252226 [37069656068,549309512537743377])) (by decide +kernel)) t1416.down⟩
def s1421 := child s1398 3 2
def s1422 := child s1421 4 0
def t1422 : PLift (Reject s1422) := ⟨divide 4 (by decide +kernel) (viaSym 1 t227.down (by decide +kernel)) (certify (t:=(.e 17567811 [])) (by decide +kernel)) (viaSym 2 t1393.down (by decide +kernel)) (certify (t:=(.e 34368126978 [567873462916206597])) (by decide +kernel))⟩
def s1427 := child s1421 4 1
def s1430 := child s1427 6 2
def t1430 : PLift (Reject s1430) := ⟨certify (t:=(.e 34468806658 [567046836247732253,9527335801770819059589150])) (by decide +kernel)⟩
def t1427 : PLift (Reject s1427) := ⟨divide 6 (by decide +kernel) (viaSym 11 t178.down (by decide +kernel)) (certify (t:=(.e 17567811 [])) (by decide +kernel)) t1430.down (certify (t:=(.e 34368126978 [567873462916206597])) (by decide +kernel))⟩
def t1421 : PLift (Reject s1421) := ⟨divide 4 (by decide +kernel) t1422.down t1427.down (certify (t:=(.e 34435252226 [37069656068,549309512537743377])) (by decide +kernel)) (certify (t:=(.e 0 [])) (by decide +kernel))⟩
def t1398 : PLift (Reject s1398) := ⟨divide 3 (by decide +kernel) (viaSym 8 t1296.down (by decide +kernel)) t1400.down t1421.down (certify (t:=(.e 34368126978 [567042437127479301])) (by decide +kernel))⟩
def s1435 := child s1368 1 2
def s1436 := child s1435 2 0
def s1438 := child s1436 2 1
def t1438 : PLift (Reject s1438) := ⟨divide 4 (by decide +kernel) (viaSym 11 t45.down (by decide +kernel)) (viaSym 3 t1032.down (by decide +kernel)) (viaSym 3 t1233.down (by decide +kernel)) (viaSym 3 t1306.down (by decide +kernel))⟩
def t1436 : PLift (Reject s1436) := ⟨divide 2 (by decide +kernel) (viaSym 9 t279.down (by decide +kernel)) t1438.down (certify (t:=(.e 34368126978 [567042438251278341,549309512537743369])) (by decide +kernel)) (certify (t:=(.e 34368126978 [549304977068781573])) (by decide +kernel))⟩
def s1445 := child s1435 2 1
def s1447 := child s1445 4 1
def t1447 : PLift (Reject s1447) := ⟨divide 6 (by decide +kernel) (viaSym 11 t142.down (by decide +kernel)) (viaSym 11 t1155.down (by decide +kernel)) (certify (t:=(.e 34401681410 [35962097668,567882326638981129])) (by decide +kernel)) (viaSym 11 t1420.down (by decide +kernel))⟩
def t1445 : PLift (Reject s1445) := ⟨divide 4 (by decide +kernel) (viaSym 9 t1360.down (by decide +kernel)) t1447.down (certify (t:=(.e 34435252226 [37069656068,549309512537743377])) (by decide +kernel)) (certify (t:=(.e 34368126978 [549304977068781573])) (by decide +kernel))⟩
def t1435 : PLift (Reject s1435) := ⟨divide 2 (by decide +kernel) t1436.down t1445.down (certify (t:=(.e 34368126978 [567042438251278341,567046836247732233])) (by decide +kernel)) (certify (t:=(.e 0 [])) (by decide +kernel))⟩
def t1368 : PLift (Reject s1368) := ⟨divide 1 (by decide +kernel) t1369.down t1398.down t1435.down (certify (t:=(.e 0 [])) (by decide +kernel))⟩
def s1457 := child s1 0 3
def s1459 := child s1457 1 1
def s1461 := child s1459 3 1
def s1463 := child s1461 5 1
def t1463 : PLift (Reject s1463) := ⟨divide 7 (by decide +kernel) (viaSym 11 t127.down (by decide +kernel)) (certify (t:=(.e 17567811 [])) (by decide +kernel)) (certify (t:=(.e 34401681410 [567886862124716037])) (by decide +kernel)) (viaSym 11 t1405.down (by decide +kernel))⟩
def s1468 := child s1461 5 2
def s1471 := child s1468 6 2
def t1471 : PLift (Reject s1471) := ⟨certify (t:=(.e 34401681410 [567886862124716037])) (by decide +kernel)⟩
def t1468 : PLift (Reject s1468) := ⟨divide 6 (by decide +kernel) (viaSym 1 t269.down (by decide +kernel)) (certify (t:=(.e 17567811 [])) (by decide +kernel)) t1471.down (certify (t:=(.e 0 [])) (by decide +kernel))⟩
def t1461 : PLift (Reject s1461) := ⟨divide 5 (by decide +kernel) (viaSym 9 t1161.down (by decide +kernel)) t1463.down t1468.down (certify (t:=(.e 34401681410 [35979137028,549309512554516489])) (by decide +kernel))⟩
def s1474 := child s1459 3 2
def s1475 := child s1474 4 0
def s1478 := child s1475 4 2
def t1478 : PLift (Reject s1478) := ⟨certify (t:=(.e 34401681410 [567886862124716037])) (by decide +kernel)⟩
def t1475 : PLift (Reject s1475) := ⟨divide 4 (by decide +kernel) (certify (t:=(.e 34317791234 [])) (by decide +kernel)) (certify (t:=(.e 17567811 [])) (by decide +kernel)) t1478.down (viaSym 9 t1478.down (by decide +kernel))⟩
def s1480 := child s1474 4 1
def s1483 := child s1480 6 2
def t1483 : PLift (Reject s1483) := ⟨certify (t:=(.e 34401681410 [567886862124716037])) (by decide +kernel)⟩
def t1480 : PLift (Reject s1480) := ⟨divide 6 (by decide +kernel) (viaSym 11 t177.down (by decide +kernel)) (certify (t:=(.e 17567811 [])) (by decide +kernel)) t1483.down (certify (t:=(.e 34368126978 [567873462916206597])) (by decide +kernel))⟩
def t1474 : PLift (Reject s1474) := ⟨divide 4 (by decide +kernel) t1475.down t1480.down (certify (t:=(.e 34368126978 [548746564714500101,9206214880931078980112390])) (by decide +kernel)) (certify (t:=(.e 0 [])) (by decide +kernel))⟩
def s1487 := child s1459 3 3
def s1489 := child s1487 4 1
def t1489 : PLift (Reject s1489) := ⟨divide 6 (by decide +kernel) (viaSym 11 t156.down (by decide +kernel)) (certify (t:=(.e 17567811 [])) (by decide +kernel)) (viaSym 11 t1483.down (by decide +kernel)) (viaSym 11 t1430.down (by decide +kernel))⟩
def t1487 : PLift (Reject s1487) := ⟨divide 4 (by decide +kernel) (viaSym 9 t1422.down (by decide +kernel)) t1489.down (certify (t:=(.e 34368126978 [549296112238981125,549296114419486725])) (by decide +kernel)) (certify (t:=(.e 34401681410 [35979137028,549309512554516489])) (by decide +kernel))⟩
def t1459 : PLift (Reject s1459) := ⟨divide 3 (by decide +kernel) (viaSym 8 t1223.down (by decide +kernel)) t1461.down t1474.down t1487.down⟩
def s1497 := child s1457 1 3
def s1499 := child s1497 2 1
def s1501 := child s1499 4 1
def t1501 : PLift (Reject s1501) := ⟨divide 6 (by decide +kernel) (viaSym 11 t136.down (by decide +kernel)) (viaSym 11 t1121.down (by decide +kernel)) (viaSym 11 t1471.down (by decide +kernel)) (certify (t:=(.e 34368126978 [567882327729233933,567886724652208137])) (by decide +kernel))⟩
def t1499 : PLift (Reject s1499) := ⟨divide 4 (by decide +kernel) (viaSym 9 t1286.down (by decide +kernel)) t1501.down (certify (t:=(.e 34368126978 [549309377279287301,9215808340207964764639238])) (by decide +kernel)) (certify (t:=(.e 34401681410 [35979137028,549309512554516489])) (by decide +kernel))⟩
def t1497 : PLift (Reject s1497) := ⟨divide 2 (by decide +kernel) (viaSym 8 t1436.down (by decide +kernel)) t1499.down (certify (t:=(.e 34368126978 [567037902748770309,567037902715224069])) (by decide +kernel)) (certify (t:=(.e 34368126978 [567042440364691461,566760962150764553])) (by decide +kernel))⟩
def t1457 : PLift (Reject s1457) := ⟨divide 1 (by decide +kernel) (viaSym 7 t1369.down (by decide +kernel)) t1459.down (certify (t:=(.e 34368126978 [603352711304187909,603352713451147269])) (by decide +kernel)) t1497.down⟩
def t1 : PLift (Reject s1) := ⟨divide 0 (by decide +kernel) t2.down t287.down t1368.down t1457.down⟩
def s1510 := child s0 0 1
def s1512 := child s1510 2 1
def s1514 := child s1512 4 1
def s1517 := child s1514 6 2
def s1520 := child s1517 7 2
def s1522 := child s1520 8 1
def t1522 : PLift (Reject s1522) := ⟨certify (t:=(.e 17567811 [])) (by decide +kernel)⟩
def s1523 := child s1520 8 2
def t1523 : PLift (Reject s1523) := ⟨certify (t:=(.e 34401697794 [568154935678869509,567868995059699721])) (by decide +kernel)⟩
def t1520 : PLift (Reject s1520) := ⟨divide 8 (by decide +kernel) (viaSym 1 t1121.down (by decide +kernel)) t1522.down t1523.down (certify (t:=(.e 0 [])) (by decide +kernel))⟩
def t1517 : PLift (Reject s1517) := ⟨divide 7 (by decide +kernel) (viaSym 9 t1463.down (by decide +kernel)) (certify (t:=(.e 17567939 [])) (by decide +kernel)) t1520.down (certify (t:=(.e 0 [])) (by decide +kernel))⟩
def s1526 := child s1514 6 3
def s1530 := child s1526 7 3
def t1530 : PLift (Reject s1530) := ⟨divide 8 (by decide +kernel) (viaSym 1 t1155.down (by decide +kernel)) (viaSym 6 t1522.down (by decide +kernel)) (certify (t:=(.e 34368135170 [567869132498661381,567869131391635461])) (by decide +kernel)) (viaSym 7 t1523.down (by decide +kernel))⟩
def t1526 : PLift (Reject s1526) := ⟨divide 7 (by decide +kernel) (viaSym 9 t1402.down (by decide +kernel)) (certify (t:=(.e 17567939 [])) (by decide +kernel)) (certify (t:=(.e 34368126978 [549296114419486725,549296112238981125])) (by decide +kernel)) t1530.down⟩
def t1514 : PLift (Reject s1514) := ⟨divide 6 (by decide +kernel) (viaSym 8 t1043.down (by decide +kernel)) (certify (t:=(.e 17576003 [])) (by decide +kernel)) t1517.down t1526.down⟩
def s1535 := child s1512 4 2
def s1538 := child s1535 5 2
def t1538 : PLift (Reject s1538) := ⟨divide 6 (by decide +kernel) (viaSym 9 t1501.down (by decide +kernel)) (certify (t:=(.e 17567939 [])) (by decide +kernel)) (certify (t:=(.e 34368135170 [549304979182194693,549304908332527625])) (by decide +kernel)) (certify (t:=(.e 0 [])) (by decide +kernel))⟩
def t1535 : PLift (Reject s1535) := ⟨divide 5 (by decide +kernel) (viaSym 8 t1461.down (by decide +kernel)) (certify (t:=(.e 17576003 [])) (by decide +kernel)) t1538.down (certify (t:=(.e 0 [])) (by decide +kernel))⟩
def s1544 := child s1512 4 3
def s1546 := child s1544 5 1
def t1546 : PLift (Reject s1546) := ⟨certify (t:=(.e 17576003 [])) (by decide +kernel)⟩
def s1548 := child s1544 5 3
def t1548 : PLift (Reject s1548) := ⟨divide 6 (by decide +kernel) (viaSym 9 t1447.down (by decide +kernel)) (certify (t:=(.e 17567939 [])) (by decide +kernel)) (certify (t:=(.e 34368126978 [549296112238981125,549296114419486725])) (by decide +kernel)) (certify (t:=(.e 34368126978 [549304978108715013,531009103582322697])) (by decide +kernel))⟩
def t1544 : PLift (Reject s1544) := ⟨divide 5 (by decide +kernel) (viaSym 8 t1400.down (by decide +kernel)) t1546.down (certify (t:=(.e 34368126978 [567037902748770309,567037902715224069])) (by decide +kernel)) t1548.down⟩
def t1512 : PLift (Reject s1512) := ⟨divide 4 (by decide +kernel) (viaSym 7 t1025.down (by decide +kernel)) t1514.down t1535.down t1544.down⟩
def s1553 := child s1510 2 2
def s1555 := child s1553 3 1
def s1558 := child s1555 5 2
def s1560 := child s1558 6 1
def t1560 : PLift (Reject s1560) := ⟨divide 8 (by decide +kernel) (viaSym 1 t1277.down (by decide +kernel)) (certify (t:=(.e 17567811 [])) (by decide +kernel)) (certify (t:=(.e 34401697794 [567868995059699717,9527335801770683801149446,567046836247732229,568168337101430789])) (by decide +kernel)) (certify (t:=(.e 34368126978 [567873462916206597])) (by decide +kernel))⟩
def t1558 : PLift (Reject s1558) := ⟨divide 6 (by decide +kernel) (viaSym 9 t1489.down (by decide +kernel)) t1560.down (certify (t:=(.e 34435252226 [37069656068,549309512537743377])) (by decide +kernel)) (certify (t:=(.e 0 [])) (by decide +kernel))⟩
def t1555 : PLift (Reject s1555) := ⟨divide 5 (by decide +kernel) (viaSym 8 t1313.down (by decide +kernel)) (viaSym 8 t1546.down (by decide +kernel)) t1558.down (certify (t:=(.e 34368126978 [567042437127479301])) (by decide +kernel))⟩
def s1568 := child s1553 3 2
def s1570 := child s1568 4 1
def t1570 : PLift (Reject s1570) := ⟨certify (t:=(.e 17576003 [])) (by decide +kernel)⟩
def t1568 : PLift (Reject s1568) := ⟨divide 4 (by decide +kernel) (viaSym 8 t1499.down (by decide +kernel)) t1570.down (certify (t:=(.e 34368126978 [567042438251278341,567046836247732233])) (by decide +kernel)) (certify (t:=(.e 0 [])) (by decide +kernel))⟩
def t1553 : PLift (Reject s1553) := ⟨divide 3 (by decide +kernel) (viaSym 7 t1459.down (by decide +kernel)) t1555.down t1568.down (certify (t:=(.e 0 [])) (by decide +kernel))⟩
def s1574 := child s1510 2 3
def s1578 := child s1574 3 3
def t1578 : PLift (Reject s1578) := ⟨divide 4 (by decide +kernel) (viaSym 8 t1445.down (by decide +kernel)) (viaSym 8 t1570.down (by decide +kernel)) (certify (t:=(.e 34368126978 [567037902748770309,567037902715224069])) (by decide +kernel)) (certify (t:=(.e 34368126978 [567042440364691461,566760962150764553])) (by decide +kernel))⟩
def t1574 : PLift (Reject s1574) := ⟨divide 3 (by decide +kernel) (viaSym 7 t1398.down (by decide +kernel)) (viaSym 7 t1555.down (by decide +kernel)) (certify (t:=(.e 34368126978 [603352711304187909,603352713451147269])) (by decide +kernel)) t1578.down⟩
def t1510 : PLift (Reject s1510) := ⟨divide 2 (by decide +kernel) (viaSym 6 t287.down (by decide +kernel)) t1512.down t1553.down t1574.down⟩
def s1583 := child s0 0 2
def s1586 := child s1583 1 2
def t1586 : PLift (Reject s1586) := ⟨divide 2 (by decide +kernel) (viaSym 7 t1497.down (by decide +kernel)) (viaSym 7 t1578.down (by decide +kernel)) (certify (t:=(.e 34368126978 [603348380903415813,603352850890108937])) (by decide +kernel)) (certify (t:=(.e 0 [])) (by decide +kernel))⟩
def t1583 : PLift (Reject s1583) := ⟨divide 1 (by decide +kernel) (viaSym 6 t1457.down (by decide +kernel)) (viaSym 6 t1574.down (by decide +kernel)) t1586.down (certify (t:=(.e 0 [])) (by decide +kernel))⟩
def t0 : PLift (Reject s0) := ⟨divide 0 (by decide +kernel) t1.down t1510.down t1583.down (viaSym 11 t1583.down (by decide +kernel))⟩
def s1593 := initial (1,0,0,0,0,0)
def s1594 := child s1593 1 0
def s1596 := child s1594 0 1
def s1597 := child s1596 4 0
def s1603 := child s1597 3 1
def s1609 := child s1603 1 1
def s1610 := child s1609 4 0
def s1611 := child s1610 1 0
set_option maxHeartbeats 1400000 in
def t1611 : PLift (Reject s1611) := ⟨certify (t:=(.b 0 (.b 1 (.e 34351349762 []) (.e 34401673218 [35979137032,10122506128217673244221446]) (.e 34401673218 [640217136103567369,35979137028]) (.e 0 [])) (.b 1 (.b 1 (.e 34401681410 [531004840810778629,35979137028]) (.b 3 (.e 34351349762 []) (.e 18100419 []) (.b 0 (.e 34351349762 []) (.e 34401681410 [640217135013314565,35979137028]) (.e 0 []) (.e 0 [])) (.e 0 [])) (.e 34401681410 [531004840810778629,35979137028]) (.e 34401681410 [531004840810778629,35979137028])) (.e 34368126978 [495239793486188549]) (.e 34368126978 [513227666276331525]) (.e 34368126978 [495226530626387973])) (.e 34368118786 [440651377629581317]) (.e 34368126978 [495239793486188549]))) (by decide +kernel)⟩
def s1636 := child s1610 1 1
def s1637 := child s1636 1 0
def s1638 := child s1637 0 0
set_option maxHeartbeats 1400000 in
def t1638 : PLift (Reject s1638) := ⟨certify (t:=(.b 2 (.e 34351349762 []) (.b 1 (.b 0 (.e 34368131074 []) (.b 0 (.e 34334568450 [35979137028]) (.e 34401673218 [604188335846866949,35979137036]) (.e 34401673218 [622484209333325829,35979137036]) (.e 0 [])) (.e 34502352898 [604188335846866949]) (.e 0 [])) (.e 34401681410 [639935660036599813,35979137028]) (.e 34368126978 [639957789856387077]) (.e 34368118786 [639940125729374213,35979137036])) (.b 0 (.e 34368131074 []) (.e 34502352898 [604188335846866949]) (.e 0 []) (.e 0 [])) (.e 0 []))) (by decide +kernel)⟩
def s1659 := child s1637 0 1
set_option maxHeartbeats 1400000 in
def t1659 : PLift (Reject s1659) := ⟨certify (t:=(.b 2 (.e 34401681410 [494976041644331013,35979137028]) (.b 4 (.e 34401681410 [531004840810778629,35979137028]) (.b 6 (.e 34351349762 []) (.e 18100419 []) (.e 34468790274 [8309117398804653300396038]) (.e 0 [])) (.e 34401681410 [531004840810778629,35979137028]) (.e 34401681410 [531004840810778629,35979137028])) (.e 34401681410 [494976041644331013,35979137028]) (.e 34401681410 [494976041644331013,35979137028]))) (by decide +kernel)⟩
def t1637 : PLift (Reject s1637) := ⟨divide 0 (by decide +kernel) t1638.down t1659.down (certify (t:=(.e 34368126978 [477220996929671173])) (by decide +kernel)) (certify (t:=(.e 34368126978 [459206598419927045])) (by decide +kernel))⟩
def s1674 := child s1636 1 1
def s1675 := child s1674 1 0
def s1677 := child s1675 5 1
def s1678 := child s1677 2 0
set_option maxHeartbeats 1400000 in
def t1678 : PLift (Reject s1678) := ⟨certify (t:=(.b 5 (.e 34351349762 []) (.b 1 (.b 0 (.e 34351349762 []) (.b 0 (.e 34334568450 [35979137028]) (.e 34502352898 [604188335846866949]) (.e 34535907330 [604469809750102021]) (.e 0 [])) (.e 34502352898 [604188335846866949]) (.e 0 [])) (.e 34401681410 [639935660036599813,35979137028]) (.e 34368126978 [639957789856387077]) (.e 34435252226 [35979137032,568172731894218757])) (.b 0 (.e 34351349762 []) (.e 34502352898 [604188335846866949]) (.e 0 []) (.e 0 [])) (.e 0 []))) (by decide +kernel)⟩
set_option maxHeartbeats 1400000 in
def t1677 : PLift (Reject s1677) := ⟨divide 2 (by decide +kernel) t1678.down (certify (t:=(.b 7 (.e 34351349762 []) (.e 34468798466 [477243115964342281,35979137036]) (.e 34468798466 [477247582730596357]) (.e 0 []))) (by decide +kernel)) (certify (t:=(.e 34368126978 [441187801863409669])) (by decide +kernel)) (certify (t:=(.e 34368126978 [441183403816636421])) (by decide +kernel))⟩
set_option maxHeartbeats 1400000 in
def t1675 : PLift (Reject s1675) := ⟨divide 5 (by decide +kernel) (certify (t:=(.e 34401689602 [35979137028])) (by decide +kernel)) t1677.down (certify (t:=(.e 34368118786 [548737768688046085])) (by decide +kernel)) (certify (t:=(.b 4 (.e 34468798466 [531004841901031433,35979137036]) (.e 34468798466 [567033639977226249,35979137036]) (.e 34468798466 [531004841901031433,35979137036]) (.e 34468798466 [531004841901031433,35979137036]))) (by decide +kernel))⟩
def s1712 := child s1674 1 1
set_option maxHeartbeats 1400000 in
def t1712 : PLift (Reject s1712) := ⟨certify (t:=(.b 6 (.e 34351349762 []) (.b 0 (.b 0 (.e 34351349762 []) (.e 34401673218 [658513009606799365]) (.e 34368126978 [639957789856387077]) (.e 34334572546 [604188333699907589,35979137052])) (.e 34502361090 [549863663193960453]) (.e 34535923714 [568159536680419333]) (.e 0 [])) (.e 34502361090 [549863663193960453]) (.e 0 []))) (by decide +kernel)⟩
def t1674 : PLift (Reject s1674) := ⟨divide 1 (by decide +kernel) t1675.down t1712.down (certify (t:=(.e 34368118786 [477243124602499077])) (by decide +kernel)) (certify (t:=(.e 34401673218 [477243124602499077,477243118128074757])) (by decide +kernel))⟩
def t1636 : PLift (Reject s1636) := ⟨divide 1 (by decide +kernel) t1637.down t1674.down (certify (t:=(.e 34368118786 [495257523112243205])) (by decide +kernel)) (certify (t:=(.e 34401673218 [495257523112243205,495257517711298565])) (by decide +kernel))⟩
def t1610 : PLift (Reject s1610) := ⟨divide 1 (by decide +kernel) t1611.down t1636.down (certify (t:=(.e 34368118786 [513271921621987333])) (by decide +kernel)) (certify (t:=(.e 34401673218 [513271921621987333,513271917294522373])) (by decide +kernel))⟩
set_option maxHeartbeats 1400000 in
def t1609 : PLift (Reject s1609) := ⟨divide 4 (by decide +kernel) t1610.down (certify (t:=(.e 17568067 [])) (by decide +kernel)) (certify (t:=(.b 5 (.e 34368126978 [35979137028]) (.e 34368126978 [603357108260708357]) (.e 34368126978 [603075633267220485]) (.e 34368126978 [567051233221025797]))) (by decide +kernel)) (certify (t:=(.e 34368118786 [639935661143625733,35979137028])) (by decide +kernel))⟩
set_option maxHeartbeats 1400000 in
def t1603 : PLift (Reject s1603) := ⟨divide 1 (by decide +kernel) (certify (t:=(.b 1 (.e 34301009924 [35979137028]) (.e 34334564354 [35979137028]) (.e 34334564354 [35979137028]) (.e 0 []))) (by decide +kernel)) t1609.down (certify (t:=(.e 34368118786 [531286320131731461])) (by decide +kernel)) (certify (t:=(.e 34401673218 [531286320131731461,531286316877746181])) (by decide +kernel))⟩
set_option maxHeartbeats 1400000 in
def t1597 : PLift (Reject s1597) := ⟨divide 3 (by decide +kernel) (certify (t:=(.b 2 (.e 34384904194 []) (.e 34351345666 []) (.e 34351345666 []) (.e 34351345666 []))) (by decide +kernel)) t1603.down (certify (t:=(.e 34368118786 [549300718641475589])) (by decide +kernel)) (certify (t:=(.e 34401673218 [549300718641475589,549300716460969989])) (by decide +kernel))⟩
def s1742 := child s1596 4 1
def s1743 := child s1742 2 0
def s1744 := child s1743 1 0
def s1746 := child s1744 1 1
def s1747 := child s1746 0 0
def s1749 := child s1747 0 1
def s1750 := child s1749 0 0
def s1752 := child s1750 0 1
def s1753 := child s1752 3 0
def s1759 := child s1753 2 1
def s1760 := child s1759 1 0
def s1766 := child s1760 0 1
def s1772 := child s1766 3 1
def s1773 := child s1772 2 0
set_option maxHeartbeats 1400000 in
def t1773 : PLift (Reject s1773) := ⟨certify (t:=(.b 4 (.e 34384904194 []) (.b 4 (.e 34368126978 [35979137028]) (.e 34569453570 [568159535657259013]) (.e 34569453570 [496383412317851653]) (.e 34569453570 [514397811901075461])) (.b 0 (.e 34384904194 []) (.e 34401689602 [549304975961755653,35979137040]) (.e 0 []) (.e 34368126978 [512713225734852613])) (.e 34401681410 [35979137028]))) (by decide +kernel)⟩
def s1786 := child s1772 2 1
def s1787 := child s1786 0 0
def s1789 := child s1787 5 1
set_option maxHeartbeats 1400000 in
def t1789 : PLift (Reject s1789) := ⟨certify (t:=(.b 1 (.b 5 (.b 4 (.b 0 (.e 34384904194 []) (.b 0 (.b 0 (.e 34384904194 []) (.e 34535907330 [531290576378531845,35979137060]) (.e 34368126978 [512713224661372933]) (.e 34837897218 [531281709401772037,35979137096])) (.e 34368135170 [531290577452011525,35979137040]) (.e 34368126978 [567037898404532229]) (.e 34368126978 [512713225734852613])) (.e 34368135170 [531290577452011525,35979137040]) (.e 34670125058 [531290576378531845,35979137076])) (.e 34569453570 [568159535657259013]) (.e 34569453570 [496383412317851653]) (.e 34569453570 [514397811901075461])) (.e 34502336514 [676245929919389701]) (.e 34535890946 [676259191705710597]) (.e 34368126978 [748334398361440261])) (.e 17568067 []) (.e 34468790274 [603062434849755141,35979137036]) (.e 34468790274 [603343910916722693,35979137036]))) (by decide +kernel)⟩
set_option maxHeartbeats 1400000 in
def t1787 : PLift (Reject s1787) := ⟨divide 5 (by decide +kernel) (certify (t:=(.e 34384904194 [])) (by decide +kernel)) t1789.down (certify (t:=(.b 0 (.e 34384904194 []) (.e 34401689602 [549304975961755653,35979137040]) (.e 0 []) (.e 34368126978 [512713225734852613]))) (by decide +kernel)) (certify (t:=(.e 34401681410 [35979137028])) (by decide +kernel))⟩
def s1820 := child s1786 0 1
def s1821 := child s1820 4 0
set_option maxHeartbeats 1400000 in
def t1821 : PLift (Reject s1821) := ⟨certify (t:=(.b 6 (.e 34468794370 []) (.b 6 (.e 34401689602 [35979137044]) (.e 34569453570 [568159535657259013]) (.e 34569453570 [496383412317851653]) (.e 34569453570 [514397811901075461])) (.e 35206889474 [8927522605796641106956294,549300717567995961,567033639977226269]) (.e 34670133250 [35979137036]))) (by decide +kernel)⟩
def s1830 := child s1820 4 1
def s1832 := child s1830 8 1
set_option maxHeartbeats 1400000 in
def t1832 : PLift (Reject s1832) := ⟨certify (t:=(.b 1 (.b 8 (.b 7 (.b 0 (.e 34384904194 []) (.b 0 (.b 0 (.e 34384904194 []) (.e 34535907330 [531290576378531845,35979137060]) (.e 34368126978 [512713224661372933]) (.e 34368126978 [567037896257572869])) (.e 34368126978 [603352569537761285]) (.e 34368126978 [567037898404532229]) (.e 34368126978 [512713225734852613])) (.e 34368126978 [603352569537761285]) (.e 34670125058 [531290576378531845,35979137076])) (.e 34569453570 [568159535657259013]) (.e 34603008002 [514397810827595781]) (.e 34569453570 [514397811901075461])) (.e 34569445378 [640217130752942085]) (.e 34569445378 [712556199768633349]) (.e 34368126978 [748334398361440261])) (.e 17568067 []) (.e 34468790274 [567033637830266885,35979137036]) (.e 34468790274 [603343910916722693,35979137036]))) (by decide +kernel)⟩
set_option maxHeartbeats 1400000 in
def t1830 : PLift (Reject s1830) := ⟨divide 8 (by decide +kernel) (certify (t:=(.e 34384904194 [])) (by decide +kernel)) t1832.down (certify (t:=(.b 0 (.e 34384904194 []) (.e 34368126978 [603352569537761285]) (.e 0 []) (.e 34368126978 [548742022754340869]))) (by decide +kernel)) (certify (t:=(.e 34401681410 [35979137028])) (by decide +kernel))⟩
def t1820 : PLift (Reject s1820) := ⟨divide 4 (by decide +kernel) t1821.down t1830.down (certify (t:=(.e 34569445378 [712274724791918597])) (by decide +kernel)) (certify (t:=(.e 34401673218 [711993255182602245])) (by decide +kernel))⟩
def t1786 : PLift (Reject s1786) := ⟨divide 0 (by decide +kernel) t1787.down t1820.down (certify (t:=(.e 34401681410 [477806068115050501])) (by decide +kernel)) (certify (t:=(.e 34569453570 [496101937324363781])) (by decide +kernel))⟩
def t1772 : PLift (Reject s1772) := ⟨divide 2 (by decide +kernel) t1773.down t1786.down (certify (t:=(.e 34401681410 [495820467698274309])) (by decide +kernel)) (certify (t:=(.e 34569453570 [532130736490811397])) (by decide +kernel))⟩
set_option maxHeartbeats 1400000 in
def t1766 : PLift (Reject s1766) := ⟨divide 3 (by decide +kernel) (certify (t:=(.b 3 (.e 34384904194 []) (.e 34384908290 [35979137032]) (.e 34384908290 [35979137032]) (.e 34502352898 [35979137028]))) (by decide +kernel)) t1772.down (certify (t:=(.e 34502336514 [712274726938877957])) (by decide +kernel)) (certify (t:=(.e 34401673218 [693978856672858117])) (by decide +kernel))⟩
set_option maxHeartbeats 1400000 in
def t1760 : PLift (Reject s1760) := ⟨divide 0 (by decide +kernel) (certify (t:=(.b 2 (.e 34384904194 []) (.e 34368126978 [35979137028]) (.e 34368126978 [35979137028]) (.e 34401681410 [35979137028]))) (by decide +kernel)) t1766.down (certify (t:=(.e 34401681410 [513834867281498117])) (by decide +kernel)) (certify (t:=(.e 34502344706 [532130738637770757])) (by decide +kernel))⟩
def t1759 : PLift (Reject s1759) := ⟨divide 1 (by decide +kernel) t1760.down (certify (t:=(.e 34502344706 [568159537804218373])) (by decide +kernel)) (certify (t:=(.e 34502344706 [514397814048034821])) (by decide +kernel)) (certify (t:=(.e 34535899138 [550426612141002757])) (by decide +kernel))⟩
set_option maxHeartbeats 1400000 in
def t1753 : PLift (Reject s1753) := ⟨divide 2 (by decide +kernel) (certify (t:=(.b 2 (.e 34384904194 []) (.e 34368126978 [35979137028]) (.e 34317787138 []) (.e 34401681410 [35979137028]))) (by decide +kernel)) t1759.down (certify (t:=(.e 34401681410 [531849266864721925])) (by decide +kernel)) (certify (t:=(.e 34502344706 [568159537804218373])) (by decide +kernel))⟩
def s1878 := child s1752 3 1
def s1879 := child s1878 0 0
def s1880 := child s1879 0 0
def s1881 := child s1880 1 0
set_option maxHeartbeats 1400000 in
def t1881 : PLift (Reject s1881) := ⟨certify (t:=(.b 1 (.b 1 (.e 34384904194 []) (.e 34368126978 [35979137028]) (.e 34317787138 []) (.e 34368126978 [35979137028])) (.b 1 (.b 2 (.e 34384904194 []) (.b 0 (.e 34603024386 [35979137036]) (.e 34384908290 [35979137032]) (.e 34384908290 [35979137032]) (.e 34384908290 [35979137032])) (.e 34452000770 [549300717567995913]) (.e 34502352898 [35979137028])) (.e 34502344706 [568159537804218373]) (.e 34502344706 [514397814048034821]) (.e 34535899138 [550426612141002757])) (.e 34401681410 [531849266864721925]) (.e 34502344706 [568159537804218373]))) (by decide +kernel)⟩
def s1902 := child s1880 1 1
def s1903 := child s1902 1 0
def s1909 := child s1903 2 1
def s1910 := child s1909 1 0
def s1916 := child s1910 0 1
def s1917 := child s1916 0 0
set_option maxHeartbeats 1400000 in
def t1917 : PLift (Reject s1917) := ⟨certify (t:=(.b 3 (.e 34384904194 []) (.b 2 (.e 34502336514 [603348446436003845,35979137052]) (.e 34569453570 [568159535657259013]) (.e 34569453570 [496383412317851653]) (.e 34569453570 [514397811901075461])) (.e 34535874562 [9215808340207962617679878,549300717567995921]) (.e 34670133250 [35979137036]))) (by decide +kernel)⟩
def s1926 := child s1916 0 1
def s1927 := child s1926 0 0
set_option maxHeartbeats 1400000 in
def t1927 : PLift (Reject s1927) := ⟨certify (t:=(.b 4 (.e 34384904194 []) (.b 5 (.b 1 (.b 2 (.b 0 (.e 34384904194 []) (.e 34401689602 [35979137044]) (.e 34401689602 [35979137044]) (.e 34938593282 [35979137076])) (.e 34569453570 [568159535657259013]) (.e 34569453570 [496383412317851653]) (.e 34569453570 [514397811901075461])) (.e 17568067 []) (.e 34468790274 [603062434849755141,35979137036]) (.e 34502352898 [603343910916722693,35979137052])) (.e 34368126978 [603374700447801349]) (.e 34368126978 [639412362280316933]) (.e 34368126978 [748334398361440261])) (.e 34368126978 [8611050210429282555912198]) (.e 34670133250 [35979137036]))) (by decide +kernel)⟩
def s1948 := child s1926 0 1
set_option maxHeartbeats 1400000 in
def t1948 : PLift (Reject s1948) := ⟨certify (t:=(.b 6 (.e 34468794370 []) (.b 5 (.e 34401689602 [35979137044]) (.e 34569453570 [568159535657259013]) (.e 34569453570 [496383412317851653]) (.e 34569453570 [514397811901075461])) (.e 34368126978 [8308818755521227215724550]) (.e 34670133250 [35979137036]))) (by decide +kernel)⟩
def t1926 : PLift (Reject s1926) := ⟨divide 0 (by decide +kernel) t1927.down t1948.down (certify (t:=(.e 34401681410 [477806068115050501])) (by decide +kernel)) (certify (t:=(.e 34569453570 [496101937324363781])) (by decide +kernel))⟩
def t1916 : PLift (Reject s1916) := ⟨divide 0 (by decide +kernel) t1917.down t1926.down (certify (t:=(.e 34401681410 [495820467698274309])) (by decide +kernel)) (certify (t:=(.e 34569453570 [532130736490811397])) (by decide +kernel))⟩
set_option maxHeartbeats 1400000 in
def t1910 : PLift (Reject s1910) := ⟨divide 0 (by decide +kernel) (certify (t:=(.b 2 (.e 34384904194 []) (.e 34368126978 [35979137028]) (.e 34317787138 []) (.e 34670133250 [35979137036]))) (by decide +kernel)) t1916.down (certify (t:=(.e 34401681410 [513834867281498117])) (by decide +kernel)) (certify (t:=(.e 34569453570 [568159535657259013])) (by decide +kernel))⟩
def t1909 : PLift (Reject s1909) := ⟨divide 1 (by decide +kernel) t1910.down (certify (t:=(.e 34535882754 [604188334823706629])) (by decide +kernel)) (certify (t:=(.e 34569453570 [550426611067523077])) (by decide +kernel)) (certify (t:=(.e 34569453570 [568441010650746885])) (by decide +kernel))⟩
set_option maxHeartbeats 1400000 in
def t1903 : PLift (Reject s1903) := ⟨divide 2 (by decide +kernel) (certify (t:=(.b 2 (.e 34384904194 []) (.e 34368126978 [35979137028]) (.e 34317787138 []) (.e 34368126978 [35979137028]))) (by decide +kernel)) t1909.down (certify (t:=(.e 34401681410 [531849266864721925])) (by decide +kernel)) (certify (t:=(.e 34535882754 [604188334823706629])) (by decide +kernel))⟩
def s1968 := child s1902 1 1
def s1969 := child s1968 1 0
def s1975 := child s1969 3 1
def s1976 := child s1975 1 0
def s1982 := child s1976 0 1
def s1983 := child s1982 0 0
set_option maxHeartbeats 1400000 in
def t1983 : PLift (Reject s1983) := ⟨certify (t:=(.b 4 (.e 34384904194 []) (.b 2 (.e 34368126978 [35979137028]) (.e 34569453570 [568159535657259013]) (.e 34603008002 [514397810827595781]) (.e 34569453570 [514397811901075461])) (.e 34535874562 [9215808340207962617679878,549300717567995921]) (.e 34452017154 [35979137028]))) (by decide +kernel)⟩
def s1992 := child s1982 0 1
def s1993 := child s1992 0 0
set_option maxHeartbeats 1400000 in
def t1993 : PLift (Reject s1993) := ⟨certify (t:=(.b 5 (.e 34384904194 []) (.b 6 (.b 1 (.b 2 (.b 0 (.e 34384904194 []) (.e 34368135170 [8913576885304305323741190,35979137040]) (.e 34368126978 [603352569537761285]) (.e 34686914562 [35979137056])) (.e 34569453570 [568159535657259013]) (.e 34603008002 [514397810827595781]) (.e 34569453570 [514397811901075461])) (.e 17568067 []) (.e 34468790274 [603062434849755141,35979137036]) (.e 34485571586 [603343910916722693,35979137044])) (.e 34502336514 [676245929919389701]) (.e 34368126978 [639412362280316933]) (.e 34368126978 [748334398361440261])) (.e 34368126978 [8611050210429282555912198]) (.e 34452017154 [35979137028]))) (by decide +kernel)⟩
def s2014 := child s1992 0 1
set_option maxHeartbeats 1400000 in
def t2014 : PLift (Reject s2014) := ⟨certify (t:=(.b 7 (.e 34384904194 []) (.b 8 (.b 1 (.b 4 (.b 0 (.e 34384904194 []) (.e 34368135170 [8913576885304305323741190,35979137040]) (.e 34368126978 [603352569537761285]) (.e 34686914562 [35979137056])) (.e 34569453570 [568159535657259013]) (.e 34603008002 [514397810827595781]) (.e 34569453570 [514397811901075461])) (.e 17568067 []) (.e 34468790274 [603062434849755141,35979137036]) (.e 34485571586 [603343910916722693,35979137044])) (.e 34619789314 [640217130752942085,35979137060]) (.e 34368126978 [639412362280316933]) (.e 34368126978 [748334398361440261])) (.e 34368126978 [8308818755521227215724550]) (.e 34452017154 [35979137028]))) (by decide +kernel)⟩
def t1992 : PLift (Reject s1992) := ⟨divide 0 (by decide +kernel) t1993.down t2014.down (certify (t:=(.e 34401681410 [477806068115050501])) (by decide +kernel)) (certify (t:=(.e 34569453570 [496101937324363781])) (by decide +kernel))⟩
def t1982 : PLift (Reject s1982) := ⟨divide 0 (by decide +kernel) t1983.down t1992.down (certify (t:=(.e 34401681410 [495820467698274309])) (by decide +kernel)) (certify (t:=(.e 34569453570 [532130736490811397])) (by decide +kernel))⟩
set_option maxHeartbeats 1400000 in
def t1976 : PLift (Reject s1976) := ⟨divide 0 (by decide +kernel) (certify (t:=(.b 3 (.e 34384904194 []) (.e 34368126978 [35979137028]) (.e 34317787138 []) (.e 34368126978 [35979137028]))) (by decide +kernel)) t1982.down (certify (t:=(.e 34401681410 [513834867281498117])) (by decide +kernel)) (certify (t:=(.e 34569453570 [568159535657259013])) (by decide +kernel))⟩
def t1975 : PLift (Reject s1975) := ⟨divide 1 (by decide +kernel) t1976.down (certify (t:=(.e 34535882754 [604188334823706629])) (by decide +kernel)) (certify (t:=(.e 34603008002 [568441009577267205])) (by decide +kernel)) (certify (t:=(.e 34569445378 [568164002440286213])) (by decide +kernel))⟩
set_option maxHeartbeats 1400000 in
def t1969 : PLift (Reject s1969) := ⟨divide 3 (by decide +kernel) (certify (t:=(.b 3 (.e 34384904194 []) (.e 34368126978 [35979137028]) (.e 34317787138 []) (.e 34368126978 [35979137028]))) (by decide +kernel)) t1975.down (certify (t:=(.e 34401681410 [531849266864721925])) (by decide +kernel)) (certify (t:=(.e 34535882754 [604188334823706629])) (by decide +kernel))⟩
def s2046 := child s1968 1 1
def s2052 := child s2046 5 1
def s2053 := child s2052 1 0
def s2059 := child s2053 0 1
def s2060 := child s2059 0 0
set_option maxHeartbeats 1400000 in
def t2060 : PLift (Reject s2060) := ⟨certify (t:=(.b 6 (.e 34384904194 []) (.b 2 (.e 34368126978 [35979137028]) (.e 34602991618 [604188332676747269]) (.e 34603008002 [514397810827595781]) (.e 34636562434 [550426608920563717])) (.e 36649607170 [9215808340207962617679926,9215808323033795003289646,549300717567995985]) (.e 34401681410 [35979137028]))) (by decide +kernel)⟩
def s2069 := child s2059 0 1
def s2070 := child s2069 0 0
set_option maxHeartbeats 1400000 in
def t2070 : PLift (Reject s2070) := ⟨certify (t:=(.b 7 (.e 34384904194 []) (.b 8 (.b 1 (.b 2 (.b 0 (.e 34384904194 []) (.e 34368135170 [35979137040,8913576885304305323741190]) (.e 34368126978 [603352569537761285]) (.e 34368126978 [603352568464281605])) (.e 34602991618 [604188332676747269]) (.e 34603008002 [514397810827595781]) (.e 34636562434 [550426608920563717])) (.e 17568067 []) (.e 34468790274 [603062434849755141,35979137036]) (.e 34468790274 [603343910916722693,35979137036])) (.e 34502336514 [676245929919389701]) (.e 34368126978 [639412362280316933]) (.e 34368126978 [748334398361440261])) (.e 34770731010 [9215808340207962617679878,549300717567995929,9215808323029396957040646]) (.e 34401681410 [35979137028]))) (by decide +kernel)⟩
def s2091 := child s2069 0 1
def s2092 := child s2091 0 0
set_option maxHeartbeats 1400000 in
def t2092 : PLift (Reject s2092) := ⟨certify (t:=(.b 8 (.e 34384904194 []) (.b 9 (.b 1 (.b 3 (.b 0 (.e 34384904194 []) (.e 34603008002 [8913576885304305323741198,35979137052,8913576904150140783300618]) (.e 34368126978 [603352569537761285]) (.e 34368126978 [603352568464281605])) (.e 34602991618 [604188332676747269]) (.e 34603008002 [514397810827595781]) (.e 34636562434 [550426608920563717])) (.e 17568067 []) (.e 34468790274 [603062434849755141,35979137036]) (.e 34468790274 [603343910916722693,35979137036])) (.e 34569445378 [640217130752942085]) (.e 34368126978 [639412362280316933]) (.e 34368126978 [748334398361440261])) (.e 35575939074 [549318442900131853,549300717567995977,9215808340207962617679906]) (.e 34401681410 [35979137028]))) (by decide +kernel)⟩
def s2113 := child s2091 0 1
set_option maxHeartbeats 1400000 in
def t2113 : PLift (Reject s2113) := ⟨certify (t:=(.b 10 (.e 34384904194 []) (.b 11 (.b 1 (.b 5 (.b 0 (.e 34384904194 []) (.e 34535899138 [8913576885304305323741190,8913576868116945717563398,35979137044]) (.e 34368126978 [603352569537761285]) (.e 34368126978 [603352568464281605])) (.e 34602991618 [604188332676747269]) (.e 34603008002 [514397810827595781]) (.e 34636562434 [550426608920563717])) (.e 17568067 []) (.e 34468790274 [603062434849755141,35979137036]) (.e 34468790274 [35979137036,603343910916722693])) (.e 34569445378 [640217130752942085]) (.e 34368126978 [639412362280316933]) (.e 34368126978 [748334398361440261])) (.e 35072729090 [9215808340207962617679878,9531985515599557648584714,549300717567995937]) (.e 34401681410 [35979137028]))) (by decide +kernel)⟩
def t2091 : PLift (Reject s2091) := ⟨divide 0 (by decide +kernel) t2092.down t2113.down (certify (t:=(.e 34401681410 [459791668531826693])) (by decide +kernel)) (certify (t:=(.e 34636562434 [496101935177404421])) (by decide +kernel))⟩
def t2069 : PLift (Reject s2069) := ⟨divide 0 (by decide +kernel) t2070.down t2091.down (certify (t:=(.e 34401681410 [477806068115050501])) (by decide +kernel)) (certify (t:=(.e 34636562434 [532130734343852037])) (by decide +kernel))⟩
def t2059 : PLift (Reject s2059) := ⟨divide 0 (by decide +kernel) t2060.down t2069.down (certify (t:=(.e 34401681410 [495820467698274309])) (by decide +kernel)) (certify (t:=(.e 34636562434 [568159533510299653])) (by decide +kernel))⟩
set_option maxHeartbeats 1400000 in
def t2053 : PLift (Reject s2053) := ⟨divide 0 (by decide +kernel) (certify (t:=(.b 5 (.e 34384904194 []) (.e 34368126978 [35979137028]) (.e 34317787138 []) (.e 34368126978 [35979137028]))) (by decide +kernel)) t2059.down (certify (t:=(.e 34401681410 [513834867281498117])) (by decide +kernel)) (certify (t:=(.e 34602991618 [604188332676747269])) (by decide +kernel))⟩
def t2052 : PLift (Reject s2052) := ⟨divide 1 (by decide +kernel) t2053.down (certify (t:=(.e 34535882754 [640217131843194885])) (by decide +kernel)) (certify (t:=(.e 34602999810 [568164001366806533])) (by decide +kernel)) (certify (t:=(.e 34602983426 [604469807670235141])) (by decide +kernel))⟩
set_option maxHeartbeats 1400000 in
def t2046 : PLift (Reject s2046) := ⟨divide 5 (by decide +kernel) (certify (t:=(.b 5 (.e 34384904194 []) (.e 34368126978 [35979137028]) (.e 34317787138 []) (.e 34368126978 [35979137028]))) (by decide +kernel)) t2052.down (certify (t:=(.e 34401681410 [531849266864721925])) (by decide +kernel)) (certify (t:=(.e 34535882754 [640217131843194885])) (by decide +kernel))⟩
def t1968 : PLift (Reject s1968) := ⟨divide 1 (by decide +kernel) t1969.down t2046.down (certify (t:=(.e 34368126978 [693451091043295237])) (by decide +kernel)) (certify (t:=(.e 34401673218 [730007653692346373])) (by decide +kernel))⟩
def t1902 : PLift (Reject s1902) := ⟨divide 1 (by decide +kernel) t1903.down t1968.down (certify (t:=(.e 34368126978 [675432294486777861])) (by decide +kernel)) (certify (t:=(.e 34401673218 [711993255182602245])) (by decide +kernel))⟩
def t1880 : PLift (Reject s1880) := ⟨divide 1 (by decide +kernel) t1881.down t1902.down (certify (t:=(.e 34368126978 [657413497930260485])) (by decide +kernel)) (certify (t:=(.e 34401673218 [693978856672858117])) (by decide +kernel))⟩
def t1879 : PLift (Reject s1879) := ⟨divide 0 (by decide +kernel) t1880.down (certify (t:=(.e 34368126978 [603352571684720645])) (by decide +kernel)) (certify (t:=(.e 34368126978 [566756425558003717])) (by decide +kernel)) (certify (t:=(.e 34368126978 [603066697570979845])) (by decide +kernel))⟩
def t1878 : PLift (Reject s1878) := ⟨divide 0 (by decide +kernel) t1879.down (certify (t:=(.e 34368126978 [603352572758200325])) (by decide +kernel)) (certify (t:=(.e 34368126978 [603066699717939205])) (by decide +kernel)) (certify (t:=(.e 34368126978 [566756426631483397])) (by decide +kernel))⟩
def t1752 : PLift (Reject s1752) := ⟨divide 3 (by decide +kernel) t1753.down t1878.down (certify (t:=(.e 34368126978 [603352572758200325])) (by decide +kernel)) (certify (t:=(.e 34368126978 [603352571684720645])) (by decide +kernel))⟩
def t1750 : PLift (Reject s1750) := ⟨divide 0 (by decide +kernel) (certify (t:=(.e 34435227650 [10122728642072599998631942])) (by decide +kernel)) t1752.down (certify (t:=(.e 34435227650 [712274729085837317])) (by decide +kernel)) (certify (t:=(.e 34401673218 [675964458163113989])) (by decide +kernel))⟩
def t1749 : PLift (Reject s1749) := ⟨divide 0 (by decide +kernel) t1750.down (certify (t:=(.e 34435227650 [676245932066349061])) (by decide +kernel)) (certify (t:=(.e 34435227650 [676259194926149637])) (by decide +kernel)) (certify (t:=(.e 34368126978 [712296802027966469])) (by decide +kernel))⟩
def t1747 : PLift (Reject s1747) := ⟨divide 0 (by decide +kernel) (certify (t:=(.e 34351353862 [])) (by decide +kernel)) t1749.down (certify (t:=(.e 34435227650 [676245932066349061])) (by decide +kernel)) (certify (t:=(.e 34401673218 [657950059653369861])) (by decide +kernel))⟩
def t1746 : PLift (Reject s1746) := ⟨divide 0 (by decide +kernel) t1747.down (certify (t:=(.e 34435227650 [640217135046860805])) (by decide +kernel)) (certify (t:=(.e 34435227650 [676527407043063813])) (by decide +kernel)) (certify (t:=(.e 34435227650 [676250398832603141])) (by decide +kernel))⟩
def t1744 : PLift (Reject s1744) := ⟨divide 1 (by decide +kernel) (certify (t:=(.e 34368131074 [])) (by decide +kernel)) t1746.down (certify (t:=(.e 34435227650 [640217135046860805])) (by decide +kernel)) (certify (t:=(.e 34401673218 [639935661143625733])) (by decide +kernel))⟩
def t1743 : PLift (Reject s1743) := ⟨divide 1 (by decide +kernel) t1744.down (certify (t:=(.e 34435235842 [568159539951177733])) (by decide +kernel)) (certify (t:=(.e 0 [])) (by decide +kernel)) (certify (t:=(.e 34435235842 [550426615361441797])) (by decide +kernel))⟩
def t1742 : PLift (Reject s1742) := ⟨divide 2 (by decide +kernel) t1743.down (certify (t:=(.e 34435227650 [604188338027372549])) (by decide +kernel)) (certify (t:=(.e 34435227650 [622484211513831429])) (by decide +kernel)) (certify (t:=(.e 0 [])) (by decide +kernel))⟩
def t1596 : PLift (Reject s1596) := ⟨divide 4 (by decide +kernel) t1597.down t1742.down (certify (t:=(.e 0 [])) (by decide +kernel)) (certify (t:=(.e 34435235842 [568159539951177733])) (by decide +kernel))⟩
def s2181 := child s1594 0 2
set_option maxHeartbeats 1400000 in
def t2181 : PLift (Reject s2181) := ⟨certify (t:=(.b 3 (.b 2 (.e 34368118786 [621921262617108485]) (.b 2 (.e 34351353860 []) (.e 34401681410 [621921261526855685,35979137028]) (.e 0 []) (.e 0 [])) (.e 34435252226 [37069656068,549309512537743377]) (.e 34401673218 [549300718641475589,549300716460969989])) (.e 34435227650 [604188338027372549]) (.e 0 []) (.e 34435235842 [568164006717431813]))) (by decide +kernel)⟩
def t1594 : PLift (Reject s1594) := ⟨divide 0 (by decide +kernel) (certify (t:=(.e 34368131074 [])) (by decide +kernel)) t1596.down t2181.down (certify (t:=(.e 0 [])) (by decide +kernel))⟩
def s2195 := child s1593 1 1
def s2197 := child s2195 2 1
def s2198 := child s2197 6 0
def s2200 := child s2198 5 1
def s2206 := child s2200 1 1
def s2207 := child s2206 4 0
def s2208 := child s2207 1 0
set_option maxHeartbeats 1400000 in
def t2208 : PLift (Reject s2208) := ⟨certify (t:=(.b 0 (.b 1 (.e 34351349762 []) (.e 34334564354 [35979137028]) (.e 34334564354 [35979137028]) (.e 0 [])) (.b 1 (.b 1 (.e 34401681410 [531004840810778629,35979137028]) (.b 3 (.e 34351349762 []) (.e 18100419 []) (.b 0 (.e 34351349762 []) (.e 34368126978 [639948926116839429]) (.e 0 []) (.e 0 [])) (.e 0 [])) (.e 34401681410 [531004840810778629,35979137028]) (.e 34401681410 [531004840810778629,35979137028])) (.e 34368126978 [495239793486188549]) (.e 34368126978 [513227666276331525]) (.e 34368126978 [495226530626387973])) (.e 34368118786 [440651377629581317]) (.e 34368126978 [495239793486188549]))) (by decide +kernel)⟩
def s2233 := child s2207 1 1
def s2234 := child s2233 1 0
def s2235 := child s2234 0 0
set_option maxHeartbeats 1400000 in
def t2235 : PLift (Reject s2235) := ⟨certify (t:=(.b 2 (.e 34351349762 []) (.b 1 (.b 0 (.e 34351349762 []) (.b 0 (.e 34334568450 [35979137028]) (.e 34401673218 [604188335846866949,35979137036]) (.e 34401673218 [622484209333325829,35979137036]) (.e 0 [])) (.e 34401673218 [604188335846866949,35979137036]) (.e 0 [])) (.e 34401681410 [639935660036599813,35979137028]) (.e 34368126978 [657972189439610885]) (.e 34368126978 [639957722210385925])) (.b 0 (.e 34334572546 [35979137028]) (.e 34368126978 [639948926116839429]) (.e 0 []) (.e 0 [])) (.e 0 []))) (by decide +kernel)⟩
def s2256 := child s2234 0 1
set_option maxHeartbeats 1400000 in
def t2256 : PLift (Reject s2256) := ⟨certify (t:=(.b 2 (.e 34401681410 [494976041644331013,35979137028]) (.b 4 (.e 34401681410 [531004840810778629,35979137028]) (.b 6 (.e 34351349762 []) (.e 18100419 []) (.e 34468790274 [8309117398804653300396038]) (.e 0 [])) (.e 34401681410 [531004840810778629,35979137028]) (.e 34401681410 [531004840810778629,35979137028])) (.e 34401681410 [494976041644331013,35979137028]) (.e 34401681410 [494976041644331013,35979137028]))) (by decide +kernel)⟩
def t2234 : PLift (Reject s2234) := ⟨divide 0 (by decide +kernel) t2235.down t2256.down (certify (t:=(.e 34368126978 [477220996929671173])) (by decide +kernel)) (certify (t:=(.e 34368126978 [459206598419927045])) (by decide +kernel))⟩
def s2271 := child s2233 1 1
def s2272 := child s2271 1 0
set_option maxHeartbeats 1400000 in
def t2272 : PLift (Reject s2272) := ⟨certify (t:=(.b 4 (.e 34351349762 []) (.b 1 (.b 0 (.e 34351349762 []) (.b 0 (.b 0 (.e 34334572546 [35979137028]) (.e 34368126978 [639957790929866757]) (.e 34368126978 [676558471452065797]) (.e 34200338434 [35979137044])) (.e 34502352898 [604188335846866949]) (.e 34535907330 [604469809750102021]) (.e 0 [])) (.e 34502352898 [604188335846866949]) (.e 0 [])) (.e 34401681410 [639935660036599813,35979137028]) (.e 34368126978 [657972189439610885]) (.e 34368126978 [639957722210385925])) (.b 0 (.e 34351349762 []) (.e 34368126978 [639948926116839429]) (.e 0 []) (.e 0 [])) (.e 0 []))) (by decide +kernel)⟩
def s2297 := child s2271 1 1
set_option maxHeartbeats 1400000 in
def t2297 : PLift (Reject s2297) := ⟨certify (t:=(.b 6 (.e 34351349762 []) (.b 0 (.b 0 (.e 34351349762 []) (.e 34401673218 [658513009606799365]) (.e 34368126978 [657972189439610885]) (.e 34368126978 [639957722210385925])) (.e 34502361090 [549863663193960453]) (.e 34535923714 [568159536680419333]) (.e 0 [])) (.e 34502361090 [549863663193960453]) (.e 0 []))) (by decide +kernel)⟩
def t2271 : PLift (Reject s2271) := ⟨divide 1 (by decide +kernel) t2272.down t2297.down (certify (t:=(.e 34368118786 [477243124602499077])) (by decide +kernel)) (certify (t:=(.e 34401673218 [477243118128074757,477243124602499077])) (by decide +kernel))⟩
def t2233 : PLift (Reject s2233) := ⟨divide 1 (by decide +kernel) t2234.down t2271.down (certify (t:=(.e 34368118786 [495257523112243205])) (by decide +kernel)) (certify (t:=(.e 34368118786 [495257523112243205])) (by decide +kernel))⟩
def t2207 : PLift (Reject s2207) := ⟨divide 1 (by decide +kernel) t2208.down t2233.down (certify (t:=(.e 34368118786 [513271921621987333])) (by decide +kernel)) (certify (t:=(.e 34401673218 [513271917294522373,513271921621987333])) (by decide +kernel))⟩
set_option maxHeartbeats 1400000 in
def t2206 : PLift (Reject s2206) := ⟨divide 4 (by decide +kernel) t2207.down (certify (t:=(.e 17568067 [])) (by decide +kernel)) (certify (t:=(.b 0 (.e 34368118786 [639940127909879813,35979137028]) (.e 34368126978 [675977654416846853]) (.e 0 []) (.e 34368126978 [675999782089674757]))) (by decide +kernel)) (certify (t:=(.e 34368118786 [639935661143625733,35979137028])) (by decide +kernel))⟩
set_option maxHeartbeats 1400000 in
def t2200 : PLift (Reject s2200) := ⟨divide 1 (by decide +kernel) (certify (t:=(.b 1 (.e 34334568450 []) (.e 34334564354 [35979137028]) (.e 34334564354 [35979137028]) (.e 0 []))) (by decide +kernel)) t2206.down (certify (t:=(.e 34368118786 [531286320131731461])) (by decide +kernel)) (certify (t:=(.e 34401673218 [531286320131731461,531286316877746181])) (by decide +kernel))⟩
def t2198 : PLift (Reject s2198) := ⟨divide 5 (by decide +kernel) (certify (t:=(.e 34351345666 [])) (by decide +kernel)) t2200.down (certify (t:=(.e 34334556162 [549300718641475589])) (by decide +kernel)) (certify (t:=(.e 34368118786 [549300718641475589])) (by decide +kernel))⟩
def s2327 := child s2197 6 1
def s2328 := child s2327 2 0
def s2329 := child s2328 1 0
def s2335 := child s2329 1 1
def s2336 := child s2335 0 0
def s2337 := child s2336 0 0
def s2339 := child s2337 1 1
def s2340 := child s2339 0 0
set_option maxHeartbeats 1400000 in
def t2340 : PLift (Reject s2340) := ⟨certify (t:=(.b 0 (.b 1 (.b 1 (.b 1 (.e 34384904194 []) (.b 1 (.b 0 (.e 34384908298 []) (.e 34334576642 []) (.e 34334576642 []) (.e 34334576642 [])) (.e 17568067 []) (.e 34334576642 []) (.e 34334576642 [])) (.e 34351353862 []) (.e 34368135180 [])) (.e 34368126978 [603062439143673861]) (.e 34334572546 [35962097668]) (.e 34334576642 [])) (.e 34334572546 [35962097668]) (.e 34334572546 [35962097668]) (.e 34334572546 [35962097668])) (.e 34334572546 [35962097668]) (.e 34334572546 [35962097668]) (.e 34334572546 [35962097668]))) (by decide +kernel)⟩
def t2339 : PLift (Reject s2339) := ⟨divide 0 (by decide +kernel) t2340.down (certify (t:=(.e 34334572546 [35962097668])) (by decide +kernel)) (certify (t:=(.e 34334572546 [35962097668])) (by decide +kernel)) (certify (t:=(.e 34334572546 [35962097668])) (by decide +kernel))⟩
def t2337 : PLift (Reject s2337) := ⟨divide 1 (by decide +kernel) (certify (t:=(.e 34368135178 [621358312646905861])) (by decide +kernel)) t2339.down (certify (t:=(.e 34368126978 [621358312646905861])) (by decide +kernel)) (certify (t:=(.e 34334572546 [35962097668])) (by decide +kernel))⟩
def s2370 := child s2336 0 1
def s2371 := child s2370 0 0
def s2372 := child s2371 0 0
def s2373 := child s2372 1 0
set_option maxHeartbeats 1400000 in
def t2373 : PLift (Reject s2373) := ⟨certify (t:=(.b 3 (.b 0 (.e 34351345666 []) (.e 34502320130 [35962097684,549300716494516241]) (.e 34535874562 [35962097692,531286316911292437]) (.e 34502344706 [568159537804218373])) (.e 34401681410 [621358311573426181,35979137028]) (.e 34636578818 [549300717567995933,9532280699550927613202450]) (.e 34435227650 [549300716460969993,549300717567995909]))) (by decide +kernel)⟩
def s2382 := child s2372 1 1
def s2383 := child s2382 1 0
set_option maxHeartbeats 1400000 in
def t2383 : PLift (Reject s2383) := ⟨certify (t:=(.b 3 (.b 2 (.b 2 (.e 34401681410 [35962097668]) (.b 1 (.b 0 (.b 1 (.e 34401677314 []) (.e 34401681410 [35962097668]) (.e 34401681410 [35962097668]) (.e 34670084098 [35962097668])) (.e 34368126978 [567033639977226245]) (.e 34368126978 [548737765400514565]) (.e 34368126978 [512708967307546629])) (.e 17568067 []) (.e 34368126978 [567033637830266885]) (.e 34368126978 [531286316877746181])) (.e 34368126978 [567033639977226245]) (.e 34368126978 [549300716460969989])) (.e 34435211266 [35962097680,567033641101025293]) (.e 34334572546 [35962097668]) (.e 34334572546 [35962097668])) (.e 34368126978 [639091236163162117]) (.e 34368126978 [9513463814202853065625606]) (.e 34368126978 [566752166057218053]))) (by decide +kernel)⟩
def t2382 : PLift (Reject s2382) := ⟨divide 1 (by decide +kernel) t2383.down (certify (t:=(.e 34334572546 [35962097668])) (by decide +kernel)) (certify (t:=(.e 34334572546 [35962097668])) (by decide +kernel)) (certify (t:=(.e 34334572546 [35962097668])) (by decide +kernel))⟩
def t2372 : PLift (Reject s2372) := ⟨divide 1 (by decide +kernel) t2373.down t2382.down (certify (t:=(.e 34401665026 [35962097668,621358312680452105])) (by decide +kernel)) (certify (t:=(.e 34368126978 [621358312646905861])) (by decide +kernel))⟩
def s2413 := child s2371 0 1
def s2414 := child s2413 2 0
set_option maxHeartbeats 1400000 in
def t2414 : PLift (Reject s2414) := ⟨certify (t:=(.b 5 (.e 34351345666 []) (.b 1 (.e 34334568450 []) (.e 17568067 []) (.e 34284232706 []) (.e 34368126978 [35979137028,531286316877746181])) (.e 34317787138 []) (.e 34368118786 [549300717567995909]))) (by decide +kernel)⟩
def s2423 := child s2413 2 1
def s2424 := child s2423 1 0
def s2425 := child s2424 0 0
set_option maxHeartbeats 1400000 in
def t2425 : PLift (Reject s2425) := ⟨certify (t:=(.b 5 (.e 34351345666 []) (.b 1 (.e 34334564354 [35979137028]) (.e 17568067 []) (.e 34200322050 [35979137044]) (.e 34368118786 [531286317984772101])) (.e 34317787138 []) (.e 34368118786 [549300716494516229]))) (by decide +kernel)⟩
def s2434 := child s2424 0 1
def s2435 := child s2434 3 0
def s2436 := child s2435 0 0
def s2437 := child s2436 5 0
set_option maxHeartbeats 1400000 in
def t2437 : PLift (Reject s2437) := ⟨certify (t:=(.b 4 (.e 34368122882 [35962097672]) (.b 2 (.e 34401665026 [531286316911292421]) (.e 34502344706 [532130738637770757]) (.e 34535907330 [568137609865728005]) (.e 34535899138 [496383413391331333])) (.e 34368126978 [531277383378784261]) (.e 34368126978 [513262984869040133]))) (by decide +kernel)⟩
def s2446 := child s2436 5 1
def s2447 := child s2446 1 0
def s2448 := child s2447 0 0
def s2449 := child s2448 2 0
def s2450 := child s2449 2 0
set_option maxHeartbeats 1400000 in
def t2450 : PLift (Reject s2450) := ⟨certify (t:=(.b 2 (.e 34384904194 []) (.b 3 (.e 34368126978 [531286316911292421]) (.e 34368126978 [621384700910772229]) (.e 34368126978 [730034044086398981]) (.e 34368126978 [748334398361440261])) (.b 0 (.e 34384904194 []) (.e 34368126978 [603071097764712453]) (.e 0 []) (.e 34368126978 [566474882901741573])) (.b 0 (.e 34384904194 []) (.e 34368126978 [567042298598264837]) (.e 34368126978 [566474879681302533]) (.e 0 [])))) (by decide +kernel)⟩
def s2467 := child s2449 2 1
set_option maxHeartbeats 1400000 in
def t2467 : PLift (Reject s2467) := ⟨certify (t:=(.b 0 (.b 0 (.b 2 (.e 34384904194 []) (.b 3 (.e 34368126978 [621358311573426181]) (.e 34368126978 [657413500077219845]) (.e 34368126978 [730034044086398981]) (.e 34368126978 [748334398361440261])) (.e 34636537858 [567033641101025289,621358311573426189]) (.e 35894771714 [531004841934577737])) (.e 34368126978 [621371371461677061]) (.e 34368126978 [674847220030640133]) (.e 34368126978 [639099896931160069])) (.e 34368126978 [621371372535156741]) (.e 34368126978 [639099899078119429]) (.e 34368126978 [620804025574887429]))) (by decide +kernel)⟩
def t2449 : PLift (Reject s2449) := ⟨divide 2 (by decide +kernel) t2450.down t2467.down (certify (t:=(.e 34368126978 [621371372535156741])) (by decide +kernel)) (certify (t:=(.e 34368126978 [621371371461677061])) (by decide +kernel))⟩
def s2486 := child s2448 2 1
def s2487 := child s2486 0 0
def s2488 := child s2487 0 0
def s2489 := child s2488 2 0
set_option maxHeartbeats 1400000 in
def t2489 : PLift (Reject s2489) := ⟨certify (t:=(.b 2 (.e 34384904194 []) (.b 3 (.e 34368126978 [639372710083170309]) (.e 34502336514 [676245929919389701]) (.e 34368126978 [748048443669622789]) (.e 34368126978 [748334398361440261])) (.e 34535858178 [9513316240250400827633686,8913724423786856030015494]) (.e 34368126978 [567037832922263557]))) (by decide +kernel)⟩
def s2498 := child s2488 2 1
set_option maxHeartbeats 1400000 in
def t2498 : PLift (Reject s2498) := ⟨certify (t:=(.b 0 (.b 3 (.e 34368122882 [35962097672]) (.b 4 (.e 34368126978 [639091236163162117]) (.e 34368126978 [657413500077219845]) (.e 34368126978 [748048443669622789]) (.e 34368126978 [748334398361440261])) (.e 34569412610 [35962097688,639372710083170309,567033641101025297]) (.e 34435227650 [566752166057218057,567033641101025285])) (.e 34368126978 [639390169091674117]) (.e 34368126978 [639104297124892677]) (.e 34368126978 [620808423621660677]))) (by decide +kernel)⟩
def s2512 := child s2488 2 3
set_option maxHeartbeats 1400000 in
def t2512 : PLift (Reject s2512) := ⟨certify (t:=(.b 0 (.b 2 (.e 34384904194 []) (.b 3 (.e 34368126978 [603062439143673861]) (.e 34368126978 [639122024620761093]) (.e 34368126978 [748048443669622789]) (.e 34368126978 [748334398361440261])) (.e 34368126978 [567037834029289477]) (.e 34368126978 [567037832922263557])) (.e 34368126978 [603075497958445061]) (.e 34368126978 [603075292823162885]) (.e 0 []))) (by decide +kernel)⟩
def t2488 : PLift (Reject s2488) := ⟨divide 2 (by decide +kernel) t2489.down t2498.down (certify (t:=(.e 34368126978 [639390169091674117])) (by decide +kernel)) t2512.down⟩
def s2525 := child s2487 0 1
set_option maxHeartbeats 1400000 in
def t2525 : PLift (Reject s2525) := ⟨certify (t:=(.b 0 (.b 0 (.b 3 (.e 34368122882 [35962097672]) (.b 3 (.e 34368126978 [639372711156649989]) (.e 34368126978 [693442299243667461]) (.e 34368126978 [748048443669622789]) (.e 34368126978 [748334398361440261])) (.e 34703605762 [567033638954065941,35962097752]) (.e 35206905858 [35962097724,567033638954065969])) (.e 34368126978 [639390171238633477]) (.e 34368126978 [674851623444811781]) (.e 34368126978 [675133096291340293])) (.e 34368126978 [639390172312113157]) (.e 34368126978 [675133098438299653]) (.e 34368126978 [674856022565064709]))) (by decide +kernel)⟩
def t2487 : PLift (Reject s2487) := ⟨divide 0 (by decide +kernel) t2488.down t2525.down (certify (t:=(.e 34368126978 [639390172312113157])) (by decide +kernel)) (certify (t:=(.e 34368126978 [639390171238633477])) (by decide +kernel))⟩
def t2486 : PLift (Reject s2486) := ⟨divide 0 (by decide +kernel) t2487.down (certify (t:=(.e 18084033 [])) (by decide +kernel)) (certify (t:=(.e 35039076354 [639372711190196289,639372710083170325])) (by decide +kernel)) (certify (t:=(.e 35039158274 [8909002057308383391113234,639372710083170333,531031232362176521])) (by decide +kernel))⟩
def t2448 : PLift (Reject s2448) := ⟨divide 2 (by decide +kernel) t2449.down t2486.down (certify (t:=(.e 34636521474 [621358311573426185,621358312680452113,531286316911292421])) (by decide +kernel)) (certify (t:=(.e 34904940546 [8908928270336486598893594,621358311573426197])) (by decide +kernel))⟩
def s2549 := child s2447 0 1
set_option maxHeartbeats 1400000 in
def t2549 : PLift (Reject s2549) := ⟨certify (t:=(.b 0 (.b 0 (.b 4 (.e 34468782082 [567033639977226245,35962097668,531286316911292421]) (.b 2 (.e 34368118786 [531286316911292421]) (.e 34502344706 [532130738637770757]) (.e 34535907330 [568137609865728005]) (.e 34535899138 [496383413391331333])) (.e 34502336514 [567033639977226249,494694569938374661]) (.e 34502336514 [567033639977226249,531286316911292421])) (.e 34368126978 [495239790265749509]) (.e 34334580738 [531268445451718661,35979137032]) (.e 34368126978 [513240925915693061])) (.e 34368126978 [495244188312522757]) (.e 34368126978 [513249722009239557]) (.e 34368126978 [513240857196212229]))) (by decide +kernel)⟩
def t2447 : PLift (Reject s2447) := ⟨divide 0 (by decide +kernel) t2448.down t2549.down (certify (t:=(.e 34368126978 [495244188312522757])) (by decide +kernel)) (certify (t:=(.e 34368126978 [477229789802778629])) (by decide +kernel))⟩
def s2569 := child s2446 1 2
set_option maxHeartbeats 1400000 in
def t2569 : PLift (Reject s2569) := ⟨certify (t:=(.b 0 (.b 5 (.e 34535899138 [35979137036,567033637830266889]) (.b 3 (.e 34368118786 [531286316911292421]) (.e 34502344706 [532130738637770757]) (.e 34535907330 [568137609865728005]) (.e 34535899138 [496383413391331333])) (.e 34569449474 [35979137040,567033637830266893]) (.e 34535899138 [35979137036,567033637830266889])) (.e 34368126978 [477220993709232133]) (.e 0 []) (.e 34334588930 [531255247017480201,35979137044]))) (by decide +kernel)⟩
def t2446 : PLift (Reject s2446) := ⟨divide 1 (by decide +kernel) t2447.down (certify (t:=(.e 17568067 [])) (by decide +kernel)) t2569.down (certify (t:=(.e 34468782082 [531286316877746185,35962097668,531286316911292421])) (by decide +kernel))⟩
def s2583 := child s2436 5 2
set_option maxHeartbeats 1400000 in
def t2583 : PLift (Reject s2583) := ⟨certify (t:=(.b 0 (.b 4 (.e 34435231746 [567033639977226245]) (.b 2 (.e 34368069634 [531286316911292429]) (.e 34502344706 [532130738637770757]) (.e 34535907330 [568137609865728005]) (.e 34535899138 [496383413391331333])) (.e 34368126978 [531277383378784261]) (.e 34368126978 [513262984869040133])) (.e 34368126978 [531277386599223301]) (.e 0 []) (.e 34334580738 [549282845034942469,35979137032]))) (by decide +kernel)⟩
def t2436 : PLift (Reject s2436) := ⟨divide 5 (by decide +kernel) t2437.down t2446.down t2583.down (certify (t:=(.e 34435227650 [549300716460969989,549300716494516229,35962097668])) (by decide +kernel))⟩
def s2597 := child s2435 0 1
def s2598 := child s2597 7 0
set_option maxHeartbeats 1400000 in
def t2598 : PLift (Reject s2598) := ⟨certify (t:=(.b 6 (.b 3 (.e 34401673218 [549300716494516229,35962097672]) (.e 34502336514 [676245929919389701]) (.e 34368126978 [730034044086398981]) (.e 34368126978 [748334398361440261])) (.b 5 (.b 0 (.b 0 (.e 34401673218 [35962097680,9215512003906841656815622]) (.e 34368126978 [495248585285816325]) (.e 34368126978 [548174816487018501]) (.e 34368126978 [566470689990250501])) (.e 34368126978 [513262983795560453]) (.e 34368126978 [531272915539050501]) (.e 34368126978 [531268448772796421])) (.e 34502336514 [676245929919389701]) (.e 34368126978 [730034044086398981]) (.e 34368126978 [748334398361440261])) (.e 34368126978 [513262983795560453]) (.e 34368126978 [495248585285816325]))) (by decide +kernel)⟩
def s2619 := child s2597 7 1
def s2620 := child s2619 1 0
def s2621 := child s2620 0 0
def s2622 := child s2621 4 0
def s2623 := child s2622 4 0
set_option maxHeartbeats 1400000 in
def t2623 : PLift (Reject s2623) := ⟨certify (t:=(.b 4 (.e 34452017154 []) (.b 5 (.e 34368131074 []) (.e 34368126978 [621384700910772229]) (.e 34368126978 [730034044086398981]) (.e 34368126978 [748334398361440261])) (.e 34452008962 [8913650636806163145297926]) (.e 34368126978 [513258585748787205]))) (by decide +kernel)⟩
def s2632 := child s2622 4 1
set_option maxHeartbeats 1400000 in
def t2632 : PLift (Reject s2632) := ⟨certify (t:=(.b 0 (.b 0 (.b 4 (.e 34452017154 []) (.b 5 (.e 34368131074 []) (.e 34368126978 [657413500077219845]) (.e 34368126978 [730034044086398981]) (.e 34368126978 [748334398361440261])) (.e 34502328322 [621358311573426181,567033641101025289]) (.e 34368126978 [513258585748787205])) (.e 34368126978 [621371371461677061]) (.e 34368126978 [674847220030640133]) (.e 34368126978 [639099896931160069])) (.e 34368126978 [621371372535156741]) (.e 34368126978 [639099899078119429]) (.e 34368126978 [620804025574887429]))) (by decide +kernel)⟩
def t2622 : PLift (Reject s2622) := ⟨divide 4 (by decide +kernel) t2623.down t2632.down (certify (t:=(.e 34368126978 [621371372535156741])) (by decide +kernel)) (certify (t:=(.e 34368126978 [621371371461677061])) (by decide +kernel))⟩
def s2651 := child s2621 4 1
def s2652 := child s2651 0 0
def s2653 := child s2652 0 0
set_option maxHeartbeats 1400000 in
def t2653 : PLift (Reject s2653) := ⟨certify (t:=(.b 5 (.b 3 (.e 34435235842 [639372710083170309]) (.e 34502336514 [676245929919389701]) (.e 34368126978 [748048443669622789]) (.e 34368126978 [748334398361440261])) (.b 5 (.e 34368126978 [639372710083170309]) (.e 34502336514 [676245929919389701]) (.e 34368126978 [748048443669622789]) (.e 34368126978 [748334398361440261])) (.b 4 (.e 34368126978 [656824159679418373]) (.e 34502336514 [676245929919389701]) (.e 34368126978 [748048443669622789]) (.e 34368126978 [748334398361440261])) (.e 34368126978 [513258585748787205]))) (by decide +kernel)⟩
def s2670 := child s2652 0 1
set_option maxHeartbeats 1400000 in
def t2670 : PLift (Reject s2670) := ⟨certify (t:=(.b 0 (.b 0 (.b 0 (.b 4 (.e 34468765698 [567033638954065925,35962097708]) (.b 4 (.e 34301026320 [35962097668]) (.e 34368126978 [693442299243667461]) (.e 34368126978 [748048443669622789]) (.e 34368126978 [748334398361440261])) (.e 35408150530 [567033638954065977,35962097884]) (.e 35206905858 [35962097724,567033638954065969])) (.e 34972065794 [531004839787618329,35962097716]) (.e 34401681410 [477806068115050501]) (.e 34972065794 [441214316864987161,35962097716])) (.e 34368126978 [639390171238633477]) (.e 34368126978 [674851623444811781]) (.e 34368126978 [675133096291340293])) (.e 34368126978 [639390172312113157]) (.e 34368126978 [675133098438299653]) (.e 34368126978 [674856022565064709]))) (by decide +kernel)⟩
def t2652 : PLift (Reject s2652) := ⟨divide 0 (by decide +kernel) t2653.down t2670.down (certify (t:=(.e 34368126978 [639390172312113157])) (by decide +kernel)) (certify (t:=(.e 34368126978 [639390171238633477])) (by decide +kernel))⟩
set_option maxHeartbeats 1400000 in
def t2651 : PLift (Reject s2651) := ⟨divide 0 (by decide +kernel) t2652.down (certify (t:=(.e 18084033 [])) (by decide +kernel)) (certify (t:=(.e 34703622146 [639372710083170313,639372711190196245,531286315837812741])) (by decide +kernel)) (certify (t:=(.b 1 (.e 34401673218 [35962097668,639091235140001797]) (.e 34368126978 [10727187029724723850383366]) (.e 34368126978 [639390172312113157]) (.e 34368126978 [639390171238633477]))) (by decide +kernel))⟩
def t2621 : PLift (Reject s2621) := ⟨divide 4 (by decide +kernel) t2622.down t2651.down (certify (t:=(.e 34502311938 [621358311573426181,621358312680452113])) (by decide +kernel)) (certify (t:=(.b 0 (.e 34401673218 [35962097668,8908928270336486598893574]) (.e 34368126978 [621371374682116101]) (.e 34368126978 [674851623444811781]) (.e 0 []))) (by decide +kernel))⟩
def s2706 := child s2620 0 1
def s2707 := child s2706 0 0
def s2708 := child s2707 0 0
set_option maxHeartbeats 1400000 in
def t2708 : PLift (Reject s2708) := ⟨certify (t:=(.b 6 (.e 34435235842 [567033639977226245]) (.b 5 (.b 1 (.b 3 (.b 4 (.e 34368126978 [603062436996714501]) (.b 5 (.e 34351353858 []) (.e 34368118786 [35962097684,531286315837812741]) (.e 34368126978 [621358312646905861]) (.e 34301022210 [])) (.e 34368126978 [603062439143673861]) (.e 34368126978 [603062439143673861])) (.e 34502344706 [532130738637770757]) (.e 34535907330 [568137609865728005]) (.e 34535899138 [496383413391331333])) (.e 34368126978 [513258585748787205]) (.e 34368126978 [477234049337110533]) (.e 34368126978 [531264119445504005])) (.e 34502336514 [676245929919389701]) (.e 34368126978 [730034044086398981]) (.e 34368126978 [748334398361440261])) (.e 34703654914 [567033639977226261,513271917328068617]) (.e 34368126978 [513258585748787205]))) (by decide +kernel)⟩
def t2707 : PLift (Reject s2707) := ⟨divide 0 (by decide +kernel) t2708.down (certify (t:=(.e 34368126978 [459215390219554821])) (by decide +kernel)) (certify (t:=(.e 34334580738 [531268445451718661,35979137032])) (by decide +kernel)) (certify (t:=(.e 34368126978 [459206525406527493])) (by decide +kernel))⟩
def t2706 : PLift (Reject s2706) := ⟨divide 0 (by decide +kernel) t2707.down (certify (t:=(.e 34368126978 [477229788729298949])) (by decide +kernel)) (certify (t:=(.e 34368126978 [495235322426015749])) (by decide +kernel)) (certify (t:=(.e 34368126978 [495226457612988421])) (by decide +kernel))⟩
def t2620 : PLift (Reject s2620) := ⟨divide 0 (by decide +kernel) t2621.down t2706.down (certify (t:=(.e 34368126978 [477229788729298949])) (by decide +kernel)) (certify (t:=(.e 34368126978 [459215390219554821])) (by decide +kernel))⟩
def s2742 := child s2619 1 2
set_option maxHeartbeats 1400000 in
def t2742 : PLift (Reject s2742) := ⟨certify (t:=(.b 0 (.b 7 (.e 34535899138 [35979137036,567033637830266889]) (.b 6 (.b 5 (.b 2 (.e 34368126978 [531004840810778629]) (.e 34368126978 [8006513495631272472862726]) (.e 34368126978 [531004840810778629]) (.e 34368126978 [512708967307546629])) (.e 34502344706 [532130738637770757]) (.e 34535907330 [568137609865728005]) (.e 34535899138 [496383413391331333])) (.e 34368126978 [531317102114906117]) (.e 34368126978 [730034044086398981]) (.e 34368126978 [748334398361440261])) (.e 34435235842 [567033637830266885,35979137032]) (.e 34368126978 [513258585748787205])) (.e 34368126978 [441196593663037445]) (.e 0 []) (.e 34334588930 [531255247017480201,35979137044]))) (by decide +kernel)⟩
def t2619 : PLift (Reject s2619) := ⟨divide 1 (by decide +kernel) t2620.down (certify (t:=(.e 17568067 [])) (by decide +kernel)) t2742.down (certify (t:=(.e 34401681410 [35979137028,531286316877746185])) (by decide +kernel))⟩
def s2764 := child s2597 7 2
set_option maxHeartbeats 1400000 in
def t2764 : PLift (Reject s2764) := ⟨certify (t:=(.b 0 (.b 6 (.e 34435235842 [567033639977226245]) (.e 34368126978 [8611050210429282555912198]) (.e 34368126978 [513262983795560453]) (.e 34368126978 [495248585285816325])) (.e 34368126978 [459219788266328069]) (.e 0 []) (.e 34670215170 [549282845034942517]))) (by decide +kernel)⟩
def t2597 : PLift (Reject s2597) := ⟨divide 7 (by decide +kernel) t2598.down t2619.down t2764.down (certify (t:=(.e 34401681410 [35979137028,549300716460969993])) (by decide +kernel))⟩
def t2435 : PLift (Reject s2435) := ⟨divide 0 (by decide +kernel) t2436.down t2597.down (certify (t:=(.e 34401681410 [495820467698274309])) (by decide +kernel)) (certify (t:=(.e 34502344706 [496101939471323141])) (by decide +kernel))⟩
def s2776 := child s2434 3 1
def s2777 := child s2776 2 0
def s2778 := child s2777 7 0
set_option maxHeartbeats 1400000 in
def t2778 : PLift (Reject s2778) := ⟨certify (t:=(.b 6 (.e 34368122882 [35962097672]) (.b 4 (.e 34351345666 []) (.e 34569453570 [568159535657259013]) (.e 34569453570 [496383412317851653]) (.e 34569453570 [514397811901075461])) (.e 34368126978 [531277383378784261]) (.e 34368126978 [513262984869040133]))) (by decide +kernel)⟩
def s2787 := child s2777 7 1
def s2788 := child s2787 1 0
def s2789 := child s2788 0 0
def s2790 := child s2789 4 0
def s2791 := child s2790 4 0
set_option maxHeartbeats 1400000 in
def t2791 : PLift (Reject s2791) := ⟨certify (t:=(.b 4 (.e 34384904194 []) (.b 4 (.e 34351345666 []) (.e 34569453570 [568159535657259013]) (.e 34569453570 [496383412317851653]) (.e 34569453570 [514397811901075461])) (.e 34368126978 [621371369314717701]) (.b 0 (.e 34384904194 []) (.e 34368126978 [567042298598264837]) (.e 34368126978 [566474879681302533]) (.e 0 [])))) (by decide +kernel)⟩
def s2804 := child s2790 4 1
set_option maxHeartbeats 1400000 in
def t2804 : PLift (Reject s2804) := ⟨certify (t:=(.b 0 (.b 0 (.b 4 (.e 34384904194 []) (.b 4 (.e 34351345666 []) (.e 34569453570 [568159535657259013]) (.e 34569453570 [496383412317851653]) (.e 34569453570 [514397811901075461])) (.e 34368126978 [621371369314717701]) (.e 34636546050 [531294977645744149,531004841934577693])) (.e 34368126978 [621371371461677061]) (.e 34368126978 [531290440080142341]) (.e 34368126978 [639099896931160069])) (.e 34368126978 [621371372535156741]) (.e 34368126978 [639099899078119429]) (.e 34368126978 [620804025574887429]))) (by decide +kernel)⟩
def t2790 : PLift (Reject s2790) := ⟨divide 4 (by decide +kernel) t2791.down t2804.down (certify (t:=(.e 34368126978 [621371372535156741])) (by decide +kernel)) (certify (t:=(.e 34368126978 [621371371461677061])) (by decide +kernel))⟩
def s2823 := child s2789 4 1
def s2824 := child s2823 0 0
def s2825 := child s2824 0 0
def s2826 := child s2825 4 0
set_option maxHeartbeats 1400000 in
def t2826 : PLift (Reject s2826) := ⟨certify (t:=(.b 4 (.e 34384904194 []) (.b 4 (.e 34351345666 []) (.e 34569453570 [568159535657259013]) (.e 34569453570 [496383412317851653]) (.e 34569453570 [514397811901075461])) (.e 34535858178 [9513316240250400827633686,8913724423786856030015494]) (.e 34368126978 [567037832922263557]))) (by decide +kernel)⟩
def s2835 := child s2825 4 1
set_option maxHeartbeats 1400000 in
def t2835 : PLift (Reject s2835) := ⟨certify (t:=(.b 0 (.b 0 (.b 4 (.e 34384904194 []) (.b 4 (.e 34351345666 []) (.e 34569453570 [568159535657259013]) (.e 34569453570 [496383412317851653]) (.e 34569453570 [514397811901075461])) (.e 34569412610 [35962097688,639372710083170309,567033641101025297]) (.e 34569428994 [567033641101025293,656824158605938693])) (.e 34368126978 [639390168018194437]) (.e 34368126978 [620808422548180997]) (.e 34368126978 [639104294977933317])) (.e 34368126978 [639390169091674117]) (.e 34368126978 [639104297124892677]) (.e 34368126978 [620808423621660677]))) (by decide +kernel)⟩
def t2825 : PLift (Reject s2825) := ⟨divide 4 (by decide +kernel) t2826.down t2835.down (certify (t:=(.e 34368126978 [639390169091674117])) (by decide +kernel)) (certify (t:=(.e 34368126978 [639390168018194437])) (by decide +kernel))⟩
def s2854 := child s2824 0 1
set_option maxHeartbeats 1400000 in
def t2854 : PLift (Reject s2854) := ⟨certify (t:=(.b 0 (.b 0 (.b 5 (.e 34368122882 [35962097672]) (.b 4 (.e 34351345666 []) (.e 34569453570 [568159535657259013]) (.e 34569453570 [496383412317851653]) (.e 34569453570 [514397811901075461])) (.e 34703605762 [567033638954065941,35962097752]) (.e 34535882754 [35962097676,567033638954065929])) (.e 34368126978 [639390171238633477]) (.e 34368126978 [674851623444811781]) (.e 34368126978 [675133096291340293])) (.e 34368126978 [639390172312113157]) (.e 34368126978 [675133098438299653]) (.e 34368126978 [674856022565064709]))) (by decide +kernel)⟩
def t2824 : PLift (Reject s2824) := ⟨divide 0 (by decide +kernel) t2825.down t2854.down (certify (t:=(.e 34368126978 [639390172312113157])) (by decide +kernel)) (certify (t:=(.e 34368126978 [639390171238633477])) (by decide +kernel))⟩
def t2823 : PLift (Reject s2823) := ⟨divide 0 (by decide +kernel) t2824.down (certify (t:=(.e 18084033 [])) (by decide +kernel)) (certify (t:=(.e 35039076354 [639372711190196289,639372710083170325])) (by decide +kernel)) (certify (t:=(.e 39400906754 [639372710083170453,512731027401465865,8909002057308383391113370])) (by decide +kernel))⟩
def t2789 : PLift (Reject s2789) := ⟨divide 4 (by decide +kernel) t2790.down t2823.down (certify (t:=(.e 34636521474 [621358311573426185,621358312680452113,531286316911292421])) (by decide +kernel)) (certify (t:=(.e 35005595650 [8908928270336486598893594,10424881716605418343108614,621358311573426197])) (by decide +kernel))⟩
def s2878 := child s2788 0 1
set_option maxHeartbeats 1400000 in
def t2878 : PLift (Reject s2878) := ⟨certify (t:=(.b 0 (.b 0 (.b 6 (.e 34435231746 [567033639977226245]) (.b 4 (.e 34351345666 []) (.e 34569453570 [568159535657259013]) (.e 34569453570 [496383412317851653]) (.e 34569453570 [514397811901075461])) (.e 34502336514 [567033639977226249,531286316911292421]) (.e 34502336514 [567033639977226249,531286316911292421])) (.e 34368126978 [513258588969226245]) (.e 34334580738 [531268445451718661,35979137032]) (.e 34368126978 [477220924989751301])) (.e 34368126978 [495244188312522757]) (.e 34368126978 [513249722009239557]) (.e 34368126978 [513240857196212229]))) (by decide +kernel)⟩
def t2788 : PLift (Reject s2788) := ⟨divide 0 (by decide +kernel) t2789.down t2878.down (certify (t:=(.e 34368126978 [495244188312522757])) (by decide +kernel)) (certify (t:=(.e 34368126978 [477229789802778629])) (by decide +kernel))⟩
def s2898 := child s2787 1 2
set_option maxHeartbeats 1400000 in
def t2898 : PLift (Reject s2898) := ⟨certify (t:=(.b 0 (.b 7 (.e 34603003906 [567033637830266893,35979137044]) (.b 5 (.e 34334564354 [35979137028]) (.e 34569453570 [568159535657259013]) (.e 34569453570 [496383412317851653]) (.e 34569453570 [514397811901075461])) (.e 34569449474 [35979137040,567033637830266893]) (.e 34972098562 [35979137076,567033637830266913])) (.e 34368126978 [477220993709232133]) (.e 0 []) (.e 34334588930 [531255247017480201,35979137044]))) (by decide +kernel)⟩
def t2787 : PLift (Reject s2787) := ⟨divide 1 (by decide +kernel) t2788.down (certify (t:=(.e 17568067 [])) (by decide +kernel)) t2898.down (certify (t:=(.e 34468782082 [531286316877746185,531286316911292421,35962097668])) (by decide +kernel))⟩
def s2912 := child s2777 7 2
set_option maxHeartbeats 1400000 in
def t2912 : PLift (Reject s2912) := ⟨certify (t:=(.b 0 (.b 6 (.e 34435231746 [567033639977226245]) (.b 4 (.e 34351345666 []) (.e 34569453570 [568159535657259013]) (.e 34569453570 [496383412317851653]) (.e 34569461762 [568146407032754181])) (.e 34368126978 [531277383378784261]) (.e 34368126978 [513262984869040133])) (.e 34368126978 [531277386599223301]) (.e 0 []) (.e 34334580738 [549282845034942469,35979137032]))) (by decide +kernel)⟩
def t2777 : PLift (Reject s2777) := ⟨divide 7 (by decide +kernel) t2778.down t2787.down t2912.down (certify (t:=(.e 34435227650 [549300716460969989,549300716494516229,35962097668])) (by decide +kernel))⟩
def s2926 := child s2776 2 1
def s2927 := child s2926 0 0
def s2928 := child s2927 8 0
set_option maxHeartbeats 1400000 in
def t2928 : PLift (Reject s2928) := ⟨certify (t:=(.b 7 (.b 4 (.e 34368118786 [35962097684]) (.e 34502336514 [676245929919389701]) (.e 34535890946 [676259191705710597]) (.e 34368126978 [748334398361440261])) (.b 6 (.b 0 (.b 0 (.b 5 (.e 34418454530 [35962097668]) (.e 34368118786 [35962097684]) (.e 34770739202 [35962097716]) (.e 34368118786 [35962097684])) (.e 34368126978 [495248585285816325]) (.e 34368126978 [477234049337110533]) (.e 34368126978 [495244118519562245])) (.e 34368126978 [513262983795560453]) (.e 34368126978 [531272915539050501]) (.e 34368126978 [531268448772796421])) (.e 34502336514 [676245929919389701]) (.e 34535890946 [676259191705710597]) (.e 34368126978 [748334398361440261])) (.e 34368126978 [513262983795560453]) (.e 34368126978 [495248585285816325]))) (by decide +kernel)⟩
def s2953 := child s2927 8 1
def s2954 := child s2953 1 0
def s2955 := child s2954 0 0
def s2956 := child s2955 5 0
set_option maxHeartbeats 1400000 in
def t2956 : PLift (Reject s2956) := ⟨certify (t:=(.b 6 (.b 4 (.e 34703654914 [621358311573426197]) (.e 34502336514 [676245929919389701]) (.e 34535890946 [676259191705710597]) (.e 34368126978 [748334398361440261])) (.b 0 (.b 0 (.b 4 (.e 34703654914 [621358311573426197]) (.e 34502336514 [676245929919389701]) (.e 34368126978 [639412362280316933]) (.e 34368126978 [748334398361440261])) (.e 34368126978 [513258585748787205]) (.e 34368126978 [566760823604776965]) (.e 34368126978 [495244118519562245])) (.e 34368126978 [621371369314717701]) (.e 34368126978 [639099894784200709]) (.e 34368126978 [566760824678256645])) (.e 34368126978 [621371369314717701]) (.e 34368126978 [513258585748787205]))) (by decide +kernel)⟩
def s2977 := child s2955 5 1
def s2978 := child s2977 0 0
def s2979 := child s2978 0 0
def s2980 := child s2979 5 0
def s2982 := child s2980 5 1
set_option maxHeartbeats 1400000 in
def t2982 : PLift (Reject s2982) := ⟨certify (t:=(.b 6 (.b 1 (.b 4 (.b 0 (.e 34384904194 []) (.b 0 (.b 0 (.e 34384904194 []) (.e 34368126978 [602794019744518149]) (.e 34368126978 [566193406834774021]) (.e 34368126978 [566474881828261893])) (.e 34368126978 [603075495811485701]) (.e 34368126978 [602794020817997829]) (.e 34368126978 [566474882901741573])) (.e 34368126978 [603075495811485701]) (.e 34368126978 [566765222725029893])) (.e 34569453570 [568159535657259013]) (.e 34569453570 [496383412317851653]) (.e 34569453570 [514397811901075461])) (.e 34368126978 [513258585748787205]) (.e 34368126978 [513254050263052293]) (.e 34368126978 [531264119445504005])) (.e 34502336514 [676245929919389701]) (.e 34368126978 [639412362280316933]) (.e 34368126978 [748334398361440261]))) (by decide +kernel)⟩
def t2980 : PLift (Reject s2980) := ⟨divide 5 (by decide +kernel) (certify (t:=(.e 34384904194 [])) (by decide +kernel)) t2982.down (certify (t:=(.e 34972024834 [9513316240250400827633698,8913724423782457983766550])) (by decide +kernel)) (certify (t:=(.e 34368126978 [567037832922263557])) (by decide +kernel))⟩
def s3009 := child s2979 5 1
def s3010 := child s3009 0 0
def s3011 := child s3010 0 0
def s3013 := child s3011 5 1
set_option maxHeartbeats 1400000 in
def t3013 : PLift (Reject s3013) := ⟨certify (t:=(.b 6 (.b 1 (.b 4 (.b 0 (.e 34384904194 []) (.b 0 (.b 0 (.e 34468786182 []) (.e 34368126978 [602794019744518149]) (.e 34368126978 [566474813092007941]) (.e 34368126978 [602789483151757317])) (.e 34368126978 [531272915539050501]) (.e 34368126978 [602794020817997829]) (.e 34368126978 [602789484225236997])) (.e 34368126978 [531272915539050501]) (.e 34368126978 [566765222725029893])) (.e 34569453570 [568159535657259013]) (.e 34569453570 [496383412317851653]) (.e 34569461762 [568146407032754181])) (.e 34368126978 [513258585748787205]) (.e 34317799426 [548750823141806117]) (.e 34368126978 [531264119445504005])) (.e 34502336514 [676245929919389701]) (.e 34368126978 [675441161446764549]) (.e 34368126978 [748334398361440261]))) (by decide +kernel)⟩
def t3011 : PLift (Reject s3011) := ⟨divide 5 (by decide +kernel) (certify (t:=(.e 34384904194 [])) (by decide +kernel)) t3013.down (certify (t:=(.e 34401673218 [35962097668,567033641101025285])) (by decide +kernel)) (certify (t:=(.e 34368126978 [513258585748787205])) (by decide +kernel))⟩
def t3010 : PLift (Reject s3010) := ⟨divide 0 (by decide +kernel) t3011.down (certify (t:=(.e 34368126978 [639390168018194437])) (by decide +kernel)) (certify (t:=(.e 34368126978 [620808422548180997])) (by decide +kernel)) (certify (t:=(.e 34368126978 [639104294977933317])) (by decide +kernel))⟩
def t3009 : PLift (Reject s3009) := ⟨divide 0 (by decide +kernel) t3010.down (certify (t:=(.e 34368126978 [639390169091674117])) (by decide +kernel)) (certify (t:=(.e 34368126978 [639104297124892677])) (by decide +kernel)) (certify (t:=(.e 34368126978 [620808423621660677])) (by decide +kernel))⟩
def t2979 : PLift (Reject s2979) := ⟨divide 5 (by decide +kernel) t2980.down t3009.down (certify (t:=(.e 34368126978 [639390169091674117])) (by decide +kernel)) (certify (t:=(.e 34368126978 [639390168018194437])) (by decide +kernel))⟩
def s3048 := child s2978 0 1
def s3049 := child s3048 0 0
def s3050 := child s3049 0 0
def s3052 := child s3050 6 1
set_option maxHeartbeats 1400000 in
def t3052 : PLift (Reject s3052) := ⟨certify (t:=(.b 6 (.b 1 (.b 4 (.b 4 (.e 37589032962 [603062438120513669,657387108592914521]) (.b 0 (.b 1 (.e 34368118786 [35962097684]) (.e 35173384194 [8913280602483429921906694,9206511145729174243500046,8913724423782457983766558]) (.e 34368126978 [531272915539050501]) (.e 34368126978 [566765222725029893])) (.e 34368126978 [639390169091674117]) (.e 34368126978 [675133094144380933]) (.e 34368126978 [620808423621660677])) (.e 34368126978 [639390169091674117]) (.e 34368126978 [639390168018194437])) (.e 34569453570 [568159535657259013]) (.e 34535899138 [35962097672,496088605761855501]) (.e 34603008002 [35962097680,532113005808050189])) (.e 34368126978 [513258585748787205]) (.e 34317799426 [548750823141806117]) (.e 34368126978 [531264119445504005])) (.e 34502336514 [676245929919389701]) (.e 34368126978 [711469960613212165]) (.e 34368126978 [748334398361440261]))) (by decide +kernel)⟩
def t3050 : PLift (Reject s3050) := ⟨divide 6 (by decide +kernel) (certify (t:=(.e 34468765698 [567033638954065925,35962097708])) (by decide +kernel)) t3052.down (certify (t:=(.e 35408150530 [567033638954065977,35962097884])) (by decide +kernel)) (certify (t:=(.e 34535882754 [35962097676,567033638954065929])) (by decide +kernel))⟩
def t3049 : PLift (Reject s3049) := ⟨divide 0 (by decide +kernel) t3050.down (certify (t:=(.e 34368126978 [639390171238633477])) (by decide +kernel)) (certify (t:=(.e 34368126978 [674851623444811781])) (by decide +kernel)) (certify (t:=(.e 34368126978 [675133096291340293])) (by decide +kernel))⟩
def t3048 : PLift (Reject s3048) := ⟨divide 0 (by decide +kernel) t3049.down (certify (t:=(.e 34368126978 [639390172312113157])) (by decide +kernel)) (certify (t:=(.e 34368126978 [675133098438299653])) (by decide +kernel)) (certify (t:=(.e 34368126978 [674856022565064709])) (by decide +kernel))⟩
def t2978 : PLift (Reject s2978) := ⟨divide 0 (by decide +kernel) t2979.down t3048.down (certify (t:=(.e 34368126978 [639390172312113157])) (by decide +kernel)) (certify (t:=(.e 34368126978 [639390171238633477])) (by decide +kernel))⟩
def t2977 : PLift (Reject s2977) := ⟨divide 0 (by decide +kernel) t2978.down (certify (t:=(.e 18084033 [])) (by decide +kernel)) (certify (t:=(.e 34703622146 [639372710083170313,531286315837812741,639372711190196245])) (by decide +kernel)) (certify (t:=(.e 36381245442 [8909002057308383391113278,639372710083170361,531286315837812741])) (by decide +kernel))⟩
def t2955 : PLift (Reject s2955) := ⟨divide 5 (by decide +kernel) t2956.down t2977.down (certify (t:=(.e 35273940994 [621358312680452165,621358311573426205,531009307627352069])) (by decide +kernel)) (certify (t:=(.b 0 (.e 34401673218 [35962097668,8908928270336486598893574]) (.e 34368126978 [621371374682116101]) (.e 34368126978 [674851623444811781]) (.e 0 []))) (by decide +kernel))⟩
def s3096 := child s2954 0 1
def s3097 := child s3096 0 0
def s3098 := child s3097 0 0
def s3100 := child s3098 7 1
def s3101 := child s3100 6 0
def s3102 := child s3101 1 0
def s3103 := child s3102 4 0
def s3109 := child s3103 4 1
def s3110 := child s3109 0 0
def s3112 := child s3110 5 1
def s3113 := child s3112 0 0
def s3114 := child s3113 0 0
def s3115 := child s3114 4 0
set_option maxHeartbeats 1400000 in
def t3115 : PLift (Reject s3115) := ⟨certify (t:=(.b 0 (.b 0 (.e 34452008962 []) (.b 1 (.b 0 (.e 34368126978 [531299376765997061]) (.e 34368126978 [8913353236546810070831126,639091234016202765]) (.e 34368126978 [602794020817997829]) (.e 34368126978 [602789484225236997])) (.e 34368126978 [602794019744518149]) (.e 34368126978 [602503610111496197]) (.e 34368126978 [602789483151757317])) (.e 37387878402 [8913427023523104909299778,639091234016202917]) (.e 34368126978 [566765222725029893])) (.e 35374710786 [8913353183057972447535138,8913724495285694167126114,531286315837812749]) (.e 34368126978 [639390172312113157]) (.e 34368126978 [639390171238633477]))) (by decide +kernel)⟩
def s3132 := child s3114 4 1
set_option maxHeartbeats 1400000 in
def t3132 : PLift (Reject s3132) := ⟨certify (t:=(.b 1 (.b 1 (.b 1 (.e 34384904194 []) (.b 0 (.e 34569437186 [8913353183066768540033034,8913724423782457983766534]) (.e 34368126978 [639104292830973957]) (.e 34368126978 [602794020817997829]) (.e 34368126978 [602789484225236997])) (.e 34368126978 [639104292830973957]) (.e 34368126978 [566765222725029893])) (.e 34703654914 [639372710083170309,531286315837812753,8913724495285696314085398]) (.e 34368126978 [639390172312113157]) (.e 34368126978 [639390171238633477])) (.e 34468782082 [9206511145728968085082118,8913724495285692020166662,8913353183066768540033030]) (.e 34368126978 [729479890209742853]) (.e 34401673218 [730007653692346373]))) (by decide +kernel)⟩
def t3114 : PLift (Reject s3114) := ⟨divide 4 (by decide +kernel) t3115.down t3132.down (certify (t:=(.e 34368126978 [711461093653225477])) (by decide +kernel)) (certify (t:=(.e 34401673218 [711993255182602245])) (by decide +kernel))⟩
def t3113 : PLift (Reject s3113) := ⟨divide 0 (by decide +kernel) t3114.down (certify (t:=(.e 34368126978 [639390168018194437])) (by decide +kernel)) (certify (t:=(.e 34368126978 [513276040496918533])) (by decide +kernel)) (certify (t:=(.e 35173376002 [8913574597475696733196314,531286315837812785,35962097708])) (by decide +kernel))⟩
def t3112 : PLift (Reject s3112) := ⟨divide 0 (by decide +kernel) t3113.down (certify (t:=(.e 34368126978 [639390169091674117])) (by decide +kernel)) (certify (t:=(.e 34368126978 [675133094144380933])) (by decide +kernel)) (certify (t:=(.e 34368126978 [620808423621660677])) (by decide +kernel))⟩
def t3110 : PLift (Reject s3110) := ⟨divide 5 (by decide +kernel) (certify (t:=(.e 35039182850 [603062436996714517,531286315837812753])) (by decide +kernel)) t3112.down (certify (t:=(.e 34368126978 [639390169091674117])) (by decide +kernel)) (certify (t:=(.e 34368126978 [639390168018194437])) (by decide +kernel))⟩
def t3109 : PLift (Reject s3109) := ⟨divide 0 (by decide +kernel) t3110.down (certify (t:=(.e 18084033 [])) (by decide +kernel)) (certify (t:=(.e 35206881282 [639372710083170325,639372711190196265,531286315837812749])) (by decide +kernel)) (certify (t:=(.e 34871418882 [548755221238898709,639372710083170329])) (by decide +kernel))⟩
set_option maxHeartbeats 1400000 in
def t3103 : PLift (Reject s3103) := ⟨divide 4 (by decide +kernel) (certify (t:=(.b 0 (.e 34468786178 [639091234016202757]) (.e 34368126978 [621371369314717701]) (.e 34368126978 [639099894784200709]) (.e 34368126978 [566760824678256645]))) (by decide +kernel)) t3109.down (certify (t:=(.e 35777200130 [621358312680452185,639091234016202797])) (by decide +kernel)) (certify (t:=(.e 34368118786 [35962097684,548746425145352245])) (by decide +kernel))⟩
def t3102 : PLift (Reject s3102) := ⟨divide 4 (by decide +kernel) t3103.down (certify (t:=(.e 34569453570 [568159535657259013])) (by decide +kernel)) (certify (t:=(.e 34569453570 [496383412317851653])) (by decide +kernel)) (certify (t:=(.e 34569453570 [514397811901075461])) (by decide +kernel))⟩
def t3101 : PLift (Reject s3101) := ⟨divide 1 (by decide +kernel) t3102.down (certify (t:=(.e 34368126978 [513258585748787205])) (by decide +kernel)) (certify (t:=(.e 34368126978 [477234049337110533])) (by decide +kernel)) (certify (t:=(.e 34368126978 [531264119445504005])) (by decide +kernel))⟩
def t3100 : PLift (Reject s3100) := ⟨divide 6 (by decide +kernel) t3101.down (certify (t:=(.e 34502336514 [676245929919389701])) (by decide +kernel)) (certify (t:=(.e 34535890946 [676259191705710597])) (by decide +kernel)) (certify (t:=(.e 34368126978 [748334398361440261])) (by decide +kernel))⟩
def t3098 : PLift (Reject s3098) := ⟨divide 7 (by decide +kernel) (certify (t:=(.e 34703654914 [567033639977226261])) (by decide +kernel)) t3100.down (certify (t:=(.e 34502336514 [567033639977226249,531286316911292421])) (by decide +kernel)) (certify (t:=(.e 34368126978 [513258585748787205])) (by decide +kernel))⟩
def t3097 : PLift (Reject s3097) := ⟨divide 0 (by decide +kernel) t3098.down (certify (t:=(.e 34368126978 [459215390219554821])) (by decide +kernel)) (certify (t:=(.e 34334580738 [531268445451718661,35979137032])) (by decide +kernel)) (certify (t:=(.e 34368126978 [459206525406527493])) (by decide +kernel))⟩
def t3096 : PLift (Reject s3096) := ⟨divide 0 (by decide +kernel) t3097.down (certify (t:=(.e 34368126978 [477229788729298949])) (by decide +kernel)) (certify (t:=(.e 34368126978 [495235322426015749])) (by decide +kernel)) (certify (t:=(.e 34368126978 [495226457612988421])) (by decide +kernel))⟩
def t2954 : PLift (Reject s2954) := ⟨divide 0 (by decide +kernel) t2955.down t3096.down (certify (t:=(.e 34368126978 [477229788729298949])) (by decide +kernel)) (certify (t:=(.e 34368126978 [459215390219554821])) (by decide +kernel))⟩
def s3184 := child s2953 1 2
set_option maxHeartbeats 1400000 in
def t3184 : PLift (Reject s3184) := ⟨certify (t:=(.b 0 (.b 8 (.e 34535899138 [35979137036,567033637830266889]) (.b 7 (.b 6 (.b 2 (.e 34636546050 [531004840810778637,35962097672,513271917328068617]) (.e 34368126978 [8006513495631272472862726]) (.e 34368126978 [477229788729298949]) (.e 34368126978 [459215390219554821])) (.e 34569453570 [568159535657259013]) (.e 34569453570 [496383412317851653]) (.e 34569453570 [514397811901075461])) (.e 34502336514 [676245929919389701]) (.e 34535890946 [676259191705710597]) (.e 34368126978 [748334398361440261])) (.e 35341189122 [35979137100,567033637830266937]) (.e 34368126978 [513258585748787205])) (.e 34368126978 [441196593663037445]) (.e 0 []) (.e 34334588930 [531255247017480201,35979137044]))) (by decide +kernel)⟩
def t2953 : PLift (Reject s2953) := ⟨divide 1 (by decide +kernel) t2954.down (certify (t:=(.e 17568067 [])) (by decide +kernel)) t3184.down (certify (t:=(.e 34468782082 [531286316877746185,531286316911292421,35962097668])) (by decide +kernel))⟩
def s3206 := child s2927 8 2
set_option maxHeartbeats 1400000 in
def t3206 : PLift (Reject s3206) := ⟨certify (t:=(.b 0 (.b 7 (.e 34703654914 [567033639977226261]) (.e 34368126978 [8611050210429282555912198]) (.e 34368126978 [513262983795560453]) (.e 34368126978 [495248585285816325])) (.e 34368126978 [459219788266328069]) (.e 0 []) (.e 34569510914 [549282845034942493,35979137028]))) (by decide +kernel)⟩
def t2927 : PLift (Reject s2927) := ⟨divide 8 (by decide +kernel) t2928.down t2953.down t3206.down (certify (t:=(.e 34435227650 [549300716460969989,549300716494516229,35962097668])) (by decide +kernel))⟩
def s3216 := child s2926 0 1
def s3217 := child s3216 4 0
def s3218 := child s3217 9 0
def s3219 := child s3218 8 0
set_option maxHeartbeats 1400000 in
def t3219 : PLift (Reject s3219) := ⟨certify (t:=(.b 6 (.b 5 (.b 4 (.b 4 (.e 34384904194 []) (.b 1 (.b 0 (.e 34384904194 []) (.e 34368126978 [621371372535156741]) (.e 34368126978 [639099899078119429]) (.e 34368126978 [620804025574887429])) (.e 34368126978 [621371371461677061]) (.e 34368126978 [495261640913694725]) (.e 34368126978 [639099896931160069])) (.e 34368126978 [621371372535156741]) (.e 34368126978 [621371371461677061])) (.e 34569453570 [568159535657259013]) (.e 34569453570 [496383412317851653]) (.e 34569461762 [568146407032754181])) (.e 34569445378 [640217130752942085]) (.e 34569445378 [712556199768633349]) (.e 34368126978 [748334398361440261])) (.e 34435227650 [549300715421036549,35962097672]) (.e 34468782082 [531286314764333061,35962097676]) (.e 34468782082 [531004839787618309,35962097676]))) (by decide +kernel)⟩
def s3244 := child s3218 8 1
set_option maxHeartbeats 1400000 in
def t3244 : PLift (Reject s3244) := ⟨certify (t:=(.b 7 (.b 0 (.b 0 (.b 5 (.b 4 (.b 4 (.e 34468794370 []) (.e 34334572546 [35962097668,9215882145207454205349894]) (.e 34368126978 [621371372535156741]) (.e 34368126978 [621371371461677061])) (.e 34569453570 [568159535657259013]) (.e 34569453570 [496383412317851653]) (.e 34569453570 [514397811901075461])) (.e 34435227650 [549300715421036549,35962097672]) (.e 34468782082 [531286314764333061,35962097676]) (.e 34468782082 [531004839787618309,35962097676])) (.e 34368126978 [477234185702592517]) (.e 34368126978 [495239650679828485]) (.e 34368126978 [477229718936338437])) (.e 34368126978 [495248584212336645]) (.e 34368126978 [513258515955826693]) (.e 34368126978 [513254049189572613])) (.e 34569445378 [640217130752942085]) (.e 34569445378 [712556199768633349]) (.e 34368126978 [748334398361440261]))) (by decide +kernel)⟩
def t3218 : PLift (Reject s3218) := ⟨divide 8 (by decide +kernel) t3219.down t3244.down (certify (t:=(.e 34368126978 [495248584212336645])) (by decide +kernel)) (certify (t:=(.e 34368126978 [477234185702592517])) (by decide +kernel))⟩
def s3271 := child s3217 9 1
def s3272 := child s3271 1 0
def s3273 := child s3272 9 0
def s3274 := child s3273 6 0
def s3275 := child s3274 5 0
def s3276 := child s3275 5 0
set_option maxHeartbeats 1400000 in
def t3276 : PLift (Reject s3276) := ⟨certify (t:=(.b 5 (.e 34770755586 [531286316911292437]) (.b 2 (.b 1 (.b 0 (.e 34468794370 []) (.e 34368126978 [621371372535156741]) (.e 34368126978 [639099899078119429]) (.e 34368126978 [620804025574887429])) (.e 34368126978 [621371371461677061]) (.e 34368126978 [495261640913694725]) (.e 34368126978 [639099896931160069])) (.e 34435227650 [567033641101025285,567033639977226245]) (.e 33999077378 [35979137076,531294975498784825]) (.e 34066194434 [35979137100,531294974425305189])) (.e 34368126978 [621371372535156741]) (.e 34368126978 [621371371461677061]))) (by decide +kernel)⟩
def s3293 := child s3275 5 1
set_option maxHeartbeats 1400000 in
def t3293 : PLift (Reject s3293) := ⟨certify (t:=(.b 0 (.b 0 (.b 5 (.e 34972090370 [513271916254588949]) (.b 2 (.b 1 (.e 34468782082 [513271916254588933,35962097676]) (.e 34368126978 [639390168018194437]) (.e 34368126978 [495261640913694725]) (.e 34368126978 [639104294977933317])) (.e 34435227650 [567033641101025285,567033639977226245]) (.e 34401689602 [35979137044,531299373545558033,513271916254588933]) (.e 34502410242 [531299372472078437,35979137168])) (.e 34368126978 [639390169091674117]) (.e 34368126978 [639390168018194437])) (.e 34435227650 [567033638954065925,35962097672]) (.e 34368126978 [639390172312113157]) (.e 34368126978 [639390171238633477])) (.e 18084033 []) (.e 34401665026 [35962097668,639372711190196233]) (.e 34468782082 [35962097676,567033636807106565]))) (by decide +kernel)⟩
def t3275 : PLift (Reject s3275) := ⟨divide 5 (by decide +kernel) t3276.down t3293.down (certify (t:=(.e 34468773890 [621358312680452105,35979137028,621358311573426181])) (by decide +kernel)) (certify (t:=(.e 34435227650 [567033638954065925,35962097672])) (by decide +kernel))⟩
def t3274 : PLift (Reject s3274) := ⟨divide 5 (by decide +kernel) t3275.down (certify (t:=(.e 34569453570 [568159535657259013])) (by decide +kernel)) (certify (t:=(.e 34569453570 [496383412317851653])) (by decide +kernel)) (certify (t:=(.e 34569453570 [514397811901075461])) (by decide +kernel))⟩
def t3273 : PLift (Reject s3273) := ⟨divide 6 (by decide +kernel) t3274.down (certify (t:=(.e 34569445378 [640217130752942085])) (by decide +kernel)) (certify (t:=(.e 34569445378 [712556199768633349])) (by decide +kernel)) (certify (t:=(.e 34368126978 [748334398361440261])) (by decide +kernel))⟩
def s3322 := child s3272 9 1
def s3323 := child s3322 8 0
def s3324 := child s3323 1 0
def s3325 := child s3324 6 0
def s3326 := child s3325 0 0
def s3327 := child s3326 0 0
def s3328 := child s3327 4 0
set_option maxHeartbeats 1400000 in
def t3328 : PLift (Reject s3328) := ⟨certify (t:=(.b 4 (.e 34468794370 []) (.b 1 (.e 35173392386 [8611050282486878741848082,621358311573426221,531286316911292421]) (.e 34368126978 [621371371461677061]) (.e 34368126978 [495261640913694725]) (.e 34368126978 [639099896931160069])) (.e 34368126978 [621371372535156741]) (.e 34368126978 [621371371461677061]))) (by decide +kernel)⟩
def s3337 := child s3327 4 1
set_option maxHeartbeats 1400000 in
def t3337 : PLift (Reject s3337) := ⟨certify (t:=(.b 1 (.b 0 (.b 4 (.e 34468794370 []) (.b 1 (.e 34468782082 [513271916254588933,35962097676]) (.e 34368126978 [639390168018194437]) (.e 34368126978 [674851618077413381]) (.e 34368126978 [639104294977933317])) (.e 34368126978 [639390169091674117]) (.e 34368126978 [639390168018194437])) (.e 18084033 []) (.e 34703630338 [639372711190196241,513271916254588933,639372710083170313]) (.e 34435227650 [639091235140001797,35962097672])) (.e 34468782082 [531004839787618309,35962097676]) (.e 34535890946 [566752161830391813,35962097684]) (.e 34502336514 [548737763320647685,35962097680]))) (by decide +kernel)⟩
def t3327 : PLift (Reject s3327) := ⟨divide 4 (by decide +kernel) t3328.down t3337.down (certify (t:=(.e 34468782082 [35962097676,531286314764333061])) (by decide +kernel)) (certify (t:=(.e 34468782082 [35962097676,531004839787618309])) (by decide +kernel))⟩
def s3356 := child s3326 0 1
def s3357 := child s3356 0 0
def s3358 := child s3357 0 0
def s3360 := child s3358 5 1
def s3361 := child s3360 0 0
set_option maxHeartbeats 1400000 in
def t3361 : PLift (Reject s3361) := ⟨certify (t:=(.b 1 (.b 4 (.e 34468786178 [639091234016202757]) (.b 0 (.e 34368126978 [8913724495285694167126022]) (.e 18084033 []) (.e 34703630338 [639372711190196241,639372710083170317]) (.e 34435203074 [566765221701869573,35962097752])) (.e 34468782082 [35962097676,531286314764333061]) (.e 34401665026 [35962097708,548746425145352297])) (.b 0 (.b 5 (.e 34368126978 [8913650690295000818913286]) (.b 0 (.e 34368126978 [8913724495285694167126022]) (.e 18084033 []) (.e 34837856258 [35962097708,37036097540,531286313690853393]) (.e 34401673218 [37036097544,566765221701869621])) (.e 35173384194 [621358312680452109,639091234016202781]) (.e 34804326402 [35962097736,548746425145352245])) (.e 34368126978 [8308744950521737775013894]) (.e 34401681410 [441777268948602885]) (.e 34368126978 [423740736341925893])) (.e 34401681410 [459791668531826693]) (.e 34569453570 [460073138157916165]))) (by decide +kernel)⟩
def t3360 : PLift (Reject s3360) := ⟨divide 0 (by decide +kernel) t3361.down (certify (t:=(.e 35575914498 [8611050247029822451208206,512708966301159445,35962097868,566752165050830889])) (by decide +kernel)) (certify (t:=(.e 34368126978 [548746287706390533])) (by decide +kernel)) (certify (t:=(.e 34334556162 [35962097700,531294838126915737])) (by decide +kernel))⟩
def t3358 : PLift (Reject s3358) := ⟨divide 5 (by decide +kernel) (certify (t:=(.e 34502344706 [603062436996714501])) (by decide +kernel)) t3360.down (certify (t:=(.e 34770763778 [603062436996714509,512708966301159433])) (by decide +kernel)) (certify (t:=(.e 34904965122 [531286316911292425,603062436996714513,566752166124310533,494694567791415301])) (by decide +kernel))⟩
def t3357 : PLift (Reject s3357) := ⟨divide 0 (by decide +kernel) t3358.down (certify (t:=(.e 34368126978 [477220991562272773])) (by decide +kernel)) (certify (t:=(.e 34368135170 [531281639592038405,35979137040])) (by decide +kernel)) (certify (t:=(.e 34368126978 [441192125823303685])) (by decide +kernel))⟩
def t3356 : PLift (Reject s3356) := ⟨divide 0 (by decide +kernel) t3357.down (certify (t:=(.e 34368126978 [459215389146075141])) (by decide +kernel)) (certify (t:=(.e 34368126978 [477220922842791941])) (by decide +kernel)) (certify (t:=(.e 34334588930 [531281640665518089,35979137052])) (by decide +kernel))⟩
def t3326 : PLift (Reject s3326) := ⟨divide 0 (by decide +kernel) t3327.down t3356.down (certify (t:=(.e 34368126978 [477225389609046021])) (by decide +kernel)) (certify (t:=(.e 34368126978 [441200990636331013])) (by decide +kernel))⟩
def t3325 : PLift (Reject s3325) := ⟨divide 0 (by decide +kernel) t3326.down (certify (t:=(.e 34368126978 [513258584675307525])) (by decide +kernel)) (certify (t:=(.e 34368126978 [8611050227876335212937222])) (by decide +kernel)) (certify (t:=(.e 34368126978 [477234048263630853])) (by decide +kernel))⟩
def t3324 : PLift (Reject s3324) := ⟨divide 6 (by decide +kernel) t3325.down (certify (t:=(.e 34569453570 [568159535657259013])) (by decide +kernel)) (certify (t:=(.e 34569453570 [496383412317851653])) (by decide +kernel)) (certify (t:=(.e 34569453570 [514397811901075461])) (by decide +kernel))⟩
def t3323 : PLift (Reject s3323) := ⟨divide 1 (by decide +kernel) t3324.down (certify (t:=(.e 34368126978 [495244186165563397])) (by decide +kernel)) (certify (t:=(.e 34368126978 [459219649753886725])) (by decide +kernel)) (certify (t:=(.e 34368126978 [513249719862280197])) (by decide +kernel))⟩
def t3322 : PLift (Reject s3322) := ⟨divide 8 (by decide +kernel) t3323.down (certify (t:=(.e 34569445378 [640217130752942085])) (by decide +kernel)) (certify (t:=(.e 34569445378 [712556199768633349])) (by decide +kernel)) (certify (t:=(.e 34368126978 [748334398361440261])) (by decide +kernel))⟩
def t3272 : PLift (Reject s3272) := ⟨divide 9 (by decide +kernel) t3273.down t3322.down (certify (t:=(.e 34368126978 [513258584675307525])) (by decide +kernel)) (certify (t:=(.e 34368126978 [495244186165563397])) (by decide +kernel))⟩
def s3414 := child s3271 1 2
set_option maxHeartbeats 1400000 in
def t3414 : PLift (Reject s3414) := ⟨certify (t:=(.b 0 (.b 9 (.e 34535899138 [35979137036,567033637830266889]) (.e 34368126978 [8308744950530531720552454]) (.e 34368126978 [513258584675307525]) (.e 34368126978 [495244186165563397])) (.e 34368126978 [405172193616842757]) (.e 0 []) (.e 34334588930 [531255247017480201,35979137044]))) (by decide +kernel)⟩
def t3271 : PLift (Reject s3271) := ⟨divide 1 (by decide +kernel) t3272.down (certify (t:=(.e 17568067 [])) (by decide +kernel)) t3414.down (certify (t:=(.e 34401681410 [35979137028,531286316877746185])) (by decide +kernel))⟩
def s3424 := child s3217 9 2
set_option maxHeartbeats 1400000 in
def t3424 : PLift (Reject s3424) := ⟨certify (t:=(.b 0 (.b 8 (.e 34435235842 [567033639977226245]) (.e 34368126978 [8308818755521227215724550]) (.e 34368126978 [495248584212336645]) (.e 34368126978 [477234185702592517])) (.e 34368126978 [441205388683104261]) (.e 0 []) (.e 34569510914 [549282845034942493,35979137028]))) (by decide +kernel)⟩
def t3217 : PLift (Reject s3217) := ⟨divide 9 (by decide +kernel) t3218.down t3271.down t3424.down (certify (t:=(.e 34401681410 [35979137028,549300716460969993])) (by decide +kernel))⟩
def s3434 := child s3216 4 1
def s3435 := child s3434 11 0
def s3436 := child s3435 10 0
set_option maxHeartbeats 1400000 in
def t3436 : PLift (Reject s3436) := ⟨certify (t:=(.b 8 (.b 7 (.b 6 (.b 6 (.e 34384904194 []) (.b 1 (.b 0 (.e 34384904194 []) (.e 34368126978 [621371372535156741]) (.e 34368126978 [639099899078119429]) (.e 34368126978 [620804025574887429])) (.e 34368126978 [621371371461677061]) (.e 34368126978 [495261640913694725]) (.e 34368126978 [639099896931160069])) (.e 34368126978 [621371372535156741]) (.e 34368126978 [621371371461677061])) (.e 34569453570 [568159535657259013]) (.e 34603008002 [514397810827595781]) (.e 34569453570 [514397811901075461])) (.e 34569445378 [640217130752942085]) (.e 34569445378 [712556199768633349]) (.e 34368126978 [748334398361440261])) (.e 34435227650 [549300715421036549,35962097672]) (.e 34468782082 [531286314764333061,35962097676]) (.e 34468782082 [531004839787618309,35962097676]))) (by decide +kernel)⟩
def s3461 := child s3435 10 1
set_option maxHeartbeats 1400000 in
def t3461 : PLift (Reject s3461) := ⟨certify (t:=(.b 9 (.b 0 (.b 0 (.b 7 (.b 6 (.b 6 (.e 34384904194 []) (.e 34334572546 [35962097668,9215882145207454205349894]) (.e 34368126978 [621371372535156741]) (.e 34368126978 [621371371461677061])) (.e 34569453570 [568159535657259013]) (.e 34603008002 [514397810827595781]) (.e 34569453570 [514397811901075461])) (.e 34435227650 [549300715421036549,35962097672]) (.e 34535882754 [549300714347556873,35962097684]) (.e 34468782082 [531004839787618309,35962097676])) (.e 34368126978 [477234185702592517]) (.e 34368126978 [459219649753886725]) (.e 34368126978 [477229718936338437])) (.e 34368126978 [495248584212336645]) (.e 34368126978 [513258515955826693]) (.e 34368126978 [513254049189572613])) (.e 34569445378 [640217130752942085]) (.e 34569445378 [712556199768633349]) (.e 34368126978 [748334398361440261]))) (by decide +kernel)⟩
def t3435 : PLift (Reject s3435) := ⟨divide 10 (by decide +kernel) t3436.down t3461.down (certify (t:=(.e 34368126978 [495248584212336645])) (by decide +kernel)) (certify (t:=(.e 34368126978 [477234185702592517])) (by decide +kernel))⟩
def s3488 := child s3434 11 1
def s3489 := child s3488 1 0
def s3490 := child s3489 11 0
def s3491 := child s3490 8 0
def s3492 := child s3491 7 0
def s3493 := child s3492 7 0
def s3494 := child s3493 0 0
set_option maxHeartbeats 1400000 in
def t3494 : PLift (Reject s3494) := ⟨certify (t:=(.b 6 (.e 34384904194 []) (.b 1 (.b 0 (.e 34384904194 []) (.e 34368126978 [621371372535156741]) (.e 34368126978 [639099899078119429]) (.e 34368126978 [620804025574887429])) (.e 34368126978 [621371371461677061]) (.e 34368126978 [495261640913694725]) (.e 34368126978 [639099896931160069])) (.e 34368126978 [621371372535156741]) (.e 34368126978 [621371371461677061]))) (by decide +kernel)⟩
def s3507 := child s3493 0 1
set_option maxHeartbeats 1400000 in
def t3507 : PLift (Reject s3507) := ⟨certify (t:=(.b 8 (.b 0 (.b 0 (.e 34384904194 []) (.e 34535907330 [531294974425305093,35979137060]) (.e 34368126978 [512717622708146181]) (.e 34837897218 [531299301588865029,35979137096])) (.e 34368126978 [513258587895746565]) (.e 34368126978 [567042296451305477]) (.e 34368126978 [512717623781625861])) (.e 34435227650 [567033641101025285,567033639977226245]) (.e 34368126978 [621371372535156741]) (.e 34368126978 [621371371461677061]))) (by decide +kernel)⟩
def t3493 : PLift (Reject s3493) := ⟨divide 0 (by decide +kernel) t3494.down t3507.down (certify (t:=(.e 34368126978 [513258587895746565])) (by decide +kernel)) (certify (t:=(.e 34468814850 [35979137052,531294974425305109])) (by decide +kernel))⟩
def s3522 := child s3492 7 1
def s3523 := child s3522 0 0
def s3524 := child s3523 0 0
set_option maxHeartbeats 1400000 in
def t3524 : PLift (Reject s3524) := ⟨certify (t:=(.b 7 (.b 0 (.e 34384904194 []) (.b 0 (.b 0 (.e 34384904194 []) (.e 34535907330 [531299372472078341,35979137060]) (.e 34368126978 [512722020754919429]) (.e 34837897218 [531299301588865029,35979137096])) (.e 34569445378 [531299373545558021,513271916254588937]) (.e 34368126978 [567046694498078725]) (.e 34368126978 [512722021828399109])) (.e 34569445378 [531299373545558021,513271916254588937]) (.e 34670125058 [531299372472078341,35979137076])) (.b 2 (.b 1 (.e 34468782082 [513271916254588933,35962097676]) (.e 34368126978 [639390168018194437]) (.e 34368126978 [495261640913694725]) (.e 34368126978 [639104294977933317])) (.e 34435227650 [567033641101025285,567033639977226245]) (.e 35374718978 [531299373545558085,494976042768130101]) (.e 35978674178 [531299372472078405,494976042768130105])) (.e 34368126978 [639390169091674117]) (.e 34368126978 [639390168018194437]))) (by decide +kernel)⟩
def t3523 : PLift (Reject s3523) := ⟨divide 0 (by decide +kernel) t3524.down (certify (t:=(.e 34435227650 [35962097672,567033638954065925])) (by decide +kernel)) (certify (t:=(.e 34368126978 [639390172312113157])) (by decide +kernel)) (certify (t:=(.e 34368126978 [639390171238633477])) (by decide +kernel))⟩
def t3522 : PLift (Reject s3522) := ⟨divide 0 (by decide +kernel) t3523.down (certify (t:=(.e 18084033 [])) (by decide +kernel)) (certify (t:=(.e 34401665026 [639372711190196233,35962097668])) (by decide +kernel)) (certify (t:=(.e 34468782082 [35962097676,567033636807106565])) (by decide +kernel))⟩
def t3492 : PLift (Reject s3492) := ⟨divide 7 (by decide +kernel) t3493.down t3522.down (certify (t:=(.e 34468773890 [621358312680452105,35979137028,621358311573426181])) (by decide +kernel)) (certify (t:=(.e 34435227650 [35962097672,567033638954065925])) (by decide +kernel))⟩
def t3491 : PLift (Reject s3491) := ⟨divide 7 (by decide +kernel) t3492.down (certify (t:=(.e 34569453570 [568159535657259013])) (by decide +kernel)) (certify (t:=(.e 34603008002 [514397810827595781])) (by decide +kernel)) (certify (t:=(.e 34569453570 [514397811901075461])) (by decide +kernel))⟩
def t3490 : PLift (Reject s3490) := ⟨divide 8 (by decide +kernel) t3491.down (certify (t:=(.e 34569445378 [640217130752942085])) (by decide +kernel)) (certify (t:=(.e 34569445378 [712556199768633349])) (by decide +kernel)) (certify (t:=(.e 34368126978 [748334398361440261])) (by decide +kernel))⟩
def s3563 := child s3489 11 1
def s3564 := child s3563 10 0
def s3565 := child s3564 1 0
def s3566 := child s3565 8 0
def s3567 := child s3566 0 0
def s3568 := child s3567 2 0
def s3569 := child s3568 0 0
def s3570 := child s3569 5 0
set_option maxHeartbeats 1400000 in
def t3570 : PLift (Reject s3570) := ⟨certify (t:=(.b 5 (.e 34384904194 []) (.b 1 (.e 35173392386 [8611050282486878741848082,531286316911292421,621358311573426221]) (.e 34368126978 [621371371461677061]) (.e 34368126978 [495261640913694725]) (.e 34368126978 [639099896931160069])) (.e 34368126978 [621371372535156741]) (.e 34368126978 [621371371461677061]))) (by decide +kernel)⟩
def s3579 := child s3569 5 1
set_option maxHeartbeats 1400000 in
def t3579 : PLift (Reject s3579) := ⟨certify (t:=(.b 1 (.b 0 (.b 5 (.e 34384904194 []) (.b 1 (.e 34468782082 [531286315837812741,35962097676]) (.e 34368126978 [639390168018194437]) (.e 34368126978 [674851618077413381]) (.e 34368126978 [639104294977933317])) (.e 34368126978 [639390169091674117]) (.e 34368126978 [639390168018194437])) (.e 18084033 []) (.e 34703630338 [639372711190196241,513271916254588933,639372710083170313]) (.e 34401673218 [35962097668,639091235140001797])) (.e 34468782082 [531004839787618309,35962097676]) (.e 34535890946 [566752161830391813,35962097684]) (.e 34502336514 [548737763320647685,35962097680]))) (by decide +kernel)⟩
def t3569 : PLift (Reject s3569) := ⟨divide 5 (by decide +kernel) t3570.down t3579.down (certify (t:=(.e 34468782082 [35962097676,531286314764333061])) (by decide +kernel)) (certify (t:=(.e 34468782082 [531004839787618309,35962097676])) (by decide +kernel))⟩
def s3598 := child s3568 0 1
def s3599 := child s3598 0 0
def s3600 := child s3599 0 0
def s3602 := child s3600 6 1
def s3603 := child s3602 0 0
set_option maxHeartbeats 1400000 in
def t3603 : PLift (Reject s3603) := ⟨certify (t:=(.b 2 (.b 5 (.e 34468786178 [639091234016202757]) (.b 0 (.e 34368126978 [8913724495285694167126022]) (.e 18084033 []) (.e 34703630338 [639372711190196241,639372710083170317]) (.e 34435203074 [566765221701869573,35962097752])) (.e 34468786178 [639091234016202757]) (.e 35173400578 [548746425145352201,621358311573426221])) (.b 0 (.b 6 (.e 34368126978 [8913650690295000818913286]) (.b 0 (.e 34368126978 [8913724495285694167126022]) (.e 18084033 []) (.e 35844423682 [35962097824,531286313690853421]) (.e 34435219458 [566765221701869573,35962097712])) (.e 35173384194 [621358312680452109,513271915181109261,639091234016202769]) (.e 45206396930 [550435270762041481,548746425145352805,35962098312])) (.e 34368126978 [8308744950521737775013894]) (.e 34401681410 [441777268948602885]) (.e 34368126978 [423740736341925893])) (.e 34401681410 [459791668531826693]) (.e 34569453570 [460073138157916165]))) (by decide +kernel)⟩
def t3602 : PLift (Reject s3602) := ⟨divide 0 (by decide +kernel) t3603.down (certify (t:=(.e 35575914498 [8611050247029822451208206,512708966301159445,35962097868,566752165050830889])) (by decide +kernel)) (certify (t:=(.e 34368126978 [548746287706390533])) (by decide +kernel)) (certify (t:=(.e 34334556162 [35962097700,531294838126915737])) (by decide +kernel))⟩
def t3600 : PLift (Reject s3600) := ⟨divide 6 (by decide +kernel) (certify (t:=(.e 34502344706 [603062436996714501])) (by decide +kernel)) t3602.down (certify (t:=(.e 34502344706 [603062436996714501])) (by decide +kernel)) (certify (t:=(.e 34904965122 [531286316911292425,603062436996714513,494694567791415301,566752166124310533])) (by decide +kernel))⟩
def t3599 : PLift (Reject s3599) := ⟨divide 0 (by decide +kernel) t3600.down (certify (t:=(.e 34368126978 [477220991562272773])) (by decide +kernel)) (certify (t:=(.e 34368135170 [531281639592038405,35979137040])) (by decide +kernel)) (certify (t:=(.e 34368126978 [441192125823303685])) (by decide +kernel))⟩
def t3598 : PLift (Reject s3598) := ⟨divide 0 (by decide +kernel) t3599.down (certify (t:=(.e 34368126978 [459215389146075141])) (by decide +kernel)) (certify (t:=(.e 34368126978 [477220922842791941])) (by decide +kernel)) (certify (t:=(.e 34334588930 [531281640665518089,35979137052])) (by decide +kernel))⟩
def t3568 : PLift (Reject s3568) := ⟨divide 0 (by decide +kernel) t3569.down t3598.down (certify (t:=(.e 34368126978 [459215389146075141])) (by decide +kernel)) (certify (t:=(.e 34368126978 [513258588969226245])) (by decide +kernel))⟩
def s3641 := child s3567 2 1
def s3642 := child s3641 2 0
def s3643 := child s3642 7 0
set_option maxHeartbeats 1400000 in
def t3643 : PLift (Reject s3643) := ⟨certify (t:=(.b 7 (.e 34384904194 []) (.b 1 (.e 35173392386 [8611050282486878741848082,531286316911292421,621358311573426221]) (.e 34368126978 [621371371461677061]) (.e 34368126978 [495261640913694725]) (.e 34368126978 [639099896931160069])) (.e 34368126978 [621371372535156741]) (.e 34368126978 [621371371461677061]))) (by decide +kernel)⟩
def s3652 := child s3642 7 1
set_option maxHeartbeats 1400000 in
def t3652 : PLift (Reject s3652) := ⟨certify (t:=(.b 1 (.b 0 (.b 7 (.e 34384904194 []) (.b 1 (.e 34468782082 [513271916254588933,35962097676]) (.e 34368126978 [639390168018194437]) (.e 34368126978 [674851618077413381]) (.e 34368126978 [639104294977933317])) (.e 34368126978 [639390169091674117]) (.e 34368126978 [639390168018194437])) (.e 18084033 []) (.e 34703630338 [639372711190196241,513271916254588933,639372710083170313]) (.e 34401673218 [35962097668,639091235140001797])) (.e 34468782082 [531004839787618309,35962097676]) (.e 34468782082 [35962097676,566752161830391813]) (.e 34468782082 [35962097676,548737763320647685]))) (by decide +kernel)⟩
def t3642 : PLift (Reject s3642) := ⟨divide 7 (by decide +kernel) t3643.down t3652.down (certify (t:=(.e 34468782082 [35962097676,531286314764333061])) (by decide +kernel)) (certify (t:=(.e 34468782082 [531004839787618309,35962097676])) (by decide +kernel))⟩
def s3671 := child s3641 2 1
def s3672 := child s3671 0 0
def s3673 := child s3672 0 0
def s3675 := child s3673 8 1
def s3676 := child s3675 0 0
set_option maxHeartbeats 1400000 in
def t3676 : PLift (Reject s3676) := ⟨certify (t:=(.b 4 (.b 7 (.e 34468786178 [639091234016202757]) (.b 0 (.e 34468782082 [35962097676,675120031035691013]) (.e 18084033 []) (.e 34468782082 [35962097676,675120031035691013]) (.e 34435203074 [566765221701869573,35962097752])) (.e 34468782082 [35962097676,675120031035691013]) (.e 34468782082 [35962097676,675120031035691013])) (.b 0 (.b 8 (.e 34368126978 [8913650690295000818913286]) (.b 0 (.e 34368126978 [8913724495285694167126022]) (.e 18084033 []) (.e 35844423682 [531286313690853421,35962097824]) (.e 34435219458 [566765221701869573,35962097712])) (.e 35173384194 [621358312680452109,639091234016202769,675120031035691021]) (.e 34602991618 [548746425145352197,35962097692,675120031035691017])) (.e 34368126978 [8308744950521737775013894]) (.e 34401681410 [441777268948602885]) (.e 34636562434 [460073136010956805])) (.e 34401681410 [459791668531826693]) (.e 34636562434 [496101935177404421]))) (by decide +kernel)⟩
def t3675 : PLift (Reject s3675) := ⟨divide 0 (by decide +kernel) t3676.down (certify (t:=(.e 35575914498 [8611050247029822451208206,512708966301159445,35962097868,566752165050830889])) (by decide +kernel)) (certify (t:=(.e 34368126978 [548746287706390533])) (by decide +kernel)) (certify (t:=(.e 34401673218 [531294838126915589,35962097676])) (by decide +kernel))⟩
def t3673 : PLift (Reject s3673) := ⟨divide 8 (by decide +kernel) (certify (t:=(.e 34502344706 [603062436996714501])) (by decide +kernel)) t3675.down (certify (t:=(.e 34502344706 [603062436996714501])) (by decide +kernel)) (certify (t:=(.e 34904965122 [531286316911292425,494694567791415301,603062436996714513,566752166124310533])) (by decide +kernel))⟩
def t3672 : PLift (Reject s3672) := ⟨divide 0 (by decide +kernel) t3673.down (certify (t:=(.e 34368126978 [459210991099301893])) (by decide +kernel)) (certify (t:=(.e 34368135170 [531281639592038405,35979137040])) (by decide +kernel)) (certify (t:=(.e 34368126978 [531264123739422725])) (by decide +kernel))⟩
def t3671 : PLift (Reject s3671) := ⟨divide 0 (by decide +kernel) t3672.down (certify (t:=(.e 34368126978 [459215389146075141])) (by decide +kernel)) (certify (t:=(.e 34368126978 [477220922842791941])) (by decide +kernel)) (certify (t:=(.e 33630011394 [35979137096,531281640665518189])) (by decide +kernel))⟩
def t3641 : PLift (Reject s3641) := ⟨divide 2 (by decide +kernel) t3642.down t3671.down (certify (t:=(.e 34368126978 [459215389146075141])) (by decide +kernel)) (certify (t:=(.e 34368126978 [459210991099301893])) (by decide +kernel))⟩
def t3567 : PLift (Reject s3567) := ⟨divide 2 (by decide +kernel) t3568.down t3641.down (certify (t:=(.e 34569445378 [748303521811406853])) (by decide +kernel)) (certify (t:=(.e 34401673218 [730007653692346373])) (by decide +kernel))⟩
def t3566 : PLift (Reject s3566) := ⟨divide 0 (by decide +kernel) t3567.down (certify (t:=(.e 34368126978 [513258584675307525])) (by decide +kernel)) (certify (t:=(.e 34368126978 [8611050227876335212937222])) (by decide +kernel)) (certify (t:=(.e 34368126978 [477234048263630853])) (by decide +kernel))⟩
def t3565 : PLift (Reject s3565) := ⟨divide 8 (by decide +kernel) t3566.down (certify (t:=(.e 34569453570 [568159535657259013])) (by decide +kernel)) (certify (t:=(.e 34603008002 [514397810827595781])) (by decide +kernel)) (certify (t:=(.e 34569453570 [514397811901075461])) (by decide +kernel))⟩
def t3564 : PLift (Reject s3564) := ⟨divide 1 (by decide +kernel) t3565.down (certify (t:=(.e 34368126978 [495244186165563397])) (by decide +kernel)) (certify (t:=(.e 34368126978 [459219649753886725])) (by decide +kernel)) (certify (t:=(.e 34368126978 [513249719862280197])) (by decide +kernel))⟩
def t3563 : PLift (Reject s3563) := ⟨divide 10 (by decide +kernel) t3564.down (certify (t:=(.e 34569445378 [640217130752942085])) (by decide +kernel)) (certify (t:=(.e 34569445378 [712556199768633349])) (by decide +kernel)) (certify (t:=(.e 34368126978 [748334398361440261])) (by decide +kernel))⟩
def t3489 : PLift (Reject s3489) := ⟨divide 11 (by decide +kernel) t3490.down t3563.down (certify (t:=(.e 34368126978 [513258584675307525])) (by decide +kernel)) (certify (t:=(.e 34368126978 [495244186165563397])) (by decide +kernel))⟩
def s3731 := child s3488 1 2
set_option maxHeartbeats 1400000 in
def t3731 : PLift (Reject s3731) := ⟨certify (t:=(.b 0 (.b 11 (.e 34535899138 [35979137036,567033637830266889]) (.e 34368126978 [8308744950530531720552454]) (.e 34368126978 [513258584675307525]) (.e 34368126978 [495244186165563397])) (.e 34368126978 [405172193616842757]) (.e 0 []) (.e 34334588930 [531255247017480201,35979137044]))) (by decide +kernel)⟩
def t3488 : PLift (Reject s3488) := ⟨divide 1 (by decide +kernel) t3489.down (certify (t:=(.e 17568067 [])) (by decide +kernel)) t3731.down (certify (t:=(.e 34401681410 [35979137028,531286316877746185])) (by decide +kernel))⟩
def s3741 := child s3434 11 2
set_option maxHeartbeats 1400000 in
def t3741 : PLift (Reject s3741) := ⟨certify (t:=(.b 0 (.b 10 (.e 34435235842 [567033639977226245]) (.e 34368126978 [8308818755521227215724550]) (.e 34368126978 [495248584212336645]) (.e 34368126978 [477234185702592517])) (.e 34368126978 [477225389609046021]) (.e 0 []) (.e 34569510914 [549282845034942493,35979137028]))) (by decide +kernel)⟩
def t3434 : PLift (Reject s3434) := ⟨divide 11 (by decide +kernel) t3435.down t3488.down t3741.down (certify (t:=(.e 34401681410 [35979137028,549300716460969993])) (by decide +kernel))⟩
def t3216 : PLift (Reject s3216) := ⟨divide 4 (by decide +kernel) t3217.down t3434.down (certify (t:=(.e 34569445378 [712274724791918597])) (by decide +kernel)) (certify (t:=(.e 34401673218 [711993255182602245])) (by decide +kernel))⟩
def t2926 : PLift (Reject s2926) := ⟨divide 0 (by decide +kernel) t2927.down t3216.down (certify (t:=(.e 34401681410 [477806068115050501])) (by decide +kernel)) (certify (t:=(.e 34569453570 [496101937324363781])) (by decide +kernel))⟩
def t2776 : PLift (Reject s2776) := ⟨divide 2 (by decide +kernel) t2777.down t2926.down (certify (t:=(.e 34401681410 [495820467698274309])) (by decide +kernel)) (certify (t:=(.e 34569453570 [532130736490811397])) (by decide +kernel))⟩
def t2434 : PLift (Reject s2434) := ⟨divide 3 (by decide +kernel) t2435.down t2776.down (certify (t:=(.e 34502336514 [712274726938877957])) (by decide +kernel)) (certify (t:=(.e 34401673218 [693978856672858117])) (by decide +kernel))⟩
def t2424 : PLift (Reject s2424) := ⟨divide 0 (by decide +kernel) t2425.down t2434.down (certify (t:=(.e 34401681410 [513834867281498117])) (by decide +kernel)) (certify (t:=(.e 34502344706 [532130738637770757])) (by decide +kernel))⟩
def t2423 : PLift (Reject s2423) := ⟨divide 1 (by decide +kernel) t2424.down (certify (t:=(.e 34502344706 [568159537804218373])) (by decide +kernel)) (certify (t:=(.e 34502344706 [514397814048034821])) (by decide +kernel)) (certify (t:=(.e 34535899138 [550426612141002757])) (by decide +kernel))⟩
def t2413 : PLift (Reject s2413) := ⟨divide 2 (by decide +kernel) t2414.down t2423.down (certify (t:=(.e 34401681410 [531849266864721925])) (by decide +kernel)) (certify (t:=(.e 34502344706 [568159537804218373])) (by decide +kernel))⟩
def t2371 : PLift (Reject s2371) := ⟨divide 0 (by decide +kernel) t2372.down t2413.down (certify (t:=(.e 34435227650 [712274729085837317])) (by decide +kernel)) (certify (t:=(.e 34401673218 [675964458163113989])) (by decide +kernel))⟩
def t2370 : PLift (Reject s2370) := ⟨divide 0 (by decide +kernel) t2371.down (certify (t:=(.e 34435227650 [676245932066349061])) (by decide +kernel)) (certify (t:=(.e 34435227650 [676259194926149637])) (by decide +kernel)) (certify (t:=(.e 34368126978 [712296802027966469])) (by decide +kernel))⟩
def t2336 : PLift (Reject s2336) := ⟨divide 0 (by decide +kernel) t2337.down t2370.down (certify (t:=(.e 34435227650 [676245932066349061])) (by decide +kernel)) (certify (t:=(.e 34401673218 [657950059653369861])) (by decide +kernel))⟩
def t2335 : PLift (Reject s2335) := ⟨divide 0 (by decide +kernel) t2336.down (certify (t:=(.e 34435227650 [640217135046860805])) (by decide +kernel)) (certify (t:=(.e 34435227650 [676527407043063813])) (by decide +kernel)) (certify (t:=(.e 34435227650 [676250398832603141])) (by decide +kernel))⟩
set_option maxHeartbeats 1400000 in
def t2329 : PLift (Reject s2329) := ⟨divide 1 (by decide +kernel) (certify (t:=(.b 1 (.e 34317803526 []) (.e 34334572546 [35962097668]) (.e 34334572546 [35962097668]) (.e 34334572546 [35962097668]))) (by decide +kernel)) t2335.down (certify (t:=(.e 34435227650 [640217135046860805])) (by decide +kernel)) (certify (t:=(.e 34401673218 [639935661143625733])) (by decide +kernel))⟩
def t2328 : PLift (Reject s2328) := ⟨divide 1 (by decide +kernel) t2329.down (certify (t:=(.e 34435235842 [568159539951177733])) (by decide +kernel)) (certify (t:=(.e 0 [])) (by decide +kernel)) (certify (t:=(.e 34435235842 [550426615361441797])) (by decide +kernel))⟩
def t2327 : PLift (Reject s2327) := ⟨divide 2 (by decide +kernel) t2328.down (certify (t:=(.e 34435227650 [604188338027372549])) (by decide +kernel)) (certify (t:=(.e 34435227650 [622484211513831429])) (by decide +kernel)) (certify (t:=(.e 0 [])) (by decide +kernel))⟩
def t2197 : PLift (Reject s2197) := ⟨divide 6 (by decide +kernel) t2198.down t2327.down (certify (t:=(.e 0 [])) (by decide +kernel)) (certify (t:=(.e 34435235842 [568159539951177733])) (by decide +kernel))⟩
set_option maxHeartbeats 1400000 in
def t2195 : PLift (Reject s2195) := ⟨divide 2 (by decide +kernel) (certify (t:=(.e 34334572546 [35962097668])) (by decide +kernel)) t2197.down (certify (t:=(.b 0 (.e 34401681410 [621921262617108485]) (.e 34368126978 [639944459350585349]) (.e 0 []) (.e 0 []))) (by decide +kernel)) (certify (t:=(.e 0 [])) (by decide +kernel))⟩
def s3793 := child s1593 1 3
def s3795 := child s3793 1 1
def s3796 := child s3795 2 0
def s3797 := child s3796 0 0
def s3799 := child s3797 0 1
def s3800 := child s3799 0 0
def s3802 := child s3800 0 1
def s3803 := child s3802 0 0
def s3805 := child s3803 0 1
def s3806 := child s3805 1 0
set_option maxHeartbeats 1400000 in
def t3806 : PLift (Reject s3806) := ⟨certify (t:=(.b 1 (.e 34401673218 [9513688633896391004262406]) (.b 0 (.b 0 (.e 34502311938 [10122576546791652381036550,9206363571785378512101394]) (.e 34368126978 [603352571684720645]) (.e 34368126978 [566756425558003717]) (.e 34368126978 [530164678601859077])) (.e 34368126978 [603352572758200325]) (.e 34368126978 [603356902068719621]) (.e 34368126978 [566756426631483397])) (.e 34368126978 [603352572758200325]) (.e 34368126978 [603352571684720645]))) (by decide +kernel)⟩
def s3819 := child s3805 1 1
set_option maxHeartbeats 1400000 in
def t3819 : PLift (Reject s3819) := ⟨certify (t:=(.b 1 (.b 2 (.e 34435219458 [9513317393171906541510662,567064430598557701,10122576510763057175728134]) (.e 34368126978 [10122576509918426087165958]) (.e 34368126978 [603352572758200325]) (.e 34368126978 [603352571684720645])) (.b 1 (.b 3 (.e 34468765698 [9513317393171906541510666,10122576510763057175728134]) (.e 34368126978 [10122576509918426087165958]) (.e 34368126978 [603352572758200325]) (.e 34368126978 [603352571684720645])) (.b 5 (.e 34468765698 [9513317393171906541510666,10122576546791854195216390]) (.e 34368126978 [10122576509918426087165958]) (.e 34368126978 [603352572758200325]) (.e 34368126978 [603352571684720645])) (.e 0 []) (.e 34401673218 [730007653692346373])) (.e 0 []) (.e 34401673218 [711993255182602245]))) (by decide +kernel)⟩
def t3805 : PLift (Reject s3805) := ⟨divide 1 (by decide +kernel) t3806.down t3819.down (certify (t:=(.e 0 [])) (by decide +kernel)) (certify (t:=(.e 34401673218 [693978856672858117])) (by decide +kernel))⟩
def t3803 : PLift (Reject s3803) := ⟨divide 0 (by decide +kernel) (certify (t:=(.e 34401673218 [10122576474734260156239878])) (by decide +kernel)) t3805.down (certify (t:=(.e 0 [])) (by decide +kernel)) (certify (t:=(.e 34401673218 [675964458163113989])) (by decide +kernel))⟩
def s3844 := child s3802 0 1
set_option maxHeartbeats 1400000 in
def t3844 : PLift (Reject s3844) := ⟨certify (t:=(.b 5 (.b 4 (.e 34351345666 []) (.b 1 (.e 34334568450 []) (.e 17568067 []) (.e 34284232706 []) (.e 34334572546 [35979137028])) (.e 34317787138 []) (.e 34368126978 [531009103582322693])) (.e 34435227650 [676245932066349061]) (.e 0 []) (.e 34468773890 [658513007476613125]))) (by decide +kernel)⟩
def t3802 : PLift (Reject s3802) := ⟨divide 0 (by decide +kernel) t3803.down t3844.down (certify (t:=(.e 34368126978 [657417966843473925])) (by decide +kernel)) (certify (t:=(.e 34368126978 [712296802027966469])) (by decide +kernel))⟩
def t3800 : PLift (Reject s3800) := ⟨divide 0 (by decide +kernel) (certify (t:=(.e 34368126978 [603343914137161733])) (by decide +kernel)) t3802.down (certify (t:=(.e 0 [])) (by decide +kernel)) (certify (t:=(.e 34401673218 [657950059653369861])) (by decide +kernel))⟩
def s3861 := child s3799 0 1
set_option maxHeartbeats 1400000 in
def t3861 : PLift (Reject s3861) := ⟨certify (t:=(.b 5 (.b 2 (.e 34368126978 [621375906964185093]) (.b 5 (.e 34351345666 []) (.b 1 (.e 34334568450 []) (.e 17568067 []) (.e 33931870210 [38143660036]) (.e 34334572546 [35979137028])) (.e 34317787138 []) (.e 34368126978 [531009103582322693])) (.e 0 []) (.e 34368126978 [621375906964185093])) (.e 34435227650 [640217135046860805]) (.e 0 []) (.e 34468773890 [622484210457124869]))) (by decide +kernel)⟩
def t3799 : PLift (Reject s3799) := ⟨divide 0 (by decide +kernel) t3800.down t3861.down (certify (t:=(.e 34368126978 [639394772240183301])) (by decide +kernel)) (certify (t:=(.e 34401673218 [712556205136031749])) (by decide +kernel))⟩
def t3797 : PLift (Reject s3797) := ⟨divide 0 (by decide +kernel) (certify (t:=(.e 34351357956 [])) (by decide +kernel)) t3799.down (certify (t:=(.e 0 [])) (by decide +kernel)) (certify (t:=(.e 34401673218 [639935661143625733])) (by decide +kernel))⟩
def s3882 := child s3796 0 1
set_option maxHeartbeats 1400000 in
def t3882 : PLift (Reject s3882) := ⟨certify (t:=(.b 5 (.b 2 (.e 34368126978 [603357110407667717]) (.b 5 (.e 34351345666 []) (.b 1 (.e 34334564354 [35979137028]) (.e 17568067 []) (.e 34334556162 [531286320131731461,35979137028]) (.e 34368118786 [531286320131731461])) (.e 34301001730 [37069656068]) (.e 34368126978 [531009103582322693])) (.e 0 []) (.e 34368126978 [603357110407667717])) (.e 34435227650 [604188338027372549]) (.e 0 []) (.e 34435235842 [568164006717431813]))) (by decide +kernel)⟩
def t3796 : PLift (Reject s3796) := ⟨divide 0 (by decide +kernel) t3797.down t3882.down (certify (t:=(.e 34368126978 [621371577636892677])) (by decide +kernel)) (certify (t:=(.e 0 [])) (by decide +kernel))⟩
def t3795 : PLift (Reject s3795) := ⟨divide 2 (by decide +kernel) t3796.down (certify (t:=(.e 34368126978 [603352574905159685])) (by decide +kernel)) (certify (t:=(.e 34368126978 [620799626454634501])) (by decide +kernel)) (certify (t:=(.e 0 [])) (by decide +kernel))⟩
def t3793 : PLift (Reject s3793) := ⟨divide 1 (by decide +kernel) (certify (t:=(.e 34351353858 [])) (by decide +kernel)) t3795.down (certify (t:=(.e 0 [])) (by decide +kernel)) (certify (t:=(.e 0 [])) (by decide +kernel))⟩
def t1593 : PLift (Reject s1593) := ⟨divide 1 (by decide +kernel) t1594.down t2195.down (certify (t:=(.e 34401665026 [35962097668,603343914170707977])) (by decide +kernel)) t3793.down⟩
def s3911 := initial (1,0,1,0,0,0)
set_option maxHeartbeats 1400000 in
def t3911 : PLift (Reject s3911) := ⟨certify (t:=(.b 0 (.e 34351357956 []) (.b 3 (.b 3 (.b 2 (.e 34384904194 []) (.e 34351345666 []) (.e 34351337474 []) (.e 0 [])) (.e 34435227650 [604188338027372549]) (.e 0 []) (.e 34435235842 [568164006717431813])) (.e 34401681410 [35979137028,603625388040396805]) (.e 34435252226 [35979137028,37069656068,549305045771489301]) (.e 34401673218 [549300718641475589,549300716460969989])) (.e 0 []) (.e 0 []))) (by decide +kernel)⟩
def s3928 := initial (2,0,1,0,0,0)
def t3928 : PLift (Reject s3928) := ⟨certify (t:=(.e 34401681410 [603625390187356165,603625389130649605])) (by decide +kernel)⟩
def s3929 := initial (1,0,2,0,0,0)
def t3929 : PLift (Reject s3929) := ⟨certify (t:=(.e 0 [])) (by decide +kernel)⟩
def s3933 := initial (1,0,0,1,0,0)
def t3933 : PLift (Reject s3933) := ⟨certify (t:=(.e 34401665026 [35962097668,585329515660963849])) (by decide +kernel)⟩
def s3934 := initial (2,0,0,1,0,0)
def s3936 := child s3934 3 1
def s3937 := child s3936 3 0
set_option maxHeartbeats 1400000 in
def t3937 : PLift (Reject s3937) := ⟨certify (t:=(.b 2 (.b 2 (.e 34368131076 []) (.e 34351349762 []) (.e 0 []) (.e 34351349762 [])) (.b 0 (.b 2 (.b 1 (.e 34384900098 []) (.b 3 (.e 34384908290 []) (.e 34368126978 [567033502538264581]) (.e 0 []) (.e 34368126978 [621367113017597957])) (.e 34401689602 [531004841867485189]) (.e 0 [])) (.e 34435252226 [567878064924143621]) (.e 0 []) (.e 34435252226 [549863665340919813])) (.e 34435244034 [604469812970541061]) (.e 34368126978 [621934733765537797]) (.e 0 [])) (.e 34368126978 [621930198279802885]) (.e 0 []))) (by decide +kernel)⟩
def t3936 : PLift (Reject s3936) := ⟨divide 3 (by decide +kernel) t3937.down (certify (t:=(.e 34401681410 [35979137028,585329514553937925])) (by decide +kernel)) (certify (t:=(.e 34401681410 [621921264764067845,621921262617108485])) (by decide +kernel)) (certify (t:=(.e 34368126978 [585338313867923461,585338311720964101])) (by decide +kernel))⟩
def t3934 : PLift (Reject s3934) := ⟨divide 3 (by decide +kernel) (certify (t:=(.e 34384900098 [])) (by decide +kernel)) t3936.down (certify (t:=(.e 0 [])) (by decide +kernel)) (certify (t:=(.e 0 [])) (by decide +kernel))⟩
def s3987 := initial (1,0,1,0,1,0)
def t3987 : PLift (Reject s3987) := ⟨certify (t:=(.e 34401673218 [603625389130649605,567315117151219717,567319446428192773])) (by decide +kernel)⟩
def s3988 := initial (2,0,1,0,1,0)
def t3988 : PLift (Reject s3988) := ⟨certify (t:=(.e 0 [])) (by decide +kernel)⟩

def keys : List Keys := [(0,0,0,0,0,0),(1,0,0,0,0,0),(2,0,0,0,0,0),(0,1,0,0,0,0),(0,2,0,0,0,0),(0,0,1,0,0,0),(0,0,2,0,0,0),(1,0,1,0,0,0),(2,0,1,0,0,0),(1,0,2,0,0,0),(2,0,2,0,0,0),(0,0,0,1,0,0),(0,0,0,2,0,0),(1,0,0,1,0,0),(2,0,0,1,0,0),(1,0,0,2,0,0),(2,0,0,2,0,0),(0,1,0,1,0,0),(0,2,0,1,0,0),(0,1,0,2,0,0),(0,2,0,2,0,0),(0,0,0,0,1,0),(0,0,0,0,2,0),(1,0,0,0,1,0),(2,0,0,0,1,0),(1,0,0,0,2,0),(2,0,0,0,2,0),(0,1,0,0,1,0),(0,2,0,0,1,0),(0,1,0,0,2,0),(0,2,0,0,2,0),(0,0,1,0,1,0),(0,0,2,0,1,0),(0,0,1,0,2,0),(0,0,2,0,2,0),(1,0,1,0,1,0),(2,0,1,0,1,0),(1,0,2,0,1,0),(2,0,2,0,1,0),(1,0,1,0,2,0),(2,0,1,0,2,0),(1,0,2,0,2,0),(2,0,2,0,2,0),(0,0,0,0,0,1),(0,0,0,0,0,2),(0,1,0,0,0,1),(0,2,0,0,0,1),(0,1,0,0,0,2),(0,2,0,0,0,2),(0,0,1,0,0,1),(0,0,2,0,0,1),(0,0,1,0,0,2),(0,0,2,0,0,2),(0,0,0,1,0,1),(0,0,0,2,0,1),(0,0,0,1,0,2),(0,0,0,2,0,2),(0,1,0,1,0,1),(0,2,0,1,0,1),(0,1,0,2,0,1),(0,2,0,2,0,1),(0,1,0,1,0,2),(0,2,0,1,0,2),(0,1,0,2,0,2),(0,2,0,2,0,2)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
theorem key_table : Includes keys := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
theorem key_proofs : ∀ x ∈ keys, SolvesKey x :=
  collect (by decide +kernel) t0.down (
  collect (by decide +kernel) t1593.down (
  collect (by decide +kernel) (viaSym 10 t1593.down (by decide +kernel)) (
  collect (by decide +kernel) (viaSym 5 t1593.down (by decide +kernel)) (
  collect (by decide +kernel) (viaSym 11 t1593.down (by decide +kernel)) (
  collect (by decide +kernel) (viaSym 4 t1593.down (by decide +kernel)) (
  collect (by decide +kernel) (viaSym 6 t1593.down (by decide +kernel)) (
  collect (by decide +kernel) t3911.down (
  collect (by decide +kernel) t3928.down (
  collect (by decide +kernel) t3929.down (
  collect (by decide +kernel) (viaSym 6 t3911.down (by decide +kernel)) (
  collect (by decide +kernel) (viaSym 3 t1593.down (by decide +kernel)) (
  collect (by decide +kernel) (viaSym 7 t1593.down (by decide +kernel)) (
  collect (by decide +kernel) t3933.down (
  collect (by decide +kernel) t3934.down (
  collect (by decide +kernel) (viaSym 3 t3934.down (by decide +kernel)) (
  collect (by decide +kernel) (viaSym 7 t3933.down (by decide +kernel)) (
  collect (by decide +kernel) (viaSym 5 t3911.down (by decide +kernel)) (
  collect (by decide +kernel) (viaSym 5 t3928.down (by decide +kernel)) (
  collect (by decide +kernel) (viaSym 5 t3929.down (by decide +kernel)) (
  collect (by decide +kernel) (viaSym 7 t3911.down (by decide +kernel)) (
  collect (by decide +kernel) (viaSym 2 t1593.down (by decide +kernel)) (
  collect (by decide +kernel) (viaSym 8 t1593.down (by decide +kernel)) (
  collect (by decide +kernel) (viaSym 2 t3911.down (by decide +kernel)) (
  collect (by decide +kernel) (viaSym 2 t3929.down (by decide +kernel)) (
  collect (by decide +kernel) (viaSym 2 t3928.down (by decide +kernel)) (
  collect (by decide +kernel) (viaSym 10 t3911.down (by decide +kernel)) (
  collect (by decide +kernel) (viaSym 2 t3933.down (by decide +kernel)) (
  collect (by decide +kernel) (viaSym 5 t3934.down (by decide +kernel)) (
  collect (by decide +kernel) (viaSym 2 t3934.down (by decide +kernel)) (
  collect (by decide +kernel) (viaSym 8 t3933.down (by decide +kernel)) (
  collect (by decide +kernel) (viaSym 4 t3911.down (by decide +kernel)) (
  collect (by decide +kernel) (viaSym 4 t3928.down (by decide +kernel)) (
  collect (by decide +kernel) (viaSym 4 t3929.down (by decide +kernel)) (
  collect (by decide +kernel) (viaSym 8 t3911.down (by decide +kernel)) (
  collect (by decide +kernel) t3987.down (
  collect (by decide +kernel) t3988.down (
  collect (by decide +kernel) (viaSym 4 t3988.down (by decide +kernel)) (
  collect (by decide +kernel) (viaSym 8 t3988.down (by decide +kernel)) (
  collect (by decide +kernel) (viaSym 2 t3988.down (by decide +kernel)) (
  collect (by decide +kernel) (viaSym 6 t3988.down (by decide +kernel)) (
  collect (by decide +kernel) (viaSym 10 t3988.down (by decide +kernel)) (
  collect (by decide +kernel) (viaSym 6 t3987.down (by decide +kernel)) (
  collect (by decide +kernel) (viaSym 1 t1593.down (by decide +kernel)) (
  collect (by decide +kernel) (viaSym 9 t1593.down (by decide +kernel)) (
  collect (by decide +kernel) (viaSym 1 t3911.down (by decide +kernel)) (
  collect (by decide +kernel) (viaSym 1 t3929.down (by decide +kernel)) (
  collect (by decide +kernel) (viaSym 1 t3928.down (by decide +kernel)) (
  collect (by decide +kernel) (viaSym 11 t3911.down (by decide +kernel)) (
  collect (by decide +kernel) (viaSym 1 t3933.down (by decide +kernel)) (
  collect (by decide +kernel) (viaSym 4 t3934.down (by decide +kernel)) (
  collect (by decide +kernel) (viaSym 1 t3934.down (by decide +kernel)) (
  collect (by decide +kernel) (viaSym 6 t3933.down (by decide +kernel)) (
  collect (by decide +kernel) (viaSym 3 t3911.down (by decide +kernel)) (
  collect (by decide +kernel) (viaSym 3 t3928.down (by decide +kernel)) (
  collect (by decide +kernel) (viaSym 3 t3929.down (by decide +kernel)) (
  collect (by decide +kernel) (viaSym 9 t3911.down (by decide +kernel)) (
  collect (by decide +kernel) (viaSym 1 t3987.down (by decide +kernel)) (
  collect (by decide +kernel) (viaSym 5 t3988.down (by decide +kernel)) (
  collect (by decide +kernel) (viaSym 3 t3988.down (by decide +kernel)) (
  collect (by decide +kernel) (viaSym 9 t3988.down (by decide +kernel)) (
  collect (by decide +kernel) (viaSym 1 t3988.down (by decide +kernel)) (
  collect (by decide +kernel) (viaSym 7 t3988.down (by decide +kernel)) (
  collect (by decide +kernel) (viaSym 11 t3988.down (by decide +kernel)) (
  collect (by decide +kernel) (viaSym 7 t3987.down (by decide +kernel)) (exhausted)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end Grid

theorem OMA.solution : type_of% @OMA.S_oeis_a357888.main :=
  fun _ hn => (Grid.conditional_win (Grid.table_low Grid.key_table Grid.key_proofs) hn).target
