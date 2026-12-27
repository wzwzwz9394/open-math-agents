import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1_H1_R1_H2_R1

-- Step Erdos409.erdos_409.variants.sigma_termination.R2.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos409.erdos_409.variants.sigma_termination.R2.H2.R1.H1.R1.H2.R1
-- Credit: @SeokhunEom
-- H1 := ∀ D E : ℕ, D ≤ 300 → ∃ L₀ : ℕ, ∀ L≥L₀, ∀ c p : ℕ → ℕ,       (∀ i<L, 1<c i ∧ c i≤D ∧ IsSquare (c i) ∧ (p i).Prime ∧ p i % 12 = 1 ∧ (c i).Coprime (p i)) →       (∀ i, i+1<L → c (i+1)*p (i+1)+1=σ 1 (c i)*(p i+1)) →       2^(E*L) ≤ c 0*p 0

/-!
We prove the stronger, uniform bound L < 11730.  Away from the ends the
cofactors belong to {25, 121, 289}.  Consecutive cofactors differ, and three
forbidden triples force the rank of an unordered adjacent pair to be
nondecreasing.  This yields a long alternating block.  On every other term
of such a block a multiple of the prime advances by one modulo a fixed m.
Two periods force the same prime twice, contrary to strict growth.
-/

namespace SigmaAmble
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma
variable {c p : ℕ → ℕ} {L i : ℕ}

/- The possible odd squares and the three interior states. -/

def Core (a s : ℕ) : Prop :=
  (a = 25 ∧ s = 31) ∨ (a = 121 ∧ s = 133) ∨ (a = 289 ∧ s = 307)

def OddSquare (a s : ℕ) : Prop :=
  Core a s ∨ (a % 12 = 9 ∧ s % 6 = 1) ∨ (a % 12 = 1 ∧ s % 6 = 3)

lemma square_sum {p : ℕ} (hp : p.Prime) : σ 1 (p*p) = p^2+p+1 := by
  rw [← sq, sigma_one_apply_prime_pow hp]
  norm_num [Finset.sum_range_succ]
  ring

lemma classify {a : ℕ} (l : 1 < a) (u : a ≤ 300) (h : IsSquare a) (o : a % 2 = 1) :
    OddSquare a (σ 1 a) := by
  obtain ⟨r,rfl⟩ := h
  have w : r ≤ 17 := by nlinarith
  have e : r % 2 = 1 := by
    by_contra! t
    rw [Nat.mul_mod, show r % 2 = 0 by omega] at o
    simp at o
  have z : 2 ≤ r := by nlinarith
  have t : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 9 ∨ r = 11 ∨ r = 13 ∨ r = 15 ∨ r = 17 := by omega
  rcases t with h|h|h|h|h|h|h|h <;> subst r
  all_goals try
    rw [square_sum (by decide)]
    norm_num [OddSquare, Core]
  · rw [show (9:ℕ)*9 = 3^4 by decide, sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
    norm_num [Finset.sum_range_succ, OddSquare, Core]
  rw [show (15:ℕ)*15 = 3*3*(5*5) by decide,
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3*3) (5*5)),
    square_sum (by decide : Nat.Prime 3), square_sum (by decide : Nat.Prime 5)]
  norm_num [OddSquare, Core]

lemma residue {b p q s : ℕ} (h : b*q+1 = s*(p+1)) (u : p%12 = 1) (v : q%12 = 1) :
    (b+1)%12 = (s*2)%12 := by
  have hp : p ≡ 1 [MOD 12] := u
  have hq : q ≡ 1 [MOD 12] := v
  have w := (hq.mul_left b).add_right 1
  rw [h, mul_one] at w
  exact w.symm.trans ((hp.add_right 1).mul_left s)

/- Discard the first two and the last cofactor. -/

structure Walk (L : ℕ) (c p : ℕ → ℕ) : Prop where
  shape : ∀ i<L, 1<c i ∧ c i≤300 ∧ IsSquare (c i)
  prime : ∀ i<L, (p i).Prime
  one : ∀ i<L, p i%12 = 1
  step : ∀ i, i+1<L → c (i+1)*p (i+1)+1 = σ 1 (c i)*(p i+1)

lemma Walk.res (h : Walk L c p) (e : i+1 < L) :
    (c (i+1)+1)%12 = (σ 1 (c i)*2)%12 :=
  residue (h.step i e) (h.one _ (by omega)) (h.one _ e)

lemma Walk.odd (h : Walk L c p) (e : i+1 < L) :
    OddSquare (c (i+1)) (σ 1 (c (i+1))) := by
  obtain ⟨a,b,d⟩ := h.shape _ e
  apply classify a b d
  have f := h.res e
  omega

lemma OddSquare.modulus {a s : ℕ} (h : OddSquare a s) :
    (a%12 = 1 ∨ a%12 = 9) ∧ (s%6 = 1 ∨ s%6 = 3) := by
  unfold OddSquare Core at h
  omega

lemma Walk.core (h : Walk L c p) (e : i+3 < L) :
    Core (c (i+2)) (σ 1 (c (i+2))) := by
  have u := (h.odd (i:=i) (by omega)).modulus.2
  have v := (h.odd (i:=i+2) e).modulus.1
  have u₁ := h.res (i:=i+1) (by omega)
  have v₁ := h.res (i:=i+2) e
  have f := h.odd (i:=i+1) (by omega)
  change (c (i+2)+1)%12 = (σ 1 (c (i+1))*2)%12 at u₁
  rcases f with a|a|a
  · exact a
  · change c (i+2)%12 = 9 ∧ _ at a
    omega
  change _ ∧ σ 1 (c (i+2))%6 = 3 at a
  omega

lemma indivisible {p : ℕ} (h : p.Prime) (e : p%12 = 1)
    {m : ℕ} (a : 1 < m) (b : m%12 ≠ 1) : ¬ m ∣ p := by
  intro d
  rcases (Nat.dvd_prime h).mp d with z|z <;> omega

/- The forbidden words are 289 121 25 modulo 5, and 121 25 289 and 121 289 25 modulo 7. -/

lemma separated {a s p q : ℕ} (k : Core a s) (hp : p.Prime) (p₁ : p%12 = 1)
    (e : a*q+1 = s*(p+1)) : False := by
  rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact indivisible hp p₁ (m:=5) (by decide) (by decide) (by omega)
  · exact indivisible hp p₁ (m:=11) (by decide) (by decide) (by omega)
  exact indivisible hp p₁ (m:=17) (by decide) (by decide) (by omega)

lemma no_five {p q r : ℕ} (hp : p.Prime) (u : p%12 = 1)
    (v : 121*q+1 = 307*(p+1)) (w : 25*r+1 = 133*(q+1)) : False := by
  apply indivisible hp u (m:=5) (by decide) (by decide)
  have e : 5*(46*q+5*r) = p+5*(184*p+210) := by
    linarith only [v,w]
  exact (Nat.dvd_add_iff_left (dvd_mul_right 5 (184*p+210))).mpr
    (e ▸ dvd_mul_right 5 (46*q+5*r))

lemma no_seven {a s p q r t : ℕ} (k : Core a s) (ht : t.Prime) (t₁ : t%12 = 1)
    (d : (25*q+1 = 133*(p+1) ∧ 289*r+1 = 31*(q+1) ∧ a*t+1 = 307*(r+1)) ∨
         (289*q+1 = 133*(p+1) ∧ 25*r+1 = 307*(q+1) ∧ a*t+1 = 31*(r+1))) : False := by
  have j : 7 ∣ a*t := by omega
  rcases (show Nat.Prime 7 by decide).dvd_mul.mp j with u|u
  · unfold Core at k
    omega
  exact indivisible ht t₁ (by decide) (by decide) u

def tier (a b : ℕ) : ℕ :=
  if a = 121 ∨ b = 121 then (if a = 289 ∨ b = 289 then 2 else 1) else 0

lemma tier_le (a b : ℕ) : tier a b ≤ 2 := by unfold tier; split_ifs <;> decide

set_option maxHeartbeats 1200000 in
lemma order {a b d z s t w l x y u v : ℕ}
    (A : Core a s) (B : Core b t) (C : Core d w) (Z : Core z l)
    (p : x.Prime) (q : y.Prime) (r : v.Prime) (p₁ : x%12 = 1) (q₁ : y%12 = 1)
    (r₁ : v%12 = 1) (e : b*y+1 = s*(x+1)) (f : d*u+1 = t*(y+1))
    (g : z*v+1 = w*(u+1)) : tier a b ≤ tier b d ∧ (tier a b = tier b d → a = d) := by
  have h : a ≠ b := fun j => separated A p p₁ (j.symm ▸ e)
  have i : b ≠ d := fun j => separated B q q₁ (j.symm ▸ f)
  rcases A with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases B with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases C with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> first | contradiction | decide | skip
  · exact (no_seven Z r r₁ (.inl ⟨e,f,g⟩)).elim
  · exact (no_seven Z r r₁ (.inr ⟨e,f,g⟩)).elim
  exact (no_five p p₁ e f).elim

/- Only two strict rises of the tier are possible, so one of three blocks alternates. -/

lemma flat (f : ℕ → ℕ) (k : ℕ) (b : ∀ i, f i ≤ 2)
    (m : ∀ i, i < 3*k → f i ≤ f (i+1)) :
    ∃ j, j+k ≤ 3*k ∧ ∀ i, j ≤ i → i < j+k → f i = f (i+1) := by
  have le : ∀ i n, i ≤ n → n ≤ 3*k → f i ≤ f n := by
    intro i n h
    induction n, h using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ n _ ih => exact fun e => (ih (by omega)).trans (m n (by omega))
  have pair : ∃ j, j+k ≤ 3*k ∧ f j = f (j+k) := by
    by_contra! h
    have a := h 0 (by omega)
    have d := h k (by omega)
    have e := h (k+k) (by omega)
    rw [zero_add] at a
    have v := le 0 k (by omega) (by omega)
    have w := le k (k+k) (by omega) (by omega)
    have x := le (k+k) (k+k+k) (by omega) (by omega)
    have u := b (k+k+k)
    omega
  obtain ⟨j,l,h⟩ := pair
  refine ⟨j,l,fun i a e => le_antisymm (m i (by omega)) ?_⟩
  exact (le _ _ e l).trans (h ▸ le j i a (by omega) : f (j+k) ≤ f i)

/- Number the pairs {25,289}, {25,121}, {121,289} by 0, 1, 2. -/
lemma Walk.run (h : Walk L c p) (k : ℕ) (l : 3*k+6 ≤ L) :
    ∃ j, j+k+1 < L ∧ Core (c j) (σ 1 (c j)) ∧ Core (c (j+1)) (σ 1 (c (j+1))) ∧
      c j ≠ c (j+1) ∧ ∀ t, t < k → c (j+t) = c (j+t+2) := by
  let f := fun i => tier (c (i+2)) (c (i+3))
  have o : ∀ i, i < 3*k →
      f i ≤ f (i+1) ∧ (f i = f (i+1) → c (i+2) = c (i+4)) := by
    intro i hi
    exact order (h.core (i:=i) (by omega)) (h.core (i:=i+1) (by omega))
      (h.core (i:=i+2) (by omega)) (h.core (i:=i+3) (by omega))
      (h.prime (i+2) (by omega)) (h.prime (i+3) (by omega)) (h.prime (i+5) (by omega))
      (h.one _ (by omega)) (h.one _ (by omega)) (h.one _ (by omega))
      (h.step (i+2) (by omega)) (h.step (i+3) (by omega)) (h.step (i+4) (by omega))
  obtain ⟨j,w,t⟩ := flat f k (fun _ => tier_le _ _) (fun i a => (o i a).1)
  have a := h.core (i:=j) (by omega)
  refine ⟨j+2,by omega,a,h.core (i:=j+1) (by omega),?_,?_⟩
  · intro eq
    have u := h.step (j+2) (by omega)
    rw [← eq] at u
    exact separated a (h.prime _ (by omega)) (h.one _ (by omega)) u
  intro i hi
  rw [show j+2+i = j+i+2 by omega]
  exact (o (j+i) (by omega)).2 (t _ (by omega) (by omega))

/- For each ordered pair choose a modulus in which two steps act as a translation. -/

/- Writing the two equations as b*y+1 = s*(x+1), a*z+1 = t*(y+1)
gives A*z = B*x + G with A = a*b, B = s*t and G = t*(s-1) + b*(t-1).
Choose m dividing B-A and w with w*G congruent to A modulo m. -/
lemma translate {A B G m w x z : ℕ} (h : A*z = B*x+G)
    (hg : 0 < G) (hs : A < B) (hc : m.Coprime A)
    (u : B ≡ A [MOD m]) (v : w*G ≡ A [MOD m]) :
    x < z ∧ w*z ≡ w*x+1 [MOD m] := by
  constructor
  · by_contra! e
    have := Nat.mul_le_mul hs.le e
    omega
  apply Nat.ModEq.cancel_left_of_coprime hc
  calc
    A * (w*z) = B * (w*x) + w*G := by
      rw [mul_left_comm A w z, h]
      ring
    _ ≡ A * (w*x) + A [MOD m] := (u.mul_right _).add v
    _ = A * (w*x+1) := by ring

lemma certificate {a b s t : ℕ} (ha : Core a s) (hb : Core b t) (e : a ≠ b) :
    ∃ m w : ℕ, 1 < m ∧ m ≤ 977 ∧ m.Coprime w ∧
      ∀ x y z : ℕ, b*y+1 = s*(x+1) → a*z+1 = t*(y+1) →
        x < z ∧ w*z ≡ w*x+1 [MOD m] := by
  rcases ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases hb with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> try contradiction
  · refine ⟨61, 39, by decide, by decide, by decide, ?_⟩
    intro x y z u v
    exact translate (A:=3025) (B:=4123) (G:=19962) (by linarith only [u,v])
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine ⟨191, 17, by decide, by decide, by decide, ?_⟩
    intro x y z u v
    exact translate (A:=7225) (B:=9517) (G:=97644) (by linarith only [u,v])
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine ⟨61, 44, by decide, by decide, by decide, ?_⟩
    intro x y z u v
    exact translate (A:=3025) (B:=4123) (G:=4842) (by linarith only [u,v])
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine ⟨977, 848, by decide, by decide, by decide, ?_⟩
    intro x y z u v
    exact translate (A:=34969) (B:=40831) (G:=128958) (by linarith only [u,v])
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine ⟨191, 140, by decide, by decide, by decide, ?_⟩
    intro x y z u v
    exact translate (A:=7225) (B:=9517) (G:=10236) (by linarith only [u,v])
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · refine ⟨977, 682, by decide, by decide, by decide, ?_⟩
    intro x y z u v
    exact translate (A:=34969) (B:=40831) (G:=56670) (by linarith only [u,v])
      (by decide) (by decide) (by decide) (by decide) (by decide)

/- Two full periods would give two distinct primes divisible by the same nontrivial modulus. -/

lemma cycle (P : ℕ → ℕ) {m w : ℕ} (h : 1 < m) (c : m.Coprime w)
    (p : ∀ i, i ≤ 2*m → (P i).Prime)
    (e : ∀ i, i < 2*m → P i < P (i+1) ∧ w*P (i+1) ≡ w*P i+1 [MOD m]) : False := by
  have shift : ∀ i, i ≤ 2*m → w*P i ≡ w*P 0+i [MOD m] := by
    intro i
    induction i with
    | zero => exact fun _ => Nat.ModEq.refl _
    | succ i ih =>
      intro u
      exact (e i u).2.trans ((ih (by omega)).add_right 1)
  have hit (i) (u : i ≤ 2*m) (v : w*P 0+i ≡ 0 [MOD m]) : m = P i := by
    have d : m ∣ P i := c.dvd_of_dvd_mul_left (Nat.modEq_zero_iff_dvd.mp ((shift i u).trans v))
    exact ((Nat.dvd_prime (p i u)).mp d).resolve_left (by omega)
  let j := m - (w*P 0)%m
  have z : j ≤ m := Nat.sub_le _ _
  have v : w*P 0+j ≡ 0 [MOD m] := by
    apply ((Nat.mod_modEq (w*P 0) m).symm.add_right j).trans
    rw [Nat.add_sub_of_le (Nat.mod_lt _ (show 0 < m by omega)).le]
    exact Nat.modEq_zero_iff_dvd.mpr dvd_rfl
  have v' : w*P 0+(j+m) ≡ 0 [MOD m] := by
    rw [← add_assoc]
    exact v.add (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
  have gt : ∀ n, j < n → n ≤ 2*m → P j < P n := by
    intro n l
    induction n, l using Nat.le_induction with
    | base => exact fun u => (e j u).1
    | succ n _ ih => exact fun u => lt_trans (ih (by omega)) (e n u).1
  exact (gt (j+m) (by omega) (by omega)).ne
    ((hit j (by omega) v).symm.trans (hit _ (by omega) v'))

/- A run of length 3908 gives at least two periods of the translation on even positions. -/

lemma bound (h : Walk L c p) : L < 11730 := by
  by_contra! l
  obtain ⟨j,d,a,b,ne,rep⟩ := h.run 3908 l
  obtain ⟨m,w,r,u,v,g⟩ := certificate a b ne
  have parity : ∀ t e, e ≤ 1 → t ≤ 2*m → c (j+2*t+e) = c (j+e) := by
    intro t e z
    induction t with
    | zero => simp
    | succ t ih =>
      intro t₁
      rw [show j+2*(t+1)+e = j+(2*t+e)+2 by omega, ← rep _ (by omega), ← add_assoc]
      exact ih (by omega)
  apply cycle (fun t => p (j+2*t)) r v
  · exact fun i hi => h.prime _ (by omega)
  intro i hi
  have e := h.step (j+2*i) (by omega)
  have f := h.step (j+2*i+1) (by omega)
  have x : c (j+2*i) = c j := parity i 0 (by omega) (by omega)
  have y := parity i 1 (by omega) (by omega)
  have z : c (j+2*(i+1)) = c j := parity (i+1) 0 (by omega) (by omega)
  rw [x,y] at e
  rw [show j+2*i+1+1 = j+2*(i+1) by omega, y, z] at f
  exact g _ _ _ e f

end SigmaAmble

theorem OMA.solution : OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro D E d
  refine ⟨11730, ?_⟩
  intro L l c p valid step
  have walk : SigmaAmble.Walk L c p := by
    refine ⟨?_, fun i h => (valid i h).2.2.2.1, fun i h => (valid i h).2.2.2.2.1, step⟩
    intro i h
    obtain ⟨a,b,s,_⟩ := valid i h
    exact ⟨a,b.trans d,s⟩
  exact ((SigmaAmble.bound walk).not_ge l).elim
