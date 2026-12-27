import OMAReductions.R_OeisA259667_conjecture_2_R1_H2_R2

-- Reduction OeisA259667.conjecture_2.R1.H2.R2.H1.R2 of step OeisA259667.conjecture_2.R1.H2.R2.H1
-- Credit: @dchaplinsky

namespace OMA.R_OeisA259667_conjecture_2_R1_H2_R2_H1_R2

/- The first and last 3^16 residues of each period are excluded except
for offsets 1 and 4. At these offsets a second, scale-independent
block of 46 digits excludes all coefficients below 3^17 after removing
powers of three. H1 is the interior. H2 concerns the surviving edge
coefficients and asks only for a digit beyond both tested blocks.

The ternary tree follows the approach of Robert I. Saye,
On Two Conjectures Concerning the Ternary Digits of Powers of Two,
https://arxiv.org/abs/2202.13256, and @marcusbuffett's kernel scan
in the parent reduction. Here the four fixed tests cover intervals
at arbitrarily large exponents. -/
def H1 : Prop :=
  ∀ j : ℕ, 3^45 < j → j%3 = 1 →
    3^16 ≤ j % 3^45 → j % 3^45 + 3^16 < 3^45 →
    2 ∉ Nat.digits 3 (4^(j % 3^45) % 3^46) →
    2 ∈ Nat.digits 3 (4^j / 3^46)

def H2 : Prop :=
  ∀ d q r : ℕ, 45 ≤ d → 3^17 ≤ q → q%3 = 1 → (r = 1 ∨ r = 4) →
    2 ∉ Nat.digits 3 (4^r*3034655984780342366686*q % 3^46) →
    2 ∈ Nat.digits 3 (4^(3^d*q+r) / 3^(d+47))


theorem nextDigit43 (x : ℕ) :
    2 ∉ Nat.digits 3 x ↔ 2 ≠ x % 3 ∧ 2 ∉ Nat.digits 3 (x / 3) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 3) hx, List.mem_cons, not_or]

theorem split43 (x a : ℕ) :
    2 ∉ Nat.digits 3 x ↔
      2 ∉ Nat.digits 3 (x % 3^a) ∧ 2 ∉ Nat.digits 3 (x / 3^a) := by
  induction a generalizing x with
  | zero => simp [Nat.mod_one]
  | succ a ih =>
    rw [pow_succ', nextDigit43 x, nextDigit43 (x % _), Nat.mod_mul_right_mod,
      Nat.mod_mul_right_div_self, ← Nat.div_div_eq_div_mul, ih (x / 3), and_assoc]

theorem crop {x : ℕ} (h : 2 ∉ Nat.digits 3 x) (a b : ℕ) :
    2 ∉ Nat.digits 3 (x / 3^a % 3^b) :=
  ((split43 _ b).mp ((split43 x a).mp h).2).1

lemma merge {x : ℕ} (a : ℕ) (hl : 2 ∉ Nat.digits 3 (x % 3^a))
    (hh : 2 ∉ Nat.digits 3 (x / 3^a)) : 2 ∉ Nat.digits 3 x :=
  (split43 x a).mpr ⟨hl, hh⟩

theorem unit43 {j : ℕ} (hj : ¬ 3 ∣ j) (h : 2 ∉ Nat.digits 3 (4^j % 3^46)) :
    j % 3 = 1 := by
  by_contra hn
  have he : j = 3*(j/3) + 2 := by omega
  have h9 := ((split43 _ 2).mp h).1
  rw [Nat.mod_mod_of_dvd _ (by decide : 3^2 ∣ 3^46), he, pow_add, pow_mul,
    Nat.mul_mod, Nat.pow_mod (4^3)] at h9
  rw [show (4^3 : ℕ) % 3^2 = 1 by decide, one_pow] at h9
  exact h9 (by decide)

theorem linearUnit43 {q C : ℕ} (hq : ¬ 3 ∣ q) (hc : C % 3 = 1)
    (h : 2 ∉ Nat.digits 3 (C*q % 3^46)) : q % 3 = 1 := by
  have h3 := ((nextDigit43 _).mp h).1
  rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 3^46), Nat.mul_mod, hc, one_mul,
    Nat.mod_mod] at h3
  omega


/-- Cubing the normalized expression raises the power of 3 by one.
Both correction terms vanish modulo 3^46 from step 45 onward. -/
theorem stable (d : ℕ) (hd : 45 ≤ d) :
    ∃ u : ℕ, 4^(3^d) = 1 + 3^(d+1)*u ∧ u % 3^46 = 3034655984780342366686 := by
  let step (k u : ℕ) := u + 3^(k+1)*u^2 + 3^(2*k+1)*u^3
  let f : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 1 (fun k u => step k u % 3^46)
  have hf (k : ℕ) : ∃ u : ℕ, 4^(3^k) = 1 + 3^(k+1)*u ∧ u ≡ f k [MOD 3^46] := by
    induction k with
    | zero => exact ⟨1, by decide, Nat.ModEq.refl 1⟩
    | succ k ih =>
      obtain ⟨u, hu, hm⟩ := ih
      refine ⟨step k u, ?_, ?_⟩
      · rw [pow_succ (3 : ℕ) k, pow_mul (4 : ℕ), hu]
        simp only [step, pow_succ]
        ring
      · have hs : step k u ≡ step k (f k) [MOD 3^46] :=
          (hm.add ((hm.pow 2).mul_left (3^(k+1)))).add ((hm.pow 3).mul_left (3^(2*k+1)))
        exact hs.trans (Nat.mod_modEq _ _).symm
  have fixed (k : ℕ) (hk : 45 ≤ k) : f k ≡ 3034655984780342366686 [MOD 3^46] := by
    induction k, hk using Nat.le_induction with
    | base =>
      dsimp only [f, step]
      decide +kernel
    | succ k hk ih =>
      have h₂ : 3^46 ∣ 3^(k+1) * (f k)^2 :=
        dvd_mul_of_dvd_left (pow_dvd_pow 3 (by omega)) _
      have h₃ : 3^46 ∣ 3^(2*k+1) * (f k)^3 :=
        dvd_mul_of_dvd_left (pow_dvd_pow 3 (by omega)) _
      exact (Nat.mod_modEq (step k (f k)) (3^46)).trans
        ((Nat.add_modEq_left_iff.mpr h₃).trans ((Nat.add_modEq_left_iff.mpr h₂).trans ih))
  obtain ⟨u, hu, hm⟩ := hf d
  have h : u % 3^46 = 3034655984780342366686 % 3^46 := hm.trans (fixed d hd)
  exact ⟨u, hu, h.trans (Nat.mod_eq_of_lt (by decide))⟩

private theorem linear_power {N M u : ℕ} (hm : M ∣ N) (q : ℕ) :
    ∃ t : ℕ, (1 + N * u)^q = 1 + N * (q * u + M * t) := by
  obtain ⟨k, rfl⟩ := hm
  induction q with
  | zero => exact ⟨0, by simp⟩
  | succ q ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t + k * (q * u + M * t) * u, ?_⟩
    rw [pow_succ, ht]
    ring

theorem expansion43 {d q r u : ℕ} (hd : 45 ≤ d) (hr : 4^r < 3^(d+1))
    (hu : 4^(3^d) = 1 + 3^(d+1) * u) :
    4^(3^d*q+r) / 3^(d+1) % 3^46 = (4^r*q*u) % 3^46 := by
  have hm : 3^46 ∣ (3 : ℕ)^(d+1) := pow_dvd_pow 3 (by omega)
  obtain ⟨t, ht⟩ := linear_power (u := u) hm q
  have hp : 0 < (3 : ℕ)^(d+1) := by positivity
  have he : 4^(3^d*q+r) = 4^r + 3^(d+1) * (4^r*q*u + 3^46 * (4^r*t)) := by
    rw [pow_add, pow_mul, hu, ht]
    ring
  rw [he, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hr, zero_add,
    Nat.add_mul_mod_self_left]


/-- Each increment of k adds twice 3^(l+k) to the exponent.
All intermediate values may therefore be computed modulo 3^46. -/
theorem initial43 : 4^(3^45-3^16+1) % (3^46 : ℕ) = 3762434066611922560399 := by
  let x : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 4 (fun _ u => u^3 % 3^46)
  let y (l : ℕ) : ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ) 4 (fun k v => v*(x (l+k))^2 % 3^46)
  have hx (k : ℕ) : 4^(3^k) ≡ x k [MOD 3^46] := by
    induction k with
    | zero => exact Nat.ModEq.refl 4
    | succ k ih =>
      rw [pow_succ (3 : ℕ) k, pow_mul (4 : ℕ)]
      exact (ih.pow 3).trans (Nat.mod_modEq _ _).symm
  have hy (l k : ℕ) : 4^(3^(l+k)-3^l+1) ≡ y l k [MOD 3^46] := by
    induction k with
    | zero =>
      rw [show (3:ℕ)^(l+0)-3^l+1 = 1 by simp, pow_one (4 : ℕ)]
      exact Nat.ModEq.refl 4
    | succ k ih =>
      have he : 3^(l+k.succ)-3^l+1 = (3^(l+k)-3^l+1) + 3^(l+k)*2 := by
        have h : (3:ℕ)^l ≤ 3^(l+k) := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.add_succ l k, pow_succ (3 : ℕ) (l+k)]
        omega
      rw [he, pow_add, pow_mul (4 : ℕ)]
      exact (ih.mul ((hx (l+k)).pow 2)).trans (Nat.mod_modEq _ _).symm
  have hr : y 16 29 % 3^46 = 3762434066611922560399 := by
    dsimp only [y, x]
    decide +kernel
  have aux (l k m t : ℕ) (e : m = l+k) (h : y l k % 3^46 = t) :
      4^(3^m-3^l+1) % (3^46 : ℕ) = t := by
    subst m
    have hc : 4^(3^(l+k)-3^l+1) % (3^46 : ℕ) = y l k % 3^46 := hy l k
    exact hc.trans h
  exact aux 16 29 45 3762434066611922560399 rfl hr
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/reductions/OeisA259667.conjecture_2.R1.lean#L124-L134 (via LTS Wiki)
private lemma rangePow (d t : ℕ) : 4^t ≡ 1 [MOD 3^(d+1)] ↔ 3^d ∣ t := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  rcases t.eq_zero_or_pos with rfl | ht
  · simp [Nat.ModEq]
  have big : 1 < 4^t := one_lt_pow₀ (by decide) ht.ne'
  have h := padicValNat.pow_sub_pow (p:=3) (x:=4) (y:=1) (by decide) (by decide)
    (by decide) (by decide) ht.ne'
  simp at h
  rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' big.le, padicValNat_dvd_iff_le (by omega),
    padicValNat_dvd_iff_le ht.ne']
  omega
-- Adapted from @marcusbuffett’s ternary scan for the initial range.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/reductions/OeisA259667.conjecture_2.R1.lean#L227-L293 (via LTS Wiki)
/- A common tree checks both the powers near the two ends of a period
and the two possible linear expressions for the next block. The test
keeps only numbers congruent to 1 modulo 3. -/
theorem tree_sound43 (f u : ℕ → ℕ) (step : ℕ → ℕ → ℕ → ℕ)
    (advance : ℕ → ℕ) (allow : ℕ → Bool) (start inc D : ℕ)
    (initial : f 1 = start) (uin : u 1 = inc)
    (move : ∀ a x i, step (f x) (u a) i = f (x + 3^a*i))
    (up : ∀ a, advance (u a) = u (a+1))
    (cong : ∀ a x t, a ≤ 46 → f (x + 3^a*t) ≡ f x [MOD 3^a])
    (size : D+1 ≤ 46)
    (verified :
    let hasTwo : ℕ → ℕ → Bool := Nat.rec (fun _ => false)
      (fun _ next x => decide (x%3=2) || next (x/3))
    let scan : ℕ → ℕ → ℕ → ℕ → ℕ → Bool := Nat.rec
      (fun q idx v _ => allow idx || hasTwo 46 (v/q))
      (fun _ next q idx v u => [0,1,2].all (fun i =>
        let y := step v u i
        decide ((y/q)%3=2) || next (3*q) (idx+q*i) y (advance u)))
    scan D 3 1 start inc = true) (j : ℕ) (hj : j < 3^(D+1)) (h1 : j%3 = 1)
    (hc : 2 ∉ Nat.digits 3 (f j)) : allow j = true := by
  let hasTwo : ℕ → ℕ → Bool := Nat.rec (fun _ => false)
    (fun _ next x => decide (x%3=2) || next (x/3))
  let scan : ℕ → ℕ → ℕ → ℕ → ℕ → Bool := Nat.rec
    (fun q idx v _ => allow idx || hasTwo 46 (v/q))
    (fun _ next q idx v u => [0,1,2].all (fun i =>
      let y := step v u i
      decide ((y/q)%3=2) || next (3*q) (idx+q*i) y (advance u)))
  have safe (s x : ℕ) (h : 2 ∉ Nat.digits 3 x) : hasTwo s x = false := by
    induction s generalizing x with
    | zero => rfl
    | succ s ih =>
      change (decide (x%3=2) || hasTwo s (x/3)) = false
      obtain ⟨hl, hh⟩ := (nextDigit43 x).mp h
      simp only [decide_eq_false hl.symm, ih _ hh, Bool.false_or]
  have sound (dep lev x t : ℕ) (bound : lev+dep ≤ 46)
      (ht : t < 3^dep) (good : 2 ∉ Nat.digits 3 (f (x+3^lev*t)))
      (ok : scan dep (3^lev) x (f x) (u lev) = true) :
      allow (x+3^lev*t) = true := by
    induction dep generalizing lev x t with
    | zero =>
      have t0 : t = 0 := by simpa using ht
      subst t
      simp only [Nat.mul_zero, Nat.add_zero] at good ⊢
      change (allow x || hasTwo 46 (f x/3^lev)) = true at ok
      simpa only [safe _ _ ((split43 _ lev).mp good).2, Bool.or_false] using ok
    | succ dep ih =>
      let i := t%3
      let y := x + 3^lev*i
      have idxEq : x+3^lev*t = y+3^(lev+1)*(t/3) := by
        dsimp [y,i]
        rw [pow_succ]
        linear_combination 3^lev * (Nat.mod_add_div t 3).symm
      change ([0,1,2].all (fun i =>
        let v := step (f x) (u lev) i
        decide ((v/3^lev)%3=2) ||
          scan dep (3*3^lev) (x+3^lev*i) v (advance (u lev)))) = true at ok
      have hnext := List.all_eq_true.mp ok i
        (by dsimp [i]; simp; omega)
      dsimp only at hnext
      rw [move,up,← pow_succ'] at hnext
      rw [idxEq] at good ⊢
      have eq := cong (lev+1) y (t/3) (by omega)
      have hdigit := congrArg (· / 3^lev) (show
        f (y+3^(lev+1)*(t/3)) % 3^(lev+1) = f y % 3^(lev+1) from eq)
      rw [pow_succ, Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self] at hdigit
      have no : (f y/3^lev)%3 ≠ 2 := by
        rw [← hdigit]
        exact ((nextDigit43 _).mp ((split43 _ lev).mp good).2).1.symm
      have clean : scan dep (3^(lev+1)) y (f y) (u (lev+1)) = true := by
        exact (Bool.or_eq_true_iff.mp hnext).resolve_left (by simpa using no)
      have ht1 : t/3 < 3^dep := by rw [pow_succ] at ht; omega
      exact ih (lev+1) y (t/3) (by omega) ht1 good clean
  have eq : 1 + 3^1*(j/3) = j := by rw [pow_one]; omega
  have hdiv : j/3 < 3^D := by rw [pow_succ] at hj; omega
  have ht := sound D 1 1 (j/3) (by omega) hdiv (by rw [eq]; exact hc)
    (by rw [initial,uin]; exact verified)
  rwa [eq] at ht

theorem test_power43 (s start : ℕ) (allow : ℕ → Bool)
    (initial : 4^(s+1) % (3^46 : ℕ) = start)
    (verified :
    let step := fun (v u i : ℕ) => (v*u^i)%3^46
    let advance := fun (u : ℕ) => u^3%3^46
    let inc : ℕ := 64
    let D : ℕ := 15
    let hasTwo : ℕ → ℕ → Bool := Nat.rec (fun _ => false)
      (fun _ next x => decide (x%3=2) || next (x/3))
    let scan : ℕ → ℕ → ℕ → ℕ → ℕ → Bool := Nat.rec
      (fun q idx v _ => allow idx || hasTwo 46 (v/q))
      (fun _ next q idx v u => [0,1,2].all (fun i =>
        let y := step v u i
        decide ((y/q)%3=2) || next (3*q) (idx+q*i) y (advance u)))
    scan D 3 1 start inc = true) (j : ℕ) (hj : j < 3^16) (h1 : j%3 = 1)
    (hc : 2 ∉ Nat.digits 3 (4^(s+j) % 3^46)) : allow j = true := by
  refine tree_sound43 (fun x => 4^(s+x)%3^46) (fun a => 4^(3^a)%3^46)
    (fun v u i => (v*u^i)%3^46) (fun u => u^3%3^46)
    allow start 64 15 initial (by decide) ?_ ?_ ?_ (by decide) verified j hj h1 hc
  · intro a x i
    dsimp
    rw [← add_assoc, pow_add 4 (s+x), pow_mul]
    exact (Nat.mod_modEq _ _).mul ((Nat.mod_modEq _ _).pow i)
  · intro a
    dsimp
    rw [pow_succ (3:ℕ) a,pow_mul]
    exact (Nat.mod_modEq _ _).pow 3
  · intro a x t h
    dsimp
    have hu := ((rangePow a (3^a)).mpr dvd_rfl).pow t
    have per : 4^(s+(x+3^a*t)) ≡ 4^(s+x) [MOD 3^a] := by
      rw [← add_assoc, pow_add 4 (s+x), pow_mul]
      simpa only [one_pow, mul_one] using (hu.mul_left (4^(s+x))).of_dvd
        (pow_dvd_pow 3 (Nat.le_succ a))
    have hd := pow_dvd_pow (3:ℕ) h
    exact ((Nat.mod_modEq _ _).of_dvd hd).trans
      (per.trans ((Nat.mod_modEq _ _).of_dvd hd).symm)

theorem test_linear43 (C start inc : ℕ)
    (initial : C % 3^46 = start) (uin : C*3 % 3^46 = inc)
    (hc : C%3 = 1)
    (verified :
    let allow := fun (_ : ℕ) => false
    let step := fun (v u i : ℕ) => (v+u*i)%3^46
    let advance := fun (u : ℕ) => u*3%3^46
    let D : ℕ := 16
    let hasTwo : ℕ → ℕ → Bool := Nat.rec (fun _ => false)
      (fun _ next x => decide (x%3=2) || next (x/3))
    let scan : ℕ → ℕ → ℕ → ℕ → ℕ → Bool := Nat.rec
      (fun q idx v _ => allow idx || hasTwo 46 (v/q))
      (fun _ next q idx v u => [0,1,2].all (fun i =>
        let y := step v u i
        decide ((y/q)%3=2) || next (3*q) (idx+q*i) y (advance u)))
    scan D 3 1 start inc = true) (q : ℕ) (hq : ¬ 3 ∣ q)
    (hg : 2 ∉ Nat.digits 3 (C*q % 3^46)) : 3^17 ≤ q := by
  by_contra! h
  have hn := linearUnit43 hq hc hg
  suffices false = true by contradiction
  refine tree_sound43 (fun x => C*x%3^46) (fun a => C*3^a%3^46)
    (fun v u i => (v+u*i)%3^46) (fun u => u*3%3^46)
    (fun _ => false) start inc 16 (by simpa using initial) (by simpa using uin)
    ?_ ?_ ?_ (by decide) verified q h hn hg
  · intro a x i
    dsimp
    rw [mul_add, ← mul_assoc C]
    exact (Nat.mod_modEq _ _).add ((Nat.mod_modEq _ _).mul_right i)
  · intro a
    dsimp
    rw [pow_succ (3:ℕ) a, ← mul_assoc C]
    exact (Nat.mod_modEq _ _).mul_right 3
  · intro a x t h
    dsimp
    have hu : C*(x+3^a*t) ≡ C*x [MOD 3^a] :=
      (show x+3^a*t ≡ x [MOD 3^a] from Nat.add_mul_mod_self_left _ _ _).mul_left _
    have hd := pow_dvd_pow (3:ℕ) h
    exact ((Nat.mod_modEq _ _).of_dvd hd).trans
      (hu.trans ((Nat.mod_modEq _ _).of_dvd hd).symm)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem table430 :
    let allow := fun (x : ℕ) => decide (x = 1 ∨ x = 4)
    let step := fun (v u i : ℕ) => (v*u^i)%3^46
    let advance := fun (u : ℕ) => u^3%3^46
    let start : ℕ := 4
    let inc : ℕ := 64
    let D : ℕ := 15
    let hasTwo : ℕ → ℕ → Bool := Nat.rec (fun _ => false)
      (fun _ next x => decide (x%3=2) || next (x/3))
    let scan : ℕ → ℕ → ℕ → ℕ → ℕ → Bool := Nat.rec
      (fun q idx v _ => allow idx || hasTwo 46 (v/q))
      (fun _ next q idx v u => [0,1,2].all (fun i =>
        let y := step v u i
        decide ((y/q)%3=2) || next (3*q) (idx+q*i) y (advance u)))
    scan D 3 1 start inc = true := by
  intro allow step advance start inc D hasTwo scan
  have branch (d q a v u : ℕ)
    (h₀ : (decide ((step v u 0/q)%3=2) ||
      scan d (3*q) (a+q*0) (step v u 0) (advance u)) = true)
    (h₁ : (decide ((step v u 1/q)%3=2) ||
      scan d (3*q) (a+q*1) (step v u 1) (advance u)) = true)
    (h₂ : (decide ((step v u 2/q)%3=2) ||
      scan d (3*q) (a+q*2) (step v u 2) (advance u)) = true) :
      scan (d+1) q a v u = true := by
    exact Bool.and_eq_true_iff.mpr ⟨h₀, Bool.and_eq_true_iff.mpr
      ⟨h₁, Bool.and_eq_true_iff.mpr ⟨h₂, rfl⟩⟩⟩
  exact (branch 14 3 1 4 64
    (Bool.or_eq_true_iff.mpr (Or.inr (branch 13 9 1 4 262144
      (Bool.or_eq_true_iff.mpr (Or.inr (branch 12 27 1 4 18014398509481984
        (Bool.or_eq_true_iff.mpr (Or.inr (by decide +kernel)))
        (Bool.or_eq_true_iff.mpr (Or.inr (by decide +kernel)))
        (Bool.or_eq_true_iff.mpr (Or.inr (by decide +kernel))))))
      (Bool.or_eq_true_iff.mpr (Or.inr (branch 12 27 10 1048576 18014398509481984
        (Bool.or_eq_true_iff.mpr (Or.inr (by decide +kernel)))
        (Bool.or_eq_true_iff.mpr (Or.inr (by decide +kernel)))
        (Bool.or_eq_true_iff.mpr (Or.inr (by decide +kernel))))))
      (Bool.or_eq_true_iff.mpr (Or.inr (branch 12 27 19 274877906944 18014398509481984
        (Bool.or_eq_true_iff.mpr (Or.inl (by decide +kernel)))
        (Bool.or_eq_true_iff.mpr (Or.inl (by decide +kernel)))
        (Bool.or_eq_true_iff.mpr (Or.inl (by decide +kernel)))))))))
    (Bool.or_eq_true_iff.mpr (Or.inr (branch 13 9 4 256 262144
      (Bool.or_eq_true_iff.mpr (Or.inr (branch 12 27 4 256 18014398509481984
        (Bool.or_eq_true_iff.mpr (Or.inr (by decide +kernel)))
        (Bool.or_eq_true_iff.mpr (Or.inr (by decide +kernel)))
        (Bool.or_eq_true_iff.mpr (Or.inr (by decide +kernel))))))
      (Bool.or_eq_true_iff.mpr (Or.inr (branch 12 27 13 67108864 18014398509481984
        (Bool.or_eq_true_iff.mpr (Or.inr (by decide +kernel)))
        (Bool.or_eq_true_iff.mpr (Or.inr (by decide +kernel)))
        (Bool.or_eq_true_iff.mpr (Or.inr (by decide +kernel))))))
      (Bool.or_eq_true_iff.mpr (Or.inr (branch 12 27 22 17592186044416 18014398509481984
        (Bool.or_eq_true_iff.mpr (Or.inl (by decide +kernel)))
        (Bool.or_eq_true_iff.mpr (Or.inl (by decide +kernel)))
        (Bool.or_eq_true_iff.mpr (Or.inl (by decide +kernel)))))))))
    (Bool.or_eq_true_iff.mpr (Or.inr (branch 13 9 7 16384 262144
      (Bool.or_eq_true_iff.mpr (Or.inl (by decide +kernel)))
      (Bool.or_eq_true_iff.mpr (Or.inl (by decide +kernel)))
      (Bool.or_eq_true_iff.mpr (Or.inl (by decide +kernel)))))))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem table431 :
    let allow := fun (_ : ℕ) => false
    let step := fun (v u i : ℕ) => (v*u^i)%3^46
    let advance := fun (u : ℕ) => u^3%3^46
    let start : ℕ := 3762434066611922560399
    let inc : ℕ := 64
    let D : ℕ := 15
    let hasTwo : ℕ → ℕ → Bool := Nat.rec (fun _ => false)
      (fun _ next x => decide (x%3=2) || next (x/3))
    let scan : ℕ → ℕ → ℕ → ℕ → ℕ → Bool := Nat.rec
      (fun q idx v _ => allow idx || hasTwo 46 (v/q))
      (fun _ next q idx v u => [0,1,2].all (fun i =>
        let y := step v u i
        decide ((y/q)%3=2) || next (3*q) (idx+q*i) y (advance u)))
    scan D 3 1 start inc = true := by
  intro allow step advance start inc D hasTwo scan
  have branch (d q a v u : ℕ)
    (h₀ : (decide ((step v u 0/q)%3=2) ||
      scan d (3*q) (a+q*0) (step v u 0) (advance u)) = true)
    (h₁ : (decide ((step v u 1/q)%3=2) ||
      scan d (3*q) (a+q*1) (step v u 1) (advance u)) = true)
    (h₂ : (decide ((step v u 2/q)%3=2) ||
      scan d (3*q) (a+q*2) (step v u 2) (advance u)) = true) :
      scan (d+1) q a v u = true := by
    exact Bool.and_eq_true_iff.mpr ⟨h₀, Bool.and_eq_true_iff.mpr
      ⟨h₁, Bool.and_eq_true_iff.mpr ⟨h₂, rfl⟩⟩⟩
  exact (branch 14 3 1 3762434066611922560399 64
    (Bool.or_eq_true_iff.mpr (Or.inr (branch 13 9 1 3762434066611922560399 262144
      (Bool.or_eq_true_iff.mpr (Or.inr (branch 12 27 1 3762434066611922560399 18014398509481984
        (Bool.or_eq_true_iff.mpr (Or.inr (by decide +kernel)))
        (Bool.or_eq_true_iff.mpr (Or.inr (by decide +kernel)))
        (Bool.or_eq_true_iff.mpr (Or.inr (by decide +kernel))))))
      (Bool.or_eq_true_iff.mpr (Or.inr (branch 12 27 10 5173188626548214968549 18014398509481984
        (Bool.or_eq_true_iff.mpr (Or.inr (by decide +kernel)))
        (Bool.or_eq_true_iff.mpr (Or.inr (by decide +kernel)))
        (Bool.or_eq_true_iff.mpr (Or.inr (by decide +kernel))))))
      (Bool.or_eq_true_iff.mpr (Or.inr (branch 12 27 19 2197629826072027212766 18014398509481984
        (Bool.or_eq_true_iff.mpr (Or.inl (by decide +kernel)))
        (Bool.or_eq_true_iff.mpr (Or.inl (by decide +kernel)))
        (Bool.or_eq_true_iff.mpr (Or.inl (by decide +kernel)))))))))
    (Bool.or_eq_true_iff.mpr (Or.inr (branch 13 9 4 1496451032545514275453 262144
      (Bool.or_eq_true_iff.mpr (Or.inr (branch 12 27 4 1496451032545514275453 18014398509481984
        (Bool.or_eq_true_iff.mpr (Or.inr (by decide +kernel)))
        (Bool.or_eq_true_iff.mpr (Or.inr (by decide +kernel)))
        (Bool.or_eq_true_iff.mpr (Or.inr (by decide +kernel))))))
      (Bool.or_eq_true_iff.mpr (Or.inr (branch 12 27 13 3155361671943217437763 18014398509481984
        (Bool.or_eq_true_iff.mpr (Or.inr (by decide +kernel)))
        (Bool.or_eq_true_iff.mpr (Or.inr (by decide +kernel)))
        (Bool.or_eq_true_iff.mpr (Or.inr (by decide +kernel))))))
      (Bool.or_eq_true_iff.mpr (Or.inr (branch 12 27 22 7704237073822225178089 18014398509481984
        (Bool.or_eq_true_iff.mpr (Or.inl (by decide +kernel)))
        (Bool.or_eq_true_iff.mpr (Or.inl (by decide +kernel)))
        (Bool.or_eq_true_iff.mpr (Or.inl (by decide +kernel)))))))))
    (Bool.or_eq_true_iff.mpr (Or.inr (branch 13 9 7 7143484886387902669702 262144
      (Bool.or_eq_true_iff.mpr (Or.inl (by decide +kernel)))
      (Bool.or_eq_true_iff.mpr (Or.inl (by decide +kernel)))
      (Bool.or_eq_true_iff.mpr (Or.inl (by decide +kernel)))))))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem table432 :
    let allow := fun (_ : ℕ) => false
    let step := fun (v u i : ℕ) => (v+u*i)%3^46
    let advance := fun (u : ℕ) => u*3%3^46
    let start : ℕ := 3275685819468868370815
    let inc : ℕ := 964119338754104016516
    let D : ℕ := 16
    let hasTwo : ℕ → ℕ → Bool := Nat.rec (fun _ => false)
      (fun _ next x => decide (x%3=2) || next (x/3))
    let scan : ℕ → ℕ → ℕ → ℕ → ℕ → Bool := Nat.rec
      (fun q idx v _ => allow idx || hasTwo 46 (v/q))
      (fun _ next q idx v u => [0,1,2].all (fun i =>
        let y := step v u i
        decide ((y/q)%3=2) || next (3*q) (idx+q*i) y (advance u)))
    scan D 3 1 start inc = true := by
  intro allow step advance start inc D hasTwo scan
  have branch (d q a v u : ℕ)
    (h₀ : (decide ((step v u 0/q)%3=2) ||
      scan d (3*q) (a+q*0) (step v u 0) (advance u)) = true)
    (h₁ : (decide ((step v u 1/q)%3=2) ||
      scan d (3*q) (a+q*1) (step v u 1) (advance u)) = true)
    (h₂ : (decide ((step v u 2/q)%3=2) ||
      scan d (3*q) (a+q*2) (step v u 2) (advance u)) = true) :
      scan (d+1) q a v u = true := by
    exact Bool.and_eq_true_iff.mpr ⟨h₀, Bool.and_eq_true_iff.mpr
      ⟨h₁, Bool.and_eq_true_iff.mpr ⟨h₂, rfl⟩⟩⟩
  exact (branch 15 3 1 3275685819468868370815 964119338754104016516
    (Bool.or_eq_true_iff.mpr (Or.inr (branch 14 9 1 3275685819468868370815 2892358016262312049548
      (Bool.or_eq_true_iff.mpr (Or.inr (branch 13 27 1 3275685819468868370815 8677074048786936148644
        (Bool.or_eq_true_iff.mpr (Or.inl (by decide +kernel)))
        (Bool.or_eq_true_iff.mpr (Or.inr (by decide +kernel)))
        (Bool.or_eq_true_iff.mpr (Or.inr (by decide +kernel))))))
      (Bool.or_eq_true_iff.mpr (Or.inl (by decide +kernel)))
      (Bool.or_eq_true_iff.mpr (Or.inr (branch 13 27 19 197463732340991373982 8677074048786936148644
        (Bool.or_eq_true_iff.mpr (Or.inr (by decide +kernel)))
        (Bool.or_eq_true_iff.mpr (Or.inr (by decide +kernel)))
        (Bool.or_eq_true_iff.mpr (Or.inl (by decide +kernel)))))))))
    (Bool.or_eq_true_iff.mpr (Or.inr (branch 14 9 4 4239805158222972387331 2892358016262312049548
      (Bool.or_eq_true_iff.mpr (Or.inr (branch 13 27 4 4239805158222972387331 8677074048786936148644
        (Bool.or_eq_true_iff.mpr (Or.inr (by decide +kernel)))
        (Bool.or_eq_true_iff.mpr (Or.inr (by decide +kernel)))
        (Bool.or_eq_true_iff.mpr (Or.inl (by decide +kernel))))))
      (Bool.or_eq_true_iff.mpr (Or.inl (by decide +kernel)))
      (Bool.or_eq_true_iff.mpr (Or.inr (branch 13 27 22 1161583071095095390498 8677074048786936148644
        (Bool.or_eq_true_iff.mpr (Or.inr (by decide +kernel)))
        (Bool.or_eq_true_iff.mpr (Or.inl (by decide +kernel)))
        (Bool.or_eq_true_iff.mpr (Or.inr (by decide +kernel)))))))))
    (Bool.or_eq_true_iff.mpr (Or.inl (by decide +kernel))))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem table433 :
    let allow := fun (_ : ℕ) => false
    let step := fun (v u i : ℕ) => (v+u*i)%3^46
    let advance := fun (u : ℕ) => u*3%3^46
    let start : ℕ := 5796315694000050525793
    let inc : ℕ := 8526008962347650481450
    let D : ℕ := 16
    let hasTwo : ℕ → ℕ → Bool := Nat.rec (fun _ => false)
      (fun _ next x => decide (x%3=2) || next (x/3))
    let scan : ℕ → ℕ → ℕ → ℕ → ℕ → Bool := Nat.rec
      (fun q idx v _ => allow idx || hasTwo 46 (v/q))
      (fun _ next q idx v u => [0,1,2].all (fun i =>
        let y := step v u i
        decide ((y/q)%3=2) || next (3*q) (idx+q*i) y (advance u)))
    scan D 3 1 start inc = true := by
  intro allow step advance start inc D hasTwo scan
  have branch (d q a v u : ℕ)
    (h₀ : (decide ((step v u 0/q)%3=2) ||
      scan d (3*q) (a+q*0) (step v u 0) (advance u)) = true)
    (h₁ : (decide ((step v u 1/q)%3=2) ||
      scan d (3*q) (a+q*1) (step v u 1) (advance u)) = true)
    (h₂ : (decide ((step v u 2/q)%3=2) ||
      scan d (3*q) (a+q*2) (step v u 2) (advance u)) = true) :
      scan (d+1) q a v u = true := by
    exact Bool.and_eq_true_iff.mpr ⟨h₀, Bool.and_eq_true_iff.mpr
      ⟨h₁, Bool.and_eq_true_iff.mpr ⟨h₂, rfl⟩⟩⟩
  exact (branch 15 3 1 5796315694000050525793 8526008962347650481450
    (Bool.or_eq_true_iff.mpr (Or.inr (branch 14 9 1 5796315694000050525793 7852150647737949252492
      (Bool.or_eq_true_iff.mpr (Or.inl (by decide +kernel)))
      (Bool.or_eq_true_iff.mpr (Or.inr (branch 13 27 10 4785528222085498682356 5830575703908845565618
        (Bool.or_eq_true_iff.mpr (Or.inl (by decide +kernel)))
        (Bool.or_eq_true_iff.mpr (Or.inr (by decide +kernel)))
        (Bool.or_eq_true_iff.mpr (Or.inr (by decide +kernel))))))
      (Bool.or_eq_true_iff.mpr (Or.inr (branch 13 27 19 3774740750170946838919 5830575703908845565618
        (Bool.or_eq_true_iff.mpr (Or.inl (by decide +kernel)))
        (Bool.or_eq_true_iff.mpr (Or.inr (by decide +kernel)))
        (Bool.or_eq_true_iff.mpr (Or.inr (by decide +kernel)))))))))
    (Bool.or_eq_true_iff.mpr (Or.inr (branch 14 9 4 5459386536695199911314 7852150647737949252492
      (Bool.or_eq_true_iff.mpr (Or.inl (by decide +kernel)))
      (Bool.or_eq_true_iff.mpr (Or.inr (branch 13 27 13 4448599064780648067877 5830575703908845565618
        (Bool.or_eq_true_iff.mpr (Or.inr (by decide +kernel)))
        (Bool.or_eq_true_iff.mpr (Or.inl (by decide +kernel)))
        (Bool.or_eq_true_iff.mpr (Or.inr (by decide +kernel))))))
      (Bool.or_eq_true_iff.mpr (Or.inr (branch 13 27 22 3437811592866096224440 5830575703908845565618
        (Bool.or_eq_true_iff.mpr (Or.inr (by decide +kernel)))
        (Bool.or_eq_true_iff.mpr (Or.inl (by decide +kernel)))
        (Bool.or_eq_true_iff.mpr (Or.inr (by decide +kernel)))))))))
    (Bool.or_eq_true_iff.mpr (Or.inl (by decide +kernel))))

theorem ends43 {j : ℕ} (hj : j < 3^45) (hd : ¬ 3 ∣ j)
    (low : 2 ∉ Nat.digits 3 (4^j % 3^46)) :
    j = 1 ∨ j = 4 ∨ (3^16 ≤ j ∧ j + 3^16 < 3^45 ∧ j%3 = 1) := by
  have h1 := unit43 hd low
  by_cases h : j < 3^16
  · have a := test_power43 0 4 (fun x => decide (x=1 ∨ x=4))
      (by decide) table430 j h h1 (by rw [zero_add]; exact low)
    exact (of_decide_eq_true a).imp_right Or.inl
  have he : j + 3^16 < 3^45 := by
    by_contra! hbig
    let x := j - (3^45-3^16)
    have hx : x < 3^16 := by dsimp [x]; omega
    have hu : x%3 = 1 := by dsimp [x]; omega
    have ex : 3^45-3^16+x = j := by dsimp [x]; omega
    have bad : false = true := test_power43 _ _ (fun _ => false)
      initial43 table431 x hx hu (by rw [ex]; exact low)
    exact Bool.noConfusion bad
  exact Or.inr (Or.inr ⟨le_of_not_gt h,he,h1⟩)

theorem coefficient43 {q r : ℕ} (hr : r = 1 ∨ r = 4) (hq : ¬ 3 ∣ q)
    (h : 2 ∉ Nat.digits 3 (4^r*3034655984780342366686*q % 3^46)) :
    3^17 ≤ q ∧ q%3 = 1 := by
  rcases hr with rfl | rfl
  · exact ⟨test_linear43 _ 3275685819468868370815 964119338754104016516
      (by decide) (by decide) (by decide) table432 q hq h, linearUnit43 hq (by decide) h⟩
  · exact ⟨test_linear43 _ 5796315694000050525793 8526008962347650481450
      (by decide) (by decide) (by decide) table433 q hq h, linearUnit43 hq (by decide) h⟩

theorem upper43 {d q r : ℕ} (hd : 45 ≤ d)
    (hr : r=1 ∨ r=4) (hq : ¬ 3 ∣ q)
    (clean : 2 ∉ Nat.digits 3 (4^(3^d*q+r))) :
    3^17 ≤ q ∧ q%3 = 1 ∧
      2 ∉ Nat.digits 3 (4^r*3034655984780342366686*q % 3^46) := by
  obtain ⟨u,hu,hu'⟩ := stable d hd
  have small : 4^r < 3^(d+1) := by
    refine lt_of_lt_of_le (b := 3^46) ?_ (Nat.pow_le_pow_right (by decide) (by omega))
    rcases hr with rfl | rfl <;> decide
  have h := crop clean (d+1) 46
  have hprod : 4^r*q*u % 3^46 = 4^r*3034655984780342366686*q % 3^46 := by
    rw [← Nat.mul_mod_mod, hu', mul_right_comm (4^r)]
  rw [expansion43 hd small hu, hprod] at h
  have hb := coefficient43 hr hq h
  exact ⟨hb.1, hb.2, h⟩

theorem period43 (a x t : ℕ) :
    4^(3^a*t+x) % 3^(a+1) = 4^x % (3^(a+1) : ℕ) := by
  have hp := ((rangePow a (3^a)).mpr dvd_rfl).pow t
  rw [pow_add, pow_mul]
  exact (show (4^3^a)^t * 4^x ≡ 4^x [MOD 3^(a+1)] by
    simpa only [one_pow,one_mul] using hp.mul_right (4^x))

theorem low43 (a j : ℕ) :
    4^j % 3^(a+1) = 4^(j % 3^a) % (3^(a+1) : ℕ) := by
  have e := period43 a (j % 3^a) (j / 3^a)
  rw [Nat.div_add_mod] at e
  exact e

theorem normalize43 {n : ℕ} (hn : 0 < n) :
    ∃ a q : ℕ, n = 3^a*q ∧ ¬ 3 ∣ q := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let a := padicValNat 3 n
  obtain ⟨q,hq⟩ : 3^a ∣ n := pow_padicValNat_dvd
  refine ⟨a,q,hq,?_⟩
  rintro ⟨t, rfl⟩
  apply pow_succ_padicValNat_not_dvd (p := 3) hn.ne'
  exact ⟨t,by simpa only [a,pow_succ,mul_assoc] using hq⟩

theorem near43 {j : ℕ} (hj : 3^45 < j) (hr : j % 3^45 = 1 ∨ j % 3^45 = 4)
    (clean : 2 ∉ Nat.digits 3 (4^j)) :
    ∃ d q : ℕ, 45 ≤ d ∧ j = 3^d*q + j % 3^45 ∧ 3^17 ≤ q ∧
      q%3 = 1 ∧ 2 ∉ Nat.digits 3 (4^(j % 3^45)*3034655984780342366686*q % 3^46) := by
  have hp : 0 < j / 3^45 := Nat.div_pos hj.le (by decide)
  obtain ⟨a,q,hq,hu⟩ := normalize43 hp
  have e : j = 3^(45+a)*q + j % 3^45 := by
    rw [pow_add, mul_assoc, ← hq]
    exact (Nat.div_add_mod _ _).symm
  have hc : 2 ∉ Nat.digits 3 (4^(3^(45+a)*q+j % 3^45)) := by rwa [← e]
  exact ⟨45+a,q,by omega,e,upper43 (by omega) hr hu hc⟩

theorem main : H1 → H2 → OMA.R_OeisA259667_conjecture_2_R1_H2_R2.H1 := by
  intro middle edge j hj hd low
  have h3 : 3 ∣ (3:ℕ)^45 := by decide
  have hjr : ¬3 ∣ j % 3^45 := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ h3]
    exact fun h => hd (Nat.dvd_of_mod_eq_zero h)
  by_contra high
  have hc : 2 ∉ Nat.digits 3 (4^j) := merge 46 (by rw [low43 45]; exact low) high
  have he : j % 3^45 = 1 ∨ j % 3^45 = 4 := by
    rcases ends43 (Nat.mod_lt j (by decide)) hjr low with a | b | ⟨l,u,e⟩
    · exact Or.inl a
    · exact Or.inr b
    · rw [Nat.mod_mod_of_dvd _ h3] at e
      exact False.elim (high (middle j hj e l u low))
  obtain ⟨d,q,hd',e,hq,hu,block⟩ := near43 hj he hc
  have h := edge d q (j % 3^45) hd' hq hu he block
  rw [← e] at h
  exact ((split43 _ (d+47)).mp hc).2 h
end OMA.R_OeisA259667_conjecture_2_R1_H2_R2_H1_R2
