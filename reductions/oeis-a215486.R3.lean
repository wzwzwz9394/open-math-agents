import OMAStatements.S_oeis_a215486

-- Reduction oeis-a215486.R3 of A215486: n - 1 mod phi(n), where phi(n) is Euler's totient function.
-- Credit: @teamwong111
-- The last-prime formula also appears in the prime-completion criteria of
-- https://hexagonmath.org/2610.00454v1. Here we add simultaneous gap bounds
-- at every intermediate subset, with different powers for the two cases.
-- With t primes left, next_bound gives q ≤ t*A for the next prime q.
-- For each length start with U empty in H1 or U = {3} in H2, then append q
-- in increasing order. Each length has only finitely many candidates.
-- The hypotheses still range over all lengths.

namespace OMA.R_oeis_a215486_R3

open Finset

/-- No prime completion of a prefix whose primes all exceed three. -/
def H1 : Prop :=
  ∀ P : Finset ℕ, P.Nonempty → (∀ p ∈ P, p.Prime ∧ 5 ≤ p) →
    let B := ∏ p ∈ P, p
    let T := ∏ p ∈ P, (p-1)
    let k := B/T + 1
    let D := k*T - B
    let s := 1 + (B-1)/D
    2 ≤ k → 3 ≤ D → (k = 2 → 5 ≤ D) →
    (3 ∣ D → k % 3 = 1 ∧ ∀ p ∈ P, p % 3 = 2) → D < T → D ∣ B-1 →
    B.Coprime (k*T) → (∀ p ∈ P, p < s) →
    (∀ U ⊆ P, ∀ q ∈ P \ U, (∀ p ∈ P \ U, q ≤ p) →
      let A := ∏ p ∈ U, p
      let V := k * ∏ p ∈ U, (p-1)
      let b := if q % 3 = 1 then q-2 else q-3
      q ≤ (P.card+1-U.card)*A ∧
      A*q < V*(q-1) ∧ b*V^3 < (b + 3*(P.card+1-U.card))*A^3) →
    ¬ s.Prime

/-- Prefixes containing three have a different multiplier and a larger gap. -/
def H2 : Prop :=
  ∀ P : Finset ℕ, 3 ∈ P → (∀ p ∈ P, p.Prime ∧ (p = 3 ∨ p % 6 = 5)) →
    let B := ∏ p ∈ P, p
    let T := ∏ p ∈ P, (p-1)
    let k := B/T + 1
    let D := k*T - B
    let s := 1 + (B-1)/D
    4 ≤ k → k % 3 = 1 → 5 ≤ D → D < T → D ∣ B-1 →
    B.Coprime (k*T) → (∀ p ∈ P, p < s) →
    (∀ U ⊆ P, 3 ∈ U → ∀ q ∈ P \ U, (∀ p ∈ P \ U, q ≤ p) →
      let A := ∏ p ∈ U, p
      let V := k * ∏ p ∈ U, (p-1)
      q ≤ (P.card+1-U.card)*A ∧
      A*q < V*(q-1) ∧ (q-4)*V^6 < (q-4 + 6*(P.card+1-U.card))*A^6) →
    ¬ s.Prime

/-- A gap of d between consecutive weights pays for the d-th power of
each Euler factor. The bound applies to any subset of the primes. -/
lemma telescope (S : Finset ℕ) (w : ℕ → ℕ) (d : ℕ)
    (factor : ∀ p ∈ S, w p * p^d ≤ (w p + d) * (p-1)^d)
    (gap : ∀ p ∈ S, ∀ r ∈ S, p < r → w p + d ≤ w r)
    (b : ℕ) (hb : ∀ p ∈ S, b ≤ w p) :
    b * (∏ p ∈ S, p)^d ≤ (b + d*S.card) * (∏ p ∈ S, (p-1))^d := by
  induction S using Finset.induction_on_min generalizing b with
  | empty => simp
  | insert p S hp ih =>
    have pn : p ∉ S := fun h => lt_irrefl _ (hp _ h)
    have i := ih (fun x hx => factor x (mem_insert_of_mem hx))
      (fun x hx y hy => gap x (mem_insert_of_mem hx) y (mem_insert_of_mem hy))
      (b+d) (fun x hx => (Nat.add_le_add_right (hb p (mem_insert_self ..)) d).trans
        (gap p (mem_insert_self ..) x (mem_insert_of_mem hx) (hp _ hx)))
    have base : b * p^d ≤ (b+d) * (p-1)^d := by
      have aux' := Nat.mul_le_mul (show w p - b ≤ w p - b from le_rfl)
        (show (p-1)^d ≤ p^d from Nat.pow_le_pow_left (by omega) d)
      rw [Nat.sub_mul, Nat.sub_mul] at aux'
      have h := hb p (mem_insert_self ..)
      have h₁ := Nat.mul_le_mul_right (p^d) h
      have h₂ := Nat.mul_le_mul_right ((p-1)^d) h
      have f := factor p (mem_insert_self ..)
      rw [Nat.add_mul] at f ⊢
      omega
    rw [prod_insert pn, prod_insert pn, card_insert_of_notMem pn, mul_pow, mul_pow]
    calc
      _ = b * p^d * (∏ r ∈ S, r)^d := by ring
      _ ≤ (b+d) * (p-1)^d * (∏ r ∈ S, r)^d := Nat.mul_le_mul_right _ base
      _ = ((b+d) * (∏ r ∈ S, r)^d) * (p-1)^d := by ring
      _ ≤ ((b+d + d*S.card) * (∏ r ∈ S, (r-1))^d) * (p-1)^d := Nat.mul_le_mul_right _ i
      _ = _ := by ring

lemma cube_factor (p : ℕ) (hp : 5 ≤ p) :
    (if p % 3 = 1 then p-2 else p-3) * p^3 ≤
      ((if p % 3 = 1 then p-2 else p-3)+3) * (p-1)^3 := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hp
  split <;> simp only [show 5+x-2 = x+3 by omega, show 5+x-3 = x+2 by omega,
    show 5+x-1 = x+4 by omega] <;> ring_nf <;> omega

lemma sixth_factor (p : ℕ) (hp : 5 ≤ p) :
    (p-4) * p^6 ≤ (p-4+6) * (p-1)^6 := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [show 5+x-4 = x+1 by omega, show 5+x-1 = x+4 by omega]
  ring_nf
  omega

lemma window (S : Finset ℕ) (k : ℕ)
    (eqn : (∏ p ∈ S, p) = k * (∏ p ∈ S, (p-1)) + 1)
    (w : ℕ → ℕ) (d : ℕ) (hd : 0 < d)
    (factor : ∀ p ∈ S, 5 ≤ p → w p * p^d ≤ (w p + d) * (p-1)^d)
    (gap : ∀ p ∈ S, 5 ≤ p → ∀ r ∈ S, p < r → w p + d ≤ w r)
    (U : Finset ℕ) (hu : U ⊆ S) (q : ℕ) (hq : q ∈ S \ U)
    (hq5 : 5 ≤ q) (hw : 0 < w q) (least : ∀ p ∈ S \ U, q ≤ p)
    (more : ∃ r ∈ S \ U, q < r) :
    let A := ∏ p ∈ U, p
    let V := k * ∏ p ∈ U, (p-1)
    A * q < V * (q-1) ∧
    w q * V^d < (w q + d*(S.card-U.card)) * A^d := by
  intro A V
  let R := S \ U
  have e : A * (∏ p ∈ R, p) = V * (∏ p ∈ R, (p-1)) + 1 := by
    dsimp [A,V,R]
    rw [mul_comm, prod_sdiff hu, mul_assoc, mul_comm (∏ p ∈ U, (p-1)), prod_sdiff hu]
    exact eqn
  constructor
  · obtain ⟨r, hr, hqr⟩ := more
    let T := R.erase q
    have hlt : (∏ p ∈ T, (p-1)) < ∏ p ∈ T, p := by
      refine prod_lt_prod_of_nonempty (fun p hp => ?_) (fun p hp => ?_)
        ⟨r, mem_erase.mpr ⟨hqr.ne',hr⟩⟩
      all_goals have := least p (mem_of_mem_erase hp); omega
    rw [← prod_erase_mul R _ hq, ← prod_erase_mul R (fun p => p-1) hq] at e
    have e' : (A*q) * (∏ p ∈ T, p) = (V*(q-1)) * (∏ p ∈ T, (p-1)) + 1 := by
      unfold T
      linear_combination e
    have ha : 0 < A := by
      by_contra! h
      have hz : A = 0 := by omega
      simp [hz] at e
    by_contra! bad
    have aux := Nat.mul_le_mul_right (∏ p ∈ T, (p-1)) bad
    have aux' := Nat.mul_le_mul_left (A*q) hlt
    rw [Nat.mul_succ] at aux'
    have aq := Nat.mul_le_mul ha hq5
    omega
  · have f := telescope R w d
      (fun x hx => factor x (mem_sdiff.mp hx).1 (hq5.trans (least x hx)))
      (fun x hx y hy => gap x (mem_sdiff.mp hx).1 (hq5.trans (least x hx)) y
        (mem_sdiff.mp hy).1)
      (w q) (by
        intro p hp
        rcases (least p hp).eq_or_lt with he | hl
        · exact le_of_eq (congrArg w he)
        · exact (Nat.le_add_right _ _).trans
            (gap q (mem_sdiff.mp hq).1 hq5 p (mem_sdiff.mp hp).1 hl))
    rw [← card_sdiff_of_subset hu]
    apply Nat.lt_of_mul_lt_mul_right (a := (∏ p ∈ R, (p-1))^d)
    calc
      _ = w q * (V * (∏ p ∈ R, (p-1)))^d := by rw [mul_pow V, mul_assoc]
      _ < w q * (A * (∏ p ∈ R, p))^d :=
        Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by omega) (by omega)) hw
      _ = A^d * (w q * (∏ p ∈ R, p)^d) := by rw [mul_pow]; ring
      _ ≤ _ := by
        have i := Nat.mul_le_mul_left (A^d) f
        change _ ≤ (w q + d*R.card) * A^d * _
        exact i.trans_eq (by ring)

/-- Comparison with the product over all integers from 3 through s-1. -/
lemma prefix_bound (P : Finset ℕ) (s : ℕ) (hs : 3 ≤ s)
    (hP : ∀ p ∈ P, 3 ≤ p ∧ p < s) :
    2 * (∏ p ∈ P, p) ≤ (s-1) * (∏ p ∈ P, (p-1)) := by
  induction P using Finset.induction_on_max generalizing s with
  | empty => simp; omega
  | insert p P hp ih =>
    have pn : p ∉ P := fun h => lt_irrefl _ (hp _ h)
    obtain ⟨hp3, hps⟩ := hP p (mem_insert_self ..)
    have i := ih p hp3 (fun x hx => ⟨(hP x (mem_insert_of_mem hx)).1, hp x hx⟩)
    rw [prod_insert pn, prod_insert pn]
    calc
      _ = 2 * (∏ r ∈ P, r) * p := by ring
      _ ≤ (p-1) * (∏ r ∈ P, (r-1)) * p := Nat.mul_le_mul_right p i
      _ = p * ((p-1) * ∏ r ∈ P, (r-1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

lemma last_step (A T s k : ℕ) (ha : 1 < A) (hs : 3 ≤ s)
    (hne : s ≠ A) (hb : 2*A ≤ (s-1)*T)
    (eqn : A*s = k*T*(s-1)+1) :
    let D := k*T-A
    k = A/T+1 ∧ 1 < D ∧ D < T ∧ D ∣ A-1 ∧ s = 1+(A-1)/D := by
  intro D
  have e : A*(s-1) + A = k*T*(s-1)+1 := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ s)]
    exact eqn
  have lt : A < k*T := Nat.lt_of_mul_lt_mul_right (a := s-1) (by omega)
  have ep : D*(s-1) = A-1 := by
    unfold D
    rw [Nat.sub_mul]
    omega
  have dp : 1 < D := by
    by_contra! h
    have : D = 1 := by unfold D at *; omega
    rw [this, one_mul] at ep
    omega
  have dt : D < T := by
    rw [mul_comm (s-1)] at hb
    exact Nat.lt_of_mul_lt_mul_right (a := s-1) (by omega)
  have kk : k = A/T+1 := by
    have low : (k-1)*T ≤ A := by rw [Nat.sub_mul, one_mul]; unfold D at dt; omega
    have kp : 0 < k := Nat.pos_of_mul_pos_right (by omega : 0 < k*T)
    rw [Nat.div_eq_of_lt_le low (by rw [Nat.sub_add_cancel kp]; exact lt)]
    omega
  refine ⟨kk, dp, dt, ⟨s-1, ep.symm⟩, ?_⟩
  rw [← ep, Nat.mul_div_cancel_left _ (by omega : 0 < D)]
  omega

lemma prime_shape (p : ℕ) (hp : p.Prime) (h : 5 ≤ p) :
    p % 2 = 1 ∧ p % 3 ≠ 0 := by
  have a : ¬ 2 ∣ p := fun hd => by
    rcases (Nat.dvd_prime hp).mp hd with e | e <;> omega
  have b : ¬ 3 ∣ p := fun hd => by
    rcases (Nat.dvd_prime hp).mp hd with e | e <;> omega
  omega

lemma product_mod_three (R : Finset ℕ) (h : ∀ p ∈ R, p % 3 = 2) :
    (∏ p ∈ R, (p-1)) % 3 = 1 := by
  induction R using Finset.induction_on with
  | empty => simp
  | @insert p R hp ih =>
    rw [prod_insert hp, Nat.mul_mod, ih (fun x hx => h x (mem_insert_of_mem hx))]
    have := h p (mem_insert_self ..)
    omega

lemma deficit_mod_three (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p)
    (B T D k : ℕ) (ht : T = ∏ p ∈ P, (p-1))
    (hd : D = k*T-B) (dp : 0 < D) (hdiv : D ∣ B-1) (hb : 1 < B)
    (d3 : 3 ∣ D) : k % 3 = 1 ∧ ∀ p ∈ P, p % 3 = 2 := by
  have b3 := d3.trans hdiv
  have hT : (k*T) % 3 = 1 := by omega
  have h : ∀ p ∈ P, p % 3 = 2 := by
    intro p hp
    have hm := (prime_shape p (hP p hp).1 (hP p hp).2).2
    have nd : ¬ 3 ∣ p-1 := by
      intro dv
      have dv' : 3 ∣ T := by
        rw [ht]
        exact dv.trans (dvd_prod_of_mem (fun x => x-1) hp)
      have := dvd_mul_of_dvd_right dv' k
      omega
    omega
  rw [Nat.mul_mod, ht, product_mod_three P h, mul_one, Nat.mod_mod] at hT
  exact ⟨hT,h⟩

lemma multiple_three (S : Finset ℕ) (pr : ∀ p ∈ S, p.Prime ∧ 3 ≤ p)
    (k : ℕ) (eqn : (∏ p ∈ S, p) = k * (∏ p ∈ S, (p-1)) + 1)
    (h3 : 3 ∈ S) :
    k % 3 = 1 ∧ ∀ p ∈ S, p = 3 ∨ p % 6 = 5 := by
  have a : 3 ∣ ∏ p ∈ S, p := dvd_prod_of_mem (fun x => x) h3
  have b : ¬ 3 ∣ ∏ p ∈ S, (p-1) := by
    intro h
    have := dvd_mul_of_dvd_right h k
    omega
  have h : ∀ p ∈ S, p = 3 ∨ p % 6 = 5 := by
    intro p hp
    obtain ⟨pp, pl⟩ := pr p hp
    have pn : p ≠ 4 := by rintro rfl; norm_num at pp
    have nd : ¬ 3 ∣ p-1 := fun e => b (e.trans (dvd_prod_of_mem (fun x => x-1) hp))
    by_cases e : p = 3
    · exact Or.inl e
    have := prime_shape p pp (by omega)
    have r3 : p % 3 = 2 := by omega
    have d6 : 6 ∣ p+1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide : Nat.Coprime 2 3) (by omega) (by rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, r3])
    omega
  refine ⟨?_, h⟩
  have t : (∏ p ∈ S, (p-1)) % 3 = 2 := by
    have hm := product_mod_three (S.erase 3) (by
      intro p hp
      obtain ⟨ne,hm⟩ := mem_erase.mp hp
      have := h p hm
      omega)
    rw [← prod_erase_mul S _ h3, Nat.mul_mod, hm]
  rw [eqn, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, t] at a
  omega

lemma cube_gap (p r : ℕ) (pp : p.Prime) (pr : r.Prime) (hp : 5 ≤ p) (h : p < r) :
    (if p % 3 = 1 then p-2 else p-3) + 3 ≤
      (if r % 3 = 1 then r-2 else r-3) := by
  obtain ⟨a,b⟩ := prime_shape p pp hp
  obtain ⟨c,d⟩ := prime_shape r pr (by omega)
  have h₁ : p+2 ≤ r := by omega
  by_cases h₂ : r = p+2
  · subst r
    split_ifs <;> omega
  have : p+4 ≤ r := by omega
  split_ifs <;> omega

lemma prefix_window (P : Finset ℕ) (s k : ℕ)
    (large : ∀ p ∈ P, p < s)
    (eqn : (∏ p ∈ insert s P, p) = k * (∏ p ∈ insert s P, (p-1)) + 1)
    (w : ℕ → ℕ) (d : ℕ) (hd : 0 < d)
    (factor : ∀ p, 5 ≤ p → w p * p^d ≤ (w p + d) * (p-1)^d)
    (gap : ∀ p ∈ insert s P, 5 ≤ p → ∀ r ∈ insert s P, p < r → w p + d ≤ w r)
    (U : Finset ℕ) (hu : U ⊆ P) (q : ℕ) (hq : q ∈ P \ U)
    (least : ∀ p ∈ P \ U, q ≤ p) (hq5 : 5 ≤ q) (hw : 0 < w q) :
    let A := ∏ p ∈ U, p
    let V := k * ∏ p ∈ U, (p-1)
    A * q < V * (q-1) ∧
    w q * V^d < (w q + d*(P.card+1-U.card)) * A^d := by
  have sn : s ∉ P := fun h => lt_irrefl _ (large s h)
  have hqs := large q (mem_sdiff.mp hq).1
  rw [← card_insert_of_notMem sn]
  refine window (insert s P) k eqn w d hd (fun p _ => factor p) gap U
    (hu.trans (subset_insert ..)) q
    (mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mp hq).1, (mem_sdiff.mp hq).2⟩)
    hq5 hw ?_ ⟨s,mem_sdiff.mpr ⟨mem_insert_self ..,fun h => sn (hu h)⟩,hqs⟩
  intro p hp
  obtain ⟨pm,pn⟩ := mem_sdiff.mp hp
  rcases mem_insert.mp pm with rfl | e
  · exact hqs.le
  · exact least p (mem_sdiff.mpr ⟨e,pn⟩)

/-- Explicit branching bound, independent of the unknown multiplier.
The power estimates sharpen it when the current deficit is large. -/
lemma next_bound (P : Finset ℕ) (s k : ℕ)
    (large : ∀ p ∈ P, p < s)
    (eqn : (∏ p ∈ insert s P, p) = k * (∏ p ∈ insert s P, (p-1)) + 1)
    (U : Finset ℕ) (hu : U ⊆ P) (q : ℕ) (hq : q ∈ P \ U)
    (least : ∀ p ∈ P \ U, q ≤ p) (hq5 : 5 ≤ q) :
    q ≤ (P.card+1-U.card) * (∏ p ∈ U, p) := by
  have h := prefix_window P s k large eqn (fun p => p-1) 1 (by decide)
    (fun p hp => by rw [Nat.sub_add_cancel (by omega : 1 ≤ p), pow_one, pow_one, mul_comm])
    (fun p _ _ r _ h => by omega) U hu q hq least hq5 (by omega)
  let A := ∏ p ∈ U, p
  let V := k * ∏ p ∈ U, (p-1)
  let t := P.card+1-U.card
  change A*q < V*(q-1) ∧ (q-1)*V^1 < (q-1+1*t)*A^1 at h
  obtain ⟨lo,hi⟩ := h
  rw [pow_one, one_mul, pow_one, Nat.add_mul] at hi
  have av : A < V := Nat.lt_of_mul_lt_mul_right
    (lo.trans_le (Nat.mul_le_mul_left V (Nat.sub_le q 1)))
  have hmin := Nat.mul_le_mul_left (q-1) (show A+1 ≤ V from av)
  rw [Nat.mul_add, Nat.mul_one] at hmin
  change q ≤ t*A
  omega

lemma exclude (h1 : H1) (h2 : H2) (P : Finset ℕ) (s k : ℕ)
    (ne : P.Nonempty) (large : ∀ p ∈ P, p < s) (hk : 2 ≤ k)
    (pr : ∀ p ∈ insert s P, p.Prime ∧ 3 ≤ p)
    (eqn : (∏ p ∈ insert s P, p) = k * (∏ p ∈ insert s P, (p-1)) + 1) : False := by
  let B := ∏ p ∈ P, p
  let T := ∏ p ∈ P, (p-1)
  let D := k*T-B
  have sn : s ∉ P := fun h => lt_irrefl _ (large s h)
  have pp : ∀ p ∈ P, p.Prime ∧ 3 ≤ p := fun p h => pr p (mem_insert_of_mem h)
  obtain ⟨sp,hs⟩ := pr s (mem_insert_self ..)
  have eq : B*s = k*T*(s-1)+1 := by
    rw [prod_insert sn, prod_insert sn, mul_comm s, mul_comm (s-1), ← mul_assoc] at eqn
    exact eqn
  have hb : 1 < B := by
    obtain ⟨p,hp⟩ := ne
    have bp : 0 < B := prod_pos fun r hr => (pp r hr).1.pos
    exact lt_of_lt_of_le (pp p hp).1.one_lt
      (Nat.le_of_dvd bp (dvd_prod_of_mem (fun x => x) hp))
  have bs : s ≠ B := by
    intro e
    have m : s ∈ B.primeFactors := Nat.mem_primeFactors.mpr ⟨sp, e ▸ dvd_rfl, by omega⟩
    unfold B at m
    rw [Nat.primeFactors_prod (fun p h => (pp p h).1)] at m
    exact sn m
  have bound := prefix_bound P s hs (fun p hp => ⟨(pp p hp).2,large p hp⟩)
  obtain ⟨ek,hd,dt,dv,es⟩ := last_step B T s k hb hs bs bound eq
  have cop : B.Coprime (k*T) := by
    have c : (B*s).Coprime (B*s-1) := (Nat.coprime_self_sub_right (by omega)).mpr
      (Nat.coprime_one_right _)
    have e : B*s-1 = k*T*(s-1) := by omega
    rw [e] at c
    exact (c.coprime_dvd_left (dvd_mul_right B s)).coprime_dvd_right (dvd_mul_right _ _)
  have dodd : 3 ≤ D ∧ D % 2 = 1 := by
    obtain ⟨p,hp⟩ := ne
    have pe : 2 ∣ p-1 := by
      have ev := Nat.totient_even (show 2 < p from (pp p hp).2)
      rw [Nat.totient_prime (pp p hp).1] at ev
      exact even_iff_two_dvd.mp ev
    have et : 2 ∣ k*T := dvd_mul_of_dvd_right
      (pe.trans (dvd_prod_of_mem (fun x => x-1) hp)) _
    have nb : ¬ 2 ∣ B := fun e => Nat.prime_two.not_dvd_one
      (cop.gcd_eq_one ▸ Nat.dvd_gcd e et : 2 ∣ 1)
    unfold D
    omega
  obtain ⟨d3,do2⟩ := dodd
  by_cases h : 3 ∈ P
  · obtain ⟨km,res⟩ := multiple_three _ pr k eqn (mem_insert_of_mem h)
    have d5 : 5 ≤ D := by
      have b3 : 3 ∣ B := dvd_prod_of_mem (fun x => x) h
      have t : T % 3 = 2 := by
        have hm := product_mod_three (P.erase 3) (by
          intro p hp
          obtain ⟨pn,pm⟩ := mem_erase.mp hp
          have := res p (mem_insert_of_mem pm)
          omega)
        unfold T
        rw [← prod_erase_mul P _ h, Nat.mul_mod, hm]
      have t' : (k*T) % 3 = 2 := by rw [Nat.mul_mod, km, t]
      unfold D at *
      omega
    have g := h2 P h (fun p hp => ⟨(pp p hp).1,res p (mem_insert_of_mem hp)⟩)
    dsimp only at g
    rw [← ek, ← es] at g
    refine g (by omega) km d5 dt dv cop large ?_ sp
    intro U hu h3 q hq least
    have q5 : 5 ≤ q := by
      obtain ⟨qm,qn⟩ := mem_sdiff.mp hq
      have qn3 : q ≠ 3 := by rintro rfl; contradiction
      have := res q (mem_insert_of_mem qm)
      omega
    refine And.intro (next_bound P s k large eqn U hu q hq least q5) ?_
    refine prefix_window P s k large eqn (fun p => p-4) 6 (by decide)
      sixth_factor ?_ U hu q hq least q5 (by omega)
    intro p hp p5 r hr hpr
    have := res p hp
    have := And.intro this (res r hr)
    omega
  · have hp5 : ∀ p ∈ P, p.Prime ∧ 5 ≤ p := by
      intro p hp
      obtain ⟨a,b⟩ := pp p hp
      have c : p ≠ 3 := fun e => h (e ▸ hp)
      have d : p ≠ 4 := by rintro rfl; norm_num at a
      exact ⟨a,by omega⟩
    have dm := deficit_mod_three P hp5 B T D k rfl rfl (by omega) dv hb
    have dg : k = 2 → 5 ≤ D := by
      intro htwo
      have dneq : ¬ 3 ∣ D := fun h => by
        have := (dm h).1
        omega
      omega
    have g := h1 P ne hp5
    dsimp only at g
    rw [← ek, ← es] at g
    refine g hk d3 dg dm dt dv cop large ?_ sp
    intro U hu q hq least
    have q5 := (hp5 q (mem_sdiff.mp hq).1).2
    refine And.intro (next_bound P s k large eqn U hu q hq least q5) ?_
    refine prefix_window P s k large eqn (fun p => if p % 3 = 1 then p-2 else p-3)
      3 (by decide) cube_factor ?_ U hu q hq least q5 (by split <;> omega)
    exact fun p hp hp5' r hr hpr => cube_gap p r (pr p hp).1 (pr r hr).1 hp5' hpr

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a215486.main := by
  intro h1 h2 n hn
  unfold OMA.S_oeis_a215486.a
  constructor
  · intro hz
    by_contra! bad
    obtain ⟨ne,np⟩ := bad
    have hd := Nat.dvd_of_mod_eq_zero hz
    have hc : n.Coprime n.totient :=
      ((Nat.coprime_self_sub_right hn).mpr (Nat.coprime_one_right n)).coprime_dvd_right hd
    have hn2 : 2 < n := by
      have : n ≠ 2 := fun e => np (e ▸ Nat.prime_two)
      omega
    have sq : Squarefree n := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp dv
      have h : p ∣ (p*p).totient := by
        rw [Nat.totient_mul_of_prime_of_dvd hp dvd_rfl]
        exact dvd_mul_right _ _
      have c := Nat.dvd_gcd ((dvd_mul_right p p).trans dv)
        (h.trans (Nat.totient_dvd_of_dvd dv))
      rw [hc.gcd_eq_one] at c
      exact hp.not_dvd_one c
    obtain ⟨k,hk⟩ := hd
    have k2 : 2 ≤ k := by
      have h0 : k ≠ 0 := by rintro rfl; simp at hk; omega
      have hne : k ≠ 1 := by
        rintro rfl
        rw [mul_one] at hk
        exact np ((Nat.totient_eq_iff_prime hn).mp hk.symm)
      omega
    have pp : ∀ p ∈ n.primeFactors, p.Prime ∧ 3 ≤ p := by
      intro p hp
      obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
      refine ⟨pr, ?_⟩
      have : p ≠ 2 := by
        rintro rfl
        have c := Nat.dvd_gcd dv (even_iff_two_dvd.mp (Nat.totient_even hn2))
        rw [hc.gcd_eq_one] at c
        exact Nat.prime_two.not_dvd_one c
      have := pr.two_le
      omega
    have prod := Nat.prod_primeFactors_of_squarefree sq
    have eqn : (∏ p ∈ n.primeFactors, p) = k * (∏ p ∈ n.primeFactors, (p-1)) + 1 := by
      have ht := Nat.totient_eq_div_primeFactors_mul n
      rw [prod, Nat.div_self hn, one_mul] at ht
      rw [prod, ← ht, mul_comm k, ← hk, Nat.sub_add_cancel hn]
    have non : n.primeFactors.Nonempty := by
      by_contra! e
      rw [e, prod_empty] at prod
      omega
    let s := n.primeFactors.max' non
    have sm : s ∈ n.primeFactors := max'_mem _ _
    have large : ∀ p ∈ n.primeFactors.erase s, p < s := by
      intro p hp
      obtain ⟨e,m⟩ := mem_erase.mp hp
      exact lt_of_le_of_ne (le_max' _ _ m) e
    have rem : (n.primeFactors.erase s).Nonempty := by
      by_contra! e
      have f := prod_erase_mul n.primeFactors (fun x => x) sm
      rw [e, prod_empty, one_mul, prod] at f
      exact np (f ▸ (pp s sm).1)
    exact exclude h1 h2 _ s k rem large k2 (by rw [insert_erase sm]; exact pp)
      (by rw [insert_erase sm]; exact eqn)
  · rintro (rfl | hp)
    · simp
    · rw [Nat.totient_prime hp, Nat.mod_self]

end OMA.R_oeis_a215486_R3
