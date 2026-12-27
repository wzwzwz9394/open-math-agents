import OMAReductions.R_oeis_a090086_R1

-- Reduction oeis-a090086.R1.H1.R1 of step oeis-a090086.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a090086_R1_H1_R1

/-!
A uniform argument for large bases. Set t to the integer square root of
the binary logarithm of n. Delete the prime divisors of n before selecting
a subsequence. There are still t primes left to use. Their entire product
is less than 2^(t*t), so every nonempty subproduct is small enough.

Sources for the two inputs still to be formalized are K. Matomäki,
Carmichael numbers in arithmetic progressions, J. Aust. Math. Soc. 94
(2013), 268–275, https://doi.org/10.1017/S1446788712000547,
Section 3 up to the exponent estimate, and Lemma 4 respectively.

For the prime supply take the auxiliary residue 1 modulo 3 and the
paper's x = t^20 = exp(y^(1+δ)), with 1+δ < θ < 2 as in that proof.
The set P₀ has more than x^(1/5) primes below or equal to x, outside
the factors of L. Its primes are 1+k*d for d dividing L, with k
coprime to L. The bounds on the number of factors give log L of
order y^θ, so x < L eventually. The lcm of q-1 for q dividing L
is exp(O(y)). Taking this for e and rounding log₂ L up to s gives
e*(s+1) < t eventually. The second input uses the coarser bound
e*(1+s) on the length of a product-one-free sequence.
-/

open Finset

/-- Combine congruences over the distinct primes in a finite set. -/
lemma all_moduli {u v : ℕ} {T : Finset ℕ} (hp : ∀ q ∈ T, q.Prime)
    (h : ∀ q ∈ T, u ≡ v [MOD q]) : u ≡ v [MOD ∏ q ∈ T, q] := by
  induction T using Finset.induction_on with
  | empty => simp [Nat.ModEq,Nat.mod_one]
  | @insert p T hpt ih =>
    rw [prod_insert hpt]
    have hp' := hp p (mem_insert_self ..)
    have hT (q) (hq : q ∈ T) := hp q (mem_insert_of_mem hq)
    have hc : p.Coprime (∏ q ∈ T, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes hp' (hT q hq)).mpr (by rintro rfl; contradiction)
    exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨h p (mem_insert_self ..), ih hT (fun q hq => h q (mem_insert_of_mem hq))⟩

lemma two_power (P : Finset ℕ) (hp : ∀ q ∈ P, q.Prime) :
    2^P.card ≤ ∏ q ∈ P, q := by
  rw [←prod_const]
  exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun q h => (hp q h).two_le)

/-- At most the binary logarithm of the base is lost in the deletion step. -/
lemma delete_divisors {n : ℕ} (hn : n ≠ 0) (P : Finset ℕ) :
    P.card ≤ (P \ n.primeFactors).card + Nat.log 2 n := by
  have hc := two_power n.primeFactors (fun _ h => (Nat.mem_primeFactors.mp h).1)
  have hdiv := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) n.prod_primeFactors_dvd
  have hle := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hn).mpr (hc.trans hdiv)
  have hh := card_sdiff_add_card_inter P n.primeFactors
  have hi : (P ∩ n.primeFactors).card ≤ n.primeFactors.card := card_le_card inter_subset_right
  omega

/-- The common progression supplies the second modulus for the whole product. -/
lemma restore_factor {T : Finset ℕ} {k L : ℕ}
    (hk : k.Coprime L) (h₁ : ∀ q ∈ T, q ≡ 1 [MOD k])
    (h₂ : (∏ q ∈ T, q) ≡ 1 [MOD L]) :
    (∏ q ∈ T, q) ≡ 1 [MOD k*L] := by
  apply (Nat.modEq_and_modEq_iff_modEq_mul hk).mp
  refine ⟨?_,h₂⟩
  have hh : (∏ q ∈ T, q) ≡ (∏ _q ∈ T, 1) [MOD k] := Nat.ModEq.prod h₁
  simpa using hh

/-- Apply Fermat at each prime and combine the resulting congruences. -/
lemma universal_power {n k L : ℕ} {T : Finset ℕ} (hT : T.Nonempty)
    (hp : ∀ q ∈ T, q.Prime) (hn : ∀ q ∈ T, n.Coprime q)
    (hs : ∀ q ∈ T, q - 1 ∣ k*L)
    (hh : (∏ q ∈ T, q) ≡ 1 [MOD k*L]) :
    let m := ∏ q ∈ T, q
    n^(m-1) % m = 1 := by
  let m := ∏ q ∈ T, q
  have hm : 1 < m := lt_of_lt_of_le (one_lt_pow₀ (by decide : 1 < (2:ℕ))
    (card_pos.mpr hT).ne') (two_power T hp)
  have hd : k*L ∣ m-1 := (Nat.modEq_iff_dvd' hm.le).mp hh.symm
  have H : n^(m-1) ≡ 1 [MOD m] := by
    apply all_moduli hp
    intro q hq
    obtain ⟨a,ha⟩ := (hs q hq).trans hd
    rw [ha,pow_mul]
    simpa using (Nat.ModEq.pow a (Nat.ModEq.pow_card_sub_one_eq_one (hp q hq) (hn q hq)))
  exact Eq.trans H (Nat.mod_eq_of_lt hm)

/-- No singleton works since all the primes are strictly below L. -/
lemma composite {T : Finset ℕ} {L : ℕ} (hT : T.Nonempty)
    (hp : ∀ q ∈ T, q.Prime) (hl : ∀ q ∈ T, q < L)
    (hc : (∏ q ∈ T, q) ≡ 1 [MOD L]) : ¬(∏ q ∈ T, q).Prime := by
  intro hm
  obtain ⟨q,hq⟩ := hT
  have hq1 := (hp _ hq).one_lt
  have hd : q ∣ ∏ q ∈ T, q := dvd_prod_of_mem (fun q => q) hq
  have he := (hm.eq_one_or_self_of_dvd q hd).resolve_left hq1.ne'
  rw [←he] at hc
  have ql := hl q hq
  change q % L = 1 % L at hc
  rw [Nat.mod_eq_of_lt ql,Nat.mod_eq_of_lt (hq1.trans ql)] at hc
  exact hq1.ne' hc

lemma product_bound {t n : ℕ} {T : Finset ℕ} (ht : T.card ≤ t) (hne : T.Nonempty)
    (hx : ∀ q ∈ T, q < 2^t) (hn : 2^(t*t) ≤ n) : ∏ q ∈ T, q < n := by
  have hb : ∏ q ∈ T, q ≤ (2^t-1)^T.card := by
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun q hq => Nat.le_sub_one_of_lt (hx q hq))
  calc
    _ ≤ _ := hb
    _ < (2^t)^T.card := Nat.pow_lt_pow_left (Nat.sub_lt (by positivity) (by decide))
      (card_pos.mpr hne).ne'
    _ ≤ (2^t)^t := Nat.pow_le_pow_right (by positivity) ht
    _ ≤ n := by rwa [← pow_mul]

lemma scale {N n : ℕ} (hn : 2^(N*N) ≤ n) :
    ∃ t ≥ N, 2^(t*t) ≤ n ∧ Nat.log 2 n < (t+1)^2 := by
  have hn' : n ≠ 0 := (lt_of_lt_of_le (by positivity : 0 < 2^(N*N)) hn).ne'
  let v := Nat.log 2 n
  have hi : N*N ≤ v := (Nat.le_log_iff_pow_le (by decide) hn').mpr hn
  refine ⟨v.sqrt,?_,(Nat.le_log_iff_pow_le (by decide) hn').mp (Nat.sqrt_le v),?_⟩
  · exact le_of_not_gt (fun h => (not_lt_of_ge hi) (Nat.sqrt_lt.mp h))
  · rw [sq]
    exact Nat.lt_succ_sqrt v

/-- A supply of primes of the form 1 + k*d for d dividing L. The exponent e
and the binary size s of L have small product relative to the scale t. -/
def H1 : Prop :=
  ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
    ∃ L k e s : ℕ, ∃ P : Finset ℕ,
      1 < L ∧ k.Coprime L ∧ 0 < e ∧ L ≤ 2^s ∧ e*(s+1) < t ∧
      (∀ u : ℕ, u.Coprime L → u^e ≡ 1 [MOD L]) ∧
      (t+1)^2 + t ≤ P.card ∧
      ∀ q ∈ P, q.Prime ∧ q < 2^t ∧ q < L ∧ q.Coprime L ∧
        q ≡ 1 [MOD k] ∧ q-1 ∣ k*L

/-- A coarse Davenport bound. Indices are distinct but group values may repeat. -/
def H2 : Prop :=
  ∀ (G : Type) [CommGroup G] [Fintype G] (e s : ℕ),
    0 < e → (∀ g : G, g^e = 1) → Fintype.card G ≤ 2^s →
    ∀ (I : Finset ℕ) (f : ℕ → G), e*(s+1) < I.card →
      ∃ T ⊆ I, T.Nonempty ∧ ∏ q ∈ T, f q = 1

/-- Apply the finite group bound to residues, keeping the primes as indices. -/
lemma select_product (hD : H2) {L e s : ℕ} (hL : 1 < L)
    (he : 0 < e) (hs : L ≤ 2^s) (hl : ∀ u : ℕ, u.Coprime L → u^e ≡ 1 [MOD L])
    (I : Finset ℕ) (hc : ∀ q ∈ I, q.Coprime L) (hi : e*(s+1) < I.card) :
    ∃ T ⊆ I, T.Nonempty ∧ (∏ q ∈ T, q) ≡ 1 [MOD L] := by
  let _ : NeZero L := ⟨by omega⟩
  let f (q : ℕ) : (ZMod L)ˣ :=
    if h : q.Coprime L then ZMod.unitOfCoprime q h else 1
  have hexp (u : (ZMod L)ˣ) : u^e = 1 := by
    apply Units.ext
    have hu := hl _ (ZMod.val_coe_unit_coprime u)
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, ZMod.natCast_zmod_val,Nat.cast_one] at hu
    simpa only [Units.val_pow_eq_pow_val,Units.val_one] using hu
  have hcard : Fintype.card (ZMod L)ˣ ≤ 2^s := by
    rw [ZMod.card_units_eq_totient]
    exact (Nat.totient_le L).trans hs
  obtain ⟨T,hT,ht,hprod⟩ := hD _ e s he hexp hcard I f hi
  refine ⟨T,hT,ht,?_⟩
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_prod,Nat.cast_one]
  have hh := congrArg (fun u : (ZMod L)ˣ => (u : ZMod L)) hprod
  simp only [Units.coe_prod,Units.val_one] at hh
  rw [←hh]
  apply prod_congr rfl
  intro q hq
  unfold f
  rw [dif_pos (hc q (hT hq)),ZMod.coe_unitOfCoprime]

/-- Neither primality assumption on the neighbors of the base is needed. -/
lemma all_bases (hsupply : H1) (hD : H2) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ m : ℕ, 1 < m ∧ m < n ∧ ¬m.Prime ∧ n^(m-1) % m = 1 := by
  obtain ⟨t₀,h₀⟩ := hsupply
  refine ⟨2^(t₀*t₀),?_⟩
  intro n hn
  have hn' : n ≠ 0 := (lt_of_lt_of_le (by positivity : 0 < 2^(t₀*t₀)) hn).ne'
  obtain ⟨t,ht,hlow,hhigh⟩ := scale hn
  obtain ⟨L,k,e,s,P,hL,hk,he,hs,het,hexp,hsize,hP⟩ := h₀ t ht
  have hleft : t ≤ (P \ n.primeFactors).card := by
    have hd := delete_divisors hn' P
    omega
  obtain ⟨I,hI,hic⟩ := exists_subset_card_eq hleft
  have hip (q) (hq : q ∈ I) := (mem_sdiff.mp (hI hq)).1
  obtain ⟨T,hT,hne,hprod⟩ := select_product hD hL he hs hexp I
    (fun q hq => (hP q (hip _ hq)).2.2.2.1) (by omega)
  have htP (q) (hq : q ∈ T) := hP q (hip q (hT hq))
  have hp (q) (hq : q ∈ T) := (htP q hq).1
  have hc (q) (hq : q ∈ T) : n.Coprime q := by
    apply Nat.Coprime.symm
    apply (hp q hq).coprime_iff_not_dvd.mpr
    intro hd
    exact (mem_sdiff.mp (hI (hT hq))).2 (Nat.mem_primeFactors.mpr ⟨hp q hq,hd,hn'⟩)
  refine ⟨∏ q ∈ T, q,?_,?_,?_,?_⟩
  · exact lt_of_lt_of_le (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (card_pos.mpr hne).ne')
      (two_power T hp)
  · exact product_bound ((card_le_card hT).trans_eq hic) hne
      (fun q hq => (htP q hq).2.1) hlow
  · exact composite hne hp (fun q hq => (htP q hq).2.2.1) hprod
  · exact universal_power hne hp hc (fun q hq => (htP q hq).2.2.2.2.2)
      (restore_factor hk (fun q hq => (htP q hq).2.2.2.2.1) hprod)

theorem main : H1 → H2 → OMA.R_oeis_a090086_R1.H1 := by
  intro h₁ h₂
  obtain ⟨N,hN⟩ := all_bases h₁ h₂
  exact ⟨N, fun p hp _ _ => hN (p+1) (Nat.le_succ_of_le hp)⟩

end OMA.R_oeis_a090086_R1_H1_R1
