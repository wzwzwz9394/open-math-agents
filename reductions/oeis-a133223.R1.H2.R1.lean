import OMAReductions.R_oeis_a133223_R1

-- Reduction oeis-a133223.R1.H2.R1 of step oeis-a133223.R1.H2
-- Credit: @dchaplinsky

namespace OMA.R_oeis_a133223_R1_H2_R1

/- OEIS A133223, Chai Wah Wu, first conjecture (digits 2 and 3).
For each length and exponent a sufficiently short prefix distinguishes
all perfect powers. Excluding squares by the last digit, and cubes in
four residue classes by the digit sum, gives two counts to compare with
all prime powers, as in von Mangoldt weighted prime searches.
For sums from 151 through 300 we instead give explicit Lucas certificates. -/

theorem drop23 (q r : ℕ) :
    Nat.digits 10 (q / 10^r) = (Nat.digits 10 q).drop r := by
  induction r generalizing q with
  | zero => simp
  | succ r ih =>
    by_cases hq : q = 0
    · simp [hq]
    rw [pow_succ', ← Nat.div_div_eq_div_mul, ih,
      Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hq, List.drop_succ_cons]

theorem prefix23 {q k : ℕ} (h : ∀ d ∈ Nat.digits 10 q, d = 2 ∨ d = 3)
    (hk : k ≤ (Nat.digits 10 q).length) :
    let p := q / 10^((Nat.digits 10 q).length-k)
    (Nat.digits 10 p).length = k ∧ ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 := by
  dsimp only
  rw [drop23, List.length_drop]
  exact ⟨by omega, fun d hd => h d (List.mem_of_mem_drop hd)⟩

theorem cover23 (k : ℕ) :
    ∃ W : Finset ℕ, W.card ≤ 2^k ∧ ∀ q : ℕ, (Nat.digits 10 q).length = k →
      (∀ d ∈ Nat.digits 10 q, d = 2 ∨ d = 3) → q ∈ W := by
  induction k with
  | zero =>
    refine ⟨{0}, by simp, ?_⟩
    intro q hq _
    have he := Nat.ofDigits_digits 10 q
    rw [List.length_eq_zero_iff.mp hq, Nat.ofDigits_nil] at he
    exact Finset.mem_singleton.mpr he.symm
  | succ k ih =>
    obtain ⟨W,hw,hm⟩ := ih
    refine ⟨W.image (fun x => 2 + 10*x) ∪ W.image (fun x => 3 + 10*x), ?_, ?_⟩
    · apply (Finset.card_union_le _ _).trans
      rw [pow_succ, Nat.mul_two]
      exact Nat.add_le_add (Finset.card_image_le.trans hw) (Finset.card_image_le.trans hw)
    intro q hq hd
    have hn : q ≠ 0 := by intro e; simp [e] at hq
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn] at hq hd
    have hmem : q / 10 ∈ W :=
      hm _ (Nat.succ.inj hq) (fun d h => hd d (List.mem_cons_of_mem _ h))
    have he := Nat.mod_add_div q 10
    rcases hd _ List.mem_cons_self with h | h <;> rw [h] at he
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨_, hmem, he⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨_, hmem, he⟩))


/-- Adjacent powers above the threshold cannot share a block of width 10^j. -/
theorem prefix_gap {x y e i j : ℕ} (he : 1 ≤ e) (hji : j * e ≤ i * (e-1))
    (hx : 10^i ≤ x^e) (hy : 10^i ≤ y^e) (hq : x^e / 10^j = y^e / 10^j) :
    x^e = y^e := by
  have strict (a b : ℕ) (hab : a < b) (ha : 10^i ≤ a^e) :
      a^e / 10^j < b^e / 10^j := by
    have hstep : 10^j ≤ a^(e-1) := by
      apply (Nat.pow_le_pow_iff_left (show e ≠ 0 by omega)).mp
      calc
        (10^j)^e = 10^(j*e) := (pow_mul _ _ _).symm
        _ ≤ 10^(i*(e-1)) := Nat.pow_le_pow_right (by decide) hji
        _ = (10^i)^(e-1) := pow_mul _ _ _
        _ ≤ (a^e)^(e-1) := Nat.pow_le_pow_left ha _
        _ = (a^(e-1))^e := by rw [← pow_mul, ← pow_mul, Nat.mul_comm e]
    have hfact (z : ℕ) : z^e = z^(e-1) * z := by
      rw [← pow_succ, Nat.sub_add_cancel he]
    have hgap : a^e + 10^j ≤ b^e := by
      calc
        a^e + 10^j ≤ a^e + a^(e-1) := Nat.add_le_add_left hstep _
        _ = a^(e-1) * (a+1) := by rw [hfact a, Nat.mul_succ]
        _ ≤ b^(e-1) * b := Nat.mul_le_mul (Nat.pow_le_pow_left hab.le _) hab
        _ = b^e := (hfact b).symm
    have hdiv := Nat.div_le_div_right (c := 10^j) hgap
    rw [Nat.add_div_right _ (by positivity)] at hdiv
    exact hdiv
  rcases lt_trichotomy x y with h | h | h
  · exact (strict x y h hx).ne hq |>.elim
  · rw [h]
  · exact (strict y x h hy).ne hq.symm |>.elim

/-- A square cannot end in 3. A cube has digit sum 0, 1 or 8 modulo 9. -/
theorem exponent_gap {s q p e : ℕ} (hn : ¬ 3 ∣ s) (hes : (Nat.digits 10 q).sum = s - 3)
    (hs : 3 ≤ s) (hpow : p^e = 10*q+3) (he : 2 ≤ e) :
    3 ≤ e ∧ ((s % 9 ≠ 1 ∧ s % 9 ≠ 8) → 5 ≤ e) := by
  have nonsquare (z : ℕ) : z^2 ≠ 10*q+3 := by
    have bad : ∀ r : Fin 10, r.val^2 % 10 ≠ 3 := by decide
    have h : (z%10)^2 % 10 ≠ 3 := bad ⟨z%10, by omega⟩
    rw [← Nat.pow_mod] at h
    intro hz
    rw [hz] at h
    omega
  have h₂ : e ≠ 2 := by
    rintro rfl
    exact nonsquare p hpow
  have h₄ : e ≠ 4 := by
    rintro rfl
    apply nonsquare (p^2)
    rw [← pow_mul]
    exact hpow
  refine ⟨by omega, ?_⟩
  intro hres
  by_contra! hlt
  have h₃ : e = 3 := by omega
  subst e
  have cubes : ∀ r : Fin 9, r.val^3 % 9 = 0 ∨ r.val^3 % 9 = 1 ∨ r.val^3 % 9 = 8 :=
    by decide
  have hc : (p%9)^3 % 9 = 0 ∨ (p%9)^3 % 9 = 1 ∨ (p%9)^3 % 9 = 8 :=
    cubes ⟨p%9, by omega⟩
  rw [← Nat.pow_mod, hpow] at hc
  have hm := Nat.modEq_nine_digits_sum q
  rw [hes, Nat.ModEq] at hm
  omega

theorem size23 (s q : ℕ) (hs : 150 < s) (hd : ∀ d ∈ Nat.digits 10 q, d = 2 ∨ d = 3)
    (ht : (Nat.digits 10 q).sum = s - 3) :
    let l := (Nat.digits 10 q).length
    2*l + 3 ≤ s ∧ s ≤ 3*l + 3 ∧ 10^l ≤ 10*q+3 ∧ 10*q+3 < 10^(l+1) := by
  have hh (ds : List ℕ) (h : ∀ d ∈ ds, d = 2 ∨ d = 3) :
      2 * ds.length ≤ ds.sum ∧ ds.sum ≤ 3 * ds.length := by
    induction ds with
    | nil => simp
    | cons d l ih =>
      have := ih (fun x hx => h _ (List.mem_cons_of_mem _ hx))
      have := h d List.mem_cons_self
      rw [List.sum_cons,List.length_cons]
      omega
  have := hh _ hd
  have hq : q ≠ 0 := by
    rintro rfl
    simp at ht
    omega
  refine ⟨by omega,by omega,(Nat.base_pow_length_digits_le 10 q (by decide) hq).trans
    (Nat.le_add_right _ _),?_⟩
  rw [pow_succ]
  have := Nat.lt_base_pow_length_digits (b := 10) (m := q) (by decide)
  omega

theorem upper_exponent {s l p e : ℕ} (hs : 2*l+3 ≤ s) (hp : p.Prime)
    (h : p^e < 10^(l+1)) : e < 2*s := by
  have hu : 2^e < 2^(2*s) := calc
    _ ≤ p^e := Nat.pow_le_pow_left hp.two_le _
    _ < 10^(l+1) := h
    _ ≤ (2^4)^(l+1) := Nat.pow_le_pow_left (by decide) _
    _ ≤ 2^(2*s) := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
  exact lt_of_not_ge (fun hn => hu.not_ge (Nat.pow_le_pow_right (by decide) hn))

theorem prefix_size {s l r e : ℕ} (hs : 150 < s)
    (hl : 2*l+3 ≤ s) (hu : s ≤ 3*l+3)
    (hr : r = 3 ∨ r = 5) (he : r ≤ e) :
    let k := s/(2*r) + 2
    k ≤ l ∧ (l - k + 1) * e ≤ l * (e-1) := by
  intro k
  have hk : k ≤ l := by rcases hr with rfl|rfl <;> unfold k <;> omega
  have h1 : l ≤ (k-1)*r := by rcases hr with rfl|rfl <;> unfold k <;> omega
  have h2 := h1.trans (Nat.mul_le_mul_left _ he)
  have he1 : 1 ≤ e := by omega
  refine ⟨hk, ?_⟩
  rw [add_mul, Nat.sub_mul, Nat.mul_sub, one_mul, mul_one]
  rw [Nat.sub_mul, one_mul] at h2
  have := Nat.mul_le_mul_right e hk
  omega

/-- Count by exponent, length and a prefix of s/(2r)+2 decimal digits.
No two distinct powers can share the same data. The bound is uniform
over all finite sets, with no counting hypothesis on the primes. -/
theorem composite_bound (s r : ℕ) (hs : 150 < s) (hn : ¬ 3 ∣ s)
    (hr : r = 3 ∨ r = 5) (ht : r = 5 → s % 9 ≠ 1 ∧ s % 9 ≠ 8)
    (A : Finset ℕ) (hA : ∀ q ∈ A, IsPrimePow (10*q+3) ∧ ¬ (10*q+3).Prime ∧
        (∀ d ∈ Nat.digits 10 q, d = 2 ∨ d = 3) ∧ (Nat.digits 10 q).sum = s - 3) :
    A.card ≤ (2*s) * ((s+1) * 2^(s/(2*r)+2)) := by
  classical
  let k := s/(2*r)+2
  let l := fun q : ℕ => (Nat.digits 10 q).length
  have hpow : ∀ q ∈ A, ∃ p e : ℕ, Nat.Prime p ∧ r ≤ e ∧ p^e = 10*q+3 := by
    intro q hq
    obtain ⟨hm,hc,_,hb⟩ := hA q hq
    obtain ⟨p,e,hp,he,hpe⟩ := (isPrimePow_nat_iff _).mp hm
    have he2 : 2 ≤ e := by
      by_contra! h
      rw [show e=1 by omega, pow_one] at hpe
      exact hc (hpe ▸ hp)
    obtain ⟨ha,hb'⟩ := exponent_gap hn hb (by omega) hpe he2
    exact ⟨p,e,hp,hr.elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hb' (ht h)),hpe⟩
  choose! p e hp he hm using hpow
  obtain ⟨W,hW,hmem⟩ := cover23 k
  let f := fun q : ℕ => (e q, l q, q / 10^(l q - k))
  have hcard : A.card ≤ ((Finset.range (2*s)) ×ˢ ((Finset.range (s+1)) ×ˢ W)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro q hq
      obtain ⟨_,_,hd,htq⟩ := hA q hq
      obtain ⟨hl,hu,_,hb⟩ := size23 s q hs hd htq
      have hk := (prefix_size hs hl hu hr (he q hq)).1
      obtain ⟨h1,h2⟩ := prefix23 hd hk
      have hb' : (p q)^(e q) < 10^(l q+1) := (hm q hq).trans_lt hb
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (upper_exponent hl (hp q hq) hb'),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by change (Nat.digits 10 q).length < s+1; omega),hmem _ h1 h2⟩⟩
    intro a ha b hb hab
    obtain ⟨hex,hL,hpref⟩ := (show e a = e b ∧ l a = l b ∧
       a / 10^(l a-k) = b / 10^(l b-k) by simpa [f] using hab)
    obtain ⟨_,_,hda,hsa⟩ := hA a ha
    obtain ⟨_,_,hdb,hsb⟩ := hA b hb
    obtain ⟨hl,hu,hx,_⟩ := size23 s a hs hda hsa
    have hy : 10^(l b) ≤ 10*b+3 := (size23 s b hs hdb hsb).2.2.1
    have hj := (prefix_size hs hl hu hr (he a ha)).2
    have he1 : 1 ≤ e a := by have := he a ha; omega
    have hpa := hm a ha
    have hpb := hm b hb
    rw [← hex] at hpb
    rw [← hL] at hpref hy
    have div10 (q j : ℕ) : (10*q+3)/10^(j+1) = q/10^j := by
      rw [pow_succ', ← Nat.div_div_eq_div_mul, show (10*q+3)/10 = q by omega]
    have eq := prefix_gap (x := p a) (y := p b) he1 hj (hx.trans_eq hpa.symm)
      (hy.trans_eq hpb.symm) (by rw [hpa,hpb,div10,div10]; exact hpref)
    omega
  rw [Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range] at hcard
  exact hcard.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hW))

theorem poly_bound (s : ℕ) (hs : 300 ≤ s) :
    2*s*(s+1)*8 < 2^(s/12) := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases h : s < 312
    · interval_cases s <;> decide
    have hu := ih (s-12) (by omega) (by omega)
    rw [show s/12 = (s-12)/12+1 by omega, pow_succ]
    apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right hu (by decide : 0 < 2))
    have ht : 299*(s-12) ≤ (s-12)*(s-12) := Nat.mul_le_mul_right _ (by omega)
    have hss : s = (s-12)+12 := by omega
    nth_rw 1 [hss]
    nth_rw 2 [hss]
    nlinarith

theorem exp_bound (s r : ℕ) (hs : 300 ≤ s) (hr : r = 3 ∨ r = 5) :
    (2*s) * ((s+1) * 2^(s/(2*r)+2)) < 2^(if r = 3 then s/4 else s/5) := by
  have he : s/12 + s/(2*r) ≤ (if r = 3 then s/4 else s/5) := by
    rcases hr with rfl|rfl <;> norm_num <;> omega
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) he)
  rw [pow_add, pow_add, mul_comm (2^(s/(2*r))) (2^2), ← mul_assoc, ← mul_assoc]
  apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (by decide)) (poly_bound s hs)

theorem power_to_prime (s r : ℕ) (hs : 300 < s) (hn : ¬ 3 ∣ s)
    (hr : r = 3 ∨ r = 5) (ht : r = 5 → s % 9 ≠ 1 ∧ s % 9 ≠ 8)
    (A : Finset ℕ) (hcard : 2^(if r = 3 then s/4 else s/5) ≤ A.card)
    (hA : ∀ q ∈ A, IsPrimePow (10*q+3) ∧ (∀ d ∈ Nat.digits 10 q, d = 2 ∨ d = 3) ∧
        (Nat.digits 10 q).sum = s - 3) :
    ∃ q : ℕ, (10*q+3).Prime ∧ (∀ d ∈ Nat.digits 10 q, d = 2 ∨ d = 3) ∧
        (Nat.digits 10 q).sum = s - 3 := by
  by_contra hf
  have hc := composite_bound s r (by omega) hn hr ht A (by
    intro q hq
    obtain ⟨hpp,hd,htq⟩ := hA q hq
    exact ⟨hpp,fun hp => hf ⟨q,hp,hd,htq⟩,hd,htq⟩)
  exact (exp_bound s r hs.le hr).not_ge (hcard.trans hc)

theorem digit_witness (s q p : ℕ) (hp : p.Prime)
    (h : 10*q+3 = p ∧ ((Nat.digits 10 q).all (fun d => d == 2 || d == 3)) = true ∧
        (Nat.digits 10 q).sum = s-3) :
    ∃ q : ℕ, (10*q+3).Prime ∧ (∀ d ∈ Nat.digits 10 q, d = 2 ∨ d = 3) ∧
        (Nat.digits 10 q).sum = s - 3 := by
  obtain ⟨rfl,hd,hs⟩ := h
  exact ⟨q,hp,fun d hm => by simpa using List.all_eq_true.mp hd d hm,hs⟩
/- Lucas certificates use Mathlib.NumberTheory.LucasPrimality (Bolton Bailey).
The modular lifting technique also occurs in the OMA proof of oeis-a187553.R1.H1. -/

theorem lower_power (p a e t : ℕ) (h : e < 2^t) :
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1%p)
      (fun _ g i => let x := g (i/2); x*x*a^(i%2)%p) t e = a^e % p := by
  induction t generalizing e with
  | zero =>
    have : e = 0 := by simpa using h
    subst e
    simp
  | succ t ih =>
    rw [pow_succ] at h
    have hr := ih (e/2) (by omega)
    dsimp only
    rw [hr]
    have hmod := Nat.mod_modEq (a^(e/2)) p
    have eq := (hmod.mul hmod).mul_right (a^(e%2))
    rw [← pow_add, ← pow_add, show e/2+e/2+e%2 = e by omega] at eq
    exact eq

theorem lower_lucas (p t a : ℕ) (f : List ℕ)
    (hf : ∀ q ∈ f, Nat.Prime q)
    (hc : let r := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1%p)
            (fun _ g i => let x := g (i/2); x*x*a^(i%2)%p) t
          1 < p ∧ p < 2^t ∧ p-1 ∣ f.prod^50 ∧ r (p-1) = 1 ∧
          f.all (fun q => r ((p-1)/q) != 1) = true) :
    p.Prime := by
  obtain ⟨hp,hu,hd,hpow,hall⟩ := hc
  have hcast (e : ℕ) : (a : ZMod p)^e = 1 ↔ a^e % p = 1 := by
    rw [← Nat.cast_pow, ← (Nat.cast_one : ((1 : ℕ) : ZMod p) = 1),
      ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp]
  apply lucas_primality p (a : ZMod p)
  · rw [hcast, ← lower_power p a _ t (by omega)]
    exact hpow
  · intro q hq hdiv
    have hmem : q ∈ f := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun v hv => Nat.prime_iff.mp (hf v hv)) (hq.dvd_of_dvd_pow (hdiv.trans hd))
    have hle := Nat.div_le_self (p-1) q
    rw [Ne, hcast, ← lower_power p a _ t (by omega)]
    exact bne_iff_ne.mp (List.all_eq_true.mp hall q hmem)

private theorem prNil : ∀ q ∈ ([] : List ℕ), Nat.Prime q := by simp

private theorem prCons {x : ℕ} {l : List ℕ} (h : x.Prime) (hl : ∀ q ∈ l, Nat.Prime q) :
    ∀ q ∈ x :: l, Nat.Prime q := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact h
  exact hl _ hq

/- Recursive Lucas certificates in increasing order. The lists contain the
distinct prime factors of p−1 and each small leaf is checked directly. -/
private theorem pc0 : Nat.Prime 2 := by norm_num
private theorem pc1 : Nat.Prime 3 := by norm_num
private theorem pc2 : Nat.Prime 5 := by norm_num
private theorem pc3 : Nat.Prime 7 := by norm_num
private theorem pc4 : Nat.Prime 11 := by norm_num
private theorem pc5 : Nat.Prime 13 := by norm_num
private theorem pc6 : Nat.Prime 17 := by norm_num
private theorem pc7 : Nat.Prime 19 := by norm_num
private theorem pc8 : Nat.Prime 23 := by norm_num
private theorem pc9 : Nat.Prime 29 := by norm_num
private theorem pc10 : Nat.Prime 31 := by norm_num
private theorem pc11 : Nat.Prime 37 := by norm_num
private theorem pc12 : Nat.Prime 41 := by norm_num
private theorem pc13 : Nat.Prime 43 := by norm_num
private theorem pc14 : Nat.Prime 47 := by norm_num
private theorem pc15 : Nat.Prime 53 := by norm_num
private theorem pc16 : Nat.Prime 59 := by norm_num
private theorem pc17 : Nat.Prime 61 := by norm_num
private theorem pc18 : Nat.Prime 67 := by norm_num
private theorem pc19 : Nat.Prime 71 := by norm_num
private theorem pc20 : Nat.Prime 73 := by norm_num
private theorem pc21 : Nat.Prime 79 := by norm_num
private theorem pc22 : Nat.Prime 83 := by norm_num
private theorem pc23 : Nat.Prime 89 := by norm_num
private theorem pc24 : Nat.Prime 97 := by norm_num
private theorem pc25 : Nat.Prime 101 := by norm_num
private theorem pc26 : Nat.Prime 103 := by norm_num
private theorem pc27 : Nat.Prime 107 := by norm_num
private theorem pc28 : Nat.Prime 109 := by norm_num
private theorem pc29 : Nat.Prime 113 := by norm_num
private theorem pc30 : Nat.Prime 127 := by norm_num
private theorem pc31 : Nat.Prime 131 := by norm_num
private theorem pc32 : Nat.Prime 137 := by norm_num
private theorem pc33 : Nat.Prime 139 := by norm_num
private theorem pc34 : Nat.Prime 149 := by norm_num
private theorem pc35 : Nat.Prime 151 := by norm_num
private theorem pc36 : Nat.Prime 157 := by norm_num
private theorem pc37 : Nat.Prime 163 := by norm_num
private theorem pc38 : Nat.Prime 167 := by norm_num
private theorem pc39 : Nat.Prime 173 := by norm_num
private theorem pc40 : Nat.Prime 179 := by norm_num
private theorem pc41 : Nat.Prime 181 := by norm_num
private theorem pc42 : Nat.Prime 191 := by norm_num
private theorem pc43 : Nat.Prime 193 := by norm_num
private theorem pc44 : Nat.Prime 197 := by norm_num
private theorem pc45 : Nat.Prime 199 := by norm_num
private theorem pc46 : Nat.Prime 211 := by norm_num
private theorem pc47 : Nat.Prime 223 := by norm_num
private theorem pc48 : Nat.Prime 227 := by norm_num
private theorem pc49 : Nat.Prime 229 := by norm_num
private theorem pc50 : Nat.Prime 233 := by norm_num
private theorem pc51 : Nat.Prime 239 := by norm_num
private theorem pc52 : Nat.Prime 241 := by norm_num
private theorem pc53 : Nat.Prime 251 := by norm_num
private theorem pc54 : Nat.Prime 257 := by norm_num
private theorem pc55 : Nat.Prime 263 := by norm_num
private theorem pc56 : Nat.Prime 269 := by norm_num
private theorem pc57 : Nat.Prime 271 := by norm_num
private theorem pc58 : Nat.Prime 277 := by norm_num
private theorem pc59 : Nat.Prime 281 := by norm_num
private theorem pc60 : Nat.Prime 283 := by norm_num
private theorem pc61 : Nat.Prime 293 := by norm_num
private theorem pc62 : Nat.Prime 307 := by norm_num
private theorem pc63 : Nat.Prime 311 := by norm_num
private theorem pc64 : Nat.Prime 313 := by norm_num
private theorem pc65 : Nat.Prime 317 := by norm_num
private theorem pc66 : Nat.Prime 331 := by norm_num
private theorem pc67 : Nat.Prime 337 := by norm_num
private theorem pc68 : Nat.Prime 347 := by norm_num
private theorem pc69 : Nat.Prime 349 := by norm_num
private theorem pc70 : Nat.Prime 353 := by norm_num
private theorem pc71 : Nat.Prime 359 := by norm_num
private theorem pc72 : Nat.Prime 367 := by norm_num
private theorem pc73 : Nat.Prime 373 := by norm_num
private theorem pc74 : Nat.Prime 379 := by norm_num
private theorem pc75 : Nat.Prime 383 := by norm_num
private theorem pc76 : Nat.Prime 389 := by norm_num
private theorem pc77 : Nat.Prime 397 := by norm_num
private theorem pc78 : Nat.Prime 401 := by norm_num
private theorem pc79 : Nat.Prime 409 := by norm_num
private theorem pc80 : Nat.Prime 419 := by norm_num
private theorem pc81 : Nat.Prime 421 := by norm_num
private theorem pc82 : Nat.Prime 431 := by norm_num
private theorem pc83 : Nat.Prime 433 := by norm_num
private theorem pc84 : Nat.Prime 439 := by norm_num
private theorem pc85 : Nat.Prime 443 := by norm_num
private theorem pc86 : Nat.Prime 449 := by norm_num
private theorem pc87 : Nat.Prime 457 := by norm_num
private theorem pc88 : Nat.Prime 461 := by norm_num
private theorem pc89 : Nat.Prime 463 := by norm_num
private theorem pc90 : Nat.Prime 467 := by norm_num
private theorem pc91 : Nat.Prime 479 := by norm_num
private theorem pc92 : Nat.Prime 487 := by norm_num
private theorem pc93 : Nat.Prime 491 := by norm_num
private theorem pc94 : Nat.Prime 499 := by norm_num
private theorem pc95 : Nat.Prime 503 := by norm_num
private theorem pc96 : Nat.Prime 509 := by norm_num
private theorem pc97 : Nat.Prime 521 := by norm_num
private theorem pc98 : Nat.Prime 523 := by norm_num
private theorem pc99 : Nat.Prime 541 := by norm_num
private theorem pc100 : Nat.Prime 547 := by norm_num
private theorem pc101 : Nat.Prime 557 := by norm_num
private theorem pc102 : Nat.Prime 563 := by norm_num
private theorem pc103 : Nat.Prime 569 := by norm_num
private theorem pc104 : Nat.Prime 577 := by norm_num
private theorem pc105 : Nat.Prime 587 := by norm_num
private theorem pc106 : Nat.Prime 593 := by norm_num
private theorem pc107 : Nat.Prime 599 := by norm_num
private theorem pc108 : Nat.Prime 601 := by norm_num
private theorem pc109 : Nat.Prime 607 := by norm_num
private theorem pc110 : Nat.Prime 613 := by norm_num
private theorem pc111 : Nat.Prime 617 := by norm_num
private theorem pc112 : Nat.Prime 619 := by norm_num
private theorem pc113 : Nat.Prime 641 := by norm_num
private theorem pc114 : Nat.Prime 643 := by norm_num
private theorem pc115 : Nat.Prime 647 := by norm_num
private theorem pc116 : Nat.Prime 653 := by norm_num
private theorem pc117 : Nat.Prime 659 := by norm_num
private theorem pc118 : Nat.Prime 661 := by norm_num
private theorem pc119 : Nat.Prime 673 := by norm_num
private theorem pc120 : Nat.Prime 677 := by norm_num
private theorem pc121 : Nat.Prime 683 := by norm_num
private theorem pc122 : Nat.Prime 691 := by norm_num
private theorem pc123 : Nat.Prime 701 := by norm_num
private theorem pc124 : Nat.Prime 709 := by norm_num
private theorem pc125 : Nat.Prime 719 := by norm_num
private theorem pc126 : Nat.Prime 733 := by norm_num
private theorem pc127 : Nat.Prime 739 := by norm_num
private theorem pc128 : Nat.Prime 743 := by norm_num
private theorem pc129 : Nat.Prime 751 := by norm_num
private theorem pc130 : Nat.Prime 757 := by norm_num
private theorem pc131 : Nat.Prime 761 := by norm_num
private theorem pc132 : Nat.Prime 769 := by norm_num
private theorem pc133 : Nat.Prime 773 := by norm_num
private theorem pc134 : Nat.Prime 787 := by norm_num
private theorem pc135 : Nat.Prime 797 := by norm_num
private theorem pc136 : Nat.Prime 809 := by norm_num
private theorem pc137 : Nat.Prime 811 := by norm_num
private theorem pc138 : Nat.Prime 821 := by norm_num
private theorem pc139 : Nat.Prime 823 := by norm_num
private theorem pc140 : Nat.Prime 827 := by norm_num
private theorem pc141 : Nat.Prime 829 := by norm_num
private theorem pc142 : Nat.Prime 853 := by norm_num
private theorem pc143 : Nat.Prime 857 := by norm_num
private theorem pc144 : Nat.Prime 863 := by norm_num
private theorem pc145 : Nat.Prime 877 := by norm_num
private theorem pc146 : Nat.Prime 881 := by norm_num
private theorem pc147 : Nat.Prime 883 := by norm_num
private theorem pc148 : Nat.Prime 887 := by norm_num
private theorem pc149 : Nat.Prime 907 := by norm_num
private theorem pc150 : Nat.Prime 911 := by norm_num
private theorem pc151 : Nat.Prime 919 := by norm_num
private theorem pc152 : Nat.Prime 929 := by norm_num
private theorem pc153 : Nat.Prime 937 := by norm_num
private theorem pc154 : Nat.Prime 941 := by norm_num
private theorem pc155 : Nat.Prime 947 := by norm_num
private theorem pc156 : Nat.Prime 953 := by norm_num
private theorem pc157 : Nat.Prime 967 := by norm_num
private theorem pc158 : Nat.Prime 971 := by norm_num
private theorem pc159 : Nat.Prime 977 := by norm_num
private theorem pc160 : Nat.Prime 983 := by norm_num
private theorem pc161 : Nat.Prime 991 := by norm_num
private theorem pc162 : Nat.Prime 997 := by norm_num
private theorem pc163 : Nat.Prime 1009 :=
  lower_lucas _ 10 11 [2, 3, 7]
    (prCons pc0 (prCons pc1 (prCons pc3 prNil))) (by decide +kernel)
private theorem pc164 : Nat.Prime 1013 :=
  lower_lucas _ 10 3 [2, 11, 23]
    (prCons pc0 (prCons pc4 (prCons pc8 prNil))) (by decide +kernel)
private theorem pc165 : Nat.Prime 1019 :=
  lower_lucas _ 10 2 [2, 509]
    (prCons pc0 (prCons pc96 prNil)) (by decide +kernel)
private theorem pc166 : Nat.Prime 1021 :=
  lower_lucas _ 10 10 [2, 3, 5, 17]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc6 prNil)))) (by decide +kernel)
private theorem pc167 : Nat.Prime 1031 :=
  lower_lucas _ 11 14 [2, 5, 103]
    (prCons pc0 (prCons pc2 (prCons pc26 prNil))) (by decide +kernel)
private theorem pc168 : Nat.Prime 1033 :=
  lower_lucas _ 11 5 [2, 3, 43]
    (prCons pc0 (prCons pc1 (prCons pc13 prNil))) (by decide +kernel)
private theorem pc169 : Nat.Prime 1039 :=
  lower_lucas _ 11 3 [2, 3, 173]
    (prCons pc0 (prCons pc1 (prCons pc39 prNil))) (by decide +kernel)
private theorem pc170 : Nat.Prime 1051 :=
  lower_lucas _ 11 7 [2, 3, 5, 7]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 prNil)))) (by decide +kernel)
private theorem pc171 : Nat.Prime 1061 :=
  lower_lucas _ 11 2 [2, 5, 53]
    (prCons pc0 (prCons pc2 (prCons pc15 prNil))) (by decide +kernel)
private theorem pc172 : Nat.Prime 1063 :=
  lower_lucas _ 11 3 [2, 3, 59]
    (prCons pc0 (prCons pc1 (prCons pc16 prNil))) (by decide +kernel)
private theorem pc173 : Nat.Prime 1069 :=
  lower_lucas _ 11 6 [2, 3, 89]
    (prCons pc0 (prCons pc1 (prCons pc23 prNil))) (by decide +kernel)
private theorem pc174 : Nat.Prime 1087 :=
  lower_lucas _ 11 3 [2, 3, 181]
    (prCons pc0 (prCons pc1 (prCons pc41 prNil))) (by decide +kernel)
private theorem pc175 : Nat.Prime 1091 :=
  lower_lucas _ 11 2 [2, 5, 109]
    (prCons pc0 (prCons pc2 (prCons pc28 prNil))) (by decide +kernel)
private theorem pc176 : Nat.Prime 1093 :=
  lower_lucas _ 11 5 [2, 3, 7, 13]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc5 prNil)))) (by decide +kernel)
private theorem pc177 : Nat.Prime 1097 :=
  lower_lucas _ 11 3 [2, 137]
    (prCons pc0 (prCons pc32 prNil)) (by decide +kernel)
private theorem pc178 : Nat.Prime 1103 :=
  lower_lucas _ 11 5 [2, 19, 29]
    (prCons pc0 (prCons pc7 (prCons pc9 prNil))) (by decide +kernel)
private theorem pc179 : Nat.Prime 1117 :=
  lower_lucas _ 11 2 [2, 3, 31]
    (prCons pc0 (prCons pc1 (prCons pc10 prNil))) (by decide +kernel)
private theorem pc180 : Nat.Prime 1123 :=
  lower_lucas _ 11 2 [2, 3, 11, 17]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc6 prNil)))) (by decide +kernel)
private theorem pc181 : Nat.Prime 1129 :=
  lower_lucas _ 11 11 [2, 3, 47]
    (prCons pc0 (prCons pc1 (prCons pc14 prNil))) (by decide +kernel)
private theorem pc182 : Nat.Prime 1151 :=
  lower_lucas _ 11 17 [2, 5, 23]
    (prCons pc0 (prCons pc2 (prCons pc8 prNil))) (by decide +kernel)
private theorem pc183 : Nat.Prime 1153 :=
  lower_lucas _ 11 5 [2, 3]
    (prCons pc0 (prCons pc1 prNil)) (by decide +kernel)
private theorem pc184 : Nat.Prime 1171 :=
  lower_lucas _ 11 2 [2, 3, 5, 13]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc5 prNil)))) (by decide +kernel)
private theorem pc185 : Nat.Prime 1181 :=
  lower_lucas _ 11 7 [2, 5, 59]
    (prCons pc0 (prCons pc2 (prCons pc16 prNil))) (by decide +kernel)
private theorem pc186 : Nat.Prime 1193 :=
  lower_lucas _ 11 3 [2, 149]
    (prCons pc0 (prCons pc34 prNil)) (by decide +kernel)
private theorem pc187 : Nat.Prime 1201 :=
  lower_lucas _ 11 11 [2, 3, 5]
    (prCons pc0 (prCons pc1 (prCons pc2 prNil))) (by decide +kernel)
private theorem pc188 : Nat.Prime 1213 :=
  lower_lucas _ 11 2 [2, 3, 101]
    (prCons pc0 (prCons pc1 (prCons pc25 prNil))) (by decide +kernel)
private theorem pc189 : Nat.Prime 1217 :=
  lower_lucas _ 11 3 [2, 19]
    (prCons pc0 (prCons pc7 prNil)) (by decide +kernel)
private theorem pc190 : Nat.Prime 1223 :=
  lower_lucas _ 11 5 [2, 13, 47]
    (prCons pc0 (prCons pc5 (prCons pc14 prNil))) (by decide +kernel)
private theorem pc191 : Nat.Prime 1229 :=
  lower_lucas _ 11 2 [2, 307]
    (prCons pc0 (prCons pc62 prNil)) (by decide +kernel)
private theorem pc192 : Nat.Prime 1231 :=
  lower_lucas _ 11 3 [2, 3, 5, 41]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc12 prNil)))) (by decide +kernel)
private theorem pc193 : Nat.Prime 1237 :=
  lower_lucas _ 11 2 [2, 3, 103]
    (prCons pc0 (prCons pc1 (prCons pc26 prNil))) (by decide +kernel)
private theorem pc194 : Nat.Prime 1249 :=
  lower_lucas _ 11 7 [2, 3, 13]
    (prCons pc0 (prCons pc1 (prCons pc5 prNil))) (by decide +kernel)
private theorem pc195 : Nat.Prime 1259 :=
  lower_lucas _ 11 2 [2, 17, 37]
    (prCons pc0 (prCons pc6 (prCons pc11 prNil))) (by decide +kernel)
private theorem pc196 : Nat.Prime 1277 :=
  lower_lucas _ 11 2 [2, 11, 29]
    (prCons pc0 (prCons pc4 (prCons pc9 prNil))) (by decide +kernel)
private theorem pc197 : Nat.Prime 1279 :=
  lower_lucas _ 11 3 [2, 3, 71]
    (prCons pc0 (prCons pc1 (prCons pc19 prNil))) (by decide +kernel)
private theorem pc198 : Nat.Prime 1283 :=
  lower_lucas _ 11 2 [2, 641]
    (prCons pc0 (prCons pc113 prNil)) (by decide +kernel)
private theorem pc199 : Nat.Prime 1289 :=
  lower_lucas _ 11 6 [2, 7, 23]
    (prCons pc0 (prCons pc3 (prCons pc8 prNil))) (by decide +kernel)
private theorem pc200 : Nat.Prime 1291 :=
  lower_lucas _ 11 2 [2, 3, 5, 43]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc13 prNil)))) (by decide +kernel)
private theorem pc201 : Nat.Prime 1297 :=
  lower_lucas _ 11 10 [2, 3]
    (prCons pc0 (prCons pc1 prNil)) (by decide +kernel)
private theorem pc202 : Nat.Prime 1307 :=
  lower_lucas _ 11 2 [2, 653]
    (prCons pc0 (prCons pc116 prNil)) (by decide +kernel)
private theorem pc203 : Nat.Prime 1319 :=
  lower_lucas _ 11 13 [2, 659]
    (prCons pc0 (prCons pc117 prNil)) (by decide +kernel)
private theorem pc204 : Nat.Prime 1321 :=
  lower_lucas _ 11 13 [2, 3, 5, 11]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 prNil)))) (by decide +kernel)
private theorem pc205 : Nat.Prime 1327 :=
  lower_lucas _ 11 3 [2, 3, 13, 17]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc6 prNil)))) (by decide +kernel)
private theorem pc206 : Nat.Prime 1361 :=
  lower_lucas _ 11 3 [2, 5, 17]
    (prCons pc0 (prCons pc2 (prCons pc6 prNil))) (by decide +kernel)
private theorem pc207 : Nat.Prime 1367 :=
  lower_lucas _ 11 5 [2, 683]
    (prCons pc0 (prCons pc121 prNil)) (by decide +kernel)
private theorem pc208 : Nat.Prime 1373 :=
  lower_lucas _ 11 2 [2, 7]
    (prCons pc0 (prCons pc3 prNil)) (by decide +kernel)
private theorem pc209 : Nat.Prime 1381 :=
  lower_lucas _ 11 2 [2, 3, 5, 23]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc8 prNil)))) (by decide +kernel)
private theorem pc210 : Nat.Prime 1399 :=
  lower_lucas _ 11 13 [2, 3, 233]
    (prCons pc0 (prCons pc1 (prCons pc50 prNil))) (by decide +kernel)
private theorem pc211 : Nat.Prime 1409 :=
  lower_lucas _ 11 3 [2, 11]
    (prCons pc0 (prCons pc4 prNil)) (by decide +kernel)
private theorem pc212 : Nat.Prime 1423 :=
  lower_lucas _ 11 3 [2, 3, 79]
    (prCons pc0 (prCons pc1 (prCons pc21 prNil))) (by decide +kernel)
private theorem pc213 : Nat.Prime 1427 :=
  lower_lucas _ 11 2 [2, 23, 31]
    (prCons pc0 (prCons pc8 (prCons pc10 prNil))) (by decide +kernel)
private theorem pc214 : Nat.Prime 1429 :=
  lower_lucas _ 11 6 [2, 3, 7, 17]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc6 prNil)))) (by decide +kernel)
private theorem pc215 : Nat.Prime 1439 :=
  lower_lucas _ 11 7 [2, 719]
    (prCons pc0 (prCons pc125 prNil)) (by decide +kernel)
private theorem pc216 : Nat.Prime 1447 :=
  lower_lucas _ 11 3 [2, 3, 241]
    (prCons pc0 (prCons pc1 (prCons pc52 prNil))) (by decide +kernel)
private theorem pc217 : Nat.Prime 1451 :=
  lower_lucas _ 11 2 [2, 5, 29]
    (prCons pc0 (prCons pc2 (prCons pc9 prNil))) (by decide +kernel)
private theorem pc218 : Nat.Prime 1459 :=
  lower_lucas _ 11 3 [2, 3]
    (prCons pc0 (prCons pc1 prNil)) (by decide +kernel)
private theorem pc219 : Nat.Prime 1471 :=
  lower_lucas _ 11 6 [2, 3, 5, 7]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 prNil)))) (by decide +kernel)
private theorem pc220 : Nat.Prime 1481 :=
  lower_lucas _ 11 3 [2, 5, 37]
    (prCons pc0 (prCons pc2 (prCons pc11 prNil))) (by decide +kernel)
private theorem pc221 : Nat.Prime 1483 :=
  lower_lucas _ 11 2 [2, 3, 13, 19]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc7 prNil)))) (by decide +kernel)
private theorem pc222 : Nat.Prime 1487 :=
  lower_lucas _ 11 5 [2, 743]
    (prCons pc0 (prCons pc128 prNil)) (by decide +kernel)
private theorem pc223 : Nat.Prime 1493 :=
  lower_lucas _ 11 2 [2, 373]
    (prCons pc0 (prCons pc73 prNil)) (by decide +kernel)
private theorem pc224 : Nat.Prime 1499 :=
  lower_lucas _ 11 2 [2, 7, 107]
    (prCons pc0 (prCons pc3 (prCons pc27 prNil))) (by decide +kernel)
private theorem pc225 : Nat.Prime 1523 :=
  lower_lucas _ 11 2 [2, 761]
    (prCons pc0 (prCons pc131 prNil)) (by decide +kernel)
private theorem pc226 : Nat.Prime 1531 :=
  lower_lucas _ 11 2 [2, 3, 5, 17]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc6 prNil)))) (by decide +kernel)
private theorem pc227 : Nat.Prime 1543 :=
  lower_lucas _ 11 5 [2, 3, 257]
    (prCons pc0 (prCons pc1 (prCons pc54 prNil))) (by decide +kernel)
private theorem pc228 : Nat.Prime 1549 :=
  lower_lucas _ 11 2 [2, 3, 43]
    (prCons pc0 (prCons pc1 (prCons pc13 prNil))) (by decide +kernel)
private theorem pc229 : Nat.Prime 1559 :=
  lower_lucas _ 11 19 [2, 19, 41]
    (prCons pc0 (prCons pc7 (prCons pc12 prNil))) (by decide +kernel)
private theorem pc230 : Nat.Prime 1567 :=
  lower_lucas _ 11 3 [2, 3, 29]
    (prCons pc0 (prCons pc1 (prCons pc9 prNil))) (by decide +kernel)
private theorem pc231 : Nat.Prime 1571 :=
  lower_lucas _ 11 2 [2, 5, 157]
    (prCons pc0 (prCons pc2 (prCons pc36 prNil))) (by decide +kernel)
private theorem pc232 : Nat.Prime 1579 :=
  lower_lucas _ 11 3 [2, 3, 263]
    (prCons pc0 (prCons pc1 (prCons pc55 prNil))) (by decide +kernel)
private theorem pc233 : Nat.Prime 1583 :=
  lower_lucas _ 11 5 [2, 7, 113]
    (prCons pc0 (prCons pc3 (prCons pc29 prNil))) (by decide +kernel)
private theorem pc234 : Nat.Prime 1597 :=
  lower_lucas _ 11 11 [2, 3, 7, 19]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc7 prNil)))) (by decide +kernel)
private theorem pc235 : Nat.Prime 1601 :=
  lower_lucas _ 11 3 [2, 5]
    (prCons pc0 (prCons pc2 prNil)) (by decide +kernel)
private theorem pc236 : Nat.Prime 1613 :=
  lower_lucas _ 11 3 [2, 13, 31]
    (prCons pc0 (prCons pc5 (prCons pc10 prNil))) (by decide +kernel)
private theorem pc237 : Nat.Prime 1619 :=
  lower_lucas _ 11 2 [2, 809]
    (prCons pc0 (prCons pc136 prNil)) (by decide +kernel)
private theorem pc238 : Nat.Prime 1621 :=
  lower_lucas _ 11 2 [2, 3, 5]
    (prCons pc0 (prCons pc1 (prCons pc2 prNil))) (by decide +kernel)
private theorem pc239 : Nat.Prime 1657 :=
  lower_lucas _ 11 11 [2, 3, 23]
    (prCons pc0 (prCons pc1 (prCons pc8 prNil))) (by decide +kernel)
private theorem pc240 : Nat.Prime 1663 :=
  lower_lucas _ 11 3 [2, 3, 277]
    (prCons pc0 (prCons pc1 (prCons pc58 prNil))) (by decide +kernel)
private theorem pc241 : Nat.Prime 1669 :=
  lower_lucas _ 11 2 [2, 3, 139]
    (prCons pc0 (prCons pc1 (prCons pc33 prNil))) (by decide +kernel)
private theorem pc242 : Nat.Prime 1693 :=
  lower_lucas _ 11 2 [2, 3, 47]
    (prCons pc0 (prCons pc1 (prCons pc14 prNil))) (by decide +kernel)
private theorem pc243 : Nat.Prime 1721 :=
  lower_lucas _ 11 3 [2, 5, 43]
    (prCons pc0 (prCons pc2 (prCons pc13 prNil))) (by decide +kernel)
private theorem pc244 : Nat.Prime 1723 :=
  lower_lucas _ 11 3 [2, 3, 7, 41]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc12 prNil)))) (by decide +kernel)
private theorem pc245 : Nat.Prime 1733 :=
  lower_lucas _ 11 2 [2, 433]
    (prCons pc0 (prCons pc83 prNil)) (by decide +kernel)
private theorem pc246 : Nat.Prime 1741 :=
  lower_lucas _ 11 2 [2, 3, 5, 29]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc9 prNil)))) (by decide +kernel)
private theorem pc247 : Nat.Prime 1747 :=
  lower_lucas _ 11 2 [2, 3, 97]
    (prCons pc0 (prCons pc1 (prCons pc24 prNil))) (by decide +kernel)
private theorem pc248 : Nat.Prime 1753 :=
  lower_lucas _ 11 7 [2, 3, 73]
    (prCons pc0 (prCons pc1 (prCons pc20 prNil))) (by decide +kernel)
private theorem pc249 : Nat.Prime 1777 :=
  lower_lucas _ 11 5 [2, 3, 37]
    (prCons pc0 (prCons pc1 (prCons pc11 prNil))) (by decide +kernel)
private theorem pc250 : Nat.Prime 1787 :=
  lower_lucas _ 11 2 [2, 19, 47]
    (prCons pc0 (prCons pc7 (prCons pc14 prNil))) (by decide +kernel)
private theorem pc251 : Nat.Prime 1801 :=
  lower_lucas _ 11 11 [2, 3, 5]
    (prCons pc0 (prCons pc1 (prCons pc2 prNil))) (by decide +kernel)
private theorem pc252 : Nat.Prime 1811 :=
  lower_lucas _ 11 6 [2, 5, 181]
    (prCons pc0 (prCons pc2 (prCons pc41 prNil))) (by decide +kernel)
private theorem pc253 : Nat.Prime 1847 :=
  lower_lucas _ 11 5 [2, 13, 71]
    (prCons pc0 (prCons pc5 (prCons pc19 prNil))) (by decide +kernel)
private theorem pc254 : Nat.Prime 1861 :=
  lower_lucas _ 11 2 [2, 3, 5, 31]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc10 prNil)))) (by decide +kernel)
private theorem pc255 : Nat.Prime 1871 :=
  lower_lucas _ 11 14 [2, 5, 11, 17]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc6 prNil)))) (by decide +kernel)
private theorem pc256 : Nat.Prime 1873 :=
  lower_lucas _ 11 10 [2, 3, 13]
    (prCons pc0 (prCons pc1 (prCons pc5 prNil))) (by decide +kernel)
private theorem pc257 : Nat.Prime 1877 :=
  lower_lucas _ 11 2 [2, 7, 67]
    (prCons pc0 (prCons pc3 (prCons pc18 prNil))) (by decide +kernel)
private theorem pc258 : Nat.Prime 1879 :=
  lower_lucas _ 11 6 [2, 3, 313]
    (prCons pc0 (prCons pc1 (prCons pc64 prNil))) (by decide +kernel)
private theorem pc259 : Nat.Prime 1889 :=
  lower_lucas _ 11 3 [2, 59]
    (prCons pc0 (prCons pc16 prNil)) (by decide +kernel)
private theorem pc260 : Nat.Prime 1901 :=
  lower_lucas _ 11 2 [2, 5, 19]
    (prCons pc0 (prCons pc2 (prCons pc7 prNil))) (by decide +kernel)
private theorem pc261 : Nat.Prime 1907 :=
  lower_lucas _ 11 2 [2, 953]
    (prCons pc0 (prCons pc156 prNil)) (by decide +kernel)
private theorem pc262 : Nat.Prime 1931 :=
  lower_lucas _ 11 2 [2, 5, 193]
    (prCons pc0 (prCons pc2 (prCons pc43 prNil))) (by decide +kernel)
private theorem pc263 : Nat.Prime 1933 :=
  lower_lucas _ 11 5 [2, 3, 7, 23]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc8 prNil)))) (by decide +kernel)
private theorem pc264 : Nat.Prime 1949 :=
  lower_lucas _ 11 2 [2, 487]
    (prCons pc0 (prCons pc92 prNil)) (by decide +kernel)
private theorem pc265 : Nat.Prime 1973 :=
  lower_lucas _ 11 2 [2, 17, 29]
    (prCons pc0 (prCons pc6 (prCons pc9 prNil))) (by decide +kernel)
private theorem pc266 : Nat.Prime 1979 :=
  lower_lucas _ 11 2 [2, 23, 43]
    (prCons pc0 (prCons pc8 (prCons pc13 prNil))) (by decide +kernel)
private theorem pc267 : Nat.Prime 1993 :=
  lower_lucas _ 11 5 [2, 3, 83]
    (prCons pc0 (prCons pc1 (prCons pc22 prNil))) (by decide +kernel)
private theorem pc268 : Nat.Prime 1999 :=
  lower_lucas _ 11 3 [2, 3, 37]
    (prCons pc0 (prCons pc1 (prCons pc11 prNil))) (by decide +kernel)
private theorem pc269 : Nat.Prime 2003 :=
  lower_lucas _ 11 5 [2, 7, 11, 13]
    (prCons pc0 (prCons pc3 (prCons pc4 (prCons pc5 prNil)))) (by decide +kernel)
private theorem pc270 : Nat.Prime 2017 :=
  lower_lucas _ 11 5 [2, 3, 7]
    (prCons pc0 (prCons pc1 (prCons pc3 prNil))) (by decide +kernel)
private theorem pc271 : Nat.Prime 2027 :=
  lower_lucas _ 11 2 [2, 1013]
    (prCons pc0 (prCons pc164 prNil)) (by decide +kernel)
private theorem pc272 : Nat.Prime 2029 :=
  lower_lucas _ 11 2 [2, 3, 13]
    (prCons pc0 (prCons pc1 (prCons pc5 prNil))) (by decide +kernel)
private theorem pc273 : Nat.Prime 2039 :=
  lower_lucas _ 11 7 [2, 1019]
    (prCons pc0 (prCons pc165 prNil)) (by decide +kernel)
private theorem pc274 : Nat.Prime 2063 :=
  lower_lucas _ 12 5 [2, 1031]
    (prCons pc0 (prCons pc167 prNil)) (by decide +kernel)
private theorem pc275 : Nat.Prime 2069 :=
  lower_lucas _ 12 2 [2, 11, 47]
    (prCons pc0 (prCons pc4 (prCons pc14 prNil))) (by decide +kernel)
private theorem pc276 : Nat.Prime 2081 :=
  lower_lucas _ 12 3 [2, 5, 13]
    (prCons pc0 (prCons pc2 (prCons pc5 prNil))) (by decide +kernel)
private theorem pc277 : Nat.Prime 2111 :=
  lower_lucas _ 12 7 [2, 5, 211]
    (prCons pc0 (prCons pc2 (prCons pc46 prNil))) (by decide +kernel)
private theorem pc278 : Nat.Prime 2131 :=
  lower_lucas _ 12 2 [2, 3, 5, 71]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc19 prNil)))) (by decide +kernel)
private theorem pc279 : Nat.Prime 2141 :=
  lower_lucas _ 12 2 [2, 5, 107]
    (prCons pc0 (prCons pc2 (prCons pc27 prNil))) (by decide +kernel)
private theorem pc280 : Nat.Prime 2153 :=
  lower_lucas _ 12 3 [2, 269]
    (prCons pc0 (prCons pc56 prNil)) (by decide +kernel)
private theorem pc281 : Nat.Prime 2161 :=
  lower_lucas _ 12 23 [2, 3, 5]
    (prCons pc0 (prCons pc1 (prCons pc2 prNil))) (by decide +kernel)
private theorem pc282 : Nat.Prime 2203 :=
  lower_lucas _ 12 5 [2, 3, 367]
    (prCons pc0 (prCons pc1 (prCons pc72 prNil))) (by decide +kernel)
private theorem pc283 : Nat.Prime 2221 :=
  lower_lucas _ 12 2 [2, 3, 5, 37]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc11 prNil)))) (by decide +kernel)
private theorem pc284 : Nat.Prime 2237 :=
  lower_lucas _ 12 2 [2, 13, 43]
    (prCons pc0 (prCons pc5 (prCons pc13 prNil))) (by decide +kernel)
private theorem pc285 : Nat.Prime 2239 :=
  lower_lucas _ 12 3 [2, 3, 373]
    (prCons pc0 (prCons pc1 (prCons pc73 prNil))) (by decide +kernel)
private theorem pc286 : Nat.Prime 2251 :=
  lower_lucas _ 12 7 [2, 3, 5]
    (prCons pc0 (prCons pc1 (prCons pc2 prNil))) (by decide +kernel)
private theorem pc287 : Nat.Prime 2293 :=
  lower_lucas _ 12 2 [2, 3, 191]
    (prCons pc0 (prCons pc1 (prCons pc42 prNil))) (by decide +kernel)
private theorem pc288 : Nat.Prime 2297 :=
  lower_lucas _ 12 5 [2, 7, 41]
    (prCons pc0 (prCons pc3 (prCons pc12 prNil))) (by decide +kernel)
private theorem pc289 : Nat.Prime 2309 :=
  lower_lucas _ 12 2 [2, 577]
    (prCons pc0 (prCons pc104 prNil)) (by decide +kernel)
private theorem pc290 : Nat.Prime 2339 :=
  lower_lucas _ 12 2 [2, 7, 167]
    (prCons pc0 (prCons pc3 (prCons pc38 prNil))) (by decide +kernel)
private theorem pc291 : Nat.Prime 2347 :=
  lower_lucas _ 12 3 [2, 3, 17, 23]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc8 prNil)))) (by decide +kernel)
private theorem pc292 : Nat.Prime 2351 :=
  lower_lucas _ 12 13 [2, 5, 47]
    (prCons pc0 (prCons pc2 (prCons pc14 prNil))) (by decide +kernel)
private theorem pc293 : Nat.Prime 2393 :=
  lower_lucas _ 12 3 [2, 13, 23]
    (prCons pc0 (prCons pc5 (prCons pc8 prNil))) (by decide +kernel)
private theorem pc294 : Nat.Prime 2399 :=
  lower_lucas _ 12 11 [2, 11, 109]
    (prCons pc0 (prCons pc4 (prCons pc28 prNil))) (by decide +kernel)
private theorem pc295 : Nat.Prime 2411 :=
  lower_lucas _ 12 6 [2, 5, 241]
    (prCons pc0 (prCons pc2 (prCons pc52 prNil))) (by decide +kernel)
private theorem pc296 : Nat.Prime 2417 :=
  lower_lucas _ 12 3 [2, 151]
    (prCons pc0 (prCons pc35 prNil)) (by decide +kernel)
private theorem pc297 : Nat.Prime 2437 :=
  lower_lucas _ 12 2 [2, 3, 7, 29]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc9 prNil)))) (by decide +kernel)
private theorem pc298 : Nat.Prime 2441 :=
  lower_lucas _ 12 6 [2, 5, 61]
    (prCons pc0 (prCons pc2 (prCons pc17 prNil))) (by decide +kernel)
private theorem pc299 : Nat.Prime 2447 :=
  lower_lucas _ 12 5 [2, 1223]
    (prCons pc0 (prCons pc190 prNil)) (by decide +kernel)
private theorem pc300 : Nat.Prime 2459 :=
  lower_lucas _ 12 2 [2, 1229]
    (prCons pc0 (prCons pc191 prNil)) (by decide +kernel)
private theorem pc301 : Nat.Prime 2521 :=
  lower_lucas _ 12 17 [2, 3, 5, 7]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 prNil)))) (by decide +kernel)
private theorem pc302 : Nat.Prime 2531 :=
  lower_lucas _ 12 2 [2, 5, 11, 23]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc8 prNil)))) (by decide +kernel)
private theorem pc303 : Nat.Prime 2543 :=
  lower_lucas _ 12 5 [2, 31, 41]
    (prCons pc0 (prCons pc10 (prCons pc12 prNil))) (by decide +kernel)
private theorem pc304 : Nat.Prime 2551 :=
  lower_lucas _ 12 6 [2, 3, 5, 17]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc6 prNil)))) (by decide +kernel)
private theorem pc305 : Nat.Prime 2557 :=
  lower_lucas _ 12 2 [2, 3, 71]
    (prCons pc0 (prCons pc1 (prCons pc19 prNil))) (by decide +kernel)
private theorem pc306 : Nat.Prime 2579 :=
  lower_lucas _ 12 2 [2, 1289]
    (prCons pc0 (prCons pc199 prNil)) (by decide +kernel)
private theorem pc307 : Nat.Prime 2621 :=
  lower_lucas _ 12 2 [2, 5, 131]
    (prCons pc0 (prCons pc2 (prCons pc31 prNil))) (by decide +kernel)
private theorem pc308 : Nat.Prime 2647 :=
  lower_lucas _ 12 3 [2, 3, 7]
    (prCons pc0 (prCons pc1 (prCons pc3 prNil))) (by decide +kernel)
private theorem pc309 : Nat.Prime 2659 :=
  lower_lucas _ 12 2 [2, 3, 443]
    (prCons pc0 (prCons pc1 (prCons pc85 prNil))) (by decide +kernel)
private theorem pc310 : Nat.Prime 2671 :=
  lower_lucas _ 12 7 [2, 3, 5, 89]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc23 prNil)))) (by decide +kernel)
private theorem pc311 : Nat.Prime 2687 :=
  lower_lucas _ 12 5 [2, 17, 79]
    (prCons pc0 (prCons pc6 (prCons pc21 prNil))) (by decide +kernel)
private theorem pc312 : Nat.Prime 2689 :=
  lower_lucas _ 12 19 [2, 3, 7]
    (prCons pc0 (prCons pc1 (prCons pc3 prNil))) (by decide +kernel)
private theorem pc313 : Nat.Prime 2707 :=
  lower_lucas _ 12 2 [2, 3, 11, 41]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc12 prNil)))) (by decide +kernel)
private theorem pc314 : Nat.Prime 2719 :=
  lower_lucas _ 12 3 [2, 3, 151]
    (prCons pc0 (prCons pc1 (prCons pc35 prNil))) (by decide +kernel)
private theorem pc315 : Nat.Prime 2729 :=
  lower_lucas _ 12 3 [2, 11, 31]
    (prCons pc0 (prCons pc4 (prCons pc10 prNil))) (by decide +kernel)
private theorem pc316 : Nat.Prime 2731 :=
  lower_lucas _ 12 3 [2, 3, 5, 7, 13]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc5 prNil))))) (by decide +kernel)
private theorem pc317 : Nat.Prime 2767 :=
  lower_lucas _ 12 3 [2, 3, 461]
    (prCons pc0 (prCons pc1 (prCons pc88 prNil))) (by decide +kernel)
private theorem pc318 : Nat.Prime 2777 :=
  lower_lucas _ 12 3 [2, 347]
    (prCons pc0 (prCons pc68 prNil)) (by decide +kernel)
private theorem pc319 : Nat.Prime 2797 :=
  lower_lucas _ 12 2 [2, 3, 233]
    (prCons pc0 (prCons pc1 (prCons pc50 prNil))) (by decide +kernel)
private theorem pc320 : Nat.Prime 2801 :=
  lower_lucas _ 12 3 [2, 5, 7]
    (prCons pc0 (prCons pc2 (prCons pc3 prNil))) (by decide +kernel)
private theorem pc321 : Nat.Prime 2803 :=
  lower_lucas _ 12 2 [2, 3, 467]
    (prCons pc0 (prCons pc1 (prCons pc90 prNil))) (by decide +kernel)
private theorem pc322 : Nat.Prime 2819 :=
  lower_lucas _ 12 2 [2, 1409]
    (prCons pc0 (prCons pc211 prNil)) (by decide +kernel)
private theorem pc323 : Nat.Prime 2837 :=
  lower_lucas _ 12 2 [2, 709]
    (prCons pc0 (prCons pc124 prNil)) (by decide +kernel)
private theorem pc324 : Nat.Prime 2851 :=
  lower_lucas _ 12 2 [2, 3, 5, 19]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc7 prNil)))) (by decide +kernel)
private theorem pc325 : Nat.Prime 2857 :=
  lower_lucas _ 12 11 [2, 3, 7, 17]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc6 prNil)))) (by decide +kernel)
private theorem pc326 : Nat.Prime 2887 :=
  lower_lucas _ 12 5 [2, 3, 13, 37]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc11 prNil)))) (by decide +kernel)
private theorem pc327 : Nat.Prime 2903 :=
  lower_lucas _ 12 5 [2, 1451]
    (prCons pc0 (prCons pc217 prNil)) (by decide +kernel)
private theorem pc328 : Nat.Prime 2957 :=
  lower_lucas _ 12 2 [2, 739]
    (prCons pc0 (prCons pc127 prNil)) (by decide +kernel)
private theorem pc329 : Nat.Prime 2963 :=
  lower_lucas _ 12 2 [2, 1481]
    (prCons pc0 (prCons pc220 prNil)) (by decide +kernel)
private theorem pc330 : Nat.Prime 2969 :=
  lower_lucas _ 12 3 [2, 7, 53]
    (prCons pc0 (prCons pc3 (prCons pc15 prNil))) (by decide +kernel)
private theorem pc331 : Nat.Prime 2971 :=
  lower_lucas _ 12 10 [2, 3, 5, 11]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 prNil)))) (by decide +kernel)
private theorem pc332 : Nat.Prime 3037 :=
  lower_lucas _ 12 2 [2, 3, 11, 23]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc8 prNil)))) (by decide +kernel)
private theorem pc333 : Nat.Prime 3061 :=
  lower_lucas _ 12 6 [2, 3, 5, 17]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc6 prNil)))) (by decide +kernel)
private theorem pc334 : Nat.Prime 3067 :=
  lower_lucas _ 12 2 [2, 3, 7, 73]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc20 prNil)))) (by decide +kernel)
private theorem pc335 : Nat.Prime 3119 :=
  lower_lucas _ 12 7 [2, 1559]
    (prCons pc0 (prCons pc229 prNil)) (by decide +kernel)
private theorem pc336 : Nat.Prime 3137 :=
  lower_lucas _ 12 3 [2, 7]
    (prCons pc0 (prCons pc3 prNil)) (by decide +kernel)
private theorem pc337 : Nat.Prime 3167 :=
  lower_lucas _ 12 5 [2, 1583]
    (prCons pc0 (prCons pc233 prNil)) (by decide +kernel)
private theorem pc338 : Nat.Prime 3169 :=
  lower_lucas _ 12 7 [2, 3, 11]
    (prCons pc0 (prCons pc1 (prCons pc4 prNil))) (by decide +kernel)
private theorem pc339 : Nat.Prime 3187 :=
  lower_lucas _ 12 2 [2, 3, 59]
    (prCons pc0 (prCons pc1 (prCons pc16 prNil))) (by decide +kernel)
private theorem pc340 : Nat.Prime 3191 :=
  lower_lucas _ 12 11 [2, 5, 11, 29]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc9 prNil)))) (by decide +kernel)
private theorem pc341 : Nat.Prime 3203 :=
  lower_lucas _ 12 2 [2, 1601]
    (prCons pc0 (prCons pc235 prNil)) (by decide +kernel)
private theorem pc342 : Nat.Prime 3221 :=
  lower_lucas _ 12 10 [2, 5, 7, 23]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc8 prNil)))) (by decide +kernel)
private theorem pc343 : Nat.Prime 3251 :=
  lower_lucas _ 12 6 [2, 5, 13]
    (prCons pc0 (prCons pc2 (prCons pc5 prNil))) (by decide +kernel)
private theorem pc344 : Nat.Prime 3299 :=
  lower_lucas _ 12 2 [2, 17, 97]
    (prCons pc0 (prCons pc6 (prCons pc24 prNil))) (by decide +kernel)
private theorem pc345 : Nat.Prime 3307 :=
  lower_lucas _ 12 2 [2, 3, 19, 29]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc9 prNil)))) (by decide +kernel)
private theorem pc346 : Nat.Prime 3313 :=
  lower_lucas _ 12 10 [2, 3, 23]
    (prCons pc0 (prCons pc1 (prCons pc8 prNil))) (by decide +kernel)
private theorem pc347 : Nat.Prime 3323 :=
  lower_lucas _ 12 2 [2, 11, 151]
    (prCons pc0 (prCons pc4 (prCons pc35 prNil))) (by decide +kernel)
private theorem pc348 : Nat.Prime 3329 :=
  lower_lucas _ 12 3 [2, 13]
    (prCons pc0 (prCons pc5 prNil)) (by decide +kernel)
private theorem pc349 : Nat.Prime 3343 :=
  lower_lucas _ 12 5 [2, 3, 557]
    (prCons pc0 (prCons pc1 (prCons pc101 prNil))) (by decide +kernel)
private theorem pc350 : Nat.Prime 3373 :=
  lower_lucas _ 12 5 [2, 3, 281]
    (prCons pc0 (prCons pc1 (prCons pc59 prNil))) (by decide +kernel)
private theorem pc351 : Nat.Prime 3413 :=
  lower_lucas _ 12 2 [2, 853]
    (prCons pc0 (prCons pc142 prNil)) (by decide +kernel)
private theorem pc352 : Nat.Prime 3449 :=
  lower_lucas _ 12 3 [2, 431]
    (prCons pc0 (prCons pc82 prNil)) (by decide +kernel)
private theorem pc353 : Nat.Prime 3457 :=
  lower_lucas _ 12 7 [2, 3]
    (prCons pc0 (prCons pc1 prNil)) (by decide +kernel)
private theorem pc354 : Nat.Prime 3463 :=
  lower_lucas _ 12 3 [2, 3, 577]
    (prCons pc0 (prCons pc1 (prCons pc104 prNil))) (by decide +kernel)
private theorem pc355 : Nat.Prime 3467 :=
  lower_lucas _ 12 2 [2, 1733]
    (prCons pc0 (prCons pc245 prNil)) (by decide +kernel)
private theorem pc356 : Nat.Prime 3469 :=
  lower_lucas _ 12 2 [2, 3, 17]
    (prCons pc0 (prCons pc1 (prCons pc6 prNil))) (by decide +kernel)
private theorem pc357 : Nat.Prime 3491 :=
  lower_lucas _ 12 2 [2, 5, 349]
    (prCons pc0 (prCons pc2 (prCons pc69 prNil))) (by decide +kernel)
private theorem pc358 : Nat.Prime 3511 :=
  lower_lucas _ 12 7 [2, 3, 5, 13]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc5 prNil)))) (by decide +kernel)
private theorem pc359 : Nat.Prime 3517 :=
  lower_lucas _ 12 2 [2, 3, 293]
    (prCons pc0 (prCons pc1 (prCons pc61 prNil))) (by decide +kernel)
private theorem pc360 : Nat.Prime 3527 :=
  lower_lucas _ 12 5 [2, 41, 43]
    (prCons pc0 (prCons pc12 (prCons pc13 prNil))) (by decide +kernel)
private theorem pc361 : Nat.Prime 3539 :=
  lower_lucas _ 12 2 [2, 29, 61]
    (prCons pc0 (prCons pc9 (prCons pc17 prNil))) (by decide +kernel)
private theorem pc362 : Nat.Prime 3547 :=
  lower_lucas _ 12 2 [2, 3, 197]
    (prCons pc0 (prCons pc1 (prCons pc44 prNil))) (by decide +kernel)
private theorem pc363 : Nat.Prime 3559 :=
  lower_lucas _ 12 3 [2, 3, 593]
    (prCons pc0 (prCons pc1 (prCons pc106 prNil))) (by decide +kernel)
private theorem pc364 : Nat.Prime 3571 :=
  lower_lucas _ 12 2 [2, 3, 5, 7, 17]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc6 prNil))))) (by decide +kernel)
private theorem pc365 : Nat.Prime 3583 :=
  lower_lucas _ 12 3 [2, 3, 199]
    (prCons pc0 (prCons pc1 (prCons pc45 prNil))) (by decide +kernel)
private theorem pc366 : Nat.Prime 3593 :=
  lower_lucas _ 12 3 [2, 449]
    (prCons pc0 (prCons pc86 prNil)) (by decide +kernel)
private theorem pc367 : Nat.Prime 3607 :=
  lower_lucas _ 12 5 [2, 3, 601]
    (prCons pc0 (prCons pc1 (prCons pc108 prNil))) (by decide +kernel)
private theorem pc368 : Nat.Prime 3623 :=
  lower_lucas _ 12 5 [2, 1811]
    (prCons pc0 (prCons pc252 prNil)) (by decide +kernel)
private theorem pc369 : Nat.Prime 3637 :=
  lower_lucas _ 12 2 [2, 3, 101]
    (prCons pc0 (prCons pc1 (prCons pc25 prNil))) (by decide +kernel)
private theorem pc370 : Nat.Prime 3643 :=
  lower_lucas _ 12 2 [2, 3, 607]
    (prCons pc0 (prCons pc1 (prCons pc109 prNil))) (by decide +kernel)
private theorem pc371 : Nat.Prime 3677 :=
  lower_lucas _ 12 2 [2, 919]
    (prCons pc0 (prCons pc151 prNil)) (by decide +kernel)
private theorem pc372 : Nat.Prime 3691 :=
  lower_lucas _ 12 2 [2, 3, 5, 41]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc12 prNil)))) (by decide +kernel)
private theorem pc373 : Nat.Prime 3697 :=
  lower_lucas _ 12 5 [2, 3, 7, 11]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc4 prNil)))) (by decide +kernel)
private theorem pc374 : Nat.Prime 3793 :=
  lower_lucas _ 12 5 [2, 3, 79]
    (prCons pc0 (prCons pc1 (prCons pc21 prNil))) (by decide +kernel)
private theorem pc375 : Nat.Prime 3797 :=
  lower_lucas _ 12 2 [2, 13, 73]
    (prCons pc0 (prCons pc5 (prCons pc20 prNil))) (by decide +kernel)
private theorem pc376 : Nat.Prime 3803 :=
  lower_lucas _ 12 2 [2, 1901]
    (prCons pc0 (prCons pc260 prNil)) (by decide +kernel)
private theorem pc377 : Nat.Prime 3821 :=
  lower_lucas _ 12 3 [2, 5, 191]
    (prCons pc0 (prCons pc2 (prCons pc42 prNil))) (by decide +kernel)
private theorem pc378 : Nat.Prime 3823 :=
  lower_lucas _ 12 3 [2, 3, 7, 13]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc5 prNil)))) (by decide +kernel)
private theorem pc379 : Nat.Prime 3833 :=
  lower_lucas _ 12 3 [2, 479]
    (prCons pc0 (prCons pc91 prNil)) (by decide +kernel)
private theorem pc380 : Nat.Prime 3847 :=
  lower_lucas _ 12 5 [2, 3, 641]
    (prCons pc0 (prCons pc1 (prCons pc113 prNil))) (by decide +kernel)
private theorem pc381 : Nat.Prime 3863 :=
  lower_lucas _ 12 5 [2, 1931]
    (prCons pc0 (prCons pc262 prNil)) (by decide +kernel)
private theorem pc382 : Nat.Prime 3889 :=
  lower_lucas _ 12 11 [2, 3]
    (prCons pc0 (prCons pc1 prNil)) (by decide +kernel)
private theorem pc383 : Nat.Prime 3919 :=
  lower_lucas _ 12 3 [2, 3, 653]
    (prCons pc0 (prCons pc1 (prCons pc116 prNil))) (by decide +kernel)
private theorem pc384 : Nat.Prime 3931 :=
  lower_lucas _ 12 2 [2, 3, 5, 131]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc31 prNil)))) (by decide +kernel)
private theorem pc385 : Nat.Prime 3943 :=
  lower_lucas _ 12 3 [2, 3, 73]
    (prCons pc0 (prCons pc1 (prCons pc20 prNil))) (by decide +kernel)
private theorem pc386 : Nat.Prime 3947 :=
  lower_lucas _ 12 2 [2, 1973]
    (prCons pc0 (prCons pc265 prNil)) (by decide +kernel)
private theorem pc387 : Nat.Prime 4007 :=
  lower_lucas _ 12 5 [2, 2003]
    (prCons pc0 (prCons pc269 prNil)) (by decide +kernel)
private theorem pc388 : Nat.Prime 4013 :=
  lower_lucas _ 12 2 [2, 17, 59]
    (prCons pc0 (prCons pc6 (prCons pc16 prNil))) (by decide +kernel)
private theorem pc389 : Nat.Prime 4019 :=
  lower_lucas _ 12 2 [2, 7, 41]
    (prCons pc0 (prCons pc3 (prCons pc12 prNil))) (by decide +kernel)
private theorem pc390 : Nat.Prime 4027 :=
  lower_lucas _ 12 3 [2, 3, 11, 61]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc17 prNil)))) (by decide +kernel)
private theorem pc391 : Nat.Prime 4049 :=
  lower_lucas _ 12 3 [2, 11, 23]
    (prCons pc0 (prCons pc4 (prCons pc8 prNil))) (by decide +kernel)
private theorem pc392 : Nat.Prime 4073 :=
  lower_lucas _ 12 3 [2, 509]
    (prCons pc0 (prCons pc96 prNil)) (by decide +kernel)
private theorem pc393 : Nat.Prime 4079 :=
  lower_lucas _ 12 11 [2, 2039]
    (prCons pc0 (prCons pc273 prNil)) (by decide +kernel)
private theorem pc394 : Nat.Prime 4111 :=
  lower_lucas _ 13 12 [2, 3, 5, 137]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc32 prNil)))) (by decide +kernel)
private theorem pc395 : Nat.Prime 4127 :=
  lower_lucas _ 13 5 [2, 2063]
    (prCons pc0 (prCons pc274 prNil)) (by decide +kernel)
private theorem pc396 : Nat.Prime 4153 :=
  lower_lucas _ 13 5 [2, 3, 173]
    (prCons pc0 (prCons pc1 (prCons pc39 prNil))) (by decide +kernel)
private theorem pc397 : Nat.Prime 4201 :=
  lower_lucas _ 13 11 [2, 3, 5, 7]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 prNil)))) (by decide +kernel)
private theorem pc398 : Nat.Prime 4229 :=
  lower_lucas _ 13 2 [2, 7, 151]
    (prCons pc0 (prCons pc3 (prCons pc35 prNil))) (by decide +kernel)
private theorem pc399 : Nat.Prime 4241 :=
  lower_lucas _ 13 3 [2, 5, 53]
    (prCons pc0 (prCons pc2 (prCons pc15 prNil))) (by decide +kernel)
private theorem pc400 : Nat.Prime 4339 :=
  lower_lucas _ 13 10 [2, 3, 241]
    (prCons pc0 (prCons pc1 (prCons pc52 prNil))) (by decide +kernel)
private theorem pc401 : Nat.Prime 4349 :=
  lower_lucas _ 13 2 [2, 1087]
    (prCons pc0 (prCons pc174 prNil)) (by decide +kernel)
private theorem pc402 : Nat.Prime 4373 :=
  lower_lucas _ 13 2 [2, 1093]
    (prCons pc0 (prCons pc176 prNil)) (by decide +kernel)
private theorem pc403 : Nat.Prime 4409 :=
  lower_lucas _ 13 3 [2, 19, 29]
    (prCons pc0 (prCons pc7 (prCons pc9 prNil))) (by decide +kernel)
private theorem pc404 : Nat.Prime 4463 :=
  lower_lucas _ 13 5 [2, 23, 97]
    (prCons pc0 (prCons pc8 (prCons pc24 prNil))) (by decide +kernel)
private theorem pc405 : Nat.Prime 4483 :=
  lower_lucas _ 13 2 [2, 3, 83]
    (prCons pc0 (prCons pc1 (prCons pc22 prNil))) (by decide +kernel)
private theorem pc406 : Nat.Prime 4493 :=
  lower_lucas _ 13 2 [2, 1123]
    (prCons pc0 (prCons pc180 prNil)) (by decide +kernel)
private theorem pc407 : Nat.Prime 4507 :=
  lower_lucas _ 13 2 [2, 3, 751]
    (prCons pc0 (prCons pc1 (prCons pc129 prNil))) (by decide +kernel)
private theorem pc408 : Nat.Prime 4519 :=
  lower_lucas _ 13 3 [2, 3, 251]
    (prCons pc0 (prCons pc1 (prCons pc53 prNil))) (by decide +kernel)
private theorem pc409 : Nat.Prime 4583 :=
  lower_lucas _ 13 5 [2, 29, 79]
    (prCons pc0 (prCons pc9 (prCons pc21 prNil))) (by decide +kernel)
private theorem pc410 : Nat.Prime 4597 :=
  lower_lucas _ 13 5 [2, 3, 383]
    (prCons pc0 (prCons pc1 (prCons pc75 prNil))) (by decide +kernel)
private theorem pc411 : Nat.Prime 4603 :=
  lower_lucas _ 13 2 [2, 3, 13, 59]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc16 prNil)))) (by decide +kernel)
private theorem pc412 : Nat.Prime 4637 :=
  lower_lucas _ 13 2 [2, 19, 61]
    (prCons pc0 (prCons pc7 (prCons pc17 prNil))) (by decide +kernel)
private theorem pc413 : Nat.Prime 4643 :=
  lower_lucas _ 13 5 [2, 11, 211]
    (prCons pc0 (prCons pc4 (prCons pc46 prNil))) (by decide +kernel)
private theorem pc414 : Nat.Prime 4657 :=
  lower_lucas _ 13 15 [2, 3, 97]
    (prCons pc0 (prCons pc1 (prCons pc24 prNil))) (by decide +kernel)
private theorem pc415 : Nat.Prime 4673 :=
  lower_lucas _ 13 3 [2, 73]
    (prCons pc0 (prCons pc20 prNil)) (by decide +kernel)
private theorem pc416 : Nat.Prime 4783 :=
  lower_lucas _ 13 6 [2, 3, 797]
    (prCons pc0 (prCons pc1 (prCons pc135 prNil))) (by decide +kernel)
private theorem pc417 : Nat.Prime 4817 :=
  lower_lucas _ 13 3 [2, 7, 43]
    (prCons pc0 (prCons pc3 (prCons pc13 prNil))) (by decide +kernel)
private theorem pc418 : Nat.Prime 4861 :=
  lower_lucas _ 13 11 [2, 3, 5]
    (prCons pc0 (prCons pc1 (prCons pc2 prNil))) (by decide +kernel)
private theorem pc419 : Nat.Prime 4877 :=
  lower_lucas _ 13 2 [2, 23, 53]
    (prCons pc0 (prCons pc8 (prCons pc15 prNil))) (by decide +kernel)
private theorem pc420 : Nat.Prime 4889 :=
  lower_lucas _ 13 3 [2, 13, 47]
    (prCons pc0 (prCons pc5 (prCons pc14 prNil))) (by decide +kernel)
private theorem pc421 : Nat.Prime 4903 :=
  lower_lucas _ 13 3 [2, 3, 19, 43]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc13 prNil)))) (by decide +kernel)
private theorem pc422 : Nat.Prime 4957 :=
  lower_lucas _ 13 2 [2, 3, 7, 59]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc16 prNil)))) (by decide +kernel)
private theorem pc423 : Nat.Prime 4967 :=
  lower_lucas _ 13 5 [2, 13, 191]
    (prCons pc0 (prCons pc5 (prCons pc42 prNil))) (by decide +kernel)
private theorem pc424 : Nat.Prime 4993 :=
  lower_lucas _ 13 5 [2, 3, 13]
    (prCons pc0 (prCons pc1 (prCons pc5 prNil))) (by decide +kernel)
private theorem pc425 : Nat.Prime 5021 :=
  lower_lucas _ 13 3 [2, 5, 251]
    (prCons pc0 (prCons pc2 (prCons pc53 prNil))) (by decide +kernel)
private theorem pc426 : Nat.Prime 5023 :=
  lower_lucas _ 13 3 [2, 3, 31]
    (prCons pc0 (prCons pc1 (prCons pc10 prNil))) (by decide +kernel)
private theorem pc427 : Nat.Prime 5051 :=
  lower_lucas _ 13 2 [2, 5, 101]
    (prCons pc0 (prCons pc2 (prCons pc25 prNil))) (by decide +kernel)
private theorem pc428 : Nat.Prime 5087 :=
  lower_lucas _ 13 5 [2, 2543]
    (prCons pc0 (prCons pc303 prNil)) (by decide +kernel)
private theorem pc429 : Nat.Prime 5119 :=
  lower_lucas _ 13 3 [2, 3, 853]
    (prCons pc0 (prCons pc1 (prCons pc142 prNil))) (by decide +kernel)
private theorem pc430 : Nat.Prime 5179 :=
  lower_lucas _ 13 2 [2, 3, 863]
    (prCons pc0 (prCons pc1 (prCons pc144 prNil))) (by decide +kernel)
private theorem pc431 : Nat.Prime 5189 :=
  lower_lucas _ 13 2 [2, 1297]
    (prCons pc0 (prCons pc201 prNil)) (by decide +kernel)
private theorem pc432 : Nat.Prime 5197 :=
  lower_lucas _ 13 7 [2, 3, 433]
    (prCons pc0 (prCons pc1 (prCons pc83 prNil))) (by decide +kernel)
private theorem pc433 : Nat.Prime 5227 :=
  lower_lucas _ 13 2 [2, 3, 13, 67]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc18 prNil)))) (by decide +kernel)
private theorem pc434 : Nat.Prime 5231 :=
  lower_lucas _ 13 7 [2, 5, 523]
    (prCons pc0 (prCons pc2 (prCons pc98 prNil))) (by decide +kernel)
private theorem pc435 : Nat.Prime 5233 :=
  lower_lucas _ 13 10 [2, 3, 109]
    (prCons pc0 (prCons pc1 (prCons pc28 prNil))) (by decide +kernel)
private theorem pc436 : Nat.Prime 5237 :=
  lower_lucas _ 13 3 [2, 7, 11, 17]
    (prCons pc0 (prCons pc3 (prCons pc4 (prCons pc6 prNil)))) (by decide +kernel)
private theorem pc437 : Nat.Prime 5273 :=
  lower_lucas _ 13 3 [2, 659]
    (prCons pc0 (prCons pc117 prNil)) (by decide +kernel)
private theorem pc438 : Nat.Prime 5381 :=
  lower_lucas _ 13 3 [2, 5, 269]
    (prCons pc0 (prCons pc2 (prCons pc56 prNil))) (by decide +kernel)
private theorem pc439 : Nat.Prime 5431 :=
  lower_lucas _ 13 3 [2, 3, 5, 181]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc41 prNil)))) (by decide +kernel)
private theorem pc440 : Nat.Prime 5441 :=
  lower_lucas _ 13 3 [2, 5, 17]
    (prCons pc0 (prCons pc2 (prCons pc6 prNil))) (by decide +kernel)
private theorem pc441 : Nat.Prime 5443 :=
  lower_lucas _ 13 2 [2, 3, 907]
    (prCons pc0 (prCons pc1 (prCons pc149 prNil))) (by decide +kernel)
private theorem pc442 : Nat.Prime 5479 :=
  lower_lucas _ 13 3 [2, 3, 11, 83]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc22 prNil)))) (by decide +kernel)
private theorem pc443 : Nat.Prime 5557 :=
  lower_lucas _ 13 2 [2, 3, 463]
    (prCons pc0 (prCons pc1 (prCons pc89 prNil))) (by decide +kernel)
private theorem pc444 : Nat.Prime 5581 :=
  lower_lucas _ 13 6 [2, 3, 5, 31]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc10 prNil)))) (by decide +kernel)
private theorem pc445 : Nat.Prime 5623 :=
  lower_lucas _ 13 5 [2, 3, 937]
    (prCons pc0 (prCons pc1 (prCons pc153 prNil))) (by decide +kernel)
private theorem pc446 : Nat.Prime 5639 :=
  lower_lucas _ 13 7 [2, 2819]
    (prCons pc0 (prCons pc322 prNil)) (by decide +kernel)
private theorem pc447 : Nat.Prime 5647 :=
  lower_lucas _ 13 3 [2, 3, 941]
    (prCons pc0 (prCons pc1 (prCons pc154 prNil))) (by decide +kernel)
private theorem pc448 : Nat.Prime 5657 :=
  lower_lucas _ 13 3 [2, 7, 101]
    (prCons pc0 (prCons pc3 (prCons pc25 prNil))) (by decide +kernel)
private theorem pc449 : Nat.Prime 5683 :=
  lower_lucas _ 13 2 [2, 3, 947]
    (prCons pc0 (prCons pc1 (prCons pc155 prNil))) (by decide +kernel)
private theorem pc450 : Nat.Prime 5689 :=
  lower_lucas _ 13 11 [2, 3, 79]
    (prCons pc0 (prCons pc1 (prCons pc21 prNil))) (by decide +kernel)
private theorem pc451 : Nat.Prime 5717 :=
  lower_lucas _ 13 2 [2, 1429]
    (prCons pc0 (prCons pc214 prNil)) (by decide +kernel)
private theorem pc452 : Nat.Prime 5741 :=
  lower_lucas _ 13 2 [2, 5, 7, 41]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc12 prNil)))) (by decide +kernel)
private theorem pc453 : Nat.Prime 5779 :=
  lower_lucas _ 13 2 [2, 3, 107]
    (prCons pc0 (prCons pc1 (prCons pc27 prNil))) (by decide +kernel)
private theorem pc454 : Nat.Prime 5783 :=
  lower_lucas _ 13 7 [2, 7, 59]
    (prCons pc0 (prCons pc3 (prCons pc16 prNil))) (by decide +kernel)
private theorem pc455 : Nat.Prime 5807 :=
  lower_lucas _ 13 5 [2, 2903]
    (prCons pc0 (prCons pc327 prNil)) (by decide +kernel)
private theorem pc456 : Nat.Prime 5843 :=
  lower_lucas _ 13 2 [2, 23, 127]
    (prCons pc0 (prCons pc8 (prCons pc30 prNil))) (by decide +kernel)
private theorem pc457 : Nat.Prime 5851 :=
  lower_lucas _ 13 2 [2, 3, 5, 13]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc5 prNil)))) (by decide +kernel)
private theorem pc458 : Nat.Prime 5857 :=
  lower_lucas _ 13 7 [2, 3, 61]
    (prCons pc0 (prCons pc1 (prCons pc17 prNil))) (by decide +kernel)
private theorem pc459 : Nat.Prime 5867 :=
  lower_lucas _ 13 5 [2, 7, 419]
    (prCons pc0 (prCons pc3 (prCons pc80 prNil))) (by decide +kernel)
private theorem pc460 : Nat.Prime 5881 :=
  lower_lucas _ 13 31 [2, 3, 5, 7]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 prNil)))) (by decide +kernel)
private theorem pc461 : Nat.Prime 6007 :=
  lower_lucas _ 13 3 [2, 3, 7, 11, 13]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc4 (prCons pc5 prNil))))) (by decide +kernel)
private theorem pc462 : Nat.Prime 6053 :=
  lower_lucas _ 13 2 [2, 17, 89]
    (prCons pc0 (prCons pc6 (prCons pc23 prNil))) (by decide +kernel)
private theorem pc463 : Nat.Prime 6089 :=
  lower_lucas _ 13 3 [2, 761]
    (prCons pc0 (prCons pc131 prNil)) (by decide +kernel)
private theorem pc464 : Nat.Prime 6101 :=
  lower_lucas _ 13 2 [2, 5, 61]
    (prCons pc0 (prCons pc2 (prCons pc17 prNil))) (by decide +kernel)
private theorem pc465 : Nat.Prime 6143 :=
  lower_lucas _ 13 5 [2, 37, 83]
    (prCons pc0 (prCons pc11 (prCons pc22 prNil))) (by decide +kernel)
private theorem pc466 : Nat.Prime 6197 :=
  lower_lucas _ 13 2 [2, 1549]
    (prCons pc0 (prCons pc228 prNil)) (by decide +kernel)
private theorem pc467 : Nat.Prime 6247 :=
  lower_lucas _ 13 5 [2, 3, 347]
    (prCons pc0 (prCons pc1 (prCons pc68 prNil))) (by decide +kernel)
private theorem pc468 : Nat.Prime 6257 :=
  lower_lucas _ 13 3 [2, 17, 23]
    (prCons pc0 (prCons pc6 (prCons pc8 prNil))) (by decide +kernel)
private theorem pc469 : Nat.Prime 6287 :=
  lower_lucas _ 13 7 [2, 7, 449]
    (prCons pc0 (prCons pc3 (prCons pc86 prNil))) (by decide +kernel)
private theorem pc470 : Nat.Prime 6301 :=
  lower_lucas _ 13 10 [2, 3, 5, 7]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 prNil)))) (by decide +kernel)
private theorem pc471 : Nat.Prime 6317 :=
  lower_lucas _ 13 2 [2, 1579]
    (prCons pc0 (prCons pc232 prNil)) (by decide +kernel)
private theorem pc472 : Nat.Prime 6359 :=
  lower_lucas _ 13 13 [2, 11, 17]
    (prCons pc0 (prCons pc4 (prCons pc6 prNil))) (by decide +kernel)
private theorem pc473 : Nat.Prime 6367 :=
  lower_lucas _ 13 3 [2, 3, 1061]
    (prCons pc0 (prCons pc1 (prCons pc171 prNil))) (by decide +kernel)
private theorem pc474 : Nat.Prime 6373 :=
  lower_lucas _ 13 2 [2, 3, 59]
    (prCons pc0 (prCons pc1 (prCons pc16 prNil))) (by decide +kernel)
private theorem pc475 : Nat.Prime 6397 :=
  lower_lucas _ 13 2 [2, 3, 13, 41]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc12 prNil)))) (by decide +kernel)
private theorem pc476 : Nat.Prime 6427 :=
  lower_lucas _ 13 3 [2, 3, 7, 17]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc6 prNil)))) (by decide +kernel)
private theorem pc477 : Nat.Prime 6449 :=
  lower_lucas _ 13 3 [2, 13, 31]
    (prCons pc0 (prCons pc5 (prCons pc10 prNil))) (by decide +kernel)
private theorem pc478 : Nat.Prime 6521 :=
  lower_lucas _ 13 6 [2, 5, 163]
    (prCons pc0 (prCons pc2 (prCons pc37 prNil))) (by decide +kernel)
private theorem pc479 : Nat.Prime 6569 :=
  lower_lucas _ 13 3 [2, 821]
    (prCons pc0 (prCons pc138 prNil)) (by decide +kernel)
private theorem pc480 : Nat.Prime 6577 :=
  lower_lucas _ 13 5 [2, 3, 137]
    (prCons pc0 (prCons pc1 (prCons pc32 prNil))) (by decide +kernel)
private theorem pc481 : Nat.Prime 6737 :=
  lower_lucas _ 13 3 [2, 421]
    (prCons pc0 (prCons pc81 prNil)) (by decide +kernel)
private theorem pc482 : Nat.Prime 6781 :=
  lower_lucas _ 13 2 [2, 3, 5, 113]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc29 prNil)))) (by decide +kernel)
private theorem pc483 : Nat.Prime 6791 :=
  lower_lucas _ 13 7 [2, 5, 7, 97]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc24 prNil)))) (by decide +kernel)
private theorem pc484 : Nat.Prime 6827 :=
  lower_lucas _ 13 2 [2, 3413]
    (prCons pc0 (prCons pc351 prNil)) (by decide +kernel)
private theorem pc485 : Nat.Prime 6829 :=
  lower_lucas _ 13 2 [2, 3, 569]
    (prCons pc0 (prCons pc1 (prCons pc103 prNil))) (by decide +kernel)
private theorem pc486 : Nat.Prime 6871 :=
  lower_lucas _ 13 3 [2, 3, 5, 229]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc49 prNil)))) (by decide +kernel)
private theorem pc487 : Nat.Prime 6911 :=
  lower_lucas _ 13 7 [2, 5, 691]
    (prCons pc0 (prCons pc2 (prCons pc122 prNil))) (by decide +kernel)
private theorem pc488 : Nat.Prime 6917 :=
  lower_lucas _ 13 2 [2, 7, 13, 19]
    (prCons pc0 (prCons pc3 (prCons pc5 (prCons pc7 prNil)))) (by decide +kernel)
private theorem pc489 : Nat.Prime 7013 :=
  lower_lucas _ 13 2 [2, 1753]
    (prCons pc0 (prCons pc248 prNil)) (by decide +kernel)
private theorem pc490 : Nat.Prime 7027 :=
  lower_lucas _ 13 2 [2, 3, 1171]
    (prCons pc0 (prCons pc1 (prCons pc184 prNil))) (by decide +kernel)
private theorem pc491 : Nat.Prime 7039 :=
  lower_lucas _ 13 3 [2, 3, 17, 23]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc8 prNil)))) (by decide +kernel)
private theorem pc492 : Nat.Prime 7079 :=
  lower_lucas _ 13 7 [2, 3539]
    (prCons pc0 (prCons pc361 prNil)) (by decide +kernel)
private theorem pc493 : Nat.Prime 7177 :=
  lower_lucas _ 13 10 [2, 3, 13, 23]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc8 prNil)))) (by decide +kernel)
private theorem pc494 : Nat.Prime 7229 :=
  lower_lucas _ 13 2 [2, 13, 139]
    (prCons pc0 (prCons pc5 (prCons pc33 prNil))) (by decide +kernel)
private theorem pc495 : Nat.Prime 7253 :=
  lower_lucas _ 13 2 [2, 7, 37]
    (prCons pc0 (prCons pc3 (prCons pc11 prNil))) (by decide +kernel)
private theorem pc496 : Nat.Prime 7369 :=
  lower_lucas _ 13 7 [2, 3, 307]
    (prCons pc0 (prCons pc1 (prCons pc62 prNil))) (by decide +kernel)
private theorem pc497 : Nat.Prime 7451 :=
  lower_lucas _ 13 2 [2, 5, 149]
    (prCons pc0 (prCons pc2 (prCons pc34 prNil))) (by decide +kernel)
private theorem pc498 : Nat.Prime 7499 :=
  lower_lucas _ 13 2 [2, 23, 163]
    (prCons pc0 (prCons pc8 (prCons pc37 prNil))) (by decide +kernel)
private theorem pc499 : Nat.Prime 7507 :=
  lower_lucas _ 13 2 [2, 3, 139]
    (prCons pc0 (prCons pc1 (prCons pc33 prNil))) (by decide +kernel)
private theorem pc500 : Nat.Prime 7537 :=
  lower_lucas _ 13 7 [2, 3, 157]
    (prCons pc0 (prCons pc1 (prCons pc36 prNil))) (by decide +kernel)
private theorem pc501 : Nat.Prime 7549 :=
  lower_lucas _ 13 2 [2, 3, 17, 37]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc11 prNil)))) (by decide +kernel)
private theorem pc502 : Nat.Prime 7591 :=
  lower_lucas _ 13 6 [2, 3, 5, 11, 23]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc8 prNil))))) (by decide +kernel)
private theorem pc503 : Nat.Prime 7643 :=
  lower_lucas _ 13 2 [2, 3821]
    (prCons pc0 (prCons pc377 prNil)) (by decide +kernel)
private theorem pc504 : Nat.Prime 7649 :=
  lower_lucas _ 13 3 [2, 239]
    (prCons pc0 (prCons pc51 prNil)) (by decide +kernel)
private theorem pc505 : Nat.Prime 7681 :=
  lower_lucas _ 13 17 [2, 3, 5]
    (prCons pc0 (prCons pc1 (prCons pc2 prNil))) (by decide +kernel)
private theorem pc506 : Nat.Prime 7723 :=
  lower_lucas _ 13 3 [2, 3, 11, 13]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc5 prNil)))) (by decide +kernel)
private theorem pc507 : Nat.Prime 7727 :=
  lower_lucas _ 13 5 [2, 3863]
    (prCons pc0 (prCons pc381 prNil)) (by decide +kernel)
private theorem pc508 : Nat.Prime 7937 :=
  lower_lucas _ 13 3 [2, 31]
    (prCons pc0 (prCons pc10 prNil)) (by decide +kernel)
private theorem pc509 : Nat.Prime 8009 :=
  lower_lucas _ 13 3 [2, 7, 11, 13]
    (prCons pc0 (prCons pc3 (prCons pc4 (prCons pc5 prNil)))) (by decide +kernel)
private theorem pc510 : Nat.Prime 8117 :=
  lower_lucas _ 13 2 [2, 2029]
    (prCons pc0 (prCons pc272 prNil)) (by decide +kernel)
private theorem pc511 : Nat.Prime 8147 :=
  lower_lucas _ 13 2 [2, 4073]
    (prCons pc0 (prCons pc392 prNil)) (by decide +kernel)
private theorem pc512 : Nat.Prime 8191 :=
  lower_lucas _ 13 17 [2, 3, 5, 7, 13]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc5 prNil))))) (by decide +kernel)
private theorem pc513 : Nat.Prime 8221 :=
  lower_lucas _ 14 2 [2, 3, 5, 137]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc32 prNil)))) (by decide +kernel)
private theorem pc514 : Nat.Prime 8231 :=
  lower_lucas _ 14 11 [2, 5, 823]
    (prCons pc0 (prCons pc2 (prCons pc139 prNil))) (by decide +kernel)
private theorem pc515 : Nat.Prime 8273 :=
  lower_lucas _ 14 3 [2, 11, 47]
    (prCons pc0 (prCons pc4 (prCons pc14 prNil))) (by decide +kernel)
private theorem pc516 : Nat.Prime 8291 :=
  lower_lucas _ 14 2 [2, 5, 829]
    (prCons pc0 (prCons pc2 (prCons pc141 prNil))) (by decide +kernel)
private theorem pc517 : Nat.Prime 8521 :=
  lower_lucas _ 14 13 [2, 3, 5, 71]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc19 prNil)))) (by decide +kernel)
private theorem pc518 : Nat.Prime 8563 :=
  lower_lucas _ 14 2 [2, 3, 1427]
    (prCons pc0 (prCons pc1 (prCons pc213 prNil))) (by decide +kernel)
private theorem pc519 : Nat.Prime 8629 :=
  lower_lucas _ 14 6 [2, 3, 719]
    (prCons pc0 (prCons pc1 (prCons pc125 prNil))) (by decide +kernel)
private theorem pc520 : Nat.Prime 8663 :=
  lower_lucas _ 14 5 [2, 61, 71]
    (prCons pc0 (prCons pc17 (prCons pc19 prNil))) (by decide +kernel)
private theorem pc521 : Nat.Prime 8681 :=
  lower_lucas _ 14 15 [2, 5, 7, 31]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc10 prNil)))) (by decide +kernel)
private theorem pc522 : Nat.Prime 8689 :=
  lower_lucas _ 14 13 [2, 3, 181]
    (prCons pc0 (prCons pc1 (prCons pc41 prNil))) (by decide +kernel)
private theorem pc523 : Nat.Prime 8747 :=
  lower_lucas _ 14 2 [2, 4373]
    (prCons pc0 (prCons pc402 prNil)) (by decide +kernel)
private theorem pc524 : Nat.Prime 8807 :=
  lower_lucas _ 14 5 [2, 7, 17, 37]
    (prCons pc0 (prCons pc3 (prCons pc6 (prCons pc11 prNil)))) (by decide +kernel)
private theorem pc525 : Nat.Prime 8819 :=
  lower_lucas _ 14 2 [2, 4409]
    (prCons pc0 (prCons pc403 prNil)) (by decide +kernel)
private theorem pc526 : Nat.Prime 8861 :=
  lower_lucas _ 14 2 [2, 5, 443]
    (prCons pc0 (prCons pc2 (prCons pc85 prNil))) (by decide +kernel)
private theorem pc527 : Nat.Prime 8923 :=
  lower_lucas _ 14 2 [2, 3, 1487]
    (prCons pc0 (prCons pc1 (prCons pc222 prNil))) (by decide +kernel)
private theorem pc528 : Nat.Prime 8941 :=
  lower_lucas _ 14 6 [2, 3, 5, 149]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc34 prNil)))) (by decide +kernel)
private theorem pc529 : Nat.Prime 8999 :=
  lower_lucas _ 14 7 [2, 11, 409]
    (prCons pc0 (prCons pc4 (prCons pc79 prNil))) (by decide +kernel)
private theorem pc530 : Nat.Prime 9091 :=
  lower_lucas _ 14 3 [2, 3, 5, 101]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc25 prNil)))) (by decide +kernel)
private theorem pc531 : Nat.Prime 9157 :=
  lower_lucas _ 14 6 [2, 3, 7, 109]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc28 prNil)))) (by decide +kernel)
private theorem pc532 : Nat.Prime 9181 :=
  lower_lucas _ 14 2 [2, 3, 5, 17]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc6 prNil)))) (by decide +kernel)
private theorem pc533 : Nat.Prime 9203 :=
  lower_lucas _ 14 2 [2, 43, 107]
    (prCons pc0 (prCons pc13 (prCons pc27 prNil))) (by decide +kernel)
private theorem pc534 : Nat.Prime 9241 :=
  lower_lucas _ 14 13 [2, 3, 5, 7, 11]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc4 prNil))))) (by decide +kernel)
private theorem pc535 : Nat.Prime 9323 :=
  lower_lucas _ 14 2 [2, 59, 79]
    (prCons pc0 (prCons pc16 (prCons pc21 prNil))) (by decide +kernel)
private theorem pc536 : Nat.Prime 9337 :=
  lower_lucas _ 14 5 [2, 3, 389]
    (prCons pc0 (prCons pc1 (prCons pc76 prNil))) (by decide +kernel)
private theorem pc537 : Nat.Prime 9413 :=
  lower_lucas _ 14 3 [2, 13, 181]
    (prCons pc0 (prCons pc5 (prCons pc41 prNil))) (by decide +kernel)
private theorem pc538 : Nat.Prime 9421 :=
  lower_lucas _ 14 2 [2, 3, 5, 157]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc36 prNil)))) (by decide +kernel)
private theorem pc539 : Nat.Prime 9437 :=
  lower_lucas _ 14 2 [2, 7, 337]
    (prCons pc0 (prCons pc3 (prCons pc67 prNil))) (by decide +kernel)
private theorem pc540 : Nat.Prime 9601 :=
  lower_lucas _ 14 13 [2, 3, 5]
    (prCons pc0 (prCons pc1 (prCons pc2 prNil))) (by decide +kernel)
private theorem pc541 : Nat.Prime 9623 :=
  lower_lucas _ 14 5 [2, 17, 283]
    (prCons pc0 (prCons pc6 (prCons pc60 prNil))) (by decide +kernel)
private theorem pc542 : Nat.Prime 9689 :=
  lower_lucas _ 14 3 [2, 7, 173]
    (prCons pc0 (prCons pc3 (prCons pc39 prNil))) (by decide +kernel)
private theorem pc543 : Nat.Prime 9749 :=
  lower_lucas _ 14 2 [2, 2437]
    (prCons pc0 (prCons pc297 prNil)) (by decide +kernel)
private theorem pc544 : Nat.Prime 9851 :=
  lower_lucas _ 14 2 [2, 5, 197]
    (prCons pc0 (prCons pc2 (prCons pc44 prNil))) (by decide +kernel)
private theorem pc545 : Nat.Prime 9901 :=
  lower_lucas _ 14 2 [2, 3, 5, 11]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 prNil)))) (by decide +kernel)
private theorem pc546 : Nat.Prime 9929 :=
  lower_lucas _ 14 3 [2, 17, 73]
    (prCons pc0 (prCons pc6 (prCons pc20 prNil))) (by decide +kernel)
private theorem pc547 : Nat.Prime 9949 :=
  lower_lucas _ 14 2 [2, 3, 829]
    (prCons pc0 (prCons pc1 (prCons pc141 prNil))) (by decide +kernel)
private theorem pc548 : Nat.Prime 10139 :=
  lower_lucas _ 14 2 [2, 37, 137]
    (prCons pc0 (prCons pc11 (prCons pc32 prNil))) (by decide +kernel)
private theorem pc549 : Nat.Prime 10181 :=
  lower_lucas _ 14 2 [2, 5, 509]
    (prCons pc0 (prCons pc2 (prCons pc96 prNil))) (by decide +kernel)
private theorem pc550 : Nat.Prime 10243 :=
  lower_lucas _ 14 7 [2, 3, 569]
    (prCons pc0 (prCons pc1 (prCons pc103 prNil))) (by decide +kernel)
private theorem pc551 : Nat.Prime 10259 :=
  lower_lucas _ 14 2 [2, 23, 223]
    (prCons pc0 (prCons pc8 (prCons pc47 prNil))) (by decide +kernel)
private theorem pc552 : Nat.Prime 10459 :=
  lower_lucas _ 14 2 [2, 3, 7, 83]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc22 prNil)))) (by decide +kernel)
private theorem pc553 : Nat.Prime 10499 :=
  lower_lucas _ 14 2 [2, 29, 181]
    (prCons pc0 (prCons pc9 (prCons pc41 prNil))) (by decide +kernel)
private theorem pc554 : Nat.Prime 10663 :=
  lower_lucas _ 14 3 [2, 3, 1777]
    (prCons pc0 (prCons pc1 (prCons pc249 prNil))) (by decide +kernel)
private theorem pc555 : Nat.Prime 10691 :=
  lower_lucas _ 14 2 [2, 5, 1069]
    (prCons pc0 (prCons pc2 (prCons pc173 prNil))) (by decide +kernel)
private theorem pc556 : Nat.Prime 10831 :=
  lower_lucas _ 14 7 [2, 3, 5, 19]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc7 prNil)))) (by decide +kernel)
private theorem pc557 : Nat.Prime 10889 :=
  lower_lucas _ 14 3 [2, 1361]
    (prCons pc0 (prCons pc206 prNil)) (by decide +kernel)
private theorem pc558 : Nat.Prime 10891 :=
  lower_lucas _ 14 2 [2, 3, 5, 11]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 prNil)))) (by decide +kernel)
private theorem pc559 : Nat.Prime 10949 :=
  lower_lucas _ 14 2 [2, 7, 17, 23]
    (prCons pc0 (prCons pc3 (prCons pc6 (prCons pc8 prNil)))) (by decide +kernel)
private theorem pc560 : Nat.Prime 10957 :=
  lower_lucas _ 14 5 [2, 3, 11, 83]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc22 prNil)))) (by decide +kernel)
private theorem pc561 : Nat.Prime 11059 :=
  lower_lucas _ 14 10 [2, 3, 19, 97]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc24 prNil)))) (by decide +kernel)
private theorem pc562 : Nat.Prime 11119 :=
  lower_lucas _ 14 3 [2, 3, 17, 109]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc28 prNil)))) (by decide +kernel)
private theorem pc563 : Nat.Prime 11299 :=
  lower_lucas _ 14 3 [2, 3, 7, 269]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc56 prNil)))) (by decide +kernel)
private theorem pc564 : Nat.Prime 11311 :=
  lower_lucas _ 14 3 [2, 3, 5, 13, 29]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc5 (prCons pc9 prNil))))) (by decide +kernel)
private theorem pc565 : Nat.Prime 11443 :=
  lower_lucas _ 14 2 [2, 3, 1907]
    (prCons pc0 (prCons pc1 (prCons pc261 prNil))) (by decide +kernel)
private theorem pc566 : Nat.Prime 11717 :=
  lower_lucas _ 14 2 [2, 29, 101]
    (prCons pc0 (prCons pc9 (prCons pc25 prNil))) (by decide +kernel)
private theorem pc567 : Nat.Prime 11801 :=
  lower_lucas _ 14 3 [2, 5, 59]
    (prCons pc0 (prCons pc2 (prCons pc16 prNil))) (by decide +kernel)
private theorem pc568 : Nat.Prime 11897 :=
  lower_lucas _ 14 3 [2, 1487]
    (prCons pc0 (prCons pc222 prNil)) (by decide +kernel)
private theorem pc569 : Nat.Prime 12101 :=
  lower_lucas _ 14 3 [2, 5, 11]
    (prCons pc0 (prCons pc2 (prCons pc4 prNil))) (by decide +kernel)
private theorem pc570 : Nat.Prime 12163 :=
  lower_lucas _ 14 5 [2, 3, 2027]
    (prCons pc0 (prCons pc1 (prCons pc271 prNil))) (by decide +kernel)
private theorem pc571 : Nat.Prime 12281 :=
  lower_lucas _ 14 3 [2, 5, 307]
    (prCons pc0 (prCons pc2 (prCons pc62 prNil))) (by decide +kernel)
private theorem pc572 : Nat.Prime 12343 :=
  lower_lucas _ 14 7 [2, 3, 11, 17]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc6 prNil)))) (by decide +kernel)
private theorem pc573 : Nat.Prime 12421 :=
  lower_lucas _ 14 7 [2, 3, 5, 23]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc8 prNil)))) (by decide +kernel)
private theorem pc574 : Nat.Prime 12547 :=
  lower_lucas _ 14 2 [2, 3, 17, 41]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc12 prNil)))) (by decide +kernel)
private theorem pc575 : Nat.Prime 12611 :=
  lower_lucas _ 14 2 [2, 5, 13, 97]
    (prCons pc0 (prCons pc2 (prCons pc5 (prCons pc24 prNil)))) (by decide +kernel)
private theorem pc576 : Nat.Prime 12613 :=
  lower_lucas _ 14 2 [2, 3, 1051]
    (prCons pc0 (prCons pc1 (prCons pc170 prNil))) (by decide +kernel)
private theorem pc577 : Nat.Prime 12641 :=
  lower_lucas _ 14 3 [2, 5, 79]
    (prCons pc0 (prCons pc2 (prCons pc21 prNil))) (by decide +kernel)
private theorem pc578 : Nat.Prime 12671 :=
  lower_lucas _ 14 14 [2, 5, 7, 181]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc41 prNil)))) (by decide +kernel)
private theorem pc579 : Nat.Prime 12791 :=
  lower_lucas _ 14 7 [2, 5, 1279]
    (prCons pc0 (prCons pc2 (prCons pc197 prNil))) (by decide +kernel)
private theorem pc580 : Nat.Prime 12821 :=
  lower_lucas _ 14 2 [2, 5, 641]
    (prCons pc0 (prCons pc2 (prCons pc113 prNil))) (by decide +kernel)
private theorem pc581 : Nat.Prime 12829 :=
  lower_lucas _ 14 2 [2, 3, 1069]
    (prCons pc0 (prCons pc1 (prCons pc173 prNil))) (by decide +kernel)
private theorem pc582 : Nat.Prime 12911 :=
  lower_lucas _ 14 23 [2, 5, 1291]
    (prCons pc0 (prCons pc2 (prCons pc200 prNil))) (by decide +kernel)
private theorem pc583 : Nat.Prime 13063 :=
  lower_lucas _ 14 5 [2, 3, 7, 311]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc63 prNil)))) (by decide +kernel)
private theorem pc584 : Nat.Prime 13093 :=
  lower_lucas _ 14 6 [2, 3, 1091]
    (prCons pc0 (prCons pc1 (prCons pc175 prNil))) (by decide +kernel)
private theorem pc585 : Nat.Prime 13147 :=
  lower_lucas _ 14 2 [2, 3, 7, 313]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc64 prNil)))) (by decide +kernel)
private theorem pc586 : Nat.Prime 13177 :=
  lower_lucas _ 14 5 [2, 3, 61]
    (prCons pc0 (prCons pc1 (prCons pc17 prNil))) (by decide +kernel)
private theorem pc587 : Nat.Prime 13229 :=
  lower_lucas _ 14 2 [2, 3307]
    (prCons pc0 (prCons pc345 prNil)) (by decide +kernel)
private theorem pc588 : Nat.Prime 13241 :=
  lower_lucas _ 14 3 [2, 5, 331]
    (prCons pc0 (prCons pc2 (prCons pc66 prNil))) (by decide +kernel)
private theorem pc589 : Nat.Prime 13397 :=
  lower_lucas _ 14 2 [2, 17, 197]
    (prCons pc0 (prCons pc6 (prCons pc44 prNil))) (by decide +kernel)
private theorem pc590 : Nat.Prime 13441 :=
  lower_lucas _ 14 11 [2, 3, 5, 7]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 prNil)))) (by decide +kernel)
private theorem pc591 : Nat.Prime 13457 :=
  lower_lucas _ 14 3 [2, 29]
    (prCons pc0 (prCons pc9 prNil)) (by decide +kernel)
private theorem pc592 : Nat.Prime 13469 :=
  lower_lucas _ 14 2 [2, 7, 13, 37]
    (prCons pc0 (prCons pc3 (prCons pc5 (prCons pc11 prNil)))) (by decide +kernel)
private theorem pc593 : Nat.Prime 13763 :=
  lower_lucas _ 14 2 [2, 7, 983]
    (prCons pc0 (prCons pc3 (prCons pc160 prNil))) (by decide +kernel)
private theorem pc594 : Nat.Prime 13807 :=
  lower_lucas _ 14 5 [2, 3, 13, 59]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc16 prNil)))) (by decide +kernel)
private theorem pc595 : Nat.Prime 13831 :=
  lower_lucas _ 14 6 [2, 3, 5, 461]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc88 prNil)))) (by decide +kernel)
private theorem pc596 : Nat.Prime 13859 :=
  lower_lucas _ 14 2 [2, 13, 41]
    (prCons pc0 (prCons pc5 (prCons pc12 prNil))) (by decide +kernel)
private theorem pc597 : Nat.Prime 13879 :=
  lower_lucas _ 14 6 [2, 3, 257]
    (prCons pc0 (prCons pc1 (prCons pc54 prNil))) (by decide +kernel)
private theorem pc598 : Nat.Prime 13931 :=
  lower_lucas _ 14 2 [2, 5, 7, 199]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc45 prNil)))) (by decide +kernel)
private theorem pc599 : Nat.Prime 13963 :=
  lower_lucas _ 14 3 [2, 3, 13, 179]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc40 prNil)))) (by decide +kernel)
private theorem pc600 : Nat.Prime 14009 :=
  lower_lucas _ 14 3 [2, 17, 103]
    (prCons pc0 (prCons pc6 (prCons pc26 prNil))) (by decide +kernel)
private theorem pc601 : Nat.Prime 14051 :=
  lower_lucas _ 14 2 [2, 5, 281]
    (prCons pc0 (prCons pc2 (prCons pc59 prNil))) (by decide +kernel)
private theorem pc602 : Nat.Prime 14149 :=
  lower_lucas _ 14 6 [2, 3, 131]
    (prCons pc0 (prCons pc1 (prCons pc31 prNil))) (by decide +kernel)
private theorem pc603 : Nat.Prime 14159 :=
  lower_lucas _ 14 13 [2, 7079]
    (prCons pc0 (prCons pc492 prNil)) (by decide +kernel)
private theorem pc604 : Nat.Prime 14177 :=
  lower_lucas _ 14 3 [2, 443]
    (prCons pc0 (prCons pc85 prNil)) (by decide +kernel)
private theorem pc605 : Nat.Prime 14389 :=
  lower_lucas _ 14 2 [2, 3, 11, 109]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc28 prNil)))) (by decide +kernel)
private theorem pc606 : Nat.Prime 14449 :=
  lower_lucas _ 14 22 [2, 3, 7, 43]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc13 prNil)))) (by decide +kernel)
private theorem pc607 : Nat.Prime 14669 :=
  lower_lucas _ 14 2 [2, 19, 193]
    (prCons pc0 (prCons pc7 (prCons pc43 prNil))) (by decide +kernel)
private theorem pc608 : Nat.Prime 14713 :=
  lower_lucas _ 14 5 [2, 3, 613]
    (prCons pc0 (prCons pc1 (prCons pc110 prNil))) (by decide +kernel)
private theorem pc609 : Nat.Prime 15013 :=
  lower_lucas _ 14 2 [2, 3, 139]
    (prCons pc0 (prCons pc1 (prCons pc33 prNil))) (by decide +kernel)
private theorem pc610 : Nat.Prime 15173 :=
  lower_lucas _ 14 2 [2, 3793]
    (prCons pc0 (prCons pc374 prNil)) (by decide +kernel)
private theorem pc611 : Nat.Prime 15227 :=
  lower_lucas _ 14 2 [2, 23, 331]
    (prCons pc0 (prCons pc8 (prCons pc66 prNil))) (by decide +kernel)
private theorem pc612 : Nat.Prime 15307 :=
  lower_lucas _ 14 3 [2, 3, 2551]
    (prCons pc0 (prCons pc1 (prCons pc304 prNil))) (by decide +kernel)
private theorem pc613 : Nat.Prime 15473 :=
  lower_lucas _ 14 3 [2, 967]
    (prCons pc0 (prCons pc157 prNil)) (by decide +kernel)
private theorem pc614 : Nat.Prime 15737 :=
  lower_lucas _ 14 3 [2, 7, 281]
    (prCons pc0 (prCons pc3 (prCons pc59 prNil))) (by decide +kernel)
private theorem pc615 : Nat.Prime 15739 :=
  lower_lucas _ 14 2 [2, 3, 43, 61]
    (prCons pc0 (prCons pc1 (prCons pc13 (prCons pc17 prNil)))) (by decide +kernel)
private theorem pc616 : Nat.Prime 15773 :=
  lower_lucas _ 14 2 [2, 3943]
    (prCons pc0 (prCons pc385 prNil)) (by decide +kernel)
private theorem pc617 : Nat.Prime 15817 :=
  lower_lucas _ 14 5 [2, 3, 659]
    (prCons pc0 (prCons pc1 (prCons pc117 prNil))) (by decide +kernel)
private theorem pc618 : Nat.Prime 15859 :=
  lower_lucas _ 14 2 [2, 3, 881]
    (prCons pc0 (prCons pc1 (prCons pc146 prNil))) (by decide +kernel)
private theorem pc619 : Nat.Prime 16007 :=
  lower_lucas _ 14 5 [2, 53, 151]
    (prCons pc0 (prCons pc15 (prCons pc35 prNil))) (by decide +kernel)
private theorem pc620 : Nat.Prime 16361 :=
  lower_lucas _ 14 3 [2, 5, 409]
    (prCons pc0 (prCons pc2 (prCons pc79 prNil))) (by decide +kernel)
private theorem pc621 : Nat.Prime 16411 :=
  lower_lucas _ 15 3 [2, 3, 5, 547]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc100 prNil)))) (by decide +kernel)
private theorem pc622 : Nat.Prime 16811 :=
  lower_lucas _ 15 7 [2, 5, 41]
    (prCons pc0 (prCons pc2 (prCons pc12 prNil))) (by decide +kernel)
private theorem pc623 : Nat.Prime 16831 :=
  lower_lucas _ 15 6 [2, 3, 5, 11, 17]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc6 prNil))))) (by decide +kernel)
private theorem pc624 : Nat.Prime 16889 :=
  lower_lucas _ 15 3 [2, 2111]
    (prCons pc0 (prCons pc277 prNil)) (by decide +kernel)
private theorem pc625 : Nat.Prime 17231 :=
  lower_lucas _ 15 13 [2, 5, 1723]
    (prCons pc0 (prCons pc2 (prCons pc244 prNil))) (by decide +kernel)
private theorem pc626 : Nat.Prime 17351 :=
  lower_lucas _ 15 11 [2, 5, 347]
    (prCons pc0 (prCons pc2 (prCons pc68 prNil))) (by decide +kernel)
private theorem pc627 : Nat.Prime 17401 :=
  lower_lucas _ 15 11 [2, 3, 5, 29]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc9 prNil)))) (by decide +kernel)
private theorem pc628 : Nat.Prime 17491 :=
  lower_lucas _ 15 3 [2, 3, 5, 11, 53]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc15 prNil))))) (by decide +kernel)
private theorem pc629 : Nat.Prime 17497 :=
  lower_lucas _ 15 5 [2, 3]
    (prCons pc0 (prCons pc1 prNil)) (by decide +kernel)
private theorem pc630 : Nat.Prime 17551 :=
  lower_lucas _ 15 3 [2, 3, 5, 13]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc5 prNil)))) (by decide +kernel)
private theorem pc631 : Nat.Prime 17881 :=
  lower_lucas _ 15 7 [2, 3, 5, 149]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc34 prNil)))) (by decide +kernel)
private theorem pc632 : Nat.Prime 18077 :=
  lower_lucas _ 15 2 [2, 4519]
    (prCons pc0 (prCons pc408 prNil)) (by decide +kernel)
private theorem pc633 : Nat.Prime 18143 :=
  lower_lucas _ 15 5 [2, 47, 193]
    (prCons pc0 (prCons pc14 (prCons pc43 prNil))) (by decide +kernel)
private theorem pc634 : Nat.Prime 18367 :=
  lower_lucas _ 15 3 [2, 3, 3061]
    (prCons pc0 (prCons pc1 (prCons pc333 prNil))) (by decide +kernel)
private theorem pc635 : Nat.Prime 18413 :=
  lower_lucas _ 15 2 [2, 4603]
    (prCons pc0 (prCons pc411 prNil)) (by decide +kernel)
private theorem pc636 : Nat.Prime 18433 :=
  lower_lucas _ 15 5 [2, 3]
    (prCons pc0 (prCons pc1 prNil)) (by decide +kernel)
private theorem pc637 : Nat.Prime 18713 :=
  lower_lucas _ 15 3 [2, 2339]
    (prCons pc0 (prCons pc290 prNil)) (by decide +kernel)
private theorem pc638 : Nat.Prime 18731 :=
  lower_lucas _ 15 2 [2, 5, 1873]
    (prCons pc0 (prCons pc2 (prCons pc256 prNil))) (by decide +kernel)
private theorem pc639 : Nat.Prime 19031 :=
  lower_lucas _ 15 11 [2, 5, 11, 173]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc39 prNil)))) (by decide +kernel)
private theorem pc640 : Nat.Prime 19373 :=
  lower_lucas _ 15 2 [2, 29, 167]
    (prCons pc0 (prCons pc9 (prCons pc38 prNil))) (by decide +kernel)
private theorem pc641 : Nat.Prime 19387 :=
  lower_lucas _ 15 2 [2, 3, 359]
    (prCons pc0 (prCons pc1 (prCons pc71 prNil))) (by decide +kernel)
private theorem pc642 : Nat.Prime 19423 :=
  lower_lucas _ 15 3 [2, 3, 13, 83]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc22 prNil)))) (by decide +kernel)
private theorem pc643 : Nat.Prime 19433 :=
  lower_lucas _ 15 3 [2, 7, 347]
    (prCons pc0 (prCons pc3 (prCons pc68 prNil))) (by decide +kernel)
private theorem pc644 : Nat.Prime 19603 :=
  lower_lucas _ 15 2 [2, 3, 11]
    (prCons pc0 (prCons pc1 (prCons pc4 prNil))) (by decide +kernel)
private theorem pc645 : Nat.Prime 19751 :=
  lower_lucas _ 15 7 [2, 5, 79]
    (prCons pc0 (prCons pc2 (prCons pc21 prNil))) (by decide +kernel)
private theorem pc646 : Nat.Prime 19793 :=
  lower_lucas _ 15 3 [2, 1237]
    (prCons pc0 (prCons pc193 prNil)) (by decide +kernel)
private theorem pc647 : Nat.Prime 19961 :=
  lower_lucas _ 15 6 [2, 5, 499]
    (prCons pc0 (prCons pc2 (prCons pc94 prNil))) (by decide +kernel)
private theorem pc648 : Nat.Prime 20149 :=
  lower_lucas _ 15 2 [2, 3, 23, 73]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc20 prNil)))) (by decide +kernel)
private theorem pc649 : Nat.Prime 20333 :=
  lower_lucas _ 15 3 [2, 13, 17, 23]
    (prCons pc0 (prCons pc5 (prCons pc6 (prCons pc8 prNil)))) (by decide +kernel)
private theorem pc650 : Nat.Prime 20717 :=
  lower_lucas _ 15 2 [2, 5179]
    (prCons pc0 (prCons pc430 prNil)) (by decide +kernel)
private theorem pc651 : Nat.Prime 20753 :=
  lower_lucas _ 15 3 [2, 1297]
    (prCons pc0 (prCons pc201 prNil)) (by decide +kernel)
private theorem pc652 : Nat.Prime 20789 :=
  lower_lucas _ 15 2 [2, 5197]
    (prCons pc0 (prCons pc432 prNil)) (by decide +kernel)
private theorem pc653 : Nat.Prime 21001 :=
  lower_lucas _ 15 11 [2, 3, 5, 7]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 prNil)))) (by decide +kernel)
private theorem pc654 : Nat.Prime 21013 :=
  lower_lucas _ 15 2 [2, 3, 17, 103]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc26 prNil)))) (by decide +kernel)
private theorem pc655 : Nat.Prime 21101 :=
  lower_lucas _ 15 2 [2, 5, 211]
    (prCons pc0 (prCons pc2 (prCons pc46 prNil))) (by decide +kernel)
private theorem pc656 : Nat.Prime 21221 :=
  lower_lucas _ 15 2 [2, 5, 1061]
    (prCons pc0 (prCons pc2 (prCons pc171 prNil))) (by decide +kernel)
private theorem pc657 : Nat.Prime 21391 :=
  lower_lucas _ 15 6 [2, 3, 5, 23, 31]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc8 (prCons pc10 prNil))))) (by decide +kernel)
private theorem pc658 : Nat.Prime 21433 :=
  lower_lucas _ 15 5 [2, 3, 19, 47]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc14 prNil)))) (by decide +kernel)
private theorem pc659 : Nat.Prime 21521 :=
  lower_lucas _ 15 3 [2, 5, 269]
    (prCons pc0 (prCons pc2 (prCons pc56 prNil))) (by decide +kernel)
private theorem pc660 : Nat.Prime 21559 :=
  lower_lucas _ 15 15 [2, 3, 3593]
    (prCons pc0 (prCons pc1 (prCons pc366 prNil))) (by decide +kernel)
private theorem pc661 : Nat.Prime 21613 :=
  lower_lucas _ 15 2 [2, 3, 1801]
    (prCons pc0 (prCons pc1 (prCons pc251 prNil))) (by decide +kernel)
private theorem pc662 : Nat.Prime 21739 :=
  lower_lucas _ 15 2 [2, 3, 3623]
    (prCons pc0 (prCons pc1 (prCons pc368 prNil))) (by decide +kernel)
private theorem pc663 : Nat.Prime 21851 :=
  lower_lucas _ 15 6 [2, 5, 19, 23]
    (prCons pc0 (prCons pc2 (prCons pc7 (prCons pc8 prNil)))) (by decide +kernel)
private theorem pc664 : Nat.Prime 22003 :=
  lower_lucas _ 15 2 [2, 3, 19, 193]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc43 prNil)))) (by decide +kernel)
private theorem pc665 : Nat.Prime 22051 :=
  lower_lucas _ 15 3 [2, 3, 5, 7]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 prNil)))) (by decide +kernel)
private theorem pc666 : Nat.Prime 22063 :=
  lower_lucas _ 15 5 [2, 3, 3677]
    (prCons pc0 (prCons pc1 (prCons pc371 prNil))) (by decide +kernel)
private theorem pc667 : Nat.Prime 22123 :=
  lower_lucas _ 15 2 [2, 3, 1229]
    (prCons pc0 (prCons pc1 (prCons pc191 prNil))) (by decide +kernel)
private theorem pc668 : Nat.Prime 22129 :=
  lower_lucas _ 15 19 [2, 3, 461]
    (prCons pc0 (prCons pc1 (prCons pc88 prNil))) (by decide +kernel)
private theorem pc669 : Nat.Prime 22433 :=
  lower_lucas _ 15 3 [2, 701]
    (prCons pc0 (prCons pc123 prNil)) (by decide +kernel)
private theorem pc670 : Nat.Prime 22447 :=
  lower_lucas _ 15 3 [2, 3, 29, 43]
    (prCons pc0 (prCons pc1 (prCons pc9 (prCons pc13 prNil)))) (by decide +kernel)
private theorem pc671 : Nat.Prime 22993 :=
  lower_lucas _ 15 5 [2, 3, 479]
    (prCons pc0 (prCons pc1 (prCons pc91 prNil))) (by decide +kernel)
private theorem pc672 : Nat.Prime 23071 :=
  lower_lucas _ 15 3 [2, 3, 5, 769]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc132 prNil)))) (by decide +kernel)
private theorem pc673 : Nat.Prime 23117 :=
  lower_lucas _ 15 2 [2, 5779]
    (prCons pc0 (prCons pc453 prNil)) (by decide +kernel)
private theorem pc674 : Nat.Prime 23279 :=
  lower_lucas _ 15 7 [2, 103, 113]
    (prCons pc0 (prCons pc26 (prCons pc29 prNil))) (by decide +kernel)
private theorem pc675 : Nat.Prime 23603 :=
  lower_lucas _ 15 2 [2, 11801]
    (prCons pc0 (prCons pc567 prNil)) (by decide +kernel)
private theorem pc676 : Nat.Prime 23689 :=
  lower_lucas _ 15 11 [2, 3, 7, 47]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc14 prNil)))) (by decide +kernel)
private theorem pc677 : Nat.Prime 23719 :=
  lower_lucas _ 15 6 [2, 3, 59, 67]
    (prCons pc0 (prCons pc1 (prCons pc16 (prCons pc18 prNil)))) (by decide +kernel)
private theorem pc678 : Nat.Prime 24049 :=
  lower_lucas _ 15 19 [2, 3, 167]
    (prCons pc0 (prCons pc1 (prCons pc38 prNil))) (by decide +kernel)
private theorem pc679 : Nat.Prime 24121 :=
  lower_lucas _ 15 13 [2, 3, 5, 67]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc18 prNil)))) (by decide +kernel)
private theorem pc680 : Nat.Prime 24197 :=
  lower_lucas _ 15 2 [2, 23, 263]
    (prCons pc0 (prCons pc8 (prCons pc55 prNil))) (by decide +kernel)
private theorem pc681 : Nat.Prime 24281 :=
  lower_lucas _ 15 3 [2, 5, 607]
    (prCons pc0 (prCons pc2 (prCons pc109 prNil))) (by decide +kernel)
private theorem pc682 : Nat.Prime 24359 :=
  lower_lucas _ 15 11 [2, 19, 641]
    (prCons pc0 (prCons pc7 (prCons pc113 prNil))) (by decide +kernel)
private theorem pc683 : Nat.Prime 24379 :=
  lower_lucas _ 15 2 [2, 3, 17, 239]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc51 prNil)))) (by decide +kernel)
private theorem pc684 : Nat.Prime 24391 :=
  lower_lucas _ 15 3 [2, 3, 5, 271]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc57 prNil)))) (by decide +kernel)
private theorem pc685 : Nat.Prime 24979 :=
  lower_lucas _ 15 2 [2, 3, 23, 181]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc41 prNil)))) (by decide +kernel)
private theorem pc686 : Nat.Prime 25073 :=
  lower_lucas _ 15 3 [2, 1567]
    (prCons pc0 (prCons pc230 prNil)) (by decide +kernel)
private theorem pc687 : Nat.Prime 25183 :=
  lower_lucas _ 15 5 [2, 3, 1399]
    (prCons pc0 (prCons pc1 (prCons pc210 prNil))) (by decide +kernel)
private theorem pc688 : Nat.Prime 25439 :=
  lower_lucas _ 15 7 [2, 7, 23, 79]
    (prCons pc0 (prCons pc3 (prCons pc8 (prCons pc21 prNil)))) (by decide +kernel)
private theorem pc689 : Nat.Prime 25643 :=
  lower_lucas _ 15 2 [2, 12821]
    (prCons pc0 (prCons pc580 prNil)) (by decide +kernel)
private theorem pc690 : Nat.Prime 25867 :=
  lower_lucas _ 15 2 [2, 3, 479]
    (prCons pc0 (prCons pc1 (prCons pc91 prNil))) (by decide +kernel)
private theorem pc691 : Nat.Prime 25873 :=
  lower_lucas _ 15 10 [2, 3, 7, 11]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc4 prNil)))) (by decide +kernel)
private theorem pc692 : Nat.Prime 26029 :=
  lower_lucas _ 15 6 [2, 3, 241]
    (prCons pc0 (prCons pc1 (prCons pc52 prNil))) (by decide +kernel)
private theorem pc693 : Nat.Prime 26083 :=
  lower_lucas _ 15 7 [2, 3, 7, 23]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc8 prNil)))) (by decide +kernel)
private theorem pc694 : Nat.Prime 26321 :=
  lower_lucas _ 15 3 [2, 5, 7, 47]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc14 prNil)))) (by decide +kernel)
private theorem pc695 : Nat.Prime 26399 :=
  lower_lucas _ 15 7 [2, 67, 197]
    (prCons pc0 (prCons pc18 (prCons pc44 prNil))) (by decide +kernel)
private theorem pc696 : Nat.Prime 26839 :=
  lower_lucas _ 15 3 [2, 3, 7, 71]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc19 prNil)))) (by decide +kernel)
private theorem pc697 : Nat.Prime 27427 :=
  lower_lucas _ 15 5 [2, 3, 7, 653]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc116 prNil)))) (by decide +kernel)
private theorem pc698 : Nat.Prime 27527 :=
  lower_lucas _ 15 5 [2, 13763]
    (prCons pc0 (prCons pc593 prNil)) (by decide +kernel)
private theorem pc699 : Nat.Prime 27847 :=
  lower_lucas _ 15 6 [2, 3, 7, 13, 17]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc5 (prCons pc6 prNil))))) (by decide +kernel)
private theorem pc700 : Nat.Prime 28019 :=
  lower_lucas _ 15 2 [2, 14009]
    (prCons pc0 (prCons pc600 prNil)) (by decide +kernel)
private theorem pc701 : Nat.Prime 28657 :=
  lower_lucas _ 15 5 [2, 3, 199]
    (prCons pc0 (prCons pc1 (prCons pc45 prNil))) (by decide +kernel)
private theorem pc702 : Nat.Prime 28697 :=
  lower_lucas _ 15 3 [2, 17, 211]
    (prCons pc0 (prCons pc6 (prCons pc46 prNil))) (by decide +kernel)
private theorem pc703 : Nat.Prime 28711 :=
  lower_lucas _ 15 3 [2, 3, 5, 11, 29]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc9 prNil))))) (by decide +kernel)
private theorem pc704 : Nat.Prime 28793 :=
  lower_lucas _ 15 3 [2, 59, 61]
    (prCons pc0 (prCons pc16 (prCons pc17 prNil))) (by decide +kernel)
private theorem pc705 : Nat.Prime 28871 :=
  lower_lucas _ 15 13 [2, 5, 2887]
    (prCons pc0 (prCons pc2 (prCons pc326 prNil))) (by decide +kernel)
private theorem pc706 : Nat.Prime 29101 :=
  lower_lucas _ 15 2 [2, 3, 5, 97]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc24 prNil)))) (by decide +kernel)
private theorem pc707 : Nat.Prime 29453 :=
  lower_lucas _ 15 2 [2, 37, 199]
    (prCons pc0 (prCons pc11 (prCons pc45 prNil))) (by decide +kernel)
private theorem pc708 : Nat.Prime 29863 :=
  lower_lucas _ 15 10 [2, 3, 7, 79]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc21 prNil)))) (by decide +kernel)
private theorem pc709 : Nat.Prime 29959 :=
  lower_lucas _ 15 6 [2, 3, 4993]
    (prCons pc0 (prCons pc1 (prCons pc424 prNil))) (by decide +kernel)
private theorem pc710 : Nat.Prime 30197 :=
  lower_lucas _ 15 2 [2, 7549]
    (prCons pc0 (prCons pc501 prNil)) (by decide +kernel)
private theorem pc711 : Nat.Prime 30347 :=
  lower_lucas _ 15 2 [2, 15173]
    (prCons pc0 (prCons pc610 prNil)) (by decide +kernel)
private theorem pc712 : Nat.Prime 30391 :=
  lower_lucas _ 15 3 [2, 3, 5, 1013]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc164 prNil)))) (by decide +kernel)
private theorem pc713 : Nat.Prime 30859 :=
  lower_lucas _ 15 2 [2, 3, 37, 139]
    (prCons pc0 (prCons pc1 (prCons pc11 (prCons pc33 prNil)))) (by decide +kernel)
private theorem pc714 : Nat.Prime 31147 :=
  lower_lucas _ 15 2 [2, 3, 29, 179]
    (prCons pc0 (prCons pc1 (prCons pc9 (prCons pc40 prNil)))) (by decide +kernel)
private theorem pc715 : Nat.Prime 31247 :=
  lower_lucas _ 15 5 [2, 17, 919]
    (prCons pc0 (prCons pc6 (prCons pc151 prNil))) (by decide +kernel)
private theorem pc716 : Nat.Prime 31327 :=
  lower_lucas _ 15 6 [2, 3, 23, 227]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc48 prNil)))) (by decide +kernel)
private theorem pc717 : Nat.Prime 31397 :=
  lower_lucas _ 15 2 [2, 47, 167]
    (prCons pc0 (prCons pc14 (prCons pc38 prNil))) (by decide +kernel)
private theorem pc718 : Nat.Prime 31481 :=
  lower_lucas _ 15 6 [2, 5, 787]
    (prCons pc0 (prCons pc2 (prCons pc134 prNil))) (by decide +kernel)
private theorem pc719 : Nat.Prime 31657 :=
  lower_lucas _ 15 5 [2, 3, 1319]
    (prCons pc0 (prCons pc1 (prCons pc203 prNil))) (by decide +kernel)
private theorem pc720 : Nat.Prime 31667 :=
  lower_lucas _ 15 2 [2, 71, 223]
    (prCons pc0 (prCons pc19 (prCons pc47 prNil))) (by decide +kernel)
private theorem pc721 : Nat.Prime 32377 :=
  lower_lucas _ 15 5 [2, 3, 19, 71]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc19 prNil)))) (by decide +kernel)
private theorem pc722 : Nat.Prime 32413 :=
  lower_lucas _ 15 5 [2, 3, 37, 73]
    (prCons pc0 (prCons pc1 (prCons pc11 (prCons pc20 prNil)))) (by decide +kernel)
private theorem pc723 : Nat.Prime 32633 :=
  lower_lucas _ 15 3 [2, 4079]
    (prCons pc0 (prCons pc393 prNil)) (by decide +kernel)
private theorem pc724 : Nat.Prime 33023 :=
  lower_lucas _ 16 5 [2, 11, 19, 79]
    (prCons pc0 (prCons pc4 (prCons pc7 (prCons pc21 prNil)))) (by decide +kernel)
private theorem pc725 : Nat.Prime 33287 :=
  lower_lucas _ 16 5 [2, 11, 17, 89]
    (prCons pc0 (prCons pc4 (prCons pc6 (prCons pc23 prNil)))) (by decide +kernel)
private theorem pc726 : Nat.Prime 33343 :=
  lower_lucas _ 16 3 [2, 3, 5557]
    (prCons pc0 (prCons pc1 (prCons pc443 prNil))) (by decide +kernel)
private theorem pc727 : Nat.Prime 33587 :=
  lower_lucas _ 16 6 [2, 7, 2399]
    (prCons pc0 (prCons pc3 (prCons pc294 prNil))) (by decide +kernel)
private theorem pc728 : Nat.Prime 33739 :=
  lower_lucas _ 16 2 [2, 3, 5623]
    (prCons pc0 (prCons pc1 (prCons pc445 prNil))) (by decide +kernel)
private theorem pc729 : Nat.Prime 34019 :=
  lower_lucas _ 16 2 [2, 73, 233]
    (prCons pc0 (prCons pc20 (prCons pc50 prNil))) (by decide +kernel)
private theorem pc730 : Nat.Prime 34033 :=
  lower_lucas _ 16 7 [2, 3, 709]
    (prCons pc0 (prCons pc1 (prCons pc124 prNil))) (by decide +kernel)
private theorem pc731 : Nat.Prime 34127 :=
  lower_lucas _ 16 5 [2, 113, 151]
    (prCons pc0 (prCons pc29 (prCons pc35 prNil))) (by decide +kernel)
private theorem pc732 : Nat.Prime 34183 :=
  lower_lucas _ 16 3 [2, 3, 211]
    (prCons pc0 (prCons pc1 (prCons pc46 prNil))) (by decide +kernel)
private theorem pc733 : Nat.Prime 34259 :=
  lower_lucas _ 16 2 [2, 7, 2447]
    (prCons pc0 (prCons pc3 (prCons pc299 prNil))) (by decide +kernel)
private theorem pc734 : Nat.Prime 34687 :=
  lower_lucas _ 16 5 [2, 3, 41, 47]
    (prCons pc0 (prCons pc1 (prCons pc12 (prCons pc14 prNil)))) (by decide +kernel)
private theorem pc735 : Nat.Prime 34883 :=
  lower_lucas _ 16 2 [2, 107, 163]
    (prCons pc0 (prCons pc27 (prCons pc37 prNil))) (by decide +kernel)
private theorem pc736 : Nat.Prime 35081 :=
  lower_lucas _ 16 3 [2, 5, 877]
    (prCons pc0 (prCons pc2 (prCons pc145 prNil))) (by decide +kernel)
private theorem pc737 : Nat.Prime 35353 :=
  lower_lucas _ 16 5 [2, 3, 491]
    (prCons pc0 (prCons pc1 (prCons pc93 prNil))) (by decide +kernel)
private theorem pc738 : Nat.Prime 35401 :=
  lower_lucas _ 16 13 [2, 3, 5, 59]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc16 prNil)))) (by decide +kernel)
private theorem pc739 : Nat.Prime 35993 :=
  lower_lucas _ 16 3 [2, 11, 409]
    (prCons pc0 (prCons pc4 (prCons pc79 prNil))) (by decide +kernel)
private theorem pc740 : Nat.Prime 36109 :=
  lower_lucas _ 16 2 [2, 3, 17, 59]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc16 prNil)))) (by decide +kernel)
private theorem pc741 : Nat.Prime 36373 :=
  lower_lucas _ 16 2 [2, 3, 7, 433]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc83 prNil)))) (by decide +kernel)
private theorem pc742 : Nat.Prime 36433 :=
  lower_lucas _ 16 5 [2, 3, 11, 23]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc8 prNil)))) (by decide +kernel)
private theorem pc743 : Nat.Prime 36809 :=
  lower_lucas _ 16 3 [2, 43, 107]
    (prCons pc0 (prCons pc13 (prCons pc27 prNil))) (by decide +kernel)
private theorem pc744 : Nat.Prime 37019 :=
  lower_lucas _ 16 2 [2, 83, 223]
    (prCons pc0 (prCons pc22 (prCons pc47 prNil))) (by decide +kernel)
private theorem pc745 : Nat.Prime 37171 :=
  lower_lucas _ 16 3 [2, 3, 5, 7, 59]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc16 prNil))))) (by decide +kernel)
private theorem pc746 : Nat.Prime 37307 :=
  lower_lucas _ 16 2 [2, 23, 811]
    (prCons pc0 (prCons pc8 (prCons pc137 prNil))) (by decide +kernel)
private theorem pc747 : Nat.Prime 37463 :=
  lower_lucas _ 16 5 [2, 18731]
    (prCons pc0 (prCons pc638 prNil)) (by decide +kernel)
private theorem pc748 : Nat.Prime 37991 :=
  lower_lucas _ 16 7 [2, 5, 29, 131]
    (prCons pc0 (prCons pc2 (prCons pc9 (prCons pc31 prNil)))) (by decide +kernel)
private theorem pc749 : Nat.Prime 38197 :=
  lower_lucas _ 16 2 [2, 3, 1061]
    (prCons pc0 (prCons pc1 (prCons pc171 prNil))) (by decide +kernel)
private theorem pc750 : Nat.Prime 38653 :=
  lower_lucas _ 16 2 [2, 3, 3221]
    (prCons pc0 (prCons pc1 (prCons pc342 prNil))) (by decide +kernel)
private theorem pc751 : Nat.Prime 38747 :=
  lower_lucas _ 16 2 [2, 19373]
    (prCons pc0 (prCons pc640 prNil)) (by decide +kernel)
private theorem pc752 : Nat.Prime 38851 :=
  lower_lucas _ 16 3 [2, 3, 5, 7, 37]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc11 prNil))))) (by decide +kernel)
private theorem pc753 : Nat.Prime 38867 :=
  lower_lucas _ 16 2 [2, 19433]
    (prCons pc0 (prCons pc643 prNil)) (by decide +kernel)
private theorem pc754 : Nat.Prime 39089 :=
  lower_lucas _ 16 3 [2, 7, 349]
    (prCons pc0 (prCons pc3 (prCons pc69 prNil))) (by decide +kernel)
private theorem pc755 : Nat.Prime 39659 :=
  lower_lucas _ 16 2 [2, 79, 251]
    (prCons pc0 (prCons pc21 (prCons pc53 prNil))) (by decide +kernel)
private theorem pc756 : Nat.Prime 39733 :=
  lower_lucas _ 16 2 [2, 3, 7, 11, 43]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc4 (prCons pc13 prNil))))) (by decide +kernel)
private theorem pc757 : Nat.Prime 40253 :=
  lower_lucas _ 16 2 [2, 29, 347]
    (prCons pc0 (prCons pc9 (prCons pc68 prNil))) (by decide +kernel)
private theorem pc758 : Nat.Prime 40433 :=
  lower_lucas _ 16 5 [2, 7, 19]
    (prCons pc0 (prCons pc3 (prCons pc7 prNil))) (by decide +kernel)
private theorem pc759 : Nat.Prime 40949 :=
  lower_lucas _ 16 2 [2, 29, 353]
    (prCons pc0 (prCons pc9 (prCons pc70 prNil))) (by decide +kernel)
private theorem pc760 : Nat.Prime 41057 :=
  lower_lucas _ 16 3 [2, 1283]
    (prCons pc0 (prCons pc198 prNil)) (by decide +kernel)
private theorem pc761 : Nat.Prime 41149 :=
  lower_lucas _ 16 2 [2, 3, 127]
    (prCons pc0 (prCons pc1 (prCons pc30 prNil))) (by decide +kernel)
private theorem pc762 : Nat.Prime 41203 :=
  lower_lucas _ 16 3 [2, 3, 7, 109]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc28 prNil)))) (by decide +kernel)
private theorem pc763 : Nat.Prime 41227 :=
  lower_lucas _ 16 2 [2, 3, 6871]
    (prCons pc0 (prCons pc1 (prCons pc486 prNil))) (by decide +kernel)
private theorem pc764 : Nat.Prime 41651 :=
  lower_lucas _ 16 2 [2, 5, 7, 17]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc6 prNil)))) (by decide +kernel)
private theorem pc765 : Nat.Prime 41849 :=
  lower_lucas _ 16 3 [2, 5231]
    (prCons pc0 (prCons pc434 prNil)) (by decide +kernel)
private theorem pc766 : Nat.Prime 42337 :=
  lower_lucas _ 16 5 [2, 3, 7]
    (prCons pc0 (prCons pc1 (prCons pc3 prNil))) (by decide +kernel)
private theorem pc767 : Nat.Prime 43541 :=
  lower_lucas _ 16 2 [2, 5, 7, 311]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc63 prNil)))) (by decide +kernel)
private theorem pc768 : Nat.Prime 43793 :=
  lower_lucas _ 16 3 [2, 7, 17, 23]
    (prCons pc0 (prCons pc3 (prCons pc6 (prCons pc8 prNil)))) (by decide +kernel)
private theorem pc769 : Nat.Prime 44357 :=
  lower_lucas _ 16 2 [2, 13, 853]
    (prCons pc0 (prCons pc5 (prCons pc142 prNil))) (by decide +kernel)
private theorem pc770 : Nat.Prime 44497 :=
  lower_lucas _ 16 5 [2, 3, 103]
    (prCons pc0 (prCons pc1 (prCons pc26 prNil))) (by decide +kernel)
private theorem pc771 : Nat.Prime 45343 :=
  lower_lucas _ 16 6 [2, 3, 11, 229]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc49 prNil)))) (by decide +kernel)
private theorem pc772 : Nat.Prime 46187 :=
  lower_lucas _ 16 2 [2, 7, 3299]
    (prCons pc0 (prCons pc3 (prCons pc344 prNil))) (by decide +kernel)
private theorem pc773 : Nat.Prime 47143 :=
  lower_lucas _ 16 6 [2, 3, 97]
    (prCons pc0 (prCons pc1 (prCons pc24 prNil))) (by decide +kernel)
private theorem pc774 : Nat.Prime 47161 :=
  lower_lucas _ 16 17 [2, 3, 5, 131]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc31 prNil)))) (by decide +kernel)
private theorem pc775 : Nat.Prime 47221 :=
  lower_lucas _ 16 6 [2, 3, 5, 787]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc134 prNil)))) (by decide +kernel)
private theorem pc776 : Nat.Prime 47279 :=
  lower_lucas _ 16 7 [2, 7, 11, 307]
    (prCons pc0 (prCons pc3 (prCons pc4 (prCons pc62 prNil)))) (by decide +kernel)
private theorem pc777 : Nat.Prime 47533 :=
  lower_lucas _ 16 2 [2, 3, 17, 233]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc50 prNil)))) (by decide +kernel)
private theorem pc778 : Nat.Prime 47657 :=
  lower_lucas _ 16 3 [2, 7, 23, 37]
    (prCons pc0 (prCons pc3 (prCons pc8 (prCons pc11 prNil)))) (by decide +kernel)
private theorem pc779 : Nat.Prime 47807 :=
  lower_lucas _ 16 5 [2, 11, 41, 53]
    (prCons pc0 (prCons pc4 (prCons pc12 (prCons pc15 prNil)))) (by decide +kernel)
private theorem pc780 : Nat.Prime 47903 :=
  lower_lucas _ 16 7 [2, 43, 557]
    (prCons pc0 (prCons pc13 (prCons pc101 prNil))) (by decide +kernel)
private theorem pc781 : Nat.Prime 48761 :=
  lower_lucas _ 16 3 [2, 5, 23, 53]
    (prCons pc0 (prCons pc2 (prCons pc8 (prCons pc15 prNil)))) (by decide +kernel)
private theorem pc782 : Nat.Prime 48821 :=
  lower_lucas _ 16 2 [2, 5, 2441]
    (prCons pc0 (prCons pc2 (prCons pc298 prNil))) (by decide +kernel)
private theorem pc783 : Nat.Prime 48871 :=
  lower_lucas _ 16 3 [2, 3, 5, 181]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc41 prNil)))) (by decide +kernel)
private theorem pc784 : Nat.Prime 49547 :=
  lower_lucas _ 16 2 [2, 7, 3539]
    (prCons pc0 (prCons pc3 (prCons pc361 prNil))) (by decide +kernel)
private theorem pc785 : Nat.Prime 50411 :=
  lower_lucas _ 16 2 [2, 5, 71]
    (prCons pc0 (prCons pc2 (prCons pc19 prNil))) (by decide +kernel)
private theorem pc786 : Nat.Prime 50513 :=
  lower_lucas _ 16 3 [2, 7, 11, 41]
    (prCons pc0 (prCons pc3 (prCons pc4 (prCons pc12 prNil)))) (by decide +kernel)
private theorem pc787 : Nat.Prime 50839 :=
  lower_lucas _ 16 3 [2, 3, 37, 229]
    (prCons pc0 (prCons pc1 (prCons pc11 (prCons pc49 prNil)))) (by decide +kernel)
private theorem pc788 : Nat.Prime 51229 :=
  lower_lucas _ 16 2 [2, 3, 1423]
    (prCons pc0 (prCons pc1 (prCons pc212 prNil))) (by decide +kernel)
private theorem pc789 : Nat.Prime 51329 :=
  lower_lucas _ 16 3 [2, 401]
    (prCons pc0 (prCons pc78 prNil)) (by decide +kernel)
private theorem pc790 : Nat.Prime 52301 :=
  lower_lucas _ 16 2 [2, 5, 523]
    (prCons pc0 (prCons pc2 (prCons pc98 prNil))) (by decide +kernel)
private theorem pc791 : Nat.Prime 52889 :=
  lower_lucas _ 16 3 [2, 11, 601]
    (prCons pc0 (prCons pc4 (prCons pc108 prNil))) (by decide +kernel)
private theorem pc792 : Nat.Prime 53951 :=
  lower_lucas _ 16 7 [2, 5, 13, 83]
    (prCons pc0 (prCons pc2 (prCons pc5 (prCons pc22 prNil)))) (by decide +kernel)
private theorem pc793 : Nat.Prime 54037 :=
  lower_lucas _ 16 2 [2, 3, 19, 79]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc21 prNil)))) (by decide +kernel)
private theorem pc794 : Nat.Prime 54059 :=
  lower_lucas _ 16 2 [2, 151, 179]
    (prCons pc0 (prCons pc35 (prCons pc40 prNil))) (by decide +kernel)
private theorem pc795 : Nat.Prime 54673 :=
  lower_lucas _ 16 5 [2, 3, 17, 67]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc18 prNil)))) (by decide +kernel)
private theorem pc796 : Nat.Prime 54829 :=
  lower_lucas _ 16 2 [2, 3, 1523]
    (prCons pc0 (prCons pc1 (prCons pc225 prNil))) (by decide +kernel)
private theorem pc797 : Nat.Prime 54877 :=
  lower_lucas _ 16 2 [2, 3, 17, 269]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc56 prNil)))) (by decide +kernel)
private theorem pc798 : Nat.Prime 55229 :=
  lower_lucas _ 16 2 [2, 13807]
    (prCons pc0 (prCons pc594 prNil)) (by decide +kernel)
private theorem pc799 : Nat.Prime 56039 :=
  lower_lucas _ 16 7 [2, 28019]
    (prCons pc0 (prCons pc700 prNil)) (by decide +kernel)
private theorem pc800 : Nat.Prime 56093 :=
  lower_lucas _ 16 2 [2, 37, 379]
    (prCons pc0 (prCons pc11 (prCons pc74 prNil))) (by decide +kernel)
private theorem pc801 : Nat.Prime 57179 :=
  lower_lucas _ 16 2 [2, 11, 23, 113]
    (prCons pc0 (prCons pc4 (prCons pc8 (prCons pc29 prNil)))) (by decide +kernel)
private theorem pc802 : Nat.Prime 57467 :=
  lower_lucas _ 16 2 [2, 59, 487]
    (prCons pc0 (prCons pc16 (prCons pc92 prNil))) (by decide +kernel)
private theorem pc803 : Nat.Prime 57587 :=
  lower_lucas _ 16 2 [2, 28793]
    (prCons pc0 (prCons pc704 prNil)) (by decide +kernel)
private theorem pc804 : Nat.Prime 61057 :=
  lower_lucas _ 16 5 [2, 3, 53]
    (prCons pc0 (prCons pc1 (prCons pc15 prNil))) (by decide +kernel)
private theorem pc805 : Nat.Prime 61673 :=
  lower_lucas _ 16 5 [2, 13, 593]
    (prCons pc0 (prCons pc5 (prCons pc106 prNil))) (by decide +kernel)
private theorem pc806 : Nat.Prime 62497 :=
  lower_lucas _ 16 10 [2, 3, 7, 31]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc10 prNil)))) (by decide +kernel)
private theorem pc807 : Nat.Prime 62819 :=
  lower_lucas _ 16 2 [2, 7, 641]
    (prCons pc0 (prCons pc3 (prCons pc113 prNil))) (by decide +kernel)
private theorem pc808 : Nat.Prime 62869 :=
  lower_lucas _ 16 2 [2, 3, 13, 31]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc10 prNil)))) (by decide +kernel)
private theorem pc809 : Nat.Prime 63317 :=
  lower_lucas _ 16 2 [2, 11, 1439]
    (prCons pc0 (prCons pc4 (prCons pc215 prNil))) (by decide +kernel)
private theorem pc810 : Nat.Prime 63559 :=
  lower_lucas _ 16 3 [2, 3, 11, 107]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc27 prNil)))) (by decide +kernel)
private theorem pc811 : Nat.Prime 64151 :=
  lower_lucas _ 16 17 [2, 5, 1283]
    (prCons pc0 (prCons pc2 (prCons pc198 prNil))) (by decide +kernel)
private theorem pc812 : Nat.Prime 64969 :=
  lower_lucas _ 16 13 [2, 3, 2707]
    (prCons pc0 (prCons pc1 (prCons pc313 prNil))) (by decide +kernel)
private theorem pc813 : Nat.Prime 65437 :=
  lower_lucas _ 16 6 [2, 3, 7, 19, 41]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc7 (prCons pc12 prNil))))) (by decide +kernel)
private theorem pc814 : Nat.Prime 65717 :=
  lower_lucas _ 17 2 [2, 7, 2347]
    (prCons pc0 (prCons pc3 (prCons pc291 prNil))) (by decide +kernel)
private theorem pc815 : Nat.Prime 65951 :=
  lower_lucas _ 17 13 [2, 5, 1319]
    (prCons pc0 (prCons pc2 (prCons pc203 prNil))) (by decide +kernel)
private theorem pc816 : Nat.Prime 67289 :=
  lower_lucas _ 17 3 [2, 13, 647]
    (prCons pc0 (prCons pc5 (prCons pc115 prNil))) (by decide +kernel)
private theorem pc817 : Nat.Prime 67511 :=
  lower_lucas _ 17 11 [2, 5, 43, 157]
    (prCons pc0 (prCons pc2 (prCons pc13 (prCons pc36 prNil)))) (by decide +kernel)
private theorem pc818 : Nat.Prime 68207 :=
  lower_lucas _ 17 5 [2, 67, 509]
    (prCons pc0 (prCons pc18 (prCons pc96 prNil))) (by decide +kernel)
private theorem pc819 : Nat.Prime 68279 :=
  lower_lucas _ 17 7 [2, 7, 4877]
    (prCons pc0 (prCons pc3 (prCons pc419 prNil))) (by decide +kernel)
private theorem pc820 : Nat.Prime 68659 :=
  lower_lucas _ 17 2 [2, 3, 11443]
    (prCons pc0 (prCons pc1 (prCons pc565 prNil))) (by decide +kernel)
private theorem pc821 : Nat.Prime 69539 :=
  lower_lucas _ 17 2 [2, 7, 4967]
    (prCons pc0 (prCons pc3 (prCons pc423 prNil))) (by decide +kernel)
private theorem pc822 : Nat.Prime 70163 :=
  lower_lucas _ 17 2 [2, 35081]
    (prCons pc0 (prCons pc736 prNil)) (by decide +kernel)
private theorem pc823 : Nat.Prime 70241 :=
  lower_lucas _ 17 6 [2, 5, 439]
    (prCons pc0 (prCons pc2 (prCons pc84 prNil))) (by decide +kernel)
private theorem pc824 : Nat.Prime 70457 :=
  lower_lucas _ 17 3 [2, 8807]
    (prCons pc0 (prCons pc524 prNil)) (by decide +kernel)
private theorem pc825 : Nat.Prime 71761 :=
  lower_lucas _ 17 44 [2, 3, 5, 13, 23]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc5 (prCons pc8 prNil))))) (by decide +kernel)
private theorem pc826 : Nat.Prime 72817 :=
  lower_lucas _ 17 5 [2, 3, 37, 41]
    (prCons pc0 (prCons pc1 (prCons pc11 (prCons pc12 prNil)))) (by decide +kernel)
private theorem pc827 : Nat.Prime 72923 :=
  lower_lucas _ 17 2 [2, 19, 101]
    (prCons pc0 (prCons pc7 (prCons pc25 prNil))) (by decide +kernel)
private theorem pc828 : Nat.Prime 73037 :=
  lower_lucas _ 17 2 [2, 19, 31]
    (prCons pc0 (prCons pc7 (prCons pc10 prNil))) (by decide +kernel)
private theorem pc829 : Nat.Prime 73823 :=
  lower_lucas _ 17 5 [2, 7, 5273]
    (prCons pc0 (prCons pc3 (prCons pc437 prNil))) (by decide +kernel)
private theorem pc830 : Nat.Prime 74551 :=
  lower_lucas _ 17 11 [2, 3, 5, 7, 71]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc19 prNil))))) (by decide +kernel)
private theorem pc831 : Nat.Prime 74797 :=
  lower_lucas _ 17 5 [2, 3, 23, 271]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc57 prNil)))) (by decide +kernel)
private theorem pc832 : Nat.Prime 75773 :=
  lower_lucas _ 17 2 [2, 19, 997]
    (prCons pc0 (prCons pc7 (prCons pc162 prNil))) (by decide +kernel)
private theorem pc833 : Nat.Prime 76493 :=
  lower_lucas _ 17 2 [2, 13, 1471]
    (prCons pc0 (prCons pc5 (prCons pc219 prNil))) (by decide +kernel)
private theorem pc834 : Nat.Prime 77239 :=
  lower_lucas _ 17 3 [2, 3, 7, 613]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc110 prNil)))) (by decide +kernel)
private theorem pc835 : Nat.Prime 78179 :=
  lower_lucas _ 17 2 [2, 39089]
    (prCons pc0 (prCons pc754 prNil)) (by decide +kernel)
private theorem pc836 : Nat.Prime 79063 :=
  lower_lucas _ 17 5 [2, 3, 13177]
    (prCons pc0 (prCons pc1 (prCons pc586 prNil))) (by decide +kernel)
private theorem pc837 : Nat.Prime 79087 :=
  lower_lucas _ 17 3 [2, 3, 7, 269]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc56 prNil)))) (by decide +kernel)
private theorem pc838 : Nat.Prime 81203 :=
  lower_lucas _ 17 2 [2, 11, 3691]
    (prCons pc0 (prCons pc4 (prCons pc372 prNil))) (by decide +kernel)
private theorem pc839 : Nat.Prime 81421 :=
  lower_lucas _ 17 11 [2, 3, 5, 23, 59]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc8 (prCons pc16 prNil))))) (by decide +kernel)
private theorem pc840 : Nat.Prime 81899 :=
  lower_lucas _ 17 2 [2, 40949]
    (prCons pc0 (prCons pc759 prNil)) (by decide +kernel)
private theorem pc841 : Nat.Prime 82529 :=
  lower_lucas _ 17 3 [2, 2579]
    (prCons pc0 (prCons pc306 prNil)) (by decide +kernel)
private theorem pc842 : Nat.Prime 82891 :=
  lower_lucas _ 17 2 [2, 3, 5, 307]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc62 prNil)))) (by decide +kernel)
private theorem pc843 : Nat.Prime 83449 :=
  lower_lucas _ 17 13 [2, 3, 19, 61]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc17 prNil)))) (by decide +kernel)
private theorem pc844 : Nat.Prime 83471 :=
  lower_lucas _ 17 11 [2, 5, 17, 491]
    (prCons pc0 (prCons pc2 (prCons pc6 (prCons pc93 prNil)))) (by decide +kernel)
private theorem pc845 : Nat.Prime 83773 :=
  lower_lucas _ 17 5 [2, 3, 13, 179]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc40 prNil)))) (by decide +kernel)
private theorem pc846 : Nat.Prime 83813 :=
  lower_lucas _ 17 2 [2, 23, 911]
    (prCons pc0 (prCons pc8 (prCons pc150 prNil))) (by decide +kernel)
private theorem pc847 : Nat.Prime 85159 :=
  lower_lucas _ 17 3 [2, 3, 19, 83]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc22 prNil)))) (by decide +kernel)
private theorem pc848 : Nat.Prime 85711 :=
  lower_lucas _ 17 6 [2, 3, 5, 2857]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc325 prNil)))) (by decide +kernel)
private theorem pc849 : Nat.Prime 86837 :=
  lower_lucas _ 17 2 [2, 17, 1277]
    (prCons pc0 (prCons pc6 (prCons pc196 prNil))) (by decide +kernel)
private theorem pc850 : Nat.Prime 87277 :=
  lower_lucas _ 17 5 [2, 3, 7, 1039]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc169 prNil)))) (by decide +kernel)
private theorem pc851 : Nat.Prime 90833 :=
  lower_lucas _ 17 3 [2, 7, 811]
    (prCons pc0 (prCons pc3 (prCons pc137 prNil))) (by decide +kernel)
private theorem pc852 : Nat.Prime 91129 :=
  lower_lucas _ 17 7 [2, 3, 3797]
    (prCons pc0 (prCons pc1 (prCons pc375 prNil))) (by decide +kernel)
private theorem pc853 : Nat.Prime 92867 :=
  lower_lucas _ 17 2 [2, 59, 787]
    (prCons pc0 (prCons pc16 (prCons pc134 prNil))) (by decide +kernel)
private theorem pc854 : Nat.Prime 93053 :=
  lower_lucas _ 17 2 [2, 43, 541]
    (prCons pc0 (prCons pc13 (prCons pc99 prNil))) (by decide +kernel)
private theorem pc855 : Nat.Prime 96517 :=
  lower_lucas _ 17 2 [2, 3, 7, 383]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc75 prNil)))) (by decide +kernel)
private theorem pc856 : Nat.Prime 96601 :=
  lower_lucas _ 17 11 [2, 3, 5, 7, 23]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc8 prNil))))) (by decide +kernel)
private theorem pc857 : Nat.Prime 97453 :=
  lower_lucas _ 17 2 [2, 3, 2707]
    (prCons pc0 (prCons pc1 (prCons pc313 prNil))) (by decide +kernel)
private theorem pc858 : Nat.Prime 97523 :=
  lower_lucas _ 17 2 [2, 48761]
    (prCons pc0 (prCons pc781 prNil)) (by decide +kernel)
private theorem pc859 : Nat.Prime 97571 :=
  lower_lucas _ 17 2 [2, 5, 11, 887]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc148 prNil)))) (by decide +kernel)
private theorem pc860 : Nat.Prime 98081 :=
  lower_lucas _ 17 6 [2, 5, 613]
    (prCons pc0 (prCons pc2 (prCons pc110 prNil))) (by decide +kernel)
private theorem pc861 : Nat.Prime 99139 :=
  lower_lucas _ 17 2 [2, 3, 13, 31, 41]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc10 (prCons pc12 prNil))))) (by decide +kernel)
private theorem pc862 : Nat.Prime 100189 :=
  lower_lucas _ 17 2 [2, 3, 11, 23]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc8 prNil)))) (by decide +kernel)
private theorem pc863 : Nat.Prime 100733 :=
  lower_lucas _ 17 2 [2, 25183]
    (prCons pc0 (prCons pc687 prNil)) (by decide +kernel)
private theorem pc864 : Nat.Prime 100823 :=
  lower_lucas _ 17 5 [2, 50411]
    (prCons pc0 (prCons pc785 prNil)) (by decide +kernel)
private theorem pc865 : Nat.Prime 101107 :=
  lower_lucas _ 17 3 [2, 3, 41, 137]
    (prCons pc0 (prCons pc1 (prCons pc12 (prCons pc32 prNil)))) (by decide +kernel)
private theorem pc866 : Nat.Prime 101383 :=
  lower_lucas _ 17 3 [2, 3, 61, 277]
    (prCons pc0 (prCons pc1 (prCons pc17 (prCons pc58 prNil)))) (by decide +kernel)
private theorem pc867 : Nat.Prime 101503 :=
  lower_lucas _ 17 5 [2, 3, 5639]
    (prCons pc0 (prCons pc1 (prCons pc446 prNil))) (by decide +kernel)
private theorem pc868 : Nat.Prime 102031 :=
  lower_lucas _ 17 3 [2, 3, 5, 19, 179]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc7 (prCons pc40 prNil))))) (by decide +kernel)
private theorem pc869 : Nat.Prime 102433 :=
  lower_lucas _ 17 5 [2, 3, 11, 97]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc24 prNil)))) (by decide +kernel)
private theorem pc870 : Nat.Prime 104173 :=
  lower_lucas _ 17 2 [2, 3, 8681]
    (prCons pc0 (prCons pc1 (prCons pc521 prNil))) (by decide +kernel)
private theorem pc871 : Nat.Prime 104527 :=
  lower_lucas _ 17 3 [2, 3, 5807]
    (prCons pc0 (prCons pc1 (prCons pc455 prNil))) (by decide +kernel)
private theorem pc872 : Nat.Prime 104891 :=
  lower_lucas _ 17 2 [2, 5, 17, 617]
    (prCons pc0 (prCons pc2 (prCons pc6 (prCons pc111 prNil)))) (by decide +kernel)
private theorem pc873 : Nat.Prime 105929 :=
  lower_lucas _ 17 3 [2, 13241]
    (prCons pc0 (prCons pc588 prNil)) (by decide +kernel)
private theorem pc874 : Nat.Prime 107357 :=
  lower_lucas _ 17 2 [2, 26839]
    (prCons pc0 (prCons pc696 prNil)) (by decide +kernel)
private theorem pc875 : Nat.Prime 107747 :=
  lower_lucas _ 17 2 [2, 17, 3169]
    (prCons pc0 (prCons pc6 (prCons pc338 prNil))) (by decide +kernel)
private theorem pc876 : Nat.Prime 107903 :=
  lower_lucas _ 17 5 [2, 53951]
    (prCons pc0 (prCons pc792 prNil)) (by decide +kernel)
private theorem pc877 : Nat.Prime 110459 :=
  lower_lucas _ 17 2 [2, 55229]
    (prCons pc0 (prCons pc798 prNil)) (by decide +kernel)
private theorem pc878 : Nat.Prime 110479 :=
  lower_lucas _ 17 3 [2, 3, 18413]
    (prCons pc0 (prCons pc1 (prCons pc635 prNil))) (by decide +kernel)
private theorem pc879 : Nat.Prime 110581 :=
  lower_lucas _ 17 2 [2, 3, 5, 19, 97]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc7 (prCons pc24 prNil))))) (by decide +kernel)
private theorem pc880 : Nat.Prime 112279 :=
  lower_lucas _ 17 3 [2, 3, 18713]
    (prCons pc0 (prCons pc1 (prCons pc637 prNil))) (by decide +kernel)
private theorem pc881 : Nat.Prime 113153 :=
  lower_lucas _ 17 3 [2, 13, 17]
    (prCons pc0 (prCons pc5 (prCons pc6 prNil))) (by decide +kernel)
private theorem pc882 : Nat.Prime 114041 :=
  lower_lucas _ 17 3 [2, 5, 2851]
    (prCons pc0 (prCons pc2 (prCons pc324 prNil))) (by decide +kernel)
private theorem pc883 : Nat.Prime 116341 :=
  lower_lucas _ 17 14 [2, 3, 5, 7, 277]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc58 prNil))))) (by decide +kernel)
private theorem pc884 : Nat.Prime 118819 :=
  lower_lucas _ 17 2 [2, 3, 7, 23, 41]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc8 (prCons pc12 prNil))))) (by decide +kernel)
private theorem pc885 : Nat.Prime 124781 :=
  lower_lucas _ 17 3 [2, 5, 17, 367]
    (prCons pc0 (prCons pc2 (prCons pc6 (prCons pc72 prNil)))) (by decide +kernel)
private theorem pc886 : Nat.Prime 125107 :=
  lower_lucas _ 17 3 [2, 3, 29, 719]
    (prCons pc0 (prCons pc1 (prCons pc9 (prCons pc125 prNil)))) (by decide +kernel)
private theorem pc887 : Nat.Prime 125539 :=
  lower_lucas _ 17 3 [2, 3, 7, 61]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc17 prNil)))) (by decide +kernel)
private theorem pc888 : Nat.Prime 126761 :=
  lower_lucas _ 17 3 [2, 5, 3169]
    (prCons pc0 (prCons pc2 (prCons pc338 prNil))) (by decide +kernel)
private theorem pc889 : Nat.Prime 127033 :=
  lower_lucas _ 17 5 [2, 3, 67, 79]
    (prCons pc0 (prCons pc1 (prCons pc18 (prCons pc21 prNil)))) (by decide +kernel)
private theorem pc890 : Nat.Prime 127549 :=
  lower_lucas _ 17 2 [2, 3, 1181]
    (prCons pc0 (prCons pc1 (prCons pc185 prNil))) (by decide +kernel)
private theorem pc891 : Nat.Prime 127867 :=
  lower_lucas _ 17 2 [2, 3, 101, 211]
    (prCons pc0 (prCons pc1 (prCons pc25 (prCons pc46 prNil)))) (by decide +kernel)
private theorem pc892 : Nat.Prime 129509 :=
  lower_lucas _ 17 2 [2, 32377]
    (prCons pc0 (prCons pc721 prNil)) (by decide +kernel)
private theorem pc893 : Nat.Prime 130523 :=
  lower_lucas _ 17 2 [2, 7, 9323]
    (prCons pc0 (prCons pc3 (prCons pc535 prNil))) (by decide +kernel)
private theorem pc894 : Nat.Prime 131501 :=
  lower_lucas _ 18 2 [2, 5, 263]
    (prCons pc0 (prCons pc2 (prCons pc55 prNil))) (by decide +kernel)
private theorem pc895 : Nat.Prime 134153 :=
  lower_lucas _ 18 3 [2, 41, 409]
    (prCons pc0 (prCons pc12 (prCons pc79 prNil))) (by decide +kernel)
private theorem pc896 : Nat.Prime 135301 :=
  lower_lucas _ 18 10 [2, 3, 5, 11, 41]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc12 prNil))))) (by decide +kernel)
private theorem pc897 : Nat.Prime 136463 :=
  lower_lucas _ 18 5 [2, 31, 71]
    (prCons pc0 (prCons pc10 (prCons pc19 prNil))) (by decide +kernel)
private theorem pc898 : Nat.Prime 136559 :=
  lower_lucas _ 18 11 [2, 68279]
    (prCons pc0 (prCons pc819 prNil)) (by decide +kernel)
private theorem pc899 : Nat.Prime 138283 :=
  lower_lucas _ 18 2 [2, 3, 19, 1213]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc188 prNil)))) (by decide +kernel)
private theorem pc900 : Nat.Prime 140263 :=
  lower_lucas _ 18 3 [2, 3, 97, 241]
    (prCons pc0 (prCons pc1 (prCons pc24 (prCons pc52 prNil)))) (by decide +kernel)
private theorem pc901 : Nat.Prime 141413 :=
  lower_lucas _ 18 2 [2, 35353]
    (prCons pc0 (prCons pc737 prNil)) (by decide +kernel)
private theorem pc902 : Nat.Prime 146647 :=
  lower_lucas _ 18 3 [2, 3, 8147]
    (prCons pc0 (prCons pc1 (prCons pc511 prNil))) (by decide +kernel)
private theorem pc903 : Nat.Prime 147031 :=
  lower_lucas _ 18 3 [2, 3, 5, 13, 29]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc5 (prCons pc9 prNil))))) (by decide +kernel)
private theorem pc904 : Nat.Prime 147647 :=
  lower_lucas _ 18 5 [2, 73823]
    (prCons pc0 (prCons pc829 prNil)) (by decide +kernel)
private theorem pc905 : Nat.Prime 148783 :=
  lower_lucas _ 18 3 [2, 3, 137, 181]
    (prCons pc0 (prCons pc1 (prCons pc32 (prCons pc41 prNil)))) (by decide +kernel)
private theorem pc906 : Nat.Prime 149153 :=
  lower_lucas _ 18 3 [2, 59, 79]
    (prCons pc0 (prCons pc16 (prCons pc21 prNil))) (by decide +kernel)
private theorem pc907 : Nat.Prime 149183 :=
  lower_lucas _ 18 5 [2, 11, 6781]
    (prCons pc0 (prCons pc4 (prCons pc482 prNil))) (by decide +kernel)
private theorem pc908 : Nat.Prime 152953 :=
  lower_lucas _ 18 5 [2, 3, 6373]
    (prCons pc0 (prCons pc1 (prCons pc474 prNil))) (by decide +kernel)
private theorem pc909 : Nat.Prime 153073 :=
  lower_lucas _ 18 5 [2, 3, 1063]
    (prCons pc0 (prCons pc1 (prCons pc172 prNil))) (by decide +kernel)
private theorem pc910 : Nat.Prime 153259 :=
  lower_lucas _ 18 7 [2, 3, 7, 41, 89]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc12 (prCons pc23 prNil))))) (by decide +kernel)
private theorem pc911 : Nat.Prime 155203 :=
  lower_lucas _ 18 3 [2, 3, 25867]
    (prCons pc0 (prCons pc1 (prCons pc690 prNil))) (by decide +kernel)
private theorem pc912 : Nat.Prime 158489 :=
  lower_lucas _ 18 3 [2, 11, 1801]
    (prCons pc0 (prCons pc4 (prCons pc251 prNil))) (by decide +kernel)
private theorem pc913 : Nat.Prime 158581 :=
  lower_lucas _ 18 7 [2, 3, 5, 881]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc146 prNil)))) (by decide +kernel)
private theorem pc914 : Nat.Prime 160861 :=
  lower_lucas _ 18 6 [2, 3, 5, 7, 383]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc75 prNil))))) (by decide +kernel)
private theorem pc915 : Nat.Prime 163909 :=
  lower_lucas _ 18 10 [2, 3, 29, 157]
    (prCons pc0 (prCons pc1 (prCons pc9 (prCons pc36 prNil)))) (by decide +kernel)
private theorem pc916 : Nat.Prime 165059 :=
  lower_lucas _ 18 2 [2, 82529]
    (prCons pc0 (prCons pc841 prNil)) (by decide +kernel)
private theorem pc917 : Nat.Prime 166301 :=
  lower_lucas _ 18 2 [2, 5, 1663]
    (prCons pc0 (prCons pc2 (prCons pc240 prNil))) (by decide +kernel)
private theorem pc918 : Nat.Prime 167173 :=
  lower_lucas _ 18 5 [2, 3, 13931]
    (prCons pc0 (prCons pc1 (prCons pc598 prNil))) (by decide +kernel)
private theorem pc919 : Nat.Prime 167429 :=
  lower_lucas _ 18 2 [2, 19, 2203]
    (prCons pc0 (prCons pc7 (prCons pc282 prNil))) (by decide +kernel)
private theorem pc920 : Nat.Prime 167627 :=
  lower_lucas _ 18 2 [2, 83813]
    (prCons pc0 (prCons pc846 prNil)) (by decide +kernel)
private theorem pc921 : Nat.Prime 169769 :=
  lower_lucas _ 18 3 [2, 21221]
    (prCons pc0 (prCons pc656 prNil)) (by decide +kernel)
private theorem pc922 : Nat.Prime 171799 :=
  lower_lucas _ 18 3 [2, 3, 11, 19, 137]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc7 (prCons pc32 prNil))))) (by decide +kernel)
private theorem pc923 : Nat.Prime 172561 :=
  lower_lucas _ 18 23 [2, 3, 5, 719]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc125 prNil)))) (by decide +kernel)
private theorem pc924 : Nat.Prime 174017 :=
  lower_lucas _ 18 3 [2, 2719]
    (prCons pc0 (prCons pc314 prNil)) (by decide +kernel)
private theorem pc925 : Nat.Prime 176207 :=
  lower_lucas _ 18 5 [2, 19, 4637]
    (prCons pc0 (prCons pc7 (prCons pc412 prNil))) (by decide +kernel)
private theorem pc926 : Nat.Prime 176261 :=
  lower_lucas _ 18 2 [2, 5, 7, 1259]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc195 prNil)))) (by decide +kernel)
private theorem pc927 : Nat.Prime 176509 :=
  lower_lucas _ 18 10 [2, 3, 4903]
    (prCons pc0 (prCons pc1 (prCons pc421 prNil))) (by decide +kernel)
private theorem pc928 : Nat.Prime 178813 :=
  lower_lucas _ 18 2 [2, 3, 4967]
    (prCons pc0 (prCons pc1 (prCons pc423 prNil))) (by decide +kernel)
private theorem pc929 : Nat.Prime 179821 :=
  lower_lucas _ 18 2 [2, 3, 5, 37]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc11 prNil)))) (by decide +kernel)
private theorem pc930 : Nat.Prime 181183 :=
  lower_lucas _ 18 3 [2, 3, 30197]
    (prCons pc0 (prCons pc1 (prCons pc710 prNil))) (by decide +kernel)
private theorem pc931 : Nat.Prime 181667 :=
  lower_lucas _ 18 2 [2, 90833]
    (prCons pc0 (prCons pc851 prNil)) (by decide +kernel)
private theorem pc932 : Nat.Prime 185491 :=
  lower_lucas _ 18 2 [2, 3, 5, 229]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc49 prNil)))) (by decide +kernel)
private theorem pc933 : Nat.Prime 186107 :=
  lower_lucas _ 18 2 [2, 93053]
    (prCons pc0 (prCons pc854 prNil)) (by decide +kernel)
private theorem pc934 : Nat.Prime 187111 :=
  lower_lucas _ 18 7 [2, 3, 5, 7, 11]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc4 prNil))))) (by decide +kernel)
private theorem pc935 : Nat.Prime 187963 :=
  lower_lucas _ 18 5 [2, 3, 31327]
    (prCons pc0 (prCons pc1 (prCons pc716 prNil))) (by decide +kernel)
private theorem pc936 : Nat.Prime 194609 :=
  lower_lucas _ 18 3 [2, 12163]
    (prCons pc0 (prCons pc570 prNil)) (by decide +kernel)
private theorem pc937 : Nat.Prime 194917 :=
  lower_lucas _ 18 2 [2, 3, 37, 439]
    (prCons pc0 (prCons pc1 (prCons pc11 (prCons pc84 prNil)))) (by decide +kernel)
private theorem pc938 : Nat.Prime 195047 :=
  lower_lucas _ 18 5 [2, 97523]
    (prCons pc0 (prCons pc858 prNil)) (by decide +kernel)
private theorem pc939 : Nat.Prime 196039 :=
  lower_lucas _ 18 3 [2, 3, 10891]
    (prCons pc0 (prCons pc1 (prCons pc558 prNil))) (by decide +kernel)
private theorem pc940 : Nat.Prime 199687 :=
  lower_lucas _ 18 3 [2, 3, 23, 1447]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc216 prNil)))) (by decide +kernel)
private theorem pc941 : Nat.Prime 202441 :=
  lower_lucas _ 18 11 [2, 3, 5, 7, 241]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc52 prNil))))) (by decide +kernel)
private theorem pc942 : Nat.Prime 204917 :=
  lower_lucas _ 18 2 [2, 51229]
    (prCons pc0 (prCons pc788 prNil)) (by decide +kernel)
private theorem pc943 : Nat.Prime 206399 :=
  lower_lucas _ 18 7 [2, 31, 3329]
    (prCons pc0 (prCons pc10 (prCons pc348 prNil))) (by decide +kernel)
private theorem pc944 : Nat.Prime 208697 :=
  lower_lucas _ 18 3 [2, 19, 1373]
    (prCons pc0 (prCons pc7 (prCons pc208 prNil))) (by decide +kernel)
private theorem pc945 : Nat.Prime 209401 :=
  lower_lucas _ 18 17 [2, 3, 5, 349]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc69 prNil)))) (by decide +kernel)
private theorem pc946 : Nat.Prime 214007 :=
  lower_lucas _ 18 5 [2, 13, 8231]
    (prCons pc0 (prCons pc5 (prCons pc514 prNil))) (by decide +kernel)
private theorem pc947 : Nat.Prime 214789 :=
  lower_lucas _ 18 6 [2, 3, 7, 2557]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc305 prNil)))) (by decide +kernel)
private theorem pc948 : Nat.Prime 215959 :=
  lower_lucas _ 18 6 [2, 3, 35993]
    (prCons pc0 (prCons pc1 (prCons pc739 prNil))) (by decide +kernel)
private theorem pc949 : Nat.Prime 216149 :=
  lower_lucas _ 18 2 [2, 54037]
    (prCons pc0 (prCons pc793 prNil)) (by decide +kernel)
private theorem pc950 : Nat.Prime 220919 :=
  lower_lucas _ 18 19 [2, 110459]
    (prCons pc0 (prCons pc877 prNil)) (by decide +kernel)
private theorem pc951 : Nat.Prime 227947 :=
  lower_lucas _ 18 2 [2, 3, 37991]
    (prCons pc0 (prCons pc1 (prCons pc748 prNil))) (by decide +kernel)
private theorem pc952 : Nat.Prime 228181 :=
  lower_lucas _ 18 2 [2, 3, 5, 3803]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc376 prNil)))) (by decide +kernel)
private theorem pc953 : Nat.Prime 234319 :=
  lower_lucas _ 18 6 [2, 3, 7, 797]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc135 prNil)))) (by decide +kernel)
private theorem pc954 : Nat.Prime 234341 :=
  lower_lucas _ 18 2 [2, 5, 11717]
    (prCons pc0 (prCons pc2 (prCons pc566 prNil))) (by decide +kernel)
private theorem pc955 : Nat.Prime 234343 :=
  lower_lucas _ 18 3 [2, 3, 47, 277]
    (prCons pc0 (prCons pc1 (prCons pc14 (prCons pc58 prNil)))) (by decide +kernel)
private theorem pc956 : Nat.Prime 234947 :=
  lower_lucas _ 18 2 [2, 79, 1487]
    (prCons pc0 (prCons pc21 (prCons pc222 prNil))) (by decide +kernel)
private theorem pc957 : Nat.Prime 238247 :=
  lower_lucas _ 18 5 [2, 139, 857]
    (prCons pc0 (prCons pc33 (prCons pc143 prNil))) (by decide +kernel)
private theorem pc958 : Nat.Prime 243911 :=
  lower_lucas _ 18 13 [2, 5, 24391]
    (prCons pc0 (prCons pc2 (prCons pc684 prNil))) (by decide +kernel)
private theorem pc959 : Nat.Prime 244381 :=
  lower_lucas _ 18 13 [2, 3, 5, 4073]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc392 prNil)))) (by decide +kernel)
private theorem pc960 : Nat.Prime 244399 :=
  lower_lucas _ 18 3 [2, 3, 7, 11, 23]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc4 (prCons pc8 prNil))))) (by decide +kernel)
private theorem pc961 : Nat.Prime 246371 :=
  lower_lucas _ 18 2 [2, 5, 71, 347]
    (prCons pc0 (prCons pc2 (prCons pc19 (prCons pc68 prNil)))) (by decide +kernel)
private theorem pc962 : Nat.Prime 249853 :=
  lower_lucas _ 18 5 [2, 3, 47, 443]
    (prCons pc0 (prCons pc1 (prCons pc14 (prCons pc85 prNil)))) (by decide +kernel)
private theorem pc963 : Nat.Prime 253601 :=
  lower_lucas _ 18 3 [2, 5, 317]
    (prCons pc0 (prCons pc2 (prCons pc65 prNil))) (by decide +kernel)
private theorem pc964 : Nat.Prime 255511 :=
  lower_lucas _ 18 3 [2, 3, 5, 17, 167]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc6 (prCons pc38 prNil))))) (by decide +kernel)
private theorem pc965 : Nat.Prime 258707 :=
  lower_lucas _ 18 2 [2, 7, 17, 1087]
    (prCons pc0 (prCons pc3 (prCons pc6 (prCons pc174 prNil)))) (by decide +kernel)
private theorem pc966 : Nat.Prime 261223 :=
  lower_lucas _ 18 3 [2, 3, 13, 17, 197]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc6 (prCons pc44 prNil))))) (by decide +kernel)
private theorem pc967 : Nat.Prime 263573 :=
  lower_lucas _ 19 2 [2, 131, 503]
    (prCons pc0 (prCons pc31 (prCons pc95 prNil))) (by decide +kernel)
private theorem pc968 : Nat.Prime 269879 :=
  lower_lucas _ 19 11 [2, 7, 37, 521]
    (prCons pc0 (prCons pc3 (prCons pc11 (prCons pc97 prNil)))) (by decide +kernel)
private theorem pc969 : Nat.Prime 272059 :=
  lower_lucas _ 19 2 [2, 3, 45343]
    (prCons pc0 (prCons pc1 (prCons pc771 prNil))) (by decide +kernel)
private theorem pc970 : Nat.Prime 275503 :=
  lower_lucas _ 19 5 [2, 3, 17, 37, 73]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc11 (prCons pc20 prNil))))) (by decide +kernel)
private theorem pc971 : Nat.Prime 281081 :=
  lower_lucas _ 19 3 [2, 5, 7027]
    (prCons pc0 (prCons pc2 (prCons pc490 prNil))) (by decide +kernel)
private theorem pc972 : Nat.Prime 283303 :=
  lower_lucas _ 19 3 [2, 3, 15739]
    (prCons pc0 (prCons pc1 (prCons pc615 prNil))) (by decide +kernel)
private theorem pc973 : Nat.Prime 283541 :=
  lower_lucas _ 19 2 [2, 5, 14177]
    (prCons pc0 (prCons pc2 (prCons pc604 prNil))) (by decide +kernel)
private theorem pc974 : Nat.Prime 286367 :=
  lower_lucas _ 19 5 [2, 131, 1093]
    (prCons pc0 (prCons pc31 (prCons pc176 prNil))) (by decide +kernel)
private theorem pc975 : Nat.Prime 286513 :=
  lower_lucas _ 19 7 [2, 3, 47, 127]
    (prCons pc0 (prCons pc1 (prCons pc14 (prCons pc30 prNil)))) (by decide +kernel)
private theorem pc976 : Nat.Prime 289669 :=
  lower_lucas _ 19 2 [2, 3, 101, 239]
    (prCons pc0 (prCons pc1 (prCons pc25 (prCons pc51 prNil)))) (by decide +kernel)
private theorem pc977 : Nat.Prime 291169 :=
  lower_lucas _ 19 13 [2, 3, 337]
    (prCons pc0 (prCons pc1 (prCons pc67 prNil))) (by decide +kernel)
private theorem pc978 : Nat.Prime 298307 :=
  lower_lucas _ 19 2 [2, 149153]
    (prCons pc0 (prCons pc906 prNil)) (by decide +kernel)
private theorem pc979 : Nat.Prime 303571 :=
  lower_lucas _ 19 3 [2, 3, 5, 3373]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc350 prNil)))) (by decide +kernel)
private theorem pc980 : Nat.Prime 305917 :=
  lower_lucas _ 19 5 [2, 3, 13, 37, 53]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc11 (prCons pc15 prNil))))) (by decide +kernel)
private theorem pc981 : Nat.Prime 306139 :=
  lower_lucas _ 19 11 [2, 3, 7, 37, 197]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc11 (prCons pc44 prNil))))) (by decide +kernel)
private theorem pc982 : Nat.Prime 306419 :=
  lower_lucas _ 19 2 [2, 7, 43, 509]
    (prCons pc0 (prCons pc3 (prCons pc13 (prCons pc96 prNil)))) (by decide +kernel)
private theorem pc983 : Nat.Prime 308293 :=
  lower_lucas _ 19 2 [2, 3, 23, 1117]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc179 prNil)))) (by decide +kernel)
private theorem pc984 : Nat.Prime 313921 :=
  lower_lucas _ 19 7 [2, 3, 5, 109]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc28 prNil)))) (by decide +kernel)
private theorem pc985 : Nat.Prime 316759 :=
  lower_lucas _ 19 6 [2, 3, 13, 31, 131]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc10 (prCons pc31 prNil))))) (by decide +kernel)
private theorem pc986 : Nat.Prime 317323 :=
  lower_lucas _ 19 2 [2, 3, 17, 61]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc17 prNil)))) (by decide +kernel)
private theorem pc987 : Nat.Prime 322849 :=
  lower_lucas _ 19 11 [2, 3, 19, 59]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc16 prNil)))) (by decide +kernel)
private theorem pc988 : Nat.Prime 325693 :=
  lower_lucas _ 19 2 [2, 3, 83, 109]
    (prCons pc0 (prCons pc1 (prCons pc22 (prCons pc28 prNil)))) (by decide +kernel)
private theorem pc989 : Nat.Prime 325769 :=
  lower_lucas _ 19 3 [2, 43, 947]
    (prCons pc0 (prCons pc13 (prCons pc155 prNil))) (by decide +kernel)
private theorem pc990 : Nat.Prime 328667 :=
  lower_lucas _ 19 2 [2, 13, 12641]
    (prCons pc0 (prCons pc5 (prCons pc577 prNil))) (by decide +kernel)
private theorem pc991 : Nat.Prime 336307 :=
  lower_lucas _ 19 3 [2, 3, 23, 2437]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc297 prNil)))) (by decide +kernel)
private theorem pc992 : Nat.Prime 345803 :=
  lower_lucas _ 19 2 [2, 37, 4673]
    (prCons pc0 (prCons pc11 (prCons pc415 prNil))) (by decide +kernel)
private theorem pc993 : Nat.Prime 347801 :=
  lower_lucas _ 19 3 [2, 5, 37, 47]
    (prCons pc0 (prCons pc2 (prCons pc11 (prCons pc14 prNil)))) (by decide +kernel)
private theorem pc994 : Nat.Prime 353737 :=
  lower_lucas _ 19 5 [2, 3, 17]
    (prCons pc0 (prCons pc1 (prCons pc6 prNil))) (by decide +kernel)
private theorem pc995 : Nat.Prime 364753 :=
  lower_lucas _ 19 5 [2, 3, 17, 149]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc34 prNil)))) (by decide +kernel)
private theorem pc996 : Nat.Prime 365089 :=
  lower_lucas _ 19 23 [2, 3, 3803]
    (prCons pc0 (prCons pc1 (prCons pc376 prNil))) (by decide +kernel)
private theorem pc997 : Nat.Prime 367949 :=
  lower_lucas _ 19 2 [2, 7, 17, 773]
    (prCons pc0 (prCons pc3 (prCons pc6 (prCons pc133 prNil)))) (by decide +kernel)
private theorem pc998 : Nat.Prime 370609 :=
  lower_lucas _ 19 13 [2, 3, 7, 1103]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc178 prNil)))) (by decide +kernel)
private theorem pc999 : Nat.Prime 373181 :=
  lower_lucas _ 19 2 [2, 5, 47, 397]
    (prCons pc0 (prCons pc2 (prCons pc14 (prCons pc77 prNil)))) (by decide +kernel)
private theorem pc1000 : Nat.Prime 374683 :=
  lower_lucas _ 19 2 [2, 3, 7, 11, 811]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc4 (prCons pc137 prNil))))) (by decide +kernel)
private theorem pc1001 : Nat.Prime 375523 :=
  lower_lucas _ 19 2 [2, 3, 7, 8941]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc528 prNil)))) (by decide +kernel)
private theorem pc1002 : Nat.Prime 383681 :=
  lower_lucas _ 19 6 [2, 5, 11, 109]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc28 prNil)))) (by decide +kernel)
private theorem pc1003 : Nat.Prime 406013 :=
  lower_lucas _ 19 2 [2, 101503]
    (prCons pc0 (prCons pc867 prNil)) (by decide +kernel)
private theorem pc1004 : Nat.Prime 408263 :=
  lower_lucas _ 19 5 [2, 29, 7039]
    (prCons pc0 (prCons pc9 (prCons pc491 prNil))) (by decide +kernel)
private theorem pc1005 : Nat.Prime 409733 :=
  lower_lucas _ 19 2 [2, 102433]
    (prCons pc0 (prCons pc869 prNil)) (by decide +kernel)
private theorem pc1006 : Nat.Prime 411737 :=
  lower_lucas _ 19 3 [2, 13, 37, 107]
    (prCons pc0 (prCons pc5 (prCons pc11 (prCons pc27 prNil)))) (by decide +kernel)
private theorem pc1007 : Nat.Prime 414571 :=
  lower_lucas _ 19 3 [2, 3, 5, 13, 1063]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc5 (prCons pc172 prNil))))) (by decide +kernel)
private theorem pc1008 : Nat.Prime 415061 :=
  lower_lucas _ 19 2 [2, 5, 20753]
    (prCons pc0 (prCons pc2 (prCons pc651 prNil))) (by decide +kernel)
private theorem pc1009 : Nat.Prime 415073 :=
  lower_lucas _ 19 3 [2, 7, 17, 109]
    (prCons pc0 (prCons pc3 (prCons pc6 (prCons pc28 prNil)))) (by decide +kernel)
private theorem pc1010 : Nat.Prime 423557 :=
  lower_lucas _ 19 2 [2, 7, 2161]
    (prCons pc0 (prCons pc3 (prCons pc281 prNil))) (by decide +kernel)
private theorem pc1011 : Nat.Prime 427333 :=
  lower_lucas _ 19 2 [2, 3, 149, 239]
    (prCons pc0 (prCons pc1 (prCons pc34 (prCons pc51 prNil)))) (by decide +kernel)
private theorem pc1012 : Nat.Prime 429503 :=
  lower_lucas _ 19 5 [2, 23, 9337]
    (prCons pc0 (prCons pc8 (prCons pc536 prNil))) (by decide +kernel)
private theorem pc1013 : Nat.Prime 430891 :=
  lower_lucas _ 19 2 [2, 3, 5, 53, 271]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc15 (prCons pc57 prNil))))) (by decide +kernel)
private theorem pc1014 : Nat.Prime 433309 :=
  lower_lucas _ 19 2 [2, 3, 36109]
    (prCons pc0 (prCons pc1 (prCons pc740 prNil))) (by decide +kernel)
private theorem pc1015 : Nat.Prime 433471 :=
  lower_lucas _ 19 3 [2, 3, 5, 14449]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc606 prNil)))) (by decide +kernel)
private theorem pc1016 : Nat.Prime 437539 :=
  lower_lucas _ 19 2 [2, 3, 72923]
    (prCons pc0 (prCons pc1 (prCons pc827 prNil))) (by decide +kernel)
private theorem pc1017 : Nat.Prime 442121 :=
  lower_lucas _ 19 3 [2, 5, 7, 1579]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc232 prNil)))) (by decide +kernel)
private theorem pc1018 : Nat.Prime 449117 :=
  lower_lucas _ 19 2 [2, 112279]
    (prCons pc0 (prCons pc880 prNil)) (by decide +kernel)
private theorem pc1019 : Nat.Prime 458959 :=
  lower_lucas _ 19 3 [2, 3, 76493]
    (prCons pc0 (prCons pc1 (prCons pc833 prNil))) (by decide +kernel)
private theorem pc1020 : Nat.Prime 466027 :=
  lower_lucas _ 19 2 [2, 3, 11, 23, 307]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc8 (prCons pc62 prNil))))) (by decide +kernel)
private theorem pc1021 : Nat.Prime 467237 :=
  lower_lucas _ 19 2 [2, 7, 11, 37, 41]
    (prCons pc0 (prCons pc3 (prCons pc4 (prCons pc11 (prCons pc12 prNil))))) (by decide +kernel)
private theorem pc1022 : Nat.Prime 470219 :=
  lower_lucas _ 19 2 [2, 7, 33587]
    (prCons pc0 (prCons pc3 (prCons pc727 prNil))) (by decide +kernel)
private theorem pc1023 : Nat.Prime 490591 :=
  lower_lucas _ 19 3 [2, 3, 5, 23, 79]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc8 (prCons pc21 prNil))))) (by decide +kernel)
private theorem pc1024 : Nat.Prime 502553 :=
  lower_lucas _ 19 3 [2, 62819]
    (prCons pc0 (prCons pc807 prNil)) (by decide +kernel)
private theorem pc1025 : Nat.Prime 505277 :=
  lower_lucas _ 19 2 [2, 59, 2141]
    (prCons pc0 (prCons pc16 (prCons pc279 prNil))) (by decide +kernel)
private theorem pc1026 : Nat.Prime 514847 :=
  lower_lucas _ 19 5 [2, 137, 1879]
    (prCons pc0 (prCons pc32 (prCons pc258 prNil))) (by decide +kernel)
private theorem pc1027 : Nat.Prime 518893 :=
  lower_lucas _ 19 2 [2, 3, 11, 3931]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc384 prNil)))) (by decide +kernel)
private theorem pc1028 : Nat.Prime 519889 :=
  lower_lucas _ 19 7 [2, 3, 10831]
    (prCons pc0 (prCons pc1 (prCons pc556 prNil))) (by decide +kernel)
private theorem pc1029 : Nat.Prime 525157 :=
  lower_lucas _ 20 2 [2, 3, 107, 409]
    (prCons pc0 (prCons pc1 (prCons pc27 (prCons pc79 prNil)))) (by decide +kernel)
private theorem pc1030 : Nat.Prime 525937 :=
  lower_lucas _ 20 5 [2, 3, 10957]
    (prCons pc0 (prCons pc1 (prCons pc560 prNil))) (by decide +kernel)
private theorem pc1031 : Nat.Prime 529051 :=
  lower_lucas _ 20 2 [2, 3, 5, 3527]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc360 prNil)))) (by decide +kernel)
private theorem pc1032 : Nat.Prime 548771 :=
  lower_lucas _ 20 2 [2, 5, 54877]
    (prCons pc0 (prCons pc2 (prCons pc797 prNil))) (by decide +kernel)
private theorem pc1033 : Nat.Prime 566543 :=
  lower_lucas _ 20 5 [2, 17, 19, 877]
    (prCons pc0 (prCons pc6 (prCons pc7 (prCons pc145 prNil)))) (by decide +kernel)
private theorem pc1034 : Nat.Prime 581311 :=
  lower_lucas _ 20 3 [2, 3, 5, 2153]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc280 prNil)))) (by decide +kernel)
private theorem pc1035 : Nat.Prime 603101 :=
  lower_lucas _ 20 2 [2, 5, 37, 163]
    (prCons pc0 (prCons pc2 (prCons pc11 (prCons pc37 prNil)))) (by decide +kernel)
private theorem pc1036 : Nat.Prime 604649 :=
  lower_lucas _ 20 6 [2, 11, 6871]
    (prCons pc0 (prCons pc4 (prCons pc486 prNil))) (by decide +kernel)
private theorem pc1037 : Nat.Prime 605239 :=
  lower_lucas _ 20 13 [2, 3, 149, 677]
    (prCons pc0 (prCons pc1 (prCons pc34 (prCons pc120 prNil)))) (by decide +kernel)
private theorem pc1038 : Nat.Prime 627163 :=
  lower_lucas _ 20 2 [2, 3, 104527]
    (prCons pc0 (prCons pc1 (prCons pc871 prNil))) (by decide +kernel)
private theorem pc1039 : Nat.Prime 630101 :=
  lower_lucas _ 20 2 [2, 5, 6301]
    (prCons pc0 (prCons pc2 (prCons pc470 prNil))) (by decide +kernel)
private theorem pc1040 : Nat.Prime 652903 :=
  lower_lucas _ 20 3 [2, 3, 17, 37, 173]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc11 (prCons pc39 prNil))))) (by decide +kernel)
private theorem pc1041 : Nat.Prime 657127 :=
  lower_lucas _ 20 6 [2, 3, 43, 283]
    (prCons pc0 (prCons pc1 (prCons pc13 (prCons pc60 prNil)))) (by decide +kernel)
private theorem pc1042 : Nat.Prime 660029 :=
  lower_lucas _ 20 2 [2, 157, 1051]
    (prCons pc0 (prCons pc36 (prCons pc170 prNil))) (by decide +kernel)
private theorem pc1043 : Nat.Prime 670811 :=
  lower_lucas _ 20 2 [2, 5, 7, 37]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc11 prNil)))) (by decide +kernel)
private theorem pc1044 : Nat.Prime 673117 :=
  lower_lucas _ 20 2 [2, 3, 56093]
    (prCons pc0 (prCons pc1 (prCons pc800 prNil))) (by decide +kernel)
private theorem pc1045 : Nat.Prime 683777 :=
  lower_lucas _ 20 3 [2, 2671]
    (prCons pc0 (prCons pc310 prNil)) (by decide +kernel)
private theorem pc1046 : Nat.Prime 695603 :=
  lower_lucas _ 20 2 [2, 347801]
    (prCons pc0 (prCons pc993 prNil)) (by decide +kernel)
private theorem pc1047 : Nat.Prime 704269 :=
  lower_lucas _ 20 2 [2, 3, 6521]
    (prCons pc0 (prCons pc1 (prCons pc478 prNil))) (by decide +kernel)
private theorem pc1048 : Nat.Prime 715159 :=
  lower_lucas _ 20 7 [2, 3, 67, 593]
    (prCons pc0 (prCons pc1 (prCons pc18 (prCons pc106 prNil)))) (by decide +kernel)
private theorem pc1049 : Nat.Prime 767167 :=
  lower_lucas _ 20 3 [2, 3, 29, 4409]
    (prCons pc0 (prCons pc1 (prCons pc9 (prCons pc403 prNil)))) (by decide +kernel)
private theorem pc1050 : Nat.Prime 767203 :=
  lower_lucas _ 20 2 [2, 3, 127867]
    (prCons pc0 (prCons pc1 (prCons pc891 prNil))) (by decide +kernel)
private theorem pc1051 : Nat.Prime 811241 :=
  lower_lucas _ 20 3 [2, 5, 17, 1193]
    (prCons pc0 (prCons pc2 (prCons pc6 (prCons pc186 prNil)))) (by decide +kernel)
private theorem pc1052 : Nat.Prime 816367 :=
  lower_lucas _ 20 3 [2, 3, 359, 379]
    (prCons pc0 (prCons pc1 (prCons pc71 (prCons pc74 prNil)))) (by decide +kernel)
private theorem pc1053 : Nat.Prime 817169 :=
  lower_lucas _ 20 3 [2, 11, 4643]
    (prCons pc0 (prCons pc4 (prCons pc413 prNil))) (by decide +kernel)
private theorem pc1054 : Nat.Prime 824123 :=
  lower_lucas _ 20 2 [2, 13, 29, 1093]
    (prCons pc0 (prCons pc5 (prCons pc9 (prCons pc176 prNil)))) (by decide +kernel)
private theorem pc1055 : Nat.Prime 835451 :=
  lower_lucas _ 20 2 [2, 5, 7, 11, 31]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc4 (prCons pc10 prNil))))) (by decide +kernel)
private theorem pc1056 : Nat.Prime 846407 :=
  lower_lucas _ 20 5 [2, 11, 79, 487]
    (prCons pc0 (prCons pc4 (prCons pc21 (prCons pc92 prNil)))) (by decide +kernel)
private theorem pc1057 : Nat.Prime 856061 :=
  lower_lucas _ 20 2 [2, 5, 23, 1861]
    (prCons pc0 (prCons pc2 (prCons pc8 (prCons pc254 prNil)))) (by decide +kernel)
private theorem pc1058 : Nat.Prime 858479 :=
  lower_lucas _ 20 13 [2, 347, 1237]
    (prCons pc0 (prCons pc68 (prCons pc193 prNil))) (by decide +kernel)
private theorem pc1059 : Nat.Prime 894613 :=
  lower_lucas _ 20 6 [2, 3, 74551]
    (prCons pc0 (prCons pc1 (prCons pc830 prNil))) (by decide +kernel)
private theorem pc1060 : Nat.Prime 895903 :=
  lower_lucas _ 20 3 [2, 3, 7, 83, 257]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc22 (prCons pc54 prNil))))) (by decide +kernel)
private theorem pc1061 : Nat.Prime 916219 :=
  lower_lucas _ 20 3 [2, 3, 19, 47]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc14 prNil)))) (by decide +kernel)
private theorem pc1062 : Nat.Prime 926899 :=
  lower_lucas _ 20 2 [2, 3, 7, 29, 761]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc9 (prCons pc131 prNil))))) (by decide +kernel)
private theorem pc1063 : Nat.Prime 948877 :=
  lower_lucas _ 20 6 [2, 3, 107, 739]
    (prCons pc0 (prCons pc1 (prCons pc27 (prCons pc127 prNil)))) (by decide +kernel)
private theorem pc1064 : Nat.Prime 955051 :=
  lower_lucas _ 20 3 [2, 3, 5, 6367]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc473 prNil)))) (by decide +kernel)
private theorem pc1065 : Nat.Prime 970091 :=
  lower_lucas _ 20 10 [2, 5, 11, 8819]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc525 prNil)))) (by decide +kernel)
private theorem pc1066 : Nat.Prime 978947 :=
  lower_lucas _ 20 2 [2, 37, 13229]
    (prCons pc0 (prCons pc11 (prCons pc587 prNil))) (by decide +kernel)
private theorem pc1067 : Nat.Prime 981437 :=
  lower_lucas _ 20 2 [2, 109, 2251]
    (prCons pc0 (prCons pc28 (prCons pc286 prNil))) (by decide +kernel)
private theorem pc1068 : Nat.Prime 984817 :=
  lower_lucas _ 20 30 [2, 3, 7, 977]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc159 prNil)))) (by decide +kernel)
private theorem pc1069 : Nat.Prime 997807 :=
  lower_lucas _ 20 3 [2, 3, 166301]
    (prCons pc0 (prCons pc1 (prCons pc917 prNil))) (by decide +kernel)
private theorem pc1070 : Nat.Prime 1000291 :=
  lower_lucas _ 20 3 [2, 3, 5, 33343]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc726 prNil)))) (by decide +kernel)
private theorem pc1071 : Nat.Prime 1003039 :=
  lower_lucas _ 20 3 [2, 3, 167173]
    (prCons pc0 (prCons pc1 (prCons pc918 prNil))) (by decide +kernel)
private theorem pc1072 : Nat.Prime 1019647 :=
  lower_lucas _ 20 3 [2, 3, 37, 1531]
    (prCons pc0 (prCons pc1 (prCons pc11 (prCons pc226 prNil)))) (by decide +kernel)
private theorem pc1073 : Nat.Prime 1023079 :=
  lower_lucas _ 20 3 [2, 3, 7, 24359]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc682 prNil)))) (by decide +kernel)
private theorem pc1074 : Nat.Prime 1049473 :=
  lower_lucas _ 21 7 [2, 3, 911]
    (prCons pc0 (prCons pc1 (prCons pc150 prNil))) (by decide +kernel)
private theorem pc1075 : Nat.Prime 1063427 :=
  lower_lucas _ 21 2 [2, 7, 13, 5843]
    (prCons pc0 (prCons pc3 (prCons pc5 (prCons pc456 prNil)))) (by decide +kernel)
private theorem pc1076 : Nat.Prime 1078927 :=
  lower_lucas _ 21 5 [2, 3, 179821]
    (prCons pc0 (prCons pc1 (prCons pc929 prNil))) (by decide +kernel)
private theorem pc1077 : Nat.Prime 1089919 :=
  lower_lucas _ 21 15 [2, 3, 151, 401]
    (prCons pc0 (prCons pc1 (prCons pc35 (prCons pc78 prNil)))) (by decide +kernel)
private theorem pc1078 : Nat.Prime 1097543 :=
  lower_lucas _ 21 5 [2, 548771]
    (prCons pc0 (prCons pc1032 prNil)) (by decide +kernel)
private theorem pc1079 : Nat.Prime 1102021 :=
  lower_lucas _ 21 10 [2, 3, 5, 18367]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc634 prNil)))) (by decide +kernel)
private theorem pc1080 : Nat.Prime 1130047 :=
  lower_lucas _ 21 3 [2, 3, 127, 1483]
    (prCons pc0 (prCons pc1 (prCons pc30 (prCons pc221 prNil)))) (by decide +kernel)
private theorem pc1081 : Nat.Prime 1178833 :=
  lower_lucas _ 21 7 [2, 3, 41, 599]
    (prCons pc0 (prCons pc1 (prCons pc12 (prCons pc107 prNil)))) (by decide +kernel)
private theorem pc1082 : Nat.Prime 1184609 :=
  lower_lucas _ 21 3 [2, 37019]
    (prCons pc0 (prCons pc744 prNil)) (by decide +kernel)
private theorem pc1083 : Nat.Prime 1186769 :=
  lower_lucas _ 21 3 [2, 11, 613]
    (prCons pc0 (prCons pc4 (prCons pc110 prNil))) (by decide +kernel)
private theorem pc1084 : Nat.Prime 1216337 :=
  lower_lucas _ 21 3 [2, 11, 6911]
    (prCons pc0 (prCons pc4 (prCons pc487 prNil))) (by decide +kernel)
private theorem pc1085 : Nat.Prime 1216807 :=
  lower_lucas _ 21 6 [2, 3, 139, 1459]
    (prCons pc0 (prCons pc1 (prCons pc33 (prCons pc218 prNil)))) (by decide +kernel)
private theorem pc1086 : Nat.Prime 1237499 :=
  lower_lucas _ 21 2 [2, 17, 2141]
    (prCons pc0 (prCons pc6 (prCons pc279 prNil))) (by decide +kernel)
private theorem pc1087 : Nat.Prime 1252267 :=
  lower_lucas _ 21 2 [2, 3, 113, 1847]
    (prCons pc0 (prCons pc1 (prCons pc29 (prCons pc253 prNil)))) (by decide +kernel)
private theorem pc1088 : Nat.Prime 1311043 :=
  lower_lucas _ 21 2 [2, 3, 353, 619]
    (prCons pc0 (prCons pc1 (prCons pc70 (prCons pc112 prNil)))) (by decide +kernel)
private theorem pc1089 : Nat.Prime 1362833 :=
  lower_lucas _ 21 3 [2, 19, 4483]
    (prCons pc0 (prCons pc7 (prCons pc405 prNil))) (by decide +kernel)
private theorem pc1090 : Nat.Prime 1379867 :=
  lower_lucas _ 21 2 [2, 199, 3467]
    (prCons pc0 (prCons pc45 (prCons pc355 prNil))) (by decide +kernel)
private theorem pc1091 : Nat.Prime 1384171 :=
  lower_lucas _ 21 10 [2, 3, 5, 29, 37, 43]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc9 (prCons pc11 (prCons pc13 prNil)))))) (by decide +kernel)
private theorem pc1092 : Nat.Prime 1410007 :=
  lower_lucas _ 21 3 [2, 3, 13, 18077]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc632 prNil)))) (by decide +kernel)
private theorem pc1093 : Nat.Prime 1418449 :=
  lower_lucas _ 21 11 [2, 3, 29, 1019]
    (prCons pc0 (prCons pc1 (prCons pc9 (prCons pc165 prNil)))) (by decide +kernel)
private theorem pc1094 : Nat.Prime 1434149 :=
  lower_lucas _ 21 2 [2, 179, 2003]
    (prCons pc0 (prCons pc40 (prCons pc269 prNil))) (by decide +kernel)
private theorem pc1095 : Nat.Prime 1482121 :=
  lower_lucas _ 21 31 [2, 3, 5, 23, 179]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc8 (prCons pc40 prNil))))) (by decide +kernel)
private theorem pc1096 : Nat.Prime 1483309 :=
  lower_lucas _ 21 2 [2, 3, 41203]
    (prCons pc0 (prCons pc1 (prCons pc762 prNil))) (by decide +kernel)
private theorem pc1097 : Nat.Prime 1499627 :=
  lower_lucas _ 21 2 [2, 263, 2851]
    (prCons pc0 (prCons pc55 (prCons pc324 prNil))) (by decide +kernel)
private theorem pc1098 : Nat.Prime 1523783 :=
  lower_lucas _ 21 5 [2, 13, 103, 569]
    (prCons pc0 (prCons pc5 (prCons pc26 (prCons pc103 prNil)))) (by decide +kernel)
private theorem pc1099 : Nat.Prime 1532231 :=
  lower_lucas _ 21 7 [2, 5, 7, 53, 59]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc15 (prCons pc16 prNil))))) (by decide +kernel)
private theorem pc1100 : Nat.Prime 1541359 :=
  lower_lucas _ 21 7 [2, 3, 7, 13, 941]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc5 (prCons pc154 prNil))))) (by decide +kernel)
private theorem pc1101 : Nat.Prime 1545617 :=
  lower_lucas _ 21 3 [2, 96601]
    (prCons pc0 (prCons pc856 prNil)) (by decide +kernel)
private theorem pc1102 : Nat.Prime 1556873 :=
  lower_lucas _ 21 3 [2, 194609]
    (prCons pc0 (prCons pc936 prNil)) (by decide +kernel)
private theorem pc1103 : Nat.Prime 1592401 :=
  lower_lucas _ 21 22 [2, 3, 5, 1327]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc205 prNil)))) (by decide +kernel)
private theorem pc1104 : Nat.Prime 1597961 :=
  lower_lucas _ 21 11 [2, 5, 7, 13, 439]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc5 (prCons pc84 prNil))))) (by decide +kernel)
private theorem pc1105 : Nat.Prime 1616281 :=
  lower_lucas _ 21 11 [2, 3, 5, 13469]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc592 prNil)))) (by decide +kernel)
private theorem pc1106 : Nat.Prime 1618319 :=
  lower_lucas _ 21 23 [2, 13, 67, 929]
    (prCons pc0 (prCons pc5 (prCons pc18 (prCons pc152 prNil)))) (by decide +kernel)
private theorem pc1107 : Nat.Prime 1749697 :=
  lower_lucas _ 21 10 [2, 3, 13, 701]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc123 prNil)))) (by decide +kernel)
private theorem pc1108 : Nat.Prime 1845509 :=
  lower_lucas _ 21 2 [2, 7, 19, 3469]
    (prCons pc0 (prCons pc3 (prCons pc7 (prCons pc356 prNil)))) (by decide +kernel)
private theorem pc1109 : Nat.Prime 1864189 :=
  lower_lucas _ 21 6 [2, 3, 41, 421]
    (prCons pc0 (prCons pc1 (prCons pc12 (prCons pc81 prNil)))) (by decide +kernel)
private theorem pc1110 : Nat.Prime 1901981 :=
  lower_lucas _ 21 2 [2, 5, 61, 1559]
    (prCons pc0 (prCons pc2 (prCons pc17 (prCons pc229 prNil)))) (by decide +kernel)
private theorem pc1111 : Nat.Prime 1911373 :=
  lower_lucas _ 21 5 [2, 3, 149, 1069]
    (prCons pc0 (prCons pc1 (prCons pc34 (prCons pc173 prNil)))) (by decide +kernel)
private theorem pc1112 : Nat.Prime 1919947 :=
  lower_lucas _ 21 3 [2, 3, 7, 17, 2689]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc6 (prCons pc312 prNil))))) (by decide +kernel)
private theorem pc1113 : Nat.Prime 1959371 :=
  lower_lucas _ 21 2 [2, 5, 7, 23, 1217]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc8 (prCons pc189 prNil))))) (by decide +kernel)
private theorem pc1114 : Nat.Prime 1962809 :=
  lower_lucas _ 21 3 [2, 107, 2293]
    (prCons pc0 (prCons pc27 (prCons pc287 prNil))) (by decide +kernel)
private theorem pc1115 : Nat.Prime 2004881 :=
  lower_lucas _ 21 3 [2, 5, 19, 1319]
    (prCons pc0 (prCons pc2 (prCons pc7 (prCons pc203 prNil)))) (by decide +kernel)
private theorem pc1116 : Nat.Prime 2028809 :=
  lower_lucas _ 21 3 [2, 253601]
    (prCons pc0 (prCons pc963 prNil)) (by decide +kernel)
private theorem pc1117 : Nat.Prime 2062043 :=
  lower_lucas _ 21 2 [2, 23, 1949]
    (prCons pc0 (prCons pc8 (prCons pc264 prNil))) (by decide +kernel)
private theorem pc1118 : Nat.Prime 2066761 :=
  lower_lucas _ 21 17 [2, 3, 5, 5741]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc452 prNil)))) (by decide +kernel)
private theorem pc1119 : Nat.Prime 2071339 :=
  lower_lucas _ 21 3 [2, 3, 97, 3559]
    (prCons pc0 (prCons pc1 (prCons pc24 (prCons pc363 prNil)))) (by decide +kernel)
private theorem pc1120 : Nat.Prime 2079557 :=
  lower_lucas _ 21 2 [2, 519889]
    (prCons pc0 (prCons pc1028 prNil)) (by decide +kernel)
private theorem pc1121 : Nat.Prime 2094317 :=
  lower_lucas _ 21 2 [2, 7, 74797]
    (prCons pc0 (prCons pc3 (prCons pc831 prNil))) (by decide +kernel)
private theorem pc1122 : Nat.Prime 2219543 :=
  lower_lucas _ 22 5 [2, 13, 19, 4493]
    (prCons pc0 (prCons pc5 (prCons pc7 (prCons pc406 prNil)))) (by decide +kernel)
private theorem pc1123 : Nat.Prime 2244257 :=
  lower_lucas _ 22 3 [2, 7, 43, 233]
    (prCons pc0 (prCons pc3 (prCons pc13 (prCons pc50 prNil)))) (by decide +kernel)
private theorem pc1124 : Nat.Prime 2273209 :=
  lower_lucas _ 22 29 [2, 3, 7, 1933]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc263 prNil)))) (by decide +kernel)
private theorem pc1125 : Nat.Prime 2280521 :=
  lower_lucas _ 22 12 [2, 5, 11, 71, 73]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc19 (prCons pc20 prNil))))) (by decide +kernel)
private theorem pc1126 : Nat.Prime 2369219 :=
  lower_lucas _ 22 2 [2, 1184609]
    (prCons pc0 (prCons pc1082 prNil)) (by decide +kernel)
private theorem pc1127 : Nat.Prime 2430397 :=
  lower_lucas _ 22 2 [2, 3, 67511]
    (prCons pc0 (prCons pc1 (prCons pc817 prNil))) (by decide +kernel)
private theorem pc1128 : Nat.Prime 2510449 :=
  lower_lucas _ 22 11 [2, 3, 52301]
    (prCons pc0 (prCons pc1 (prCons pc790 prNil))) (by decide +kernel)
private theorem pc1129 : Nat.Prime 2600089 :=
  lower_lucas _ 22 11 [2, 3, 131, 827]
    (prCons pc0 (prCons pc1 (prCons pc31 (prCons pc140 prNil)))) (by decide +kernel)
private theorem pc1130 : Nat.Prime 2613521 :=
  lower_lucas _ 22 3 [2, 5, 7, 13, 359]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc5 (prCons pc71 prNil))))) (by decide +kernel)
private theorem pc1131 : Nat.Prime 2682569 :=
  lower_lucas _ 22 3 [2, 7, 47903]
    (prCons pc0 (prCons pc3 (prCons pc780 prNil))) (by decide +kernel)
private theorem pc1132 : Nat.Prime 2748817 :=
  lower_lucas _ 22 5 [2, 3, 7, 101]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc25 prNil)))) (by decide +kernel)
private theorem pc1133 : Nat.Prime 2788439 :=
  lower_lucas _ 22 11 [2, 109, 12791]
    (prCons pc0 (prCons pc28 (prCons pc579 prNil))) (by decide +kernel)
private theorem pc1134 : Nat.Prime 2854651 :=
  lower_lucas _ 22 3 [2, 3, 5, 19031]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc639 prNil)))) (by decide +kernel)
private theorem pc1135 : Nat.Prime 2890061 :=
  lower_lucas _ 22 2 [2, 5, 83, 1741]
    (prCons pc0 (prCons pc2 (prCons pc22 (prCons pc246 prNil)))) (by decide +kernel)
private theorem pc1136 : Nat.Prime 2909281 :=
  lower_lucas _ 22 23 [2, 3, 5, 11, 19, 29]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc7 (prCons pc9 prNil)))))) (by decide +kernel)
private theorem pc1137 : Nat.Prime 2949103 :=
  lower_lucas _ 22 21 [2, 3, 13, 4201]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc397 prNil)))) (by decide +kernel)
private theorem pc1138 : Nat.Prime 3004957 :=
  lower_lucas _ 22 5 [2, 3, 83471]
    (prCons pc0 (prCons pc1 (prCons pc844 prNil))) (by decide +kernel)
private theorem pc1139 : Nat.Prime 3022307 :=
  lower_lucas _ 22 2 [2, 7, 61, 3539]
    (prCons pc0 (prCons pc3 (prCons pc17 (prCons pc361 prNil)))) (by decide +kernel)
private theorem pc1140 : Nat.Prime 3022667 :=
  lower_lucas _ 22 2 [2, 419, 3607]
    (prCons pc0 (prCons pc80 (prCons pc367 prNil))) (by decide +kernel)
private theorem pc1141 : Nat.Prime 3028969 :=
  lower_lucas _ 22 14 [2, 3, 37, 379]
    (prCons pc0 (prCons pc1 (prCons pc11 (prCons pc74 prNil)))) (by decide +kernel)
private theorem pc1142 : Nat.Prime 3040727 :=
  lower_lucas _ 22 5 [2, 13, 107, 1093]
    (prCons pc0 (prCons pc5 (prCons pc27 (prCons pc176 prNil)))) (by decide +kernel)
private theorem pc1143 : Nat.Prime 3050833 :=
  lower_lucas _ 22 5 [2, 3, 63559]
    (prCons pc0 (prCons pc1 (prCons pc810 prNil))) (by decide +kernel)
private theorem pc1144 : Nat.Prime 3059141 :=
  lower_lucas _ 22 3 [2, 5, 7, 21851]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc663 prNil)))) (by decide +kernel)
private theorem pc1145 : Nat.Prime 3059393 :=
  lower_lucas _ 22 3 [2, 7, 6829]
    (prCons pc0 (prCons pc3 (prCons pc485 prNil))) (by decide +kernel)
private theorem pc1146 : Nat.Prime 3089083 :=
  lower_lucas _ 22 2 [2, 3, 514847]
    (prCons pc0 (prCons pc1 (prCons pc1026 prNil))) (by decide +kernel)
private theorem pc1147 : Nat.Prime 3104071 :=
  lower_lucas _ 22 3 [2, 3, 5, 107, 967]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc27 (prCons pc157 prNil))))) (by decide +kernel)
private theorem pc1148 : Nat.Prime 3117853 :=
  lower_lucas _ 22 2 [2, 3, 9623]
    (prCons pc0 (prCons pc1 (prCons pc541 prNil))) (by decide +kernel)
private theorem pc1149 : Nat.Prime 3159181 :=
  lower_lucas _ 22 2 [2, 3, 5, 17551]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc630 prNil)))) (by decide +kernel)
private theorem pc1150 : Nat.Prime 3250427 :=
  lower_lucas _ 22 2 [2, 47, 151, 229]
    (prCons pc0 (prCons pc14 (prCons pc35 (prCons pc49 prNil)))) (by decide +kernel)
private theorem pc1151 : Nat.Prime 3256931 :=
  lower_lucas _ 22 2 [2, 5, 325693]
    (prCons pc0 (prCons pc2 (prCons pc988 prNil))) (by decide +kernel)
private theorem pc1152 : Nat.Prime 3276109 :=
  lower_lucas _ 22 2 [2, 3, 11, 8273]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc515 prNil)))) (by decide +kernel)
private theorem pc1153 : Nat.Prime 3358723 :=
  lower_lucas _ 22 3 [2, 3, 29, 97, 199]
    (prCons pc0 (prCons pc1 (prCons pc9 (prCons pc24 (prCons pc45 prNil))))) (by decide +kernel)
private theorem pc1154 : Nat.Prime 3399259 :=
  lower_lucas _ 22 2 [2, 3, 566543]
    (prCons pc0 (prCons pc1 (prCons pc1033 prNil))) (by decide +kernel)
private theorem pc1155 : Nat.Prime 3413099 :=
  lower_lucas _ 22 2 [2, 13, 251, 523]
    (prCons pc0 (prCons pc5 (prCons pc53 (prCons pc98 prNil)))) (by decide +kernel)
private theorem pc1156 : Nat.Prime 3430879 :=
  lower_lucas _ 22 3 [2, 3, 11, 227, 229]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc48 (prCons pc49 prNil))))) (by decide +kernel)
private theorem pc1157 : Nat.Prime 3527101 :=
  lower_lucas _ 22 2 [2, 3, 5, 3919]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc383 prNil)))) (by decide +kernel)
private theorem pc1158 : Nat.Prime 3587251 :=
  lower_lucas _ 22 3 [2, 3, 5, 4783]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc416 prNil)))) (by decide +kernel)
private theorem pc1159 : Nat.Prime 3647531 :=
  lower_lucas _ 22 2 [2, 5, 364753]
    (prCons pc0 (prCons pc2 (prCons pc995 prNil))) (by decide +kernel)
private theorem pc1160 : Nat.Prime 3666727 :=
  lower_lucas _ 22 5 [2, 3, 7, 29101]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc706 prNil)))) (by decide +kernel)
private theorem pc1161 : Nat.Prime 3683179 :=
  lower_lucas _ 22 2 [2, 3, 68207]
    (prCons pc0 (prCons pc1 (prCons pc818 prNil))) (by decide +kernel)
private theorem pc1162 : Nat.Prime 3691019 :=
  lower_lucas _ 22 2 [2, 1845509]
    (prCons pc0 (prCons pc1108 prNil)) (by decide +kernel)
private theorem pc1163 : Nat.Prime 3778051 :=
  lower_lucas _ 22 3 [2, 3, 5, 89, 283]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc23 (prCons pc60 prNil))))) (by decide +kernel)
private theorem pc1164 : Nat.Prime 3780607 :=
  lower_lucas _ 22 3 [2, 3, 630101]
    (prCons pc0 (prCons pc1 (prCons pc1039 prNil))) (by decide +kernel)
private theorem pc1165 : Nat.Prime 3797389 :=
  lower_lucas _ 22 2 [2, 3, 7, 5023]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc426 prNil)))) (by decide +kernel)
private theorem pc1166 : Nat.Prime 3812987 :=
  lower_lucas _ 22 2 [2, 23, 82891]
    (prCons pc0 (prCons pc8 (prCons pc842 prNil))) (by decide +kernel)
private theorem pc1167 : Nat.Prime 3906017 :=
  lower_lucas _ 22 3 [2, 37, 3299]
    (prCons pc0 (prCons pc11 (prCons pc344 prNil))) (by decide +kernel)
private theorem pc1168 : Nat.Prime 3918743 :=
  lower_lucas _ 22 5 [2, 1959371]
    (prCons pc0 (prCons pc1113 prNil)) (by decide +kernel)
private theorem pc1169 : Nat.Prime 4005553 :=
  lower_lucas _ 22 7 [2, 3, 83449]
    (prCons pc0 (prCons pc1 (prCons pc843 prNil))) (by decide +kernel)
private theorem pc1170 : Nat.Prime 4035637 :=
  lower_lucas _ 22 5 [2, 3, 11, 43, 79]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc13 (prCons pc21 prNil))))) (by decide +kernel)
private theorem pc1171 : Nat.Prime 4065097 :=
  lower_lucas _ 22 5 [2, 3, 7, 24197]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc680 prNil)))) (by decide +kernel)
private theorem pc1172 : Nat.Prime 4078831 :=
  lower_lucas _ 22 6 [2, 3, 5, 7, 19423]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc642 prNil))))) (by decide +kernel)
private theorem pc1173 : Nat.Prime 4096621 :=
  lower_lucas _ 22 17 [2, 3, 5, 11, 2069]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc275 prNil))))) (by decide +kernel)
private theorem pc1174 : Nat.Prime 4258087 :=
  lower_lucas _ 23 3 [2, 3, 7, 101383]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc866 prNil)))) (by decide +kernel)
private theorem pc1175 : Nat.Prime 4398859 :=
  lower_lucas _ 23 2 [2, 3, 244381]
    (prCons pc0 (prCons pc1 (prCons pc959 prNil))) (by decide +kernel)
private theorem pc1176 : Nat.Prime 4533733 :=
  lower_lucas _ 23 2 [2, 3, 7, 1999]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc268 prNil)))) (by decide +kernel)
private theorem pc1177 : Nat.Prime 4561043 :=
  lower_lucas _ 23 2 [2, 2280521]
    (prCons pc0 (prCons pc1125 prNil)) (by decide +kernel)
private theorem pc1178 : Nat.Prime 4690111 :=
  lower_lucas _ 23 3 [2, 3, 5, 127, 1231]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc30 (prCons pc192 prNil))))) (by decide +kernel)
private theorem pc1179 : Nat.Prime 4738439 :=
  lower_lucas _ 23 17 [2, 2369219]
    (prCons pc0 (prCons pc1126 prNil)) (by decide +kernel)
private theorem pc1180 : Nat.Prime 4866313 :=
  lower_lucas _ 23 5 [2, 3, 11, 18433]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc636 prNil)))) (by decide +kernel)
private theorem pc1181 : Nat.Prime 4877489 :=
  lower_lucas _ 23 3 [2, 7, 11, 37, 107]
    (prCons pc0 (prCons pc3 (prCons pc4 (prCons pc11 (prCons pc27 prNil))))) (by decide +kernel)
private theorem pc1182 : Nat.Prime 4898203 :=
  lower_lucas _ 23 2 [2, 3, 816367]
    (prCons pc0 (prCons pc1 (prCons pc1052 prNil))) (by decide +kernel)
private theorem pc1183 : Nat.Prime 5028641 :=
  lower_lucas _ 23 3 [2, 5, 53, 593]
    (prCons pc0 (prCons pc2 (prCons pc15 (prCons pc106 prNil)))) (by decide +kernel)
private theorem pc1184 : Nat.Prime 5296451 :=
  lower_lucas _ 23 6 [2, 5, 105929]
    (prCons pc0 (prCons pc2 (prCons pc873 prNil))) (by decide +kernel)
private theorem pc1185 : Nat.Prime 5327843 :=
  lower_lucas _ 23 2 [2, 13, 204917]
    (prCons pc0 (prCons pc5 (prCons pc942 prNil))) (by decide +kernel)
private theorem pc1186 : Nat.Prime 5436979 :=
  lower_lucas _ 23 2 [2, 3, 29, 31247]
    (prCons pc0 (prCons pc1 (prCons pc9 (prCons pc715 prNil)))) (by decide +kernel)
private theorem pc1187 : Nat.Prime 5444627 :=
  lower_lucas _ 23 2 [2, 11, 263, 941]
    (prCons pc0 (prCons pc4 (prCons pc55 (prCons pc154 prNil)))) (by decide +kernel)
private theorem pc1188 : Nat.Prime 5496481 :=
  lower_lucas _ 23 17 [2, 3, 5, 11, 347]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc68 prNil))))) (by decide +kernel)
private theorem pc1189 : Nat.Prime 5523437 :=
  lower_lucas _ 23 2 [2, 17, 43, 1889]
    (prCons pc0 (prCons pc6 (prCons pc13 (prCons pc259 prNil)))) (by decide +kernel)
private theorem pc1190 : Nat.Prime 5531321 :=
  lower_lucas _ 23 3 [2, 5, 138283]
    (prCons pc0 (prCons pc2 (prCons pc899 prNil))) (by decide +kernel)
private theorem pc1191 : Nat.Prime 5543533 :=
  lower_lucas _ 23 2 [2, 3, 51329]
    (prCons pc0 (prCons pc1 (prCons pc789 prNil))) (by decide +kernel)
private theorem pc1192 : Nat.Prime 5583211 :=
  lower_lucas _ 23 2 [2, 3, 5, 186107]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc933 prNil)))) (by decide +kernel)
private theorem pc1193 : Nat.Prime 5630039 :=
  lower_lucas _ 23 7 [2, 41, 68659]
    (prCons pc0 (prCons pc12 (prCons pc820 prNil))) (by decide +kernel)
private theorem pc1194 : Nat.Prime 5693263 :=
  lower_lucas _ 23 5 [2, 3, 948877]
    (prCons pc0 (prCons pc1 (prCons pc1063 prNil))) (by decide +kernel)
private theorem pc1195 : Nat.Prime 5816029 :=
  lower_lucas _ 23 2 [2, 3, 353, 1373]
    (prCons pc0 (prCons pc1 (prCons pc70 (prCons pc208 prNil)))) (by decide +kernel)
private theorem pc1196 : Nat.Prime 6046853 :=
  lower_lucas _ 23 2 [2, 7, 215959]
    (prCons pc0 (prCons pc3 (prCons pc948 prNil))) (by decide +kernel)
private theorem pc1197 : Nat.Prime 6054283 :=
  lower_lucas _ 23 2 [2, 3, 13, 25873]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc691 prNil)))) (by decide +kernel)
private theorem pc1198 : Nat.Prime 6097057 :=
  lower_lucas _ 23 10 [2, 3, 7, 43, 211]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc13 (prCons pc46 prNil))))) (by decide +kernel)
private theorem pc1199 : Nat.Prime 6175853 :=
  lower_lucas _ 23 2 [2, 439, 3517]
    (prCons pc0 (prCons pc84 (prCons pc359 prNil))) (by decide +kernel)
private theorem pc1200 : Nat.Prime 6179461 :=
  lower_lucas _ 23 2 [2, 3, 5, 7, 14713]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc608 prNil))))) (by decide +kernel)
private theorem pc1201 : Nat.Prime 6404131 :=
  lower_lucas _ 23 12 [2, 3, 5, 23719]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc677 prNil)))) (by decide +kernel)
private theorem pc1202 : Nat.Prime 6436879 :=
  lower_lucas _ 23 6 [2, 3, 7, 153259]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc910 prNil)))) (by decide +kernel)
private theorem pc1203 : Nat.Prime 6441511 :=
  lower_lucas _ 23 3 [2, 3, 5, 41, 5237]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc12 (prCons pc436 prNil))))) (by decide +kernel)
private theorem pc1204 : Nat.Prime 6592669 :=
  lower_lucas _ 23 2 [2, 3, 17, 1901]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc260 prNil)))) (by decide +kernel)
private theorem pc1205 : Nat.Prime 6688151 :=
  lower_lucas _ 23 7 [2, 5, 7, 97, 197]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc24 (prCons pc44 prNil))))) (by decide +kernel)
private theorem pc1206 : Nat.Prime 6746281 :=
  lower_lucas _ 23 19 [2, 3, 5, 17, 3307]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc6 (prCons pc345 prNil))))) (by decide +kernel)
private theorem pc1207 : Nat.Prime 6813689 :=
  lower_lucas _ 23 3 [2, 7, 281, 433]
    (prCons pc0 (prCons pc3 (prCons pc59 (prCons pc83 prNil)))) (by decide +kernel)
private theorem pc1208 : Nat.Prime 6844027 :=
  lower_lucas _ 23 3 [2, 3, 7, 23279]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc674 prNil)))) (by decide +kernel)
private theorem pc1209 : Nat.Prime 6893221 :=
  lower_lucas _ 23 17 [2, 3, 5, 131, 877]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc31 (prCons pc145 prNil))))) (by decide +kernel)
private theorem pc1210 : Nat.Prime 7073879 :=
  lower_lucas _ 23 7 [2, 7, 505277]
    (prCons pc0 (prCons pc3 (prCons pc1025 prNil))) (by decide +kernel)
private theorem pc1211 : Nat.Prime 7098829 :=
  lower_lucas _ 23 7 [2, 3, 11, 4889]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc420 prNil)))) (by decide +kernel)
private theorem pc1212 : Nat.Prime 7512569 :=
  lower_lucas _ 23 3 [2, 7, 134153]
    (prCons pc0 (prCons pc3 (prCons pc895 prNil))) (by decide +kernel)
private theorem pc1213 : Nat.Prime 7534931 :=
  lower_lucas _ 23 6 [2, 5, 13, 149, 389]
    (prCons pc0 (prCons pc2 (prCons pc5 (prCons pc34 (prCons pc76 prNil))))) (by decide +kernel)
private theorem pc1214 : Nat.Prime 7550089 :=
  lower_lucas _ 23 19 [2, 3, 7, 13, 3457]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc5 (prCons pc353 prNil))))) (by decide +kernel)
private theorem pc1215 : Nat.Prime 7554929 :=
  lower_lucas _ 23 3 [2, 43, 79, 139]
    (prCons pc0 (prCons pc13 (prCons pc21 (prCons pc33 prNil)))) (by decide +kernel)
private theorem pc1216 : Nat.Prime 7754741 :=
  lower_lucas _ 23 3 [2, 5, 7, 41, 193]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc12 (prCons pc43 prNil))))) (by decide +kernel)
private theorem pc1217 : Nat.Prime 7883873 :=
  lower_lucas _ 23 3 [2, 246371]
    (prCons pc0 (prCons pc961 prNil)) (by decide +kernel)
private theorem pc1218 : Nat.Prime 7900609 :=
  lower_lucas _ 23 11 [2, 3, 41149]
    (prCons pc0 (prCons pc1 (prCons pc761 prNil))) (by decide +kernel)
private theorem pc1219 : Nat.Prime 7930333 :=
  lower_lucas _ 23 2 [2, 3, 97, 757]
    (prCons pc0 (prCons pc1 (prCons pc24 (prCons pc130 prNil)))) (by decide +kernel)
private theorem pc1220 : Nat.Prime 8071369 :=
  lower_lucas _ 23 7 [2, 3, 336307]
    (prCons pc0 (prCons pc1 (prCons pc991 prNil))) (by decide +kernel)
private theorem pc1221 : Nat.Prime 8241349 :=
  lower_lucas _ 23 2 [2, 3, 661, 1039]
    (prCons pc0 (prCons pc1 (prCons pc118 (prCons pc169 prNil)))) (by decide +kernel)
private theorem pc1222 : Nat.Prime 8245577 :=
  lower_lucas _ 23 3 [2, 263, 3919]
    (prCons pc0 (prCons pc55 (prCons pc383 prNil))) (by decide +kernel)
private theorem pc1223 : Nat.Prime 8279203 :=
  lower_lucas _ 23 5 [2, 3, 1379867]
    (prCons pc0 (prCons pc1 (prCons pc1090 prNil))) (by decide +kernel)
private theorem pc1224 : Nat.Prime 8586959 :=
  lower_lucas _ 24 19 [2, 23, 29, 41, 157]
    (prCons pc0 (prCons pc8 (prCons pc9 (prCons pc12 (prCons pc36 prNil))))) (by decide +kernel)
private theorem pc1225 : Nat.Prime 8614519 :=
  lower_lucas _ 24 3 [2, 3, 11, 130523]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc893 prNil)))) (by decide +kernel)
private theorem pc1226 : Nat.Prime 8892727 :=
  lower_lucas _ 24 3 [2, 3, 1482121]
    (prCons pc0 (prCons pc1 (prCons pc1095 prNil))) (by decide +kernel)
private theorem pc1227 : Nat.Prime 9117649 :=
  lower_lucas _ 24 17 [2, 3, 63317]
    (prCons pc0 (prCons pc1 (prCons pc809 prNil))) (by decide +kernel)
private theorem pc1228 : Nat.Prime 9162191 :=
  lower_lucas _ 24 17 [2, 5, 916219]
    (prCons pc0 (prCons pc2 (prCons pc1061 prNil))) (by decide +kernel)
private theorem pc1229 : Nat.Prime 9213067 :=
  lower_lucas _ 24 13 [2, 3, 487, 1051]
    (prCons pc0 (prCons pc1 (prCons pc92 (prCons pc170 prNil)))) (by decide +kernel)
private theorem pc1230 : Nat.Prime 9230633 :=
  lower_lucas _ 24 3 [2, 197, 5857]
    (prCons pc0 (prCons pc44 (prCons pc458 prNil))) (by decide +kernel)
private theorem pc1231 : Nat.Prime 9283763 :=
  lower_lucas _ 24 2 [2, 619, 7499]
    (prCons pc0 (prCons pc112 (prCons pc498 prNil))) (by decide +kernel)
private theorem pc1232 : Nat.Prime 9297829 :=
  lower_lucas _ 24 2 [2, 3, 28697]
    (prCons pc0 (prCons pc1 (prCons pc702 prNil))) (by decide +kernel)
private theorem pc1233 : Nat.Prime 9519691 :=
  lower_lucas _ 24 2 [2, 3, 5, 317323]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc986 prNil)))) (by decide +kernel)
private theorem pc1234 : Nat.Prime 9913901 :=
  lower_lucas _ 24 2 [2, 5, 99139]
    (prCons pc0 (prCons pc2 (prCons pc861 prNil))) (by decide +kernel)
private theorem pc1235 : Nat.Prime 9942689 :=
  lower_lucas _ 24 3 [2, 7, 17, 373]
    (prCons pc0 (prCons pc3 (prCons pc6 (prCons pc73 prNil)))) (by decide +kernel)
private theorem pc1236 : Nat.Prime 9954719 :=
  lower_lucas _ 24 11 [2, 41, 73, 1663]
    (prCons pc0 (prCons pc12 (prCons pc20 (prCons pc240 prNil)))) (by decide +kernel)
private theorem pc1237 : Nat.Prime 9988519 :=
  lower_lucas _ 24 3 [2, 3, 271, 6143]
    (prCons pc0 (prCons pc1 (prCons pc57 (prCons pc465 prNil)))) (by decide +kernel)
private theorem pc1238 : Nat.Prime 10013869 :=
  lower_lucas _ 24 2 [2, 3, 31, 997]
    (prCons pc0 (prCons pc1 (prCons pc10 (prCons pc162 prNil)))) (by decide +kernel)
private theorem pc1239 : Nat.Prime 10272733 :=
  lower_lucas _ 24 2 [2, 3, 856061]
    (prCons pc0 (prCons pc1 (prCons pc1057 prNil))) (by decide +kernel)
private theorem pc1240 : Nat.Prime 10728959 :=
  lower_lucas _ 24 13 [2, 19, 349, 809]
    (prCons pc0 (prCons pc7 (prCons pc69 (prCons pc136 prNil)))) (by decide +kernel)
private theorem pc1241 : Nat.Prime 10861073 :=
  lower_lucas _ 24 3 [2, 569, 1193]
    (prCons pc0 (prCons pc103 (prCons pc186 prNil))) (by decide +kernel)
private theorem pc1242 : Nat.Prime 10899191 :=
  lower_lucas _ 24 7 [2, 5, 1089919]
    (prCons pc0 (prCons pc2 (prCons pc1077 prNil))) (by decide +kernel)
private theorem pc1243 : Nat.Prime 10990261 :=
  lower_lucas _ 24 2 [2, 3, 5, 61057]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc804 prNil)))) (by decide +kernel)
private theorem pc1244 : Nat.Prime 11460613 :=
  lower_lucas _ 24 2 [2, 3, 955051]
    (prCons pc0 (prCons pc1 (prCons pc1064 prNil))) (by decide +kernel)
private theorem pc1245 : Nat.Prime 11762939 :=
  lower_lucas _ 24 2 [2, 11, 19, 107, 263]
    (prCons pc0 (prCons pc4 (prCons pc7 (prCons pc27 (prCons pc55 prNil))))) (by decide +kernel)
private theorem pc1246 : Nat.Prime 11796413 :=
  lower_lucas _ 24 2 [2, 2949103]
    (prCons pc0 (prCons pc1137 prNil)) (by decide +kernel)
private theorem pc1247 : Nat.Prime 11900891 :=
  lower_lucas _ 24 2 [2, 5, 23, 59, 877]
    (prCons pc0 (prCons pc2 (prCons pc8 (prCons pc16 (prCons pc145 prNil))))) (by decide +kernel)
private theorem pc1248 : Nat.Prime 11983333 :=
  lower_lucas _ 24 2 [2, 3, 263, 3797]
    (prCons pc0 (prCons pc1 (prCons pc55 (prCons pc375 prNil)))) (by decide +kernel)
private theorem pc1249 : Nat.Prime 12167357 :=
  lower_lucas _ 24 2 [2, 29, 104891]
    (prCons pc0 (prCons pc9 (prCons pc872 prNil))) (by decide +kernel)
private theorem pc1250 : Nat.Prime 12251887 :=
  lower_lucas _ 24 3 [2, 3, 191, 10691]
    (prCons pc0 (prCons pc1 (prCons pc42 (prCons pc555 prNil)))) (by decide +kernel)
private theorem pc1251 : Nat.Prime 12294991 :=
  lower_lucas _ 24 3 [2, 3, 5, 43, 353]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc13 (prCons pc70 prNil))))) (by decide +kernel)
private theorem pc1252 : Nat.Prime 12338747 :=
  lower_lucas _ 24 2 [2, 7, 29, 30391]
    (prCons pc0 (prCons pc3 (prCons pc9 (prCons pc712 prNil)))) (by decide +kernel)
private theorem pc1253 : Nat.Prime 12351049 :=
  lower_lucas _ 24 11 [2, 3, 67, 7681]
    (prCons pc0 (prCons pc1 (prCons pc18 (prCons pc505 prNil)))) (by decide +kernel)
private theorem pc1254 : Nat.Prime 12631141 :=
  lower_lucas _ 24 2 [2, 3, 5, 23, 113]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc8 (prCons pc29 prNil))))) (by decide +kernel)
private theorem pc1255 : Nat.Prime 12686783 :=
  lower_lucas _ 24 5 [2, 37, 173, 991]
    (prCons pc0 (prCons pc11 (prCons pc39 (prCons pc161 prNil)))) (by decide +kernel)
private theorem pc1256 : Nat.Prime 12872863 :=
  lower_lucas _ 24 5 [2, 3, 715159]
    (prCons pc0 (prCons pc1 (prCons pc1048 prNil))) (by decide +kernel)
private theorem pc1257 : Nat.Prime 13204721 :=
  lower_lucas _ 24 3 [2, 5, 165059]
    (prCons pc0 (prCons pc2 (prCons pc916 prNil))) (by decide +kernel)
private theorem pc1258 : Nat.Prime 13444919 :=
  lower_lucas _ 24 11 [2, 101, 659]
    (prCons pc0 (prCons pc25 (prCons pc117 prNil))) (by decide +kernel)
private theorem pc1259 : Nat.Prime 13890707 :=
  lower_lucas _ 24 2 [2, 1597, 4349]
    (prCons pc0 (prCons pc234 (prCons pc401 prNil))) (by decide +kernel)
private theorem pc1260 : Nat.Prime 14188579 :=
  lower_lucas _ 24 2 [2, 3, 97, 24379]
    (prCons pc0 (prCons pc1 (prCons pc24 (prCons pc683 prNil)))) (by decide +kernel)
private theorem pc1261 : Nat.Prime 14383619 :=
  lower_lucas _ 24 2 [2, 457, 15737]
    (prCons pc0 (prCons pc87 (prCons pc614 prNil))) (by decide +kernel)
private theorem pc1262 : Nat.Prime 14512109 :=
  lower_lucas _ 24 2 [2, 13, 73, 3823]
    (prCons pc0 (prCons pc5 (prCons pc20 (prCons pc378 prNil)))) (by decide +kernel)
private theorem pc1263 : Nat.Prime 14732717 :=
  lower_lucas _ 24 2 [2, 3683179]
    (prCons pc0 (prCons pc1161 prNil)) (by decide +kernel)
private theorem pc1264 : Nat.Prime 15047009 :=
  lower_lucas _ 24 3 [2, 470219]
    (prCons pc0 (prCons pc1022 prNil)) (by decide +kernel)
private theorem pc1265 : Nat.Prime 15908423 :=
  lower_lucas _ 24 5 [2, 337, 23603]
    (prCons pc0 (prCons pc67 (prCons pc675 prNil))) (by decide +kernel)
private theorem pc1266 : Nat.Prime 15918401 :=
  lower_lucas _ 24 3 [2, 5, 9949]
    (prCons pc0 (prCons pc2 (prCons pc547 prNil))) (by decide +kernel)
private theorem pc1267 : Nat.Prime 16022213 :=
  lower_lucas _ 24 2 [2, 4005553]
    (prCons pc0 (prCons pc1169 prNil)) (by decide +kernel)
private theorem pc1268 : Nat.Prime 16142549 :=
  lower_lucas _ 24 2 [2, 4035637]
    (prCons pc0 (prCons pc1170 prNil)) (by decide +kernel)
private theorem pc1269 : Nat.Prime 16144241 :=
  lower_lucas _ 24 15 [2, 5, 7, 127, 227]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc30 (prCons pc48 prNil))))) (by decide +kernel)
private theorem pc1270 : Nat.Prime 16295803 :=
  lower_lucas _ 24 2 [2, 3, 179, 15173]
    (prCons pc0 (prCons pc1 (prCons pc40 (prCons pc610 prNil)))) (by decide +kernel)
private theorem pc1271 : Nat.Prime 16546841 :=
  lower_lucas _ 24 3 [2, 5, 499, 829]
    (prCons pc0 (prCons pc2 (prCons pc94 (prCons pc141 prNil)))) (by decide +kernel)
private theorem pc1272 : Nat.Prime 16791569 :=
  lower_lucas _ 25 3 [2, 1049473]
    (prCons pc0 (prCons pc1074 prNil)) (by decide +kernel)
private theorem pc1273 : Nat.Prime 17053459 :=
  lower_lucas _ 25 2 [2, 3, 41, 181, 383]
    (prCons pc0 (prCons pc1 (prCons pc12 (prCons pc41 (prCons pc75 prNil))))) (by decide +kernel)
private theorem pc1274 : Nat.Prime 17095153 :=
  lower_lucas _ 25 10 [2, 3, 29, 12281]
    (prCons pc0 (prCons pc1 (prCons pc9 (prCons pc571 prNil)))) (by decide +kernel)
private theorem pc1275 : Nat.Prime 17522321 :=
  lower_lucas _ 25 26 [2, 5, 23, 89, 107]
    (prCons pc0 (prCons pc2 (prCons pc8 (prCons pc23 (prCons pc27 prNil))))) (by decide +kernel)
private theorem pc1276 : Nat.Prime 17957179 :=
  lower_lucas _ 25 3 [2, 3, 71, 14051]
    (prCons pc0 (prCons pc1 (prCons pc19 (prCons pc601 prNil)))) (by decide +kernel)
private theorem pc1277 : Nat.Prime 18794227 :=
  lower_lucas _ 25 2 [2, 3, 11, 163, 1747]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc37 (prCons pc247 prNil))))) (by decide +kernel)
private theorem pc1278 : Nat.Prime 19315441 :=
  lower_lucas _ 25 17 [2, 3, 5, 139, 193]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc33 (prCons pc43 prNil))))) (by decide +kernel)
private theorem pc1279 : Nat.Prime 20535283 :=
  lower_lucas _ 25 2 [2, 3, 126761]
    (prCons pc0 (prCons pc1 (prCons pc888 prNil))) (by decide +kernel)
private theorem pc1280 : Nat.Prime 20682769 :=
  lower_lucas _ 25 11 [2, 3, 430891]
    (prCons pc0 (prCons pc1 (prCons pc1013 prNil))) (by decide +kernel)
private theorem pc1281 : Nat.Prime 20847061 :=
  lower_lucas _ 25 2 [2, 3, 5, 13, 59, 151]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc5 (prCons pc16 (prCons pc35 prNil)))))) (by decide +kernel)
private theorem pc1282 : Nat.Prime 20868091 :=
  lower_lucas _ 25 2 [2, 3, 5, 695603]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc1046 prNil)))) (by decide +kernel)
private theorem pc1283 : Nat.Prime 21390793 :=
  lower_lucas _ 25 5 [2, 3, 601, 1483]
    (prCons pc0 (prCons pc1 (prCons pc108 (prCons pc221 prNil)))) (by decide +kernel)
private theorem pc1284 : Nat.Prime 21885187 :=
  lower_lucas _ 25 2 [2, 3, 3647531]
    (prCons pc0 (prCons pc1 (prCons pc1159 prNil))) (by decide +kernel)
private theorem pc1285 : Nat.Prime 22062169 :=
  lower_lucas _ 25 11 [2, 3, 306419]
    (prCons pc0 (prCons pc1 (prCons pc982 prNil))) (by decide +kernel)
private theorem pc1286 : Nat.Prime 22877923 :=
  lower_lucas _ 25 2 [2, 3, 3812987]
    (prCons pc0 (prCons pc1 (prCons pc1166 prNil))) (by decide +kernel)
private theorem pc1287 : Nat.Prime 23188271 :=
  lower_lucas _ 25 7 [2, 5, 7, 37, 1279]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc11 (prCons pc197 prNil))))) (by decide +kernel)
private theorem pc1288 : Nat.Prime 23199167 :=
  lower_lucas _ 25 5 [2, 863, 13441]
    (prCons pc0 (prCons pc144 (prCons pc590 prNil))) (by decide +kernel)
private theorem pc1289 : Nat.Prime 23252441 :=
  lower_lucas _ 25 3 [2, 5, 581311]
    (prCons pc0 (prCons pc2 (prCons pc1034 prNil))) (by decide +kernel)
private theorem pc1290 : Nat.Prime 24103489 :=
  lower_lucas _ 25 13 [2, 3, 125539]
    (prCons pc0 (prCons pc1 (prCons pc887 prNil))) (by decide +kernel)
private theorem pc1291 : Nat.Prime 25193941 :=
  lower_lucas _ 25 2 [2, 3, 5, 599, 701]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc107 (prCons pc123 prNil))))) (by decide +kernel)
private theorem pc1292 : Nat.Prime 25271569 :=
  lower_lucas _ 25 13 [2, 3, 7, 61, 137]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc17 (prCons pc32 prNil))))) (by decide +kernel)
private theorem pc1293 : Nat.Prime 25532083 :=
  lower_lucas _ 25 2 [2, 3, 1418449]
    (prCons pc0 (prCons pc1 (prCons pc1093 prNil))) (by decide +kernel)
private theorem pc1294 : Nat.Prime 26409443 :=
  lower_lucas _ 25 2 [2, 13204721]
    (prCons pc0 (prCons pc1257 prNil)) (by decide +kernel)
private theorem pc1295 : Nat.Prime 27438371 :=
  lower_lucas _ 25 2 [2, 5, 359, 7643]
    (prCons pc0 (prCons pc2 (prCons pc71 (prCons pc503 prNil)))) (by decide +kernel)
private theorem pc1296 : Nat.Prime 28064041 :=
  lower_lucas _ 25 7 [2, 3, 5, 97, 2411]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc24 (prCons pc295 prNil))))) (by decide +kernel)
private theorem pc1297 : Nat.Prime 28148947 :=
  lower_lucas _ 25 3 [2, 3, 7, 73, 9181]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc20 (prCons pc532 prNil))))) (by decide +kernel)
private theorem pc1298 : Nat.Prime 28403327 :=
  lower_lucas _ 25 5 [2, 7, 2028809]
    (prCons pc0 (prCons pc3 (prCons pc1116 prNil))) (by decide +kernel)
private theorem pc1299 : Nat.Prime 29027249 :=
  lower_lucas _ 25 3 [2, 1087, 1669]
    (prCons pc0 (prCons pc174 (prCons pc241 prNil))) (by decide +kernel)
private theorem pc1300 : Nat.Prime 29041277 :=
  lower_lucas _ 25 7 [2, 11, 660029]
    (prCons pc0 (prCons pc4 (prCons pc1042 prNil))) (by decide +kernel)
private theorem pc1301 : Nat.Prime 29117573 :=
  lower_lucas _ 25 2 [2, 11, 179, 3697]
    (prCons pc0 (prCons pc4 (prCons pc40 (prCons pc373 prNil)))) (by decide +kernel)
private theorem pc1302 : Nat.Prime 29199211 :=
  lower_lucas _ 25 10 [2, 3, 5, 31, 31397]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc10 (prCons pc717 prNil))))) (by decide +kernel)
private theorem pc1303 : Nat.Prime 31448581 :=
  lower_lucas _ 25 2 [2, 3, 5, 227, 2309]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc48 (prCons pc289 prNil))))) (by decide +kernel)
private theorem pc1304 : Nat.Prime 31778707 :=
  lower_lucas _ 25 3 [2, 3, 5296451]
    (prCons pc0 (prCons pc1 (prCons pc1184 prNil))) (by decide +kernel)
private theorem pc1305 : Nat.Prime 32211329 :=
  lower_lucas _ 25 3 [2, 17, 113, 131]
    (prCons pc0 (prCons pc6 (prCons pc29 (prCons pc31 prNil)))) (by decide +kernel)
private theorem pc1306 : Nat.Prime 32864911 :=
  lower_lucas _ 25 3 [2, 3, 5, 13, 17, 4957]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc5 (prCons pc6 (prCons pc422 prNil)))))) (by decide +kernel)
private theorem pc1307 : Nat.Prime 33261199 :=
  lower_lucas _ 25 6 [2, 3, 5543533]
    (prCons pc0 (prCons pc1 (prCons pc1191 prNil))) (by decide +kernel)
private theorem pc1308 : Nat.Prime 33735329 :=
  lower_lucas _ 26 3 [2, 11, 239, 401]
    (prCons pc0 (prCons pc4 (prCons pc51 (prCons pc78 prNil)))) (by decide +kernel)
private theorem pc1309 : Nat.Prime 35000683 :=
  lower_lucas _ 26 2 [2, 3, 997, 5851]
    (prCons pc0 (prCons pc1 (prCons pc162 (prCons pc457 prNil)))) (by decide +kernel)
private theorem pc1310 : Nat.Prime 35330753 :=
  lower_lucas _ 26 3 [2, 173, 3191]
    (prCons pc0 (prCons pc39 (prCons pc340 prNil))) (by decide +kernel)
private theorem pc1311 : Nat.Prime 35471617 :=
  lower_lucas _ 26 5 [2, 3, 46187]
    (prCons pc0 (prCons pc1 (prCons pc772 prNil))) (by decide +kernel)
private theorem pc1312 : Nat.Prime 36561017 :=
  lower_lucas _ 26 3 [2, 17, 19, 14149]
    (prCons pc0 (prCons pc6 (prCons pc7 (prCons pc602 prNil)))) (by decide +kernel)
private theorem pc1313 : Nat.Prime 37127147 :=
  lower_lucas _ 26 2 [2, 7, 43, 61673]
    (prCons pc0 (prCons pc3 (prCons pc13 (prCons pc805 prNil)))) (by decide +kernel)
private theorem pc1314 : Nat.Prime 37191169 :=
  lower_lucas _ 26 17 [2, 3, 7, 1153]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc183 prNil)))) (by decide +kernel)
private theorem pc1315 : Nat.Prime 38091673 :=
  lower_lucas _ 26 5 [2, 3, 529051]
    (prCons pc0 (prCons pc1 (prCons pc1031 prNil))) (by decide +kernel)
private theorem pc1316 : Nat.Prime 38307881 :=
  lower_lucas _ 26 6 [2, 5, 13, 23, 3203]
    (prCons pc0 (prCons pc2 (prCons pc5 (prCons pc8 (prCons pc341 prNil))))) (by decide +kernel)
private theorem pc1317 : Nat.Prime 39908291 :=
  lower_lucas _ 26 2 [2, 5, 139, 28711]
    (prCons pc0 (prCons pc2 (prCons pc33 (prCons pc703 prNil)))) (by decide +kernel)
private theorem pc1318 : Nat.Prime 41648923 :=
  lower_lucas _ 26 3 [2, 3, 7, 47221]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc775 prNil)))) (by decide +kernel)
private theorem pc1319 : Nat.Prime 42059021 :=
  lower_lucas _ 26 2 [2, 5, 17, 103, 1201]
    (prCons pc0 (prCons pc2 (prCons pc6 (prCons pc26 (prCons pc187 prNil))))) (by decide +kernel)
private theorem pc1320 : Nat.Prime 42209077 :=
  lower_lucas _ 26 2 [2, 3, 7, 13, 38653]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc5 (prCons pc750 prNil))))) (by decide +kernel)
private theorem pc1321 : Nat.Prime 42362161 :=
  lower_lucas _ 26 19 [2, 3, 5, 176509]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc927 prNil)))) (by decide +kernel)
private theorem pc1322 : Nat.Prime 43093013 :=
  lower_lucas _ 26 2 [2, 37, 291169]
    (prCons pc0 (prCons pc11 (prCons pc977 prNil))) (by decide +kernel)
private theorem pc1323 : Nat.Prime 43536781 :=
  lower_lucas _ 26 10 [2, 3, 5, 7, 109, 317]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc28 (prCons pc65 prNil)))))) (by decide +kernel)
private theorem pc1324 : Nat.Prime 43805053 :=
  lower_lucas _ 26 2 [2, 3, 1216807]
    (prCons pc0 (prCons pc1 (prCons pc1085 prNil))) (by decide +kernel)
private theorem pc1325 : Nat.Prime 43936853 :=
  lower_lucas _ 26 2 [2, 1231, 8923]
    (prCons pc0 (prCons pc192 (prCons pc527 prNil))) (by decide +kernel)
private theorem pc1326 : Nat.Prime 43981073 :=
  lower_lucas _ 26 3 [2, 2748817]
    (prCons pc0 (prCons pc1132 prNil)) (by decide +kernel)
private theorem pc1327 : Nat.Prime 45781649 :=
  lower_lucas _ 26 3 [2, 11, 269, 967]
    (prCons pc0 (prCons pc4 (prCons pc56 (prCons pc157 prNil)))) (by decide +kernel)
private theorem pc1328 : Nat.Prime 45913867 :=
  lower_lucas _ 26 2 [2, 3, 1223, 6257]
    (prCons pc0 (prCons pc1 (prCons pc190 (prCons pc468 prNil)))) (by decide +kernel)
private theorem pc1329 : Nat.Prime 46318169 :=
  lower_lucas _ 26 3 [2, 13, 34259]
    (prCons pc0 (prCons pc5 (prCons pc733 prNil))) (by decide +kernel)
private theorem pc1330 : Nat.Prime 46790017 :=
  lower_lucas _ 26 10 [2, 3, 7, 13, 103]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc5 (prCons pc26 prNil))))) (by decide +kernel)
private theorem pc1331 : Nat.Prime 46790789 :=
  lower_lucas _ 26 2 [2, 11, 1063427]
    (prCons pc0 (prCons pc4 (prCons pc1075 prNil))) (by decide +kernel)
private theorem pc1332 : Nat.Prime 47466719 :=
  lower_lucas _ 26 11 [2, 13, 379, 4817]
    (prCons pc0 (prCons pc5 (prCons pc74 (prCons pc417 prNil)))) (by decide +kernel)
private theorem pc1333 : Nat.Prime 48518203 :=
  lower_lucas _ 26 14 [2, 3, 191, 42337]
    (prCons pc0 (prCons pc1 (prCons pc42 (prCons pc766 prNil)))) (by decide +kernel)
private theorem pc1334 : Nat.Prime 49590941 :=
  lower_lucas _ 26 2 [2, 5, 7, 7229]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc494 prNil)))) (by decide +kernel)
private theorem pc1335 : Nat.Prime 50027309 :=
  lower_lucas _ 26 2 [2, 163, 277]
    (prCons pc0 (prCons pc37 (prCons pc58 prNil))) (by decide +kernel)
private theorem pc1336 : Nat.Prime 51786209 :=
  lower_lucas _ 26 3 [2, 1618319]
    (prCons pc0 (prCons pc1106 prNil)) (by decide +kernel)
private theorem pc1337 : Nat.Prime 53949859 :=
  lower_lucas _ 26 3 [2, 3, 23, 31, 12611]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc10 (prCons pc575 prNil))))) (by decide +kernel)
private theorem pc1338 : Nat.Prime 55140013 :=
  lower_lucas _ 26 2 [2, 3, 353, 4339]
    (prCons pc0 (prCons pc1 (prCons pc70 (prCons pc400 prNil)))) (by decide +kernel)
private theorem pc1339 : Nat.Prime 55638589 :=
  lower_lucas _ 26 2 [2, 3, 29, 61, 2621]
    (prCons pc0 (prCons pc1 (prCons pc9 (prCons pc17 (prCons pc307 prNil))))) (by decide +kernel)
private theorem pc1340 : Nat.Prime 56433617 :=
  lower_lucas _ 26 3 [2, 3527101]
    (prCons pc0 (prCons pc1157 prNil)) (by decide +kernel)
private theorem pc1341 : Nat.Prime 56588743 :=
  lower_lucas _ 26 5 [2, 3, 7, 449117]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc1018 prNil)))) (by decide +kernel)
private theorem pc1342 : Nat.Prime 56771453 :=
  lower_lucas _ 26 2 [2, 23, 59, 10459]
    (prCons pc0 (prCons pc8 (prCons pc16 (prCons pc552 prNil)))) (by decide +kernel)
private theorem pc1343 : Nat.Prime 56966089 :=
  lower_lucas _ 26 7 [2, 3, 37, 64151]
    (prCons pc0 (prCons pc1 (prCons pc11 (prCons pc811 prNil)))) (by decide +kernel)
private theorem pc1344 : Nat.Prime 57060931 :=
  lower_lucas _ 26 2 [2, 3, 5, 23, 41, 2017]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc8 (prCons pc12 (prCons pc270 prNil)))))) (by decide +kernel)
private theorem pc1345 : Nat.Prime 57439663 :=
  lower_lucas _ 26 3 [2, 3, 7, 29, 6737]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc9 (prCons pc481 prNil))))) (by decide +kernel)
private theorem pc1346 : Nat.Prime 59485571 :=
  lower_lucas _ 26 2 [2, 5, 59, 100823]
    (prCons pc0 (prCons pc2 (prCons pc16 (prCons pc864 prNil)))) (by decide +kernel)
private theorem pc1347 : Nat.Prime 60645709 :=
  lower_lucas _ 26 2 [2, 3, 601, 2803]
    (prCons pc0 (prCons pc1 (prCons pc108 (prCons pc321 prNil)))) (by decide +kernel)
private theorem pc1348 : Nat.Prime 61538579 :=
  lower_lucas _ 26 2 [2, 4507, 6827]
    (prCons pc0 (prCons pc407 (prCons pc484 prNil))) (by decide +kernel)
private theorem pc1349 : Nat.Prime 62501497 :=
  lower_lucas _ 26 5 [2, 3, 29, 89, 1009]
    (prCons pc0 (prCons pc1 (prCons pc9 (prCons pc23 (prCons pc163 prNil))))) (by decide +kernel)
private theorem pc1350 : Nat.Prime 62918353 :=
  lower_lucas _ 26 5 [2, 3, 7, 37, 241]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc11 (prCons pc52 prNil))))) (by decide +kernel)
private theorem pc1351 : Nat.Prime 67240711 :=
  lower_lucas _ 27 6 [2, 3, 5, 373, 2003]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc73 (prCons pc269 prNil))))) (by decide +kernel)
private theorem pc1352 : Nat.Prime 71344211 :=
  lower_lucas _ 27 6 [2, 5, 7, 863, 1181]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc144 (prCons pc185 prNil))))) (by decide +kernel)
private theorem pc1353 : Nat.Prime 73820381 :=
  lower_lucas _ 27 2 [2, 5, 3691019]
    (prCons pc0 (prCons pc2 (prCons pc1162 prNil))) (by decide +kernel)
private theorem pc1354 : Nat.Prime 74783699 :=
  lower_lucas _ 27 2 [2, 11, 3399259]
    (prCons pc0 (prCons pc4 (prCons pc1154 prNil))) (by decide +kernel)
private theorem pc1355 : Nat.Prime 76120699 :=
  lower_lucas _ 27 2 [2, 3, 12686783]
    (prCons pc0 (prCons pc1 (prCons pc1255 prNil))) (by decide +kernel)
private theorem pc1356 : Nat.Prime 76320703 :=
  lower_lucas _ 27 5 [2, 3, 277, 15307]
    (prCons pc0 (prCons pc1 (prCons pc58 (prCons pc612 prNil)))) (by decide +kernel)
private theorem pc1357 : Nat.Prime 77242549 :=
  lower_lucas _ 27 2 [2, 3, 6436879]
    (prCons pc0 (prCons pc1 (prCons pc1202 prNil))) (by decide +kernel)
private theorem pc1358 : Nat.Prime 77923187 :=
  lower_lucas _ 27 6 [2, 11, 557, 6359]
    (prCons pc0 (prCons pc4 (prCons pc101 (prCons pc472 prNil)))) (by decide +kernel)
private theorem pc1359 : Nat.Prime 80257813 :=
  lower_lucas _ 27 2 [2, 3, 6688151]
    (prCons pc0 (prCons pc1 (prCons pc1205 prNil))) (by decide +kernel)
private theorem pc1360 : Nat.Prime 85551119 :=
  lower_lucas _ 27 11 [2, 397, 107747]
    (prCons pc0 (prCons pc77 (prCons pc875 prNil))) (by decide +kernel)
private theorem pc1361 : Nat.Prime 86891183 :=
  lower_lucas _ 27 5 [2, 7, 17, 365089]
    (prCons pc0 (prCons pc3 (prCons pc6 (prCons pc996 prNil)))) (by decide +kernel)
private theorem pc1362 : Nat.Prime 96413957 :=
  lower_lucas _ 27 2 [2, 24103489]
    (prCons pc0 (prCons pc1290 prNil)) (by decide +kernel)
private theorem pc1363 : Nat.Prime 98442083 :=
  lower_lucas _ 27 2 [2, 197, 249853]
    (prCons pc0 (prCons pc44 (prCons pc962 prNil))) (by decide +kernel)
private theorem pc1364 : Nat.Prime 103911341 :=
  lower_lucas _ 27 2 [2, 5, 13, 71, 433]
    (prCons pc0 (prCons pc2 (prCons pc5 (prCons pc19 (prCons pc83 prNil))))) (by decide +kernel)
private theorem pc1365 : Nat.Prime 104734117 :=
  lower_lucas _ 27 2 [2, 3, 2909281]
    (prCons pc0 (prCons pc1 (prCons pc1136 prNil))) (by decide +kernel)
private theorem pc1366 : Nat.Prime 108892541 :=
  lower_lucas _ 27 2 [2, 5, 5444627]
    (prCons pc0 (prCons pc2 (prCons pc1187 prNil))) (by decide +kernel)
private theorem pc1367 : Nat.Prime 109672543 :=
  lower_lucas _ 27 6 [2, 3, 7, 17, 5689]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc6 (prCons pc450 prNil))))) (by decide +kernel)
private theorem pc1368 : Nat.Prime 112279091 :=
  lower_lucas _ 27 2 [2, 5, 7, 11, 37, 563]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc4 (prCons pc11 (prCons pc102 prNil)))))) (by decide +kernel)
private theorem pc1369 : Nat.Prime 112547389 :=
  lower_lucas _ 27 6 [2, 3, 233, 40253]
    (prCons pc0 (prCons pc1 (prCons pc50 (prCons pc757 prNil)))) (by decide +kernel)
private theorem pc1370 : Nat.Prime 113457941 :=
  lower_lucas _ 27 2 [2, 5, 223, 25439]
    (prCons pc0 (prCons pc2 (prCons pc47 (prCons pc688 prNil)))) (by decide +kernel)
private theorem pc1371 : Nat.Prime 114790157 :=
  lower_lucas _ 27 2 [2, 13, 53, 41651]
    (prCons pc0 (prCons pc5 (prCons pc15 (prCons pc764 prNil)))) (by decide +kernel)
private theorem pc1372 : Nat.Prime 116804167 :=
  lower_lucas _ 27 3 [2, 3, 23, 846407]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc1056 prNil)))) (by decide +kernel)
private theorem pc1373 : Nat.Prime 118399829 :=
  lower_lucas _ 27 2 [2, 79, 374683]
    (prCons pc0 (prCons pc21 (prCons pc1000 prNil))) (by decide +kernel)
private theorem pc1374 : Nat.Prime 118971143 :=
  lower_lucas _ 27 5 [2, 59485571]
    (prCons pc0 (prCons pc1346 prNil)) (by decide +kernel)
private theorem pc1375 : Nat.Prime 123077159 :=
  lower_lucas _ 27 7 [2, 61538579]
    (prCons pc0 (prCons pc1348 prNil)) (by decide +kernel)
private theorem pc1376 : Nat.Prime 125251787 :=
  lower_lucas _ 27 2 [2, 11, 5693263]
    (prCons pc0 (prCons pc4 (prCons pc1194 prNil))) (by decide +kernel)
private theorem pc1377 : Nat.Prime 125723683 :=
  lower_lucas _ 27 3 [2, 3, 7, 997807]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc1069 prNil)))) (by decide +kernel)
private theorem pc1378 : Nat.Prime 126732961 :=
  lower_lucas _ 27 7 [2, 3, 5, 17, 31, 167]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc6 (prCons pc10 (prCons pc38 prNil)))))) (by decide +kernel)
private theorem pc1379 : Nat.Prime 127455421 :=
  lower_lucas _ 27 2 [2, 3, 5, 19, 23, 4861]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc7 (prCons pc8 (prCons pc418 prNil)))))) (by decide +kernel)
private theorem pc1380 : Nat.Prime 128619563 :=
  lower_lucas _ 27 2 [2, 227, 283303]
    (prCons pc0 (prCons pc48 (prCons pc972 prNil))) (by decide +kernel)
private theorem pc1381 : Nat.Prime 130229293 :=
  lower_lucas _ 27 5 [2, 3, 47, 233, 991]
    (prCons pc0 (prCons pc1 (prCons pc14 (prCons pc50 (prCons pc161 prNil))))) (by decide +kernel)
private theorem pc1382 : Nat.Prime 139270291 :=
  lower_lucas _ 28 14 [2, 3, 5, 17, 23, 31, 383]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc6 (prCons pc8 (prCons pc10 (prCons pc75 prNil))))))) (by decide +kernel)
private theorem pc1383 : Nat.Prime 146283773 :=
  lower_lucas _ 28 2 [2, 23, 29, 54829]
    (prCons pc0 (prCons pc8 (prCons pc9 (prCons pc796 prNil)))) (by decide +kernel)
private theorem pc1384 : Nat.Prime 147640763 :=
  lower_lucas _ 28 2 [2, 73820381]
    (prCons pc0 (prCons pc1353 prNil)) (by decide +kernel)
private theorem pc1385 : Nat.Prime 149567399 :=
  lower_lucas _ 28 7 [2, 74783699]
    (prCons pc0 (prCons pc1354 prNil)) (by decide +kernel)
private theorem pc1386 : Nat.Prime 150698621 :=
  lower_lucas _ 28 2 [2, 5, 7534931]
    (prCons pc0 (prCons pc2 (prCons pc1213 prNil))) (by decide +kernel)
private theorem pc1387 : Nat.Prime 151163647 :=
  lower_lucas _ 28 3 [2, 3, 25193941]
    (prCons pc0 (prCons pc1 (prCons pc1291 prNil))) (by decide +kernel)
private theorem pc1388 : Nat.Prime 152366693 :=
  lower_lucas _ 28 2 [2, 38091673]
    (prCons pc0 (prCons pc1315 prNil)) (by decide +kernel)
private theorem pc1389 : Nat.Prime 154474357 :=
  lower_lucas _ 28 2 [2, 3, 12872863]
    (prCons pc0 (prCons pc1 (prCons pc1256 prNil))) (by decide +kernel)
private theorem pc1390 : Nat.Prime 155061343 :=
  lower_lucas _ 28 3 [2, 3, 8614519]
    (prCons pc0 (prCons pc1 (prCons pc1225 prNil))) (by decide +kernel)
private theorem pc1391 : Nat.Prime 155567311 :=
  lower_lucas _ 28 3 [2, 3, 5, 29, 178813]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc9 (prCons pc928 prNil))))) (by decide +kernel)
private theorem pc1392 : Nat.Prime 159699167 :=
  lower_lucas _ 28 10 [2, 11, 23, 31, 10181]
    (prCons pc0 (prCons pc4 (prCons pc8 (prCons pc10 (prCons pc549 prNil))))) (by decide +kernel)
private theorem pc1393 : Nat.Prime 161187293 :=
  lower_lucas _ 28 2 [2, 7, 59, 97571]
    (prCons pc0 (prCons pc3 (prCons pc16 (prCons pc859 prNil)))) (by decide +kernel)
private theorem pc1394 : Nat.Prime 164548771 :=
  lower_lucas _ 28 7 [2, 3, 5, 619, 8861]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc112 (prCons pc526 prNil))))) (by decide +kernel)
private theorem pc1395 : Nat.Prime 171325787 :=
  lower_lucas _ 28 2 [2, 53, 1616281]
    (prCons pc0 (prCons pc15 (prCons pc1105 prNil))) (by decide +kernel)
private theorem pc1396 : Nat.Prime 173801297 :=
  lower_lucas _ 28 3 [2, 41, 307, 863]
    (prCons pc0 (prCons pc12 (prCons pc62 (prCons pc144 prNil)))) (by decide +kernel)
private theorem pc1397 : Nat.Prime 173948851 :=
  lower_lucas _ 28 3 [2, 3, 5, 269, 479]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc56 (prCons pc91 prNil))))) (by decide +kernel)
private theorem pc1398 : Nat.Prime 177566617 :=
  lower_lucas _ 28 11 [2, 3, 67, 36809]
    (prCons pc0 (prCons pc1 (prCons pc18 (prCons pc743 prNil)))) (by decide +kernel)
private theorem pc1399 : Nat.Prime 183271111 :=
  lower_lucas _ 28 3 [2, 3, 5, 11, 59, 9413]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc16 (prCons pc537 prNil)))))) (by decide +kernel)
private theorem pc1400 : Nat.Prime 186575063 :=
  lower_lucas _ 28 5 [2, 211, 442121]
    (prCons pc0 (prCons pc46 (prCons pc1017 prNil))) (by decide +kernel)
private theorem pc1401 : Nat.Prime 187351651 :=
  lower_lucas _ 28 2 [2, 3, 5, 107, 1297]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc27 (prCons pc201 prNil))))) (by decide +kernel)
private theorem pc1402 : Nat.Prime 190672243 :=
  lower_lucas _ 28 2 [2, 3, 31778707]
    (prCons pc0 (prCons pc1 (prCons pc1304 prNil))) (by decide +kernel)
private theorem pc1403 : Nat.Prime 191563807 :=
  lower_lucas _ 28 3 [2, 3, 7, 4561043]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc1177 prNil)))) (by decide +kernel)
private theorem pc1404 : Nat.Prime 196302703 :=
  lower_lucas _ 28 3 [2, 3, 2063, 15859]
    (prCons pc0 (prCons pc1 (prCons pc274 (prCons pc618 prNil)))) (by decide +kernel)
private theorem pc1405 : Nat.Prime 207593747 :=
  lower_lucas _ 28 2 [2, 89, 1033, 1129]
    (prCons pc0 (prCons pc23 (prCons pc168 (prCons pc181 prNil)))) (by decide +kernel)
private theorem pc1406 : Nat.Prime 214252979 :=
  lower_lucas _ 28 2 [2, 47, 103, 22129]
    (prCons pc0 (prCons pc14 (prCons pc26 (prCons pc668 prNil)))) (by decide +kernel)
private theorem pc1407 : Nat.Prime 214371613 :=
  lower_lucas _ 28 14 [2, 3, 7, 13, 65437]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc5 (prCons pc813 prNil))))) (by decide +kernel)
private theorem pc1408 : Nat.Prime 216273151 :=
  lower_lucas _ 28 3 [2, 3, 5, 17, 1663]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc6 (prCons pc240 prNil))))) (by decide +kernel)
private theorem pc1409 : Nat.Prime 216324349 :=
  lower_lucas _ 28 2 [2, 3, 19, 37, 25643]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc11 (prCons pc689 prNil))))) (by decide +kernel)
private theorem pc1410 : Nat.Prime 217217261 :=
  lower_lucas _ 28 2 [2, 5, 13, 835451]
    (prCons pc0 (prCons pc2 (prCons pc5 (prCons pc1055 prNil)))) (by decide +kernel)
private theorem pc1411 : Nat.Prime 224558183 :=
  lower_lucas _ 28 5 [2, 112279091]
    (prCons pc0 (prCons pc1368 prNil)) (by decide +kernel)
private theorem pc1412 : Nat.Prime 228496267 :=
  lower_lucas _ 28 3 [2, 3, 389, 32633]
    (prCons pc0 (prCons pc1 (prCons pc76 (prCons pc723 prNil)))) (by decide +kernel)
private theorem pc1413 : Nat.Prime 237369287 :=
  lower_lucas _ 28 5 [2, 7, 11, 1541359]
    (prCons pc0 (prCons pc3 (prCons pc4 (prCons pc1100 prNil)))) (by decide +kernel)
private theorem pc1414 : Nat.Prime 245643869 :=
  lower_lucas _ 28 2 [2, 467, 131501]
    (prCons pc0 (prCons pc90 (prCons pc894 prNil))) (by decide +kernel)
private theorem pc1415 : Nat.Prime 251677117 :=
  lower_lucas _ 28 2 [2, 3, 19, 367949]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc997 prNil)))) (by decide +kernel)
private theorem pc1416 : Nat.Prime 253904029 :=
  lower_lucas _ 28 6 [2, 3, 7, 3022667]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc1140 prNil)))) (by decide +kernel)
private theorem pc1417 : Nat.Prime 257239127 :=
  lower_lucas _ 28 5 [2, 128619563]
    (prCons pc0 (prCons pc1380 prNil)) (by decide +kernel)
private theorem pc1418 : Nat.Prime 280681619 :=
  lower_lucas _ 29 2 [2, 7, 61, 328667]
    (prCons pc0 (prCons pc3 (prCons pc17 (prCons pc990 prNil)))) (by decide +kernel)
private theorem pc1419 : Nat.Prime 281041837 :=
  lower_lucas _ 29 5 [2, 3, 257, 91129]
    (prCons pc0 (prCons pc1 (prCons pc54 (prCons pc852 prNil)))) (by decide +kernel)
private theorem pc1420 : Nat.Prime 281489471 :=
  lower_lucas _ 29 7 [2, 5, 28148947]
    (prCons pc0 (prCons pc2 (prCons pc1297 prNil))) (by decide +kernel)
private theorem pc1421 : Nat.Prime 283244579 :=
  lower_lucas _ 29 2 [2, 3571, 39659]
    (prCons pc0 (prCons pc364 (prCons pc755 prNil))) (by decide +kernel)
private theorem pc1422 : Nat.Prime 290714777 :=
  lower_lucas _ 29 3 [2, 11, 31, 61, 1747]
    (prCons pc0 (prCons pc4 (prCons pc10 (prCons pc17 (prCons pc247 prNil))))) (by decide +kernel)
private theorem pc1423 : Nat.Prime 291034987 :=
  lower_lucas _ 29 2 [2, 3, 11, 1327, 3323]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc205 (prCons pc347 prNil))))) (by decide +kernel)
private theorem pc1424 : Nat.Prime 297777589 :=
  lower_lucas _ 29 6 [2, 3, 41, 605239]
    (prCons pc0 (prCons pc1 (prCons pc12 (prCons pc1037 prNil)))) (by decide +kernel)
private theorem pc1425 : Nat.Prime 299134799 :=
  lower_lucas _ 29 13 [2, 149567399]
    (prCons pc0 (prCons pc1385 prNil)) (by decide +kernel)
private theorem pc1426 : Nat.Prime 299305627 :=
  lower_lucas _ 29 2 [2, 3, 683, 73037]
    (prCons pc0 (prCons pc1 (prCons pc121 (prCons pc828 prNil)))) (by decide +kernel)
private theorem pc1427 : Nat.Prime 310851733 :=
  lower_lucas _ 29 5 [2, 3, 17, 1523783]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc1098 prNil)))) (by decide +kernel)
private theorem pc1428 : Nat.Prime 315291143 :=
  lower_lucas _ 29 5 [2, 31, 241, 21101]
    (prCons pc0 (prCons pc10 (prCons pc52 (prCons pc655 prNil)))) (by decide +kernel)
private theorem pc1429 : Nat.Prime 320463233 :=
  lower_lucas _ 29 3 [2, 23, 199, 547]
    (prCons pc0 (prCons pc8 (prCons pc45 (prCons pc100 prNil)))) (by decide +kernel)
private theorem pc1430 : Nat.Prime 321003983 :=
  lower_lucas _ 29 5 [2, 13, 1657, 7451]
    (prCons pc0 (prCons pc5 (prCons pc239 (prCons pc497 prNil)))) (by decide +kernel)
private theorem pc1431 : Nat.Prime 339127777 :=
  lower_lucas _ 29 11 [2, 3, 13, 109, 277]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc28 (prCons pc58 prNil))))) (by decide +kernel)
private theorem pc1432 : Nat.Prime 347726527 :=
  lower_lucas _ 29 5 [2, 3, 7, 8279203]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc1223 prNil)))) (by decide +kernel)
private theorem pc1433 : Nat.Prime 353712097 :=
  lower_lucas _ 29 10 [2, 3, 136463]
    (prCons pc0 (prCons pc1 (prCons pc897 prNil))) (by decide +kernel)
private theorem pc1434 : Nat.Prime 362455603 :=
  lower_lucas _ 29 2 [2, 3, 163, 370609]
    (prCons pc0 (prCons pc1 (prCons pc37 (prCons pc998 prNil)))) (by decide +kernel)
private theorem pc1435 : Nat.Prime 363793733 :=
  lower_lucas _ 29 2 [2, 1249, 72817]
    (prCons pc0 (prCons pc194 (prCons pc826 prNil))) (by decide +kernel)
private theorem pc1436 : Nat.Prime 371779123 :=
  lower_lucas _ 29 3 [2, 3, 11, 13, 433309]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc5 (prCons pc1014 prNil))))) (by decide +kernel)
private theorem pc1437 : Nat.Prime 375115669 :=
  lower_lucas _ 29 2 [2, 3, 2131, 14669]
    (prCons pc0 (prCons pc1 (prCons pc278 (prCons pc607 prNil)))) (by decide +kernel)
private theorem pc1438 : Nat.Prime 385781219 :=
  lower_lucas _ 29 2 [2, 41, 373, 12613]
    (prCons pc0 (prCons pc12 (prCons pc73 (prCons pc576 prNil)))) (by decide +kernel)
private theorem pc1439 : Nat.Prime 387009341 :=
  lower_lucas _ 29 2 [2, 5, 733, 26399]
    (prCons pc0 (prCons pc2 (prCons pc126 (prCons pc695 prNil)))) (by decide +kernel)
private theorem pc1440 : Nat.Prime 388259951 :=
  lower_lucas _ 29 7 [2, 5, 13, 47, 71, 179]
    (prCons pc0 (prCons pc2 (prCons pc5 (prCons pc14 (prCons pc19 (prCons pc40 prNil)))))) (by decide +kernel)
private theorem pc1441 : Nat.Prime 395355817 :=
  lower_lucas _ 29 7 [2, 3, 79, 7723]
    (prCons pc0 (prCons pc1 (prCons pc21 (prCons pc506 prNil)))) (by decide +kernel)
private theorem pc1442 : Nat.Prime 401409031 :=
  lower_lucas _ 29 7 [2, 3, 5, 11, 110581]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc879 prNil))))) (by decide +kernel)
private theorem pc1443 : Nat.Prime 422838967 :=
  lower_lucas _ 29 3 [2, 3, 11, 29, 220919]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc9 (prCons pc950 prNil))))) (by decide +kernel)
private theorem pc1444 : Nat.Prime 430217867 :=
  lower_lucas _ 29 2 [2, 13, 16546841]
    (prCons pc0 (prCons pc5 (prCons pc1271 prNil))) (by decide +kernel)
private theorem pc1445 : Nat.Prime 439812629 :=
  lower_lucas _ 29 2 [2, 1019, 107903]
    (prCons pc0 (prCons pc165 (prCons pc876 prNil))) (by decide +kernel)
private theorem pc1446 : Nat.Prime 447981043 :=
  lower_lucas _ 29 2 [2, 3, 17, 113, 38867]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc29 (prCons pc753 prNil))))) (by decide +kernel)
private theorem pc1447 : Nat.Prime 453540377 :=
  lower_lucas _ 29 3 [2, 37, 1532231]
    (prCons pc0 (prCons pc11 (prCons pc1099 prNil))) (by decide +kernel)
private theorem pc1448 : Nat.Prime 467551883 :=
  lower_lucas _ 29 2 [2, 7, 3067, 10889]
    (prCons pc0 (prCons pc3 (prCons pc334 (prCons pc557 prNil)))) (by decide +kernel)
private theorem pc1449 : Nat.Prime 469524859 :=
  lower_lucas _ 29 2 [2, 3, 11, 83, 85711]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc22 (prCons pc848 prNil))))) (by decide +kernel)
private theorem pc1450 : Nat.Prime 475214599 :=
  lower_lucas _ 29 3 [2, 3, 4019, 6569]
    (prCons pc0 (prCons pc1 (prCons pc389 (prCons pc479 prNil)))) (by decide +kernel)
private theorem pc1451 : Nat.Prime 486389219 :=
  lower_lucas _ 29 2 [2, 7, 29, 73, 16411]
    (prCons pc0 (prCons pc3 (prCons pc9 (prCons pc20 (prCons pc621 prNil))))) (by decide +kernel)
private theorem pc1452 : Nat.Prime 514996421 :=
  lower_lucas _ 29 2 [2, 5, 367, 70163]
    (prCons pc0 (prCons pc2 (prCons pc72 (prCons pc822 prNil)))) (by decide +kernel)
private theorem pc1453 : Nat.Prime 545804639 :=
  lower_lucas _ 30 7 [2, 109, 461, 5431]
    (prCons pc0 (prCons pc28 (prCons pc88 (prCons pc439 prNil)))) (by decide +kernel)
private theorem pc1454 : Nat.Prime 617408903 :=
  lower_lucas _ 30 5 [2, 11, 28064041]
    (prCons pc0 (prCons pc4 (prCons pc1296 prNil))) (by decide +kernel)
private theorem pc1455 : Nat.Prime 638286529 :=
  lower_lucas _ 30 14 [2, 3, 11, 31, 9749]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc10 (prCons pc543 prNil))))) (by decide +kernel)
private theorem pc1456 : Nat.Prime 665567389 :=
  lower_lucas _ 30 2 [2, 3, 673, 9157]
    (prCons pc0 (prCons pc1 (prCons pc119 (prCons pc531 prNil)))) (by decide +kernel)
private theorem pc1457 : Nat.Prime 701290517 :=
  lower_lucas _ 30 2 [2, 23, 229, 33287]
    (prCons pc0 (prCons pc8 (prCons pc49 (prCons pc725 prNil)))) (by decide +kernel)
private theorem pc1458 : Nat.Prime 704324303 :=
  lower_lucas _ 30 5 [2, 11, 1531, 1901]
    (prCons pc0 (prCons pc4 (prCons pc226 (prCons pc260 prNil)))) (by decide +kernel)
private theorem pc1459 : Nat.Prime 715296161 :=
  lower_lucas _ 30 3 [2, 5, 163, 27427]
    (prCons pc0 (prCons pc2 (prCons pc37 (prCons pc697 prNil)))) (by decide +kernel)
private theorem pc1460 : Nat.Prime 723028043 :=
  lower_lucas _ 30 2 [2, 11, 32864911]
    (prCons pc0 (prCons pc4 (prCons pc1306 prNil))) (by decide +kernel)
private theorem pc1461 : Nat.Prime 739951633 :=
  lower_lucas _ 30 5 [2, 3, 7, 179, 1367]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc40 (prCons pc207 prNil))))) (by decide +kernel)
private theorem pc1462 : Nat.Prime 748640273 :=
  lower_lucas _ 30 3 [2, 46790017]
    (prCons pc0 (prCons pc1330 prNil)) (by decide +kernel)
private theorem pc1463 : Nat.Prime 759436207 :=
  lower_lucas _ 30 3 [2, 3, 17, 373, 19961]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc73 (prCons pc647 prNil))))) (by decide +kernel)
private theorem pc1464 : Nat.Prime 816181789 :=
  lower_lucas _ 30 2 [2, 3, 5717, 11897]
    (prCons pc0 (prCons pc1 (prCons pc451 (prCons pc568 prNil)))) (by decide +kernel)
private theorem pc1465 : Nat.Prime 886838423 :=
  lower_lucas _ 30 5 [2, 17, 37, 71, 9929]
    (prCons pc0 (prCons pc6 (prCons pc11 (prCons pc19 (prCons pc546 prNil))))) (by decide +kernel)
private theorem pc1466 : Nat.Prime 906331289 :=
  lower_lucas _ 30 3 [2, 8941, 12671]
    (prCons pc0 (prCons pc528 (prCons pc578 prNil))) (by decide +kernel)
private theorem pc1467 : Nat.Prime 927617539 :=
  lower_lucas _ 30 7 [2, 3, 41, 1087, 3469]
    (prCons pc0 (prCons pc1 (prCons pc12 (prCons pc174 (prCons pc356 prNil))))) (by decide +kernel)
private theorem pc1468 : Nat.Prime 966548239 :=
  lower_lucas _ 30 3 [2, 3, 43, 167, 22433]
    (prCons pc0 (prCons pc1 (prCons pc13 (prCons pc38 (prCons pc669 prNil))))) (by decide +kernel)
private theorem pc1469 : Nat.Prime 1052946467 :=
  lower_lucas _ 30 2 [2, 11, 13, 83, 44357]
    (prCons pc0 (prCons pc4 (prCons pc5 (prCons pc22 (prCons pc769 prNil))))) (by decide +kernel)
private theorem pc1470 : Nat.Prime 1096725431 :=
  lower_lucas _ 31 7 [2, 5, 109672543]
    (prCons pc0 (prCons pc2 (prCons pc1367 prNil))) (by decide +kernel)
private theorem pc1471 : Nat.Prime 1105568041 :=
  lower_lucas _ 31 13 [2, 3, 5, 9213067]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc1229 prNil)))) (by decide +kernel)
private theorem pc1472 : Nat.Prime 1117787303 :=
  lower_lucas _ 31 5 [2, 61, 9162191]
    (prCons pc0 (prCons pc17 (prCons pc1228 prNil))) (by decide +kernel)
private theorem pc1473 : Nat.Prime 1121149517 :=
  lower_lucas _ 31 2 [2, 5657, 49547]
    (prCons pc0 (prCons pc448 (prCons pc784 prNil))) (by decide +kernel)
private theorem pc1474 : Nat.Prime 1170747937 :=
  lower_lucas _ 31 10 [2, 3, 4065097]
    (prCons pc0 (prCons pc1 (prCons pc1171 prNil))) (by decide +kernel)
private theorem pc1475 : Nat.Prime 1191110357 :=
  lower_lucas _ 31 2 [2, 297777589]
    (prCons pc0 (prCons pc1424 prNil)) (by decide +kernel)
private theorem pc1476 : Nat.Prime 1197715667 :=
  lower_lucas _ 31 2 [2, 7, 85551119]
    (prCons pc0 (prCons pc3 (prCons pc1360 prNil))) (by decide +kernel)
private theorem pc1477 : Nat.Prime 1199819779 :=
  lower_lucas _ 31 2 [2, 3, 17, 11762939]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc1245 prNil)))) (by decide +kernel)
private theorem pc1478 : Nat.Prime 1227021839 :=
  lower_lucas _ 31 7 [2, 7, 79, 158489]
    (prCons pc0 (prCons pc3 (prCons pc21 (prCons pc912 prNil)))) (by decide +kernel)
private theorem pc1479 : Nat.Prime 1242311017 :=
  lower_lucas _ 31 7 [2, 3, 103, 502553]
    (prCons pc0 (prCons pc1 (prCons pc26 (prCons pc1024 prNil)))) (by decide +kernel)
private theorem pc1480 : Nat.Prime 1248234233 :=
  lower_lucas _ 31 3 [2, 7, 127, 25073]
    (prCons pc0 (prCons pc3 (prCons pc30 (prCons pc686 prNil)))) (by decide +kernel)
private theorem pc1481 : Nat.Prime 1279589977 :=
  lower_lucas _ 31 10 [2, 3, 7, 31, 81899]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc10 (prCons pc840 prNil))))) (by decide +kernel)
private theorem pc1482 : Nat.Prime 1319286863 :=
  lower_lucas _ 31 5 [2, 229, 313, 9203]
    (prCons pc0 (prCons pc49 (prCons pc64 (prCons pc533 prNil)))) (by decide +kernel)
private theorem pc1483 : Nat.Prime 1350568669 :=
  lower_lucas _ 31 2 [2, 3, 112547389]
    (prCons pc0 (prCons pc1 (prCons pc1369 prNil))) (by decide +kernel)
private theorem pc1484 : Nat.Prime 1377416011 :=
  lower_lucas _ 31 3 [2, 3, 5, 45913867]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc1328 prNil)))) (by decide +kernel)
private theorem pc1485 : Nat.Prime 1383783607 :=
  lower_lucas _ 31 3 [2, 3, 409, 187963]
    (prCons pc0 (prCons pc1 (prCons pc79 (prCons pc935 prNil)))) (by decide +kernel)
private theorem pc1486 : Nat.Prime 1420797949 :=
  lower_lucas _ 31 2 [2, 3, 118399829]
    (prCons pc0 (prCons pc1 (prCons pc1373 prNil))) (by decide +kernel)
private theorem pc1487 : Nat.Prime 1485613243 :=
  lower_lucas _ 31 2 [2, 3, 101, 817169]
    (prCons pc0 (prCons pc1 (prCons pc25 (prCons pc1053 prNil)))) (by decide +kernel)
private theorem pc1488 : Nat.Prime 1524553903 :=
  lower_lucas _ 31 3 [2, 3, 677, 125107]
    (prCons pc0 (prCons pc1 (prCons pc120 (prCons pc886 prNil)))) (by decide +kernel)
private theorem pc1489 : Nat.Prime 1531924981 :=
  lower_lucas _ 31 10 [2, 3, 5, 25532083]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc1293 prNil)))) (by decide +kernel)
private theorem pc1490 : Nat.Prime 1535438719 :=
  lower_lucas _ 31 6 [2, 3, 11, 7754741]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc1216 prNil)))) (by decide +kernel)
private theorem pc1491 : Nat.Prime 1553050241 :=
  lower_lucas _ 31 6 [2, 5, 7, 61, 5683]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc17 (prCons pc449 prNil))))) (by decide +kernel)
private theorem pc1492 : Nat.Prime 1598636087 :=
  lower_lucas _ 31 5 [2, 31, 113, 228181]
    (prCons pc0 (prCons pc10 (prCons pc29 (prCons pc952 prNil)))) (by decide +kernel)
private theorem pc1493 : Nat.Prime 1671846509 :=
  lower_lucas _ 31 2 [2, 1283, 325769]
    (prCons pc0 (prCons pc198 (prCons pc989 prNil))) (by decide +kernel)
private theorem pc1494 : Nat.Prime 1715892323 :=
  lower_lucas _ 31 2 [2, 23, 3373, 11059]
    (prCons pc0 (prCons pc8 (prCons pc350 (prCons pc561 prNil)))) (by decide +kernel)
private theorem pc1495 : Nat.Prime 1718772721 :=
  lower_lucas _ 31 17 [2, 3, 5, 7, 1023079]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc1073 prNil))))) (by decide +kernel)
private theorem pc1496 : Nat.Prime 1737738089 :=
  lower_lucas _ 31 3 [2, 217217261]
    (prCons pc0 (prCons pc1410 prNil)) (by decide +kernel)
private theorem pc1497 : Nat.Prime 1756544443 :=
  lower_lucas _ 31 5 [2, 3, 29, 47, 214789]
    (prCons pc0 (prCons pc1 (prCons pc9 (prCons pc14 (prCons pc947 prNil))))) (by decide +kernel)
private theorem pc1498 : Nat.Prime 1776537299 :=
  lower_lucas _ 31 2 [2, 17, 41, 439, 2903]
    (prCons pc0 (prCons pc6 (prCons pc12 (prCons pc84 (prCons pc327 prNil))))) (by decide +kernel)
private theorem pc1499 : Nat.Prime 1807900511 :=
  lower_lucas _ 31 14 [2, 5, 13, 23, 604649]
    (prCons pc0 (prCons pc2 (prCons pc5 (prCons pc8 (prCons pc1036 prNil))))) (by decide +kernel)
private theorem pc1500 : Nat.Prime 1900303891 :=
  lower_lucas _ 31 2 [2, 3, 5, 101, 627163]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc25 (prCons pc1038 prNil))))) (by decide +kernel)
private theorem pc1501 : Nat.Prime 1940218081 :=
  lower_lucas _ 31 11 [2, 3, 5, 31, 101, 1291]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc10 (prCons pc25 (prCons pc200 prNil)))))) (by decide +kernel)
private theorem pc1502 : Nat.Prime 1942599553 :=
  lower_lucas _ 31 7 [2, 3, 107, 47279]
    (prCons pc0 (prCons pc1 (prCons pc27 (prCons pc776 prNil)))) (by decide +kernel)
private theorem pc1503 : Nat.Prime 2030474143 :=
  lower_lucas _ 31 21 [2, 3, 263, 47657]
    (prCons pc0 (prCons pc1 (prCons pc55 (prCons pc778 prNil)))) (by decide +kernel)
private theorem pc1504 : Nat.Prime 2043727391 :=
  lower_lucas _ 31 17 [2, 5, 31, 6592669]
    (prCons pc0 (prCons pc2 (prCons pc10 (prCons pc1204 prNil)))) (by decide +kernel)
private theorem pc1505 : Nat.Prime 2083606051 :=
  lower_lucas _ 31 3 [2, 3, 5, 13890707]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc1259 prNil)))) (by decide +kernel)
private theorem pc1506 : Nat.Prime 2135577901 :=
  lower_lucas _ 31 10 [2, 3, 5, 151, 47143]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc35 (prCons pc773 prNil))))) (by decide +kernel)
private theorem pc1507 : Nat.Prime 2220493241 :=
  lower_lucas _ 32 3 [2, 5, 7, 7930333]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc1219 prNil)))) (by decide +kernel)
private theorem pc1508 : Nat.Prime 2235233477 :=
  lower_lucas _ 32 2 [2, 7, 6427, 12421]
    (prCons pc0 (prCons pc3 (prCons pc476 (prCons pc573 prNil)))) (by decide +kernel)
private theorem pc1509 : Nat.Prime 2260369429 :=
  lower_lucas _ 32 6 [2, 3, 19, 9913901]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc1234 prNil)))) (by decide +kernel)
private theorem pc1510 : Nat.Prime 2322056047 :=
  lower_lucas _ 32 3 [2, 3, 387009341]
    (prCons pc0 (prCons pc1 (prCons pc1439 prNil))) (by decide +kernel)
private theorem pc1511 : Nat.Prime 2354294057 :=
  lower_lucas _ 32 3 [2, 709, 415073]
    (prCons pc0 (prCons pc124 (prCons pc1009 prNil))) (by decide +kernel)
private theorem pc1512 : Nat.Prime 2384917243 :=
  lower_lucas _ 32 2 [2, 3, 23, 101, 139, 1231]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc25 (prCons pc33 (prCons pc192 prNil)))))) (by decide +kernel)
private theorem pc1513 : Nat.Prime 2398561019 :=
  lower_lucas _ 32 6 [2, 7, 171325787]
    (prCons pc0 (prCons pc3 (prCons pc1395 prNil))) (by decide +kernel)
private theorem pc1514 : Nat.Prime 2660781833 :=
  lower_lucas _ 32 3 [2, 31, 10728959]
    (prCons pc0 (prCons pc10 (prCons pc1240 prNil))) (by decide +kernel)
private theorem pc1515 : Nat.Prime 2712575179 :=
  lower_lucas _ 32 2 [2, 3, 150698621]
    (prCons pc0 (prCons pc1 (prCons pc1386 prNil))) (by decide +kernel)
private theorem pc1516 : Nat.Prime 2762097769 :=
  lower_lucas _ 32 11 [2, 3, 31, 1237499]
    (prCons pc0 (prCons pc1 (prCons pc10 (prCons pc1086 prNil)))) (by decide +kernel)
private theorem pc1517 : Nat.Prime 2846234189 :=
  lower_lucas _ 32 2 [2, 7, 347, 41849]
    (prCons pc0 (prCons pc3 (prCons pc68 (prCons pc765 prNil)))) (by decide +kernel)
private theorem pc1518 : Nat.Prime 2862693571 :=
  lower_lucas _ 32 3 [2, 3, 5, 11, 59, 147031]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc16 (prCons pc903 prNil)))))) (by decide +kernel)
private theorem pc1519 : Nat.Prime 2897238611 :=
  lower_lucas _ 32 2 [2, 5, 7, 31, 163, 8191]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc10 (prCons pc37 (prCons pc512 prNil)))))) (by decide +kernel)
private theorem pc1520 : Nat.Prime 2972264621 :=
  lower_lucas _ 32 2 [2, 5, 13, 19, 31667]
    (prCons pc0 (prCons pc2 (prCons pc5 (prCons pc7 (prCons pc720 prNil))))) (by decide +kernel)
private theorem pc1521 : Nat.Prime 3081363317 :=
  lower_lucas _ 32 2 [2, 43, 107, 167429]
    (prCons pc0 (prCons pc13 (prCons pc27 (prCons pc919 prNil)))) (by decide +kernel)
private theorem pc1522 : Nat.Prime 3106079609 :=
  lower_lucas _ 32 3 [2, 388259951]
    (prCons pc0 (prCons pc1440 prNil)) (by decide +kernel)
private theorem pc1523 : Nat.Prime 3241567759 :=
  lower_lucas _ 32 6 [2, 3, 11, 13, 3778051]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc5 (prCons pc1163 prNil))))) (by decide +kernel)
private theorem pc1524 : Nat.Prime 3280603639 :=
  lower_lucas _ 32 6 [2, 3, 13, 42059021]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc1319 prNil)))) (by decide +kernel)
private theorem pc1525 : Nat.Prime 3343693019 :=
  lower_lucas _ 32 2 [2, 1671846509]
    (prCons pc0 (prCons pc1493 prNil)) (by decide +kernel)
private theorem pc1526 : Nat.Prime 3377493709 :=
  lower_lucas _ 32 2 [2, 3, 151, 701, 2659]
    (prCons pc0 (prCons pc1 (prCons pc35 (prCons pc123 (prCons pc309 prNil))))) (by decide +kernel)
private theorem pc1527 : Nat.Prime 3399475561 :=
  lower_lucas _ 32 14 [2, 3, 5, 13, 167627]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc5 (prCons pc920 prNil))))) (by decide +kernel)
private theorem pc1528 : Nat.Prime 3547742851 :=
  lower_lucas _ 32 7 [2, 3, 5, 7883873]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc1217 prNil)))) (by decide +kernel)
private theorem pc1529 : Nat.Prime 3553074599 :=
  lower_lucas _ 32 7 [2, 1776537299]
    (prCons pc0 (prCons pc1498 prNil)) (by decide +kernel)
private theorem pc1530 : Nat.Prime 3854295853 :=
  lower_lucas _ 32 2 [2, 3, 11, 29199211]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc1302 prNil)))) (by decide +kernel)
private theorem pc1531 : Nat.Prime 3865787171 :=
  lower_lucas _ 32 6 [2, 5, 7, 1171, 47161]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc184 (prCons pc774 prNil))))) (by decide +kernel)
private theorem pc1532 : Nat.Prime 3933280753 :=
  lower_lucas _ 32 5 [2, 3, 17, 283541]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc973 prNil)))) (by decide +kernel)
private theorem pc1533 : Nat.Prime 4250684491 :=
  lower_lucas _ 32 2 [2, 3, 5, 13, 10899191]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc5 (prCons pc1242 prNil))))) (by decide +kernel)
private theorem pc1534 : Nat.Prime 4562386597 :=
  lower_lucas _ 33 2 [2, 3, 126732961]
    (prCons pc0 (prCons pc1 (prCons pc1378 prNil))) (by decide +kernel)
private theorem pc1535 : Nat.Prime 4753447297 :=
  lower_lucas _ 33 10 [2, 3, 13, 467, 2039]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc90 (prCons pc273 prNil))))) (by decide +kernel)
private theorem pc1536 : Nat.Prime 4979658347 :=
  lower_lucas _ 33 2 [2, 13, 14732717]
    (prCons pc0 (prCons pc5 (prCons pc1263 prNil))) (by decide +kernel)
private theorem pc1537 : Nat.Prime 5100536101 :=
  lower_lucas _ 33 6 [2, 3, 5, 11, 1545617]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc1101 prNil))))) (by decide +kernel)
private theorem pc1538 : Nat.Prime 5123546287 :=
  lower_lucas _ 33 3 [2, 3, 23, 37127147]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc1313 prNil)))) (by decide +kernel)
private theorem pc1539 : Nat.Prime 5476933067 :=
  lower_lucas _ 33 2 [2, 11, 37, 59, 114041]
    (prCons pc0 (prCons pc4 (prCons pc11 (prCons pc16 (prCons pc882 prNil))))) (by decide +kernel)
private theorem pc1540 : Nat.Prime 5679910081 :=
  lower_lucas _ 33 7 [2, 3, 5, 13, 61, 829]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc5 (prCons pc17 (prCons pc141 prNil)))))) (by decide +kernel)
private theorem pc1541 : Nat.Prime 6017564741 :=
  lower_lucas _ 33 2 [2, 5, 11, 83, 29959]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc22 (prCons pc709 prNil))))) (by decide +kernel)
private theorem pc1542 : Nat.Prime 6089091377 :=
  lower_lucas _ 33 3 [2, 103, 1321, 2797]
    (prCons pc0 (prCons pc26 (prCons pc204 (prCons pc319 prNil)))) (by decide +kernel)
private theorem pc1543 : Nat.Prime 6234992537 :=
  lower_lucas _ 33 3 [2, 23, 83, 408263]
    (prCons pc0 (prCons pc8 (prCons pc22 (prCons pc1004 prNil)))) (by decide +kernel)
private theorem pc1544 : Nat.Prime 6235081297 :=
  lower_lucas _ 33 5 [2, 3, 17, 59, 129509]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc16 (prCons pc892 prNil))))) (by decide +kernel)
private theorem pc1545 : Nat.Prime 6250636913 :=
  lower_lucas _ 33 3 [2, 13, 883, 34033]
    (prCons pc0 (prCons pc5 (prCons pc147 (prCons pc730 prNil)))) (by decide +kernel)
private theorem pc1546 : Nat.Prime 6412637873 :=
  lower_lucas _ 33 3 [2, 15227, 26321]
    (prCons pc0 (prCons pc611 (prCons pc694 prNil))) (by decide +kernel)
private theorem pc1547 : Nat.Prime 6655673891 :=
  lower_lucas _ 33 2 [2, 5, 665567389]
    (prCons pc0 (prCons pc2 (prCons pc1456 prNil))) (by decide +kernel)
private theorem pc1548 : Nat.Prime 6747952997 :=
  lower_lucas _ 33 2 [2, 37, 47, 970091]
    (prCons pc0 (prCons pc11 (prCons pc14 (prCons pc1065 prNil)))) (by decide +kernel)
private theorem pc1549 : Nat.Prime 6940189691 :=
  lower_lucas _ 33 2 [2, 5, 7, 313, 316759]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc64 (prCons pc985 prNil))))) (by decide +kernel)
private theorem pc1550 : Nat.Prime 6977154649 :=
  lower_lucas _ 33 7 [2, 3, 290714777]
    (prCons pc0 (prCons pc1 (prCons pc1422 prNil))) (by decide +kernel)
private theorem pc1551 : Nat.Prime 7106149199 :=
  lower_lucas _ 33 7 [2, 3553074599]
    (prCons pc0 (prCons pc1529 prNil)) (by decide +kernel)
private theorem pc1552 : Nat.Prime 7289497937 :=
  lower_lucas _ 33 3 [2, 7, 9297829]
    (prCons pc0 (prCons pc3 (prCons pc1232 prNil))) (by decide +kernel)
private theorem pc1553 : Nat.Prime 8036358943 :=
  lower_lucas _ 33 3 [2, 3, 53, 25271569]
    (prCons pc0 (prCons pc1 (prCons pc15 (prCons pc1292 prNil)))) (by decide +kernel)
private theorem pc1554 : Nat.Prime 8201015231 :=
  lower_lucas _ 33 13 [2, 5, 1069, 767167]
    (prCons pc0 (prCons pc2 (prCons pc173 (prCons pc1049 prNil)))) (by decide +kernel)
private theorem pc1555 : Nat.Prime 8205269629 :=
  lower_lucas _ 33 2 [2, 3, 29, 37, 659, 967]
    (prCons pc0 (prCons pc1 (prCons pc9 (prCons pc11 (prCons pc117 (prCons pc157 prNil)))))) (by decide +kernel)
private theorem pc1556 : Nat.Prime 8238315551 :=
  lower_lucas _ 33 11 [2, 5, 6317, 26083]
    (prCons pc0 (prCons pc2 (prCons pc471 (prCons pc693 prNil)))) (by decide +kernel)
private theorem pc1557 : Nat.Prime 8575530017 :=
  lower_lucas _ 33 3 [2, 1367, 196039]
    (prCons pc0 (prCons pc207 (prCons pc939 prNil))) (by decide +kernel)
private theorem pc1558 : Nat.Prime 8606481929 :=
  lower_lucas _ 34 3 [2, 11, 1237, 79063]
    (prCons pc0 (prCons pc4 (prCons pc193 (prCons pc836 prNil)))) (by decide +kernel)
private theorem pc1559 : Nat.Prime 9151169201 :=
  lower_lucas _ 34 3 [2, 5, 22877923]
    (prCons pc0 (prCons pc2 (prCons pc1286 prNil))) (by decide +kernel)
private theorem pc1560 : Nat.Prime 9217710553 :=
  lower_lucas _ 34 5 [2, 3, 23, 29, 211, 2729]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc9 (prCons pc46 (prCons pc315 prNil)))))) (by decide +kernel)
private theorem pc1561 : Nat.Prime 9870706969 :=
  lower_lucas _ 34 11 [2, 3, 37, 2621, 4241]
    (prCons pc0 (prCons pc1 (prCons pc11 (prCons pc307 (prCons pc399 prNil))))) (by decide +kernel)
private theorem pc1562 : Nat.Prime 10086688483 :=
  lower_lucas _ 34 2 [2, 3, 13, 131, 487, 2027]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc31 (prCons pc92 (prCons pc271 prNil)))))) (by decide +kernel)
private theorem pc1563 : Nat.Prime 10134207497 :=
  lower_lucas _ 34 3 [2, 7, 587, 308293]
    (prCons pc0 (prCons pc3 (prCons pc105 (prCons pc983 prNil)))) (by decide +kernel)
private theorem pc1564 : Nat.Prime 10584542117 :=
  lower_lucas _ 34 2 [2, 19, 139270291]
    (prCons pc0 (prCons pc7 (prCons pc1382 prNil))) (by decide +kernel)
private theorem pc1565 : Nat.Prime 10861402483 :=
  lower_lucas _ 34 7 [2, 3, 7, 31, 926899]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc10 (prCons pc1062 prNil))))) (by decide +kernel)
private theorem pc1566 : Nat.Prime 11688629039 :=
  lower_lucas _ 34 19 [2, 17, 19, 71, 73, 3491]
    (prCons pc0 (prCons pc6 (prCons pc7 (prCons pc19 (prCons pc20 (prCons pc357 prNil)))))) (by decide +kernel)
private theorem pc1567 : Nat.Prime 12045468791 :=
  lower_lucas _ 34 11 [2, 5, 47, 71, 83, 4349]
    (prCons pc0 (prCons pc2 (prCons pc14 (prCons pc19 (prCons pc22 (prCons pc401 prNil)))))) (by decide +kernel)
private theorem pc1568 : Nat.Prime 12483561953 :=
  lower_lucas _ 34 3 [2, 941, 414571]
    (prCons pc0 (prCons pc154 (prCons pc1007 prNil))) (by decide +kernel)
private theorem pc1569 : Nat.Prime 12692280721 :=
  lower_lucas _ 34 19 [2, 3, 5, 7, 7554929]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc1215 prNil))))) (by decide +kernel)
private theorem pc1570 : Nat.Prime 13331759321 :=
  lower_lucas _ 34 6 [2, 5, 11, 73, 415061]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc20 (prCons pc1008 prNil))))) (by decide +kernel)
private theorem pc1571 : Nat.Prime 13812108119 :=
  lower_lucas _ 34 17 [2, 3947, 1749697]
    (prCons pc0 (prCons pc386 (prCons pc1107 prNil))) (by decide +kernel)
private theorem pc1572 : Nat.Prime 13849655177 :=
  lower_lucas _ 34 3 [2, 7, 35330753]
    (prCons pc0 (prCons pc3 (prCons pc1310 prNil))) (by decide +kernel)
private theorem pc1573 : Nat.Prime 15614723167 :=
  lower_lucas _ 34 3 [2, 3, 7, 371779123]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc1436 prNil)))) (by decide +kernel)
private theorem pc1574 : Nat.Prime 15654553379 :=
  lower_lucas _ 34 6 [2, 19, 101, 4078831]
    (prCons pc0 (prCons pc7 (prCons pc25 (prCons pc1172 prNil)))) (by decide +kernel)
private theorem pc1575 : Nat.Prime 16150199011 :=
  lower_lucas _ 34 2 [2, 3, 5, 11, 619, 79063]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc112 (prCons pc836 prNil)))))) (by decide +kernel)
private theorem pc1576 : Nat.Prime 16272085421 :=
  lower_lucas _ 34 3 [2, 5, 3329, 244399]
    (prCons pc0 (prCons pc2 (prCons pc348 (prCons pc960 prNil)))) (by decide +kernel)
private theorem pc1577 : Nat.Prime 16581352727 :=
  lower_lucas _ 34 5 [2, 31, 89, 3004957]
    (prCons pc0 (prCons pc10 (prCons pc23 (prCons pc1138 prNil)))) (by decide +kernel)
private theorem pc1578 : Nat.Prime 17168196293 :=
  lower_lucas _ 34 2 [2, 13, 109, 3028969]
    (prCons pc0 (prCons pc5 (prCons pc28 (prCons pc1141 prNil)))) (by decide +kernel)
private theorem pc1579 : Nat.Prime 17613143413 :=
  lower_lucas _ 35 5 [2, 3, 19, 23, 3358723]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc8 (prCons pc1153 prNil))))) (by decide +kernel)
private theorem pc1580 : Nat.Prime 17926354679 :=
  lower_lucas _ 35 7 [2, 79, 113457941]
    (prCons pc0 (prCons pc21 (prCons pc1370 prNil))) (by decide +kernel)
private theorem pc1581 : Nat.Prime 18094092257 :=
  lower_lucas _ 35 5 [2, 17, 33261199]
    (prCons pc0 (prCons pc6 (prCons pc1307 prNil))) (by decide +kernel)
private theorem pc1582 : Nat.Prime 18345089597 :=
  lower_lucas _ 35 2 [2, 79, 457, 127033]
    (prCons pc0 (prCons pc21 (prCons pc87 (prCons pc889 prNil)))) (by decide +kernel)
private theorem pc1583 : Nat.Prime 18861178177 :=
  lower_lucas _ 35 5 [2, 3, 41, 269, 2969]
    (prCons pc0 (prCons pc1 (prCons pc12 (prCons pc56 (prCons pc330 prNil))))) (by decide +kernel)
private theorem pc1584 : Nat.Prime 19255477303 :=
  lower_lucas _ 35 3 [2, 3, 113, 811, 1297]
    (prCons pc0 (prCons pc1 (prCons pc29 (prCons pc137 (prCons pc201 prNil))))) (by decide +kernel)
private theorem pc1585 : Nat.Prime 19763679997 :=
  lower_lucas _ 35 2 [2, 3, 19, 541, 937]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc99 (prCons pc153 prNil))))) (by decide +kernel)
private theorem pc1586 : Nat.Prime 19816959493 :=
  lower_lucas _ 35 2 [2, 3, 11, 19, 47, 56039]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc7 (prCons pc14 (prCons pc799 prNil)))))) (by decide +kernel)
private theorem pc1587 : Nat.Prime 21183757619 :=
  lower_lucas _ 35 2 [2, 43, 173, 761, 1871]
    (prCons pc0 (prCons pc13 (prCons pc39 (prCons pc131 (prCons pc255 prNil))))) (by decide +kernel)
private theorem pc1588 : Nat.Prime 21304321879 :=
  lower_lucas _ 35 3 [2, 3, 7, 43, 11796413]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc13 (prCons pc1246 prNil))))) (by decide +kernel)
private theorem pc1589 : Nat.Prime 21788647319 :=
  lower_lucas _ 35 17 [2, 89, 613, 199687]
    (prCons pc0 (prCons pc23 (prCons pc110 (prCons pc940 prNil)))) (by decide +kernel)
private theorem pc1590 : Nat.Prime 23231764819 :=
  lower_lucas _ 35 3 [2, 3, 430217867]
    (prCons pc0 (prCons pc1 (prCons pc1444 prNil))) (by decide +kernel)
private theorem pc1591 : Nat.Prime 23891537081 :=
  lower_lucas _ 35 3 [2, 5, 19, 79, 433, 919]
    (prCons pc0 (prCons pc2 (prCons pc7 (prCons pc21 (prCons pc83 (prCons pc151 prNil)))))) (by decide +kernel)
private theorem pc1592 : Nat.Prime 25015272001 :=
  lower_lucas _ 35 7 [2, 3, 5, 643, 1621]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc114 (prCons pc238 prNil))))) (by decide +kernel)
private theorem pc1593 : Nat.Prime 27246956101 :=
  lower_lucas _ 35 2 [2, 3, 5, 7, 13, 307, 3251]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc5 (prCons pc62 (prCons pc343 prNil))))))) (by decide +kernel)
private theorem pc1594 : Nat.Prime 27783258143 :=
  lower_lucas _ 35 5 [2, 4049, 3430879]
    (prCons pc0 (prCons pc391 (prCons pc1156 prNil))) (by decide +kernel)
private theorem pc1595 : Nat.Prime 31043489297 :=
  lower_lucas _ 35 3 [2, 1940218081]
    (prCons pc0 (prCons pc1501 prNil)) (by decide +kernel)
private theorem pc1596 : Nat.Prime 31468652749 :=
  lower_lucas _ 35 2 [2, 3, 13, 67240711]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc1351 prNil)))) (by decide +kernel)
private theorem pc1597 : Nat.Prime 31513150633 :=
  lower_lucas _ 35 5 [2, 3, 23, 71, 823, 977]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc19 (prCons pc139 (prCons pc159 prNil)))))) (by decide +kernel)
private theorem pc1598 : Nat.Prime 34933756723 :=
  lower_lucas _ 36 2 [2, 3, 17, 1091, 313921]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc175 (prCons pc984 prNil))))) (by decide +kernel)
private theorem pc1599 : Nat.Prime 36537206471 :=
  lower_lucas _ 36 19 [2, 5, 3329, 1097543]
    (prCons pc0 (prCons pc2 (prCons pc348 (prCons pc1078 prNil)))) (by decide +kernel)
private theorem pc1600 : Nat.Prime 37410487783 :=
  lower_lucas _ 36 6 [2, 3, 6235081297]
    (prCons pc0 (prCons pc1 (prCons pc1544 prNil))) (by decide +kernel)
private theorem pc1601 : Nat.Prime 37930218427 :=
  lower_lucas _ 36 2 [2, 3, 647, 3256931]
    (prCons pc0 (prCons pc1 (prCons pc115 (prCons pc1151 prNil)))) (by decide +kernel)
private theorem pc1602 : Nat.Prime 38625893833 :=
  lower_lucas _ 36 5 [2, 3, 521, 3089083]
    (prCons pc0 (prCons pc1 (prCons pc97 (prCons pc1146 prNil)))) (by decide +kernel)
private theorem pc1603 : Nat.Prime 43757510759 :=
  lower_lucas _ 36 7 [2, 13, 19, 6813689]
    (prCons pc0 (prCons pc5 (prCons pc7 (prCons pc1207 prNil)))) (by decide +kernel)
private theorem pc1604 : Nat.Prime 44187533227 :=
  lower_lucas _ 36 13 [2, 3, 53, 46318169]
    (prCons pc0 (prCons pc1 (prCons pc15 (prCons pc1329 prNil)))) (by decide +kernel)
private theorem pc1605 : Nat.Prime 45316564451 :=
  lower_lucas _ 36 2 [2, 5, 906331289]
    (prCons pc0 (prCons pc2 (prCons pc1466 prNil))) (by decide +kernel)
private theorem pc1606 : Nat.Prime 46822367399 :=
  lower_lucas _ 36 11 [2, 20717, 1130047]
    (prCons pc0 (prCons pc650 (prCons pc1080 prNil))) (by decide +kernel)
private theorem pc1607 : Nat.Prime 47534472971 :=
  lower_lucas _ 36 2 [2, 5, 4753447297]
    (prCons pc0 (prCons pc2 (prCons pc1535 prNil))) (by decide +kernel)
private theorem pc1608 : Nat.Prime 47889274843 :=
  lower_lucas _ 36 3 [2, 3, 886838423]
    (prCons pc0 (prCons pc1 (prCons pc1465 prNil))) (by decide +kernel)
private theorem pc1609 : Nat.Prime 48715857019 :=
  lower_lucas _ 36 2 [2, 3, 101, 883, 30347]
    (prCons pc0 (prCons pc1 (prCons pc25 (prCons pc147 (prCons pc711 prNil))))) (by decide +kernel)
private theorem pc1610 : Nat.Prime 51528484279 :=
  lower_lucas _ 36 3 [2, 3, 2862693571]
    (prCons pc0 (prCons pc1 (prCons pc1518 prNil))) (by decide +kernel)
private theorem pc1611 : Nat.Prime 53692452181 :=
  lower_lucas _ 36 2 [2, 3, 5, 17, 1091, 1787]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc6 (prCons pc175 (prCons pc250 prNil)))))) (by decide +kernel)
private theorem pc1612 : Nat.Prime 60187857391 :=
  lower_lucas _ 36 3 [2, 3, 5, 103, 593, 10949]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc26 (prCons pc106 (prCons pc559 prNil)))))) (by decide +kernel)
private theorem pc1613 : Nat.Prime 69212231587 :=
  lower_lucas _ 37 2 [2, 3, 53, 2351, 30859]
    (prCons pc0 (prCons pc1 (prCons pc15 (prCons pc292 (prCons pc713 prNil))))) (by decide +kernel)
private theorem pc1614 : Nat.Prime 71447910799 :=
  lower_lucas _ 37 3 [2, 3, 11, 29, 739, 50513]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc9 (prCons pc127 (prCons pc786 prNil)))))) (by decide +kernel)
private theorem pc1615 : Nat.Prime 71862940021 :=
  lower_lucas _ 37 2 [2, 3, 5, 1197715667]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc1476 prNil)))) (by decide +kernel)
private theorem pc1616 : Nat.Prime 72233296951 :=
  lower_lucas _ 37 3 [2, 3, 5, 233, 2066761]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc50 (prCons pc1118 prNil))))) (by decide +kernel)
private theorem pc1617 : Nat.Prime 72280106443 :=
  lower_lucas _ 37 2 [2, 3, 401, 10013869]
    (prCons pc0 (prCons pc1 (prCons pc78 (prCons pc1238 prNil)))) (by decide +kernel)
private theorem pc1618 : Nat.Prime 74216218667 :=
  lower_lucas _ 37 2 [2, 29, 1279589977]
    (prCons pc0 (prCons pc9 (prCons pc1481 prNil))) (by decide +kernel)
private theorem pc1619 : Nat.Prime 75078490699 :=
  lower_lucas _ 37 2 [2, 3, 419, 9954719]
    (prCons pc0 (prCons pc1 (prCons pc80 (prCons pc1236 prNil)))) (by decide +kernel)
private theorem pc1620 : Nat.Prime 80010289837 :=
  lower_lucas _ 37 6 [2, 3, 27438371]
    (prCons pc0 (prCons pc1 (prCons pc1295 prNil))) (by decide +kernel)
private theorem pc1621 : Nat.Prime 80500237943 :=
  lower_lucas _ 37 5 [2, 53, 759436207]
    (prCons pc0 (prCons pc15 (prCons pc1463 prNil))) (by decide +kernel)
private theorem pc1622 : Nat.Prime 87515021519 :=
  lower_lucas _ 37 7 [2, 43757510759]
    (prCons pc0 (prCons pc1603 prNil)) (by decide +kernel)
private theorem pc1623 : Nat.Prime 92440899511 :=
  lower_lucas _ 37 7 [2, 3, 5, 3081363317]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc1521 prNil)))) (by decide +kernel)
private theorem pc1624 : Nat.Prime 109131001663 :=
  lower_lucas _ 37 3 [2, 3, 17, 283, 3780607]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc60 (prCons pc1164 prNil))))) (by decide +kernel)
private theorem pc1625 : Nat.Prime 110515255183 :=
  lower_lucas _ 37 3 [2, 3, 19, 53, 6097057]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc15 (prCons pc1198 prNil))))) (by decide +kernel)
private theorem pc1626 : Nat.Prime 110803616843 :=
  lower_lucas _ 37 2 [2, 67, 14389, 57467]
    (prCons pc0 (prCons pc18 (prCons pc605 (prCons pc802 prNil)))) (by decide +kernel)
private theorem pc1627 : Nat.Prime 130585003361 :=
  lower_lucas _ 37 3 [2, 5, 7, 61, 1911373]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc17 (prCons pc1111 prNil))))) (by decide +kernel)
private theorem pc1628 : Nat.Prime 131355797411 :=
  lower_lucas _ 37 2 [2, 5, 157, 487, 171799]
    (prCons pc0 (prCons pc2 (prCons pc36 (prCons pc92 (prCons pc922 prNil))))) (by decide +kernel)
private theorem pc1629 : Nat.Prime 134387888771 :=
  lower_lucas _ 37 2 [2, 5, 29, 83, 5583211]
    (prCons pc0 (prCons pc2 (prCons pc9 (prCons pc22 (prCons pc1192 prNil))))) (by decide +kernel)
private theorem pc1630 : Nat.Prime 138370795153 :=
  lower_lucas _ 38 10 [2, 3, 677, 4258087]
    (prCons pc0 (prCons pc1 (prCons pc120 (prCons pc1174 prNil)))) (by decide +kernel)
private theorem pc1631 : Nat.Prime 146760716777 :=
  lower_lucas _ 38 3 [2, 18345089597]
    (prCons pc0 (prCons pc1582 prNil)) (by decide +kernel)
private theorem pc1632 : Nat.Prime 157295254847 :=
  lower_lucas _ 38 5 [2, 89, 241, 3666727]
    (prCons pc0 (prCons pc23 (prCons pc52 (prCons pc1160 prNil)))) (by decide +kernel)
private theorem pc1633 : Nat.Prime 168732992221 :=
  lower_lucas _ 38 2 [2, 3, 5, 13, 216324349]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc5 (prCons pc1409 prNil))))) (by decide +kernel)
private theorem pc1634 : Nat.Prime 170240815781 :=
  lower_lucas _ 38 2 [2, 5, 7, 5189, 234343]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc431 (prCons pc955 prNil))))) (by decide +kernel)
private theorem pc1635 : Nat.Prime 175030043039 :=
  lower_lucas _ 38 11 [2, 87515021519]
    (prCons pc0 (prCons pc1622 prNil)) (by decide +kernel)
private theorem pc1636 : Nat.Prime 231416956513 :=
  lower_lucas _ 38 5 [2, 3, 7, 114790157]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc1371 prNil)))) (by decide +kernel)
private theorem pc1637 : Nat.Prime 277714188989 :=
  lower_lucas _ 39 2 [2, 17, 23, 177566617]
    (prCons pc0 (prCons pc6 (prCons pc8 (prCons pc1398 prNil)))) (by decide +kernel)
private theorem pc1638 : Nat.Prime 287259536873 :=
  lower_lucas _ 39 3 [2, 7, 11, 17, 3918743]
    (prCons pc0 (prCons pc3 (prCons pc4 (prCons pc6 (prCons pc1168 prNil))))) (by decide +kernel)
private theorem pc1639 : Nat.Prime 295410622931 :=
  lower_lucas _ 39 6 [2, 5, 37, 163, 4898203]
    (prCons pc0 (prCons pc2 (prCons pc11 (prCons pc37 (prCons pc1182 prNil))))) (by decide +kernel)
private theorem pc1640 : Nat.Prime 307917328661 :=
  lower_lucas _ 39 2 [2, 5, 61, 179, 1410007]
    (prCons pc0 (prCons pc2 (prCons pc17 (prCons pc40 (prCons pc1092 prNil))))) (by decide +kernel)
private theorem pc1641 : Nat.Prime 316218879953 :=
  lower_lucas _ 39 3 [2, 19763679997]
    (prCons pc0 (prCons pc1585 prNil)) (by decide +kernel)
private theorem pc1642 : Nat.Prime 342208068911 :=
  lower_lucas _ 39 7 [2, 5, 38197, 895903]
    (prCons pc0 (prCons pc2 (prCons pc749 (prCons pc1060 prNil)))) (by decide +kernel)
private theorem pc1643 : Nat.Prime 346168529657 :=
  lower_lucas _ 39 3 [2, 709, 907, 67289]
    (prCons pc0 (prCons pc124 (prCons pc149 (prCons pc816 prNil)))) (by decide +kernel)
private theorem pc1644 : Nat.Prime 383512832411 :=
  lower_lucas _ 39 2 [2, 5, 179, 214252979]
    (prCons pc0 (prCons pc2 (prCons pc40 (prCons pc1406 prNil)))) (by decide +kernel)
private theorem pc1645 : Nat.Prime 426206243009 :=
  lower_lucas _ 39 11 [2, 7, 13, 83, 9689]
    (prCons pc0 (prCons pc3 (prCons pc5 (prCons pc22 (prCons pc542 prNil))))) (by decide +kernel)
private theorem pc1646 : Nat.Prime 428932741091 :=
  lower_lucas _ 39 2 [2, 5, 7, 199, 4398859]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc45 (prCons pc1175 prNil))))) (by decide +kernel)
private theorem pc1647 : Nat.Prime 431694979501 :=
  lower_lucas _ 39 2 [2, 3, 5, 31, 9283763]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc10 (prCons pc1231 prNil))))) (by decide +kernel)
private theorem pc1648 : Nat.Prime 482181536581 :=
  lower_lucas _ 39 7 [2, 3, 5, 8036358943]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc1553 prNil)))) (by decide +kernel)
private theorem pc1649 : Nat.Prime 520705658479 :=
  lower_lucas _ 39 3 [2, 3, 4493, 19315441]
    (prCons pc0 (prCons pc1 (prCons pc406 (prCons pc1278 prNil)))) (by decide +kernel)
private theorem pc1650 : Nat.Prime 543728826367 :=
  lower_lucas _ 39 6 [2, 3, 11, 8238315551]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc1556 prNil)))) (by decide +kernel)
private theorem pc1651 : Nat.Prime 555572177621 :=
  lower_lucas _ 40 7 [2, 5, 37, 263, 2854651]
    (prCons pc0 (prCons pc2 (prCons pc11 (prCons pc55 (prCons pc1134 prNil))))) (by decide +kernel)
private theorem pc1652 : Nat.Prime 566435749483 :=
  lower_lucas _ 40 2 [2, 3, 31468652749]
    (prCons pc0 (prCons pc1 (prCons pc1596 prNil))) (by decide +kernel)
private theorem pc1653 : Nat.Prime 573173651119 :=
  lower_lucas _ 40 3 [2, 3, 13457, 7098829]
    (prCons pc0 (prCons pc1 (prCons pc591 (prCons pc1211 prNil)))) (by decide +kernel)
private theorem pc1654 : Nat.Prime 598804307399 :=
  lower_lucas _ 40 7 [2, 11, 2237, 12167357]
    (prCons pc0 (prCons pc4 (prCons pc284 (prCons pc1249 prNil)))) (by decide +kernel)
private theorem pc1655 : Nat.Prime 677991620953 :=
  lower_lucas _ 40 5 [2, 3, 17, 10861073]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc1241 prNil)))) (by decide +kernel)
private theorem pc1656 : Nat.Prime 713410541749 :=
  lower_lucas _ 40 7 [2, 3, 19816959493]
    (prCons pc0 (prCons pc1 (prCons pc1586 prNil))) (by decide +kernel)
private theorem pc1657 : Nat.Prime 766228397489 :=
  lower_lucas _ 40 3 [2, 47889274843]
    (prCons pc0 (prCons pc1608 prNil)) (by decide +kernel)
private theorem pc1658 : Nat.Prime 792489361681 :=
  lower_lucas _ 40 11 [2, 3, 5, 61, 2004881]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc17 (prCons pc1115 prNil))))) (by decide +kernel)
private theorem pc1659 : Nat.Prime 830224770919 :=
  lower_lucas _ 40 3 [2, 3, 138370795153]
    (prCons pc0 (prCons pc1 (prCons pc1630 prNil))) (by decide +kernel)
private theorem pc1660 : Nat.Prime 867273752953 :=
  lower_lucas _ 40 5 [2, 3, 12045468791]
    (prCons pc0 (prCons pc1 (prCons pc1567 prNil))) (by decide +kernel)
private theorem pc1661 : Nat.Prime 956117504491 :=
  lower_lucas _ 40 3 [2, 3, 5, 409, 77923187]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc79 (prCons pc1358 prNil))))) (by decide +kernel)
private theorem pc1662 : Nat.Prime 1167396449383 :=
  lower_lucas _ 41 3 [2, 3, 59, 89, 12351049]
    (prCons pc0 (prCons pc1 (prCons pc16 (prCons pc23 (prCons pc1253 prNil))))) (by decide +kernel)
private theorem pc1663 : Nat.Prime 1192441586969 :=
  lower_lucas _ 41 3 [2, 47807, 3117853]
    (prCons pc0 (prCons pc779 (prCons pc1148 prNil))) (by decide +kernel)
private theorem pc1664 : Nat.Prime 1231844381191 :=
  lower_lucas _ 41 7 [2, 3, 5, 4562386597]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc1534 prNil)))) (by decide +kernel)
private theorem pc1665 : Nat.Prime 1271983678481 :=
  lower_lucas _ 41 3 [2, 5, 83, 191563807]
    (prCons pc0 (prCons pc2 (prCons pc22 (prCons pc1403 prNil)))) (by decide +kernel)
private theorem pc1666 : Nat.Prime 1275883582507 :=
  lower_lucas _ 41 2 [2, 3, 13, 461, 3137, 11311]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc88 (prCons pc336 (prCons pc564 prNil)))))) (by decide +kernel)
private theorem pc1667 : Nat.Prime 1361926526249 :=
  lower_lucas _ 41 3 [2, 170240815781]
    (prCons pc0 (prCons pc1634 prNil)) (by decide +kernel)
private theorem pc1668 : Nat.Prime 1396902550501 :=
  lower_lucas _ 41 2 [2, 3, 5, 23, 1499627]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc8 (prCons pc1097 prNil))))) (by decide +kernel)
private theorem pc1669 : Nat.Prime 1510360324871 :=
  lower_lucas _ 41 13 [2, 5, 661, 228496267]
    (prCons pc0 (prCons pc2 (prCons pc118 (prCons pc1412 prNil)))) (by decide +kernel)
private theorem pc1670 : Nat.Prime 1525863197039 :=
  lower_lucas _ 41 11 [2, 233, 21391, 153073]
    (prCons pc0 (prCons pc50 (prCons pc657 (prCons pc909 prNil)))) (by decide +kernel)
private theorem pc1671 : Nat.Prime 1660555486871 :=
  lower_lucas _ 41 14 [2, 5, 7, 29, 3491, 234319]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc9 (prCons pc357 (prCons pc953 prNil)))))) (by decide +kernel)
private theorem pc1672 : Nat.Prime 1886422863043 :=
  lower_lucas _ 41 3 [2, 3, 34933756723]
    (prCons pc0 (prCons pc1 (prCons pc1598 prNil))) (by decide +kernel)
private theorem pc1673 : Nat.Prime 2132138384149 :=
  lower_lucas _ 41 2 [2, 3, 19, 23, 53, 97, 79087]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc8 (prCons pc15 (prCons pc24 (prCons pc837 prNil))))))) (by decide +kernel)
private theorem pc1674 : Nat.Prime 2370937434209 :=
  lower_lucas _ 42 3 [2, 7, 10584542117]
    (prCons pc0 (prCons pc3 (prCons pc1564 prNil))) (by decide +kernel)
private theorem pc1675 : Nat.Prime 2419212993623 :=
  lower_lucas _ 42 5 [2, 3463, 5023, 69539]
    (prCons pc0 (prCons pc354 (prCons pc426 (prCons pc821 prNil)))) (by decide +kernel)
private theorem pc1676 : Nat.Prime 2981520281161 :=
  lower_lucas _ 42 13 [2, 3, 5, 21013, 43793]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc654 (prCons pc768 prNil))))) (by decide +kernel)
private theorem pc1677 : Nat.Prime 2998531190483 :=
  lower_lucas _ 42 5 [2, 19, 29, 139, 173, 113153]
    (prCons pc0 (prCons pc7 (prCons pc9 (prCons pc33 (prCons pc39 (prCons pc881 prNil)))))) (by decide +kernel)
private theorem pc1678 : Nat.Prime 3108860111143 :=
  lower_lucas _ 42 3 [2, 3, 29, 599, 9942689]
    (prCons pc0 (prCons pc1 (prCons pc9 (prCons pc107 (prCons pc1235 prNil))))) (by decide +kernel)
private theorem pc1679 : Nat.Prime 3164519439871 :=
  lower_lucas _ 42 3 [2, 3, 5, 19, 739, 7512569]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc7 (prCons pc127 (prCons pc1212 prNil)))))) (by decide +kernel)
private theorem pc1680 : Nat.Prime 3386036030477 :=
  lower_lucas _ 42 2 [2, 11, 17, 73, 2803, 22123]
    (prCons pc0 (prCons pc4 (prCons pc6 (prCons pc20 (prCons pc321 (prCons pc667 prNil)))))) (by decide +kernel)
private theorem pc1681 : Nat.Prime 3386396203739 :=
  lower_lucas _ 42 2 [2, 103, 81203, 202441]
    (prCons pc0 (prCons pc26 (prCons pc838 (prCons pc941 prNil)))) (by decide +kernel)
private theorem pc1682 : Nat.Prime 3802828951399 :=
  lower_lucas _ 42 6 [2, 3, 31, 19387, 34019]
    (prCons pc0 (prCons pc1 (prCons pc10 (prCons pc641 (prCons pc729 prNil))))) (by decide +kernel)
private theorem pc1683 : Nat.Prime 4345257008369 :=
  lower_lucas _ 42 3 [2, 303571, 894613]
    (prCons pc0 (prCons pc979 (prCons pc1059 prNil))) (by decide +kernel)
private theorem pc1684 : Nat.Prime 4451229244523 :=
  lower_lucas _ 43 2 [2, 38747, 57439663]
    (prCons pc0 (prCons pc751 (prCons pc1345 prNil))) (by decide +kernel)
private theorem pc1685 : Nat.Prime 4474867389887 :=
  lower_lucas _ 43 5 [2, 71, 31513150633]
    (prCons pc0 (prCons pc19 (prCons pc1597 prNil))) (by decide +kernel)
private theorem pc1686 : Nat.Prime 4646994248041 :=
  lower_lucas _ 43 11 [2, 3, 5, 101, 277, 1384171]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc25 (prCons pc58 (prCons pc1091 prNil)))))) (by decide +kernel)
private theorem pc1687 : Nat.Prime 5589263147009 :=
  lower_lucas _ 43 3 [2, 239, 613, 4657]
    (prCons pc0 (prCons pc51 (prCons pc110 (prCons pc414 prNil)))) (by decide +kernel)
private theorem pc1688 : Nat.Prime 6231033533827 :=
  lower_lucas _ 43 2 [2, 3, 346168529657]
    (prCons pc0 (prCons pc1 (prCons pc1643 prNil))) (by decide +kernel)
private theorem pc1689 : Nat.Prime 6231366773899 :=
  lower_lucas _ 43 3 [2, 3, 7, 443, 9601, 34883]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc85 (prCons pc540 (prCons pc735 prNil)))))) (by decide +kernel)
private theorem pc1690 : Nat.Prime 6490704764449 :=
  lower_lucas _ 43 7 [2, 3, 23, 719, 1362833]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc125 (prCons pc1089 prNil))))) (by decide +kernel)
private theorem pc1691 : Nat.Prime 6876040333961 :=
  lower_lucas _ 43 3 [2, 5, 7, 79, 310851733]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc21 (prCons pc1427 prNil))))) (by decide +kernel)
private theorem pc1692 : Nat.Prime 7065381151723 :=
  lower_lucas _ 43 2 [2, 3, 29, 11897, 3413099]
    (prCons pc0 (prCons pc1 (prCons pc9 (prCons pc568 (prCons pc1155 prNil))))) (by decide +kernel)
private theorem pc1693 : Nat.Prime 7932279368837 :=
  lower_lucas _ 43 2 [2, 127, 15614723167]
    (prCons pc0 (prCons pc30 (prCons pc1573 prNil))) (by decide +kernel)
private theorem pc1694 : Nat.Prime 8180989780373 :=
  lower_lucas _ 43 2 [2, 70241, 29117573]
    (prCons pc0 (prCons pc823 (prCons pc1301 prNil))) (by decide +kernel)
private theorem pc1695 : Nat.Prime 9439554831197 :=
  lower_lucas _ 44 3 [2, 7, 305917, 1102021]
    (prCons pc0 (prCons pc3 (prCons pc980 (prCons pc1079 prNil)))) (by decide +kernel)
private theorem pc1696 : Nat.Prime 10679598272857 :=
  lower_lucas _ 44 5 [2, 3, 19, 79, 13859, 21391]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc21 (prCons pc596 (prCons pc657 prNil)))))) (by decide +kernel)
private theorem pc1697 : Nat.Prime 10895412209993 :=
  lower_lucas _ 44 3 [2, 1361926526249]
    (prCons pc0 (prCons pc1667 prNil)) (by decide +kernel)
private theorem pc1698 : Nat.Prime 11187244557491 :=
  lower_lucas _ 44 6 [2, 5, 103, 10861402483]
    (prCons pc0 (prCons pc2 (prCons pc26 (prCons pc1565 prNil)))) (by decide +kernel)
private theorem pc1699 : Nat.Prime 11391498658493 :=
  lower_lucas _ 44 2 [2, 1483309, 1919947]
    (prCons pc0 (prCons pc1096 (prCons pc1112 prNil))) (by decide +kernel)
private theorem pc1700 : Nat.Prime 11900690505811 :=
  lower_lucas _ 44 3 [2, 3, 5, 9437, 1556873]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc539 (prCons pc1102 prNil))))) (by decide +kernel)
private theorem pc1701 : Nat.Prime 12435440444573 :=
  lower_lucas _ 44 2 [2, 3108860111143]
    (prCons pc0 (prCons pc1678 prNil)) (by decide +kernel)
private theorem pc1702 : Nat.Prime 12506993688359 :=
  lower_lucas _ 44 7 [2, 13, 79, 6089091377]
    (prCons pc0 (prCons pc5 (prCons pc21 (prCons pc1542 prNil)))) (by decide +kernel)
private theorem pc1703 : Nat.Prime 12775496439709 :=
  lower_lucas _ 44 2 [2, 3, 53, 1621, 458959]
    (prCons pc0 (prCons pc1 (prCons pc15 (prCons pc238 (prCons pc1019 prNil))))) (by decide +kernel)
private theorem pc1704 : Nat.Prime 12906303027313 :=
  lower_lucas _ 44 7 [2, 3, 59, 77242549]
    (prCons pc0 (prCons pc1 (prCons pc16 (prCons pc1357 prNil)))) (by decide +kernel)
private theorem pc1705 : Nat.Prime 13494354956801 :=
  lower_lucas _ 44 3 [2, 5, 31, 193, 176207]
    (prCons pc0 (prCons pc2 (prCons pc10 (prCons pc43 (prCons pc925 prNil))))) (by decide +kernel)
private theorem pc1706 : Nat.Prime 14482803142267 :=
  lower_lucas _ 44 2 [2, 3, 23, 79, 89, 1069, 13963]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc21 (prCons pc23 (prCons pc173 (prCons pc599 prNil))))))) (by decide +kernel)
private theorem pc1707 : Nat.Prime 17883204223349 :=
  lower_lucas _ 45 2 [2, 41057, 108892541]
    (prCons pc0 (prCons pc760 (prCons pc1366 prNil))) (by decide +kernel)
private theorem pc1708 : Nat.Prime 22374489114983 :=
  lower_lucas _ 45 5 [2, 11187244557491]
    (prCons pc0 (prCons pc1698 prNil)) (by decide +kernel)
private theorem pc1709 : Nat.Prime 29612425836373 :=
  lower_lucas _ 45 11 [2, 3, 41, 60187857391]
    (prCons pc0 (prCons pc1 (prCons pc12 (prCons pc1612 prNil)))) (by decide +kernel)
private theorem pc1710 : Nat.Prime 30649165524863 :=
  lower_lucas _ 45 5 [2, 322849, 47466719]
    (prCons pc0 (prCons pc987 (prCons pc1332 prNil))) (by decide +kernel)
private theorem pc1711 : Nat.Prime 30723951297409 :=
  lower_lucas _ 45 7 [2, 3, 80010289837]
    (prCons pc0 (prCons pc1 (prCons pc1620 prNil))) (by decide +kernel)
private theorem pc1712 : Nat.Prime 31427698026563 :=
  lower_lucas _ 45 2 [2, 113, 2293, 60645709]
    (prCons pc0 (prCons pc29 (prCons pc287 (prCons pc1347 prNil)))) (by decide +kernel)
private theorem pc1713 : Nat.Prime 61678983084319 :=
  lower_lucas _ 46 3 [2, 3, 353, 2963, 3276109]
    (prCons pc0 (prCons pc1 (prCons pc70 (prCons pc329 (prCons pc1152 prNil))))) (by decide +kernel)
private theorem pc1714 : Nat.Prime 65105959521593 :=
  lower_lucas _ 46 3 [2, 11, 31, 127549, 187111]
    (prCons pc0 (prCons pc4 (prCons pc10 (prCons pc890 (prCons pc934 prNil))))) (by decide +kernel)
private theorem pc1715 : Nat.Prime 70493012568989 :=
  lower_lucas _ 47 2 [2, 23, 766228397489]
    (prCons pc0 (prCons pc8 (prCons pc1657 prNil))) (by decide +kernel)
private theorem pc1716 : Nat.Prime 78250283842123 :=
  lower_lucas _ 47 2 [2, 3, 7, 17, 7507, 4866313]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc6 (prCons pc499 (prCons pc1180 prNil)))))) (by decide +kernel)
private theorem pc1717 : Nat.Prime 79687536762061 :=
  lower_lucas _ 47 6 [2, 3, 5, 1721, 257239127]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc243 (prCons pc1417 prNil))))) (by decide +kernel)
private theorem pc1718 : Nat.Prime 89087170883107 :=
  lower_lucas _ 47 3 [2, 3, 11, 2621, 514996421]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc307 (prCons pc1452 prNil))))) (by decide +kernel)
private theorem pc1719 : Nat.Prime 100653265880857 :=
  lower_lucas _ 47 10 [2, 3, 13, 347, 3187, 32413]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc68 (prCons pc339 (prCons pc722 prNil)))))) (by decide +kernel)
private theorem pc1720 : Nat.Prime 118573566697997 :=
  lower_lucas _ 47 2 [2, 151, 179, 1096725431]
    (prCons pc0 (prCons pc35 (prCons pc40 (prCons pc1470 prNil)))) (by decide +kernel)
private theorem pc1721 : Nat.Prime 122895805189637 :=
  lower_lucas _ 47 2 [2, 30723951297409]
    (prCons pc0 (prCons pc1711 prNil)) (by decide +kernel)
private theorem pc1722 : Nat.Prime 157773380192497 :=
  lower_lucas _ 48 5 [2, 3, 37, 9870706969]
    (prCons pc0 (prCons pc1 (prCons pc11 (prCons pc1561 prNil)))) (by decide +kernel)
private theorem pc1723 : Nat.Prime 175817880893411 :=
  lower_lucas _ 48 7 [2, 5, 7, 71761, 35000683]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc825 (prCons pc1309 prNil))))) (by decide +kernel)
private theorem pc1724 : Nat.Prime 273906540835897 :=
  lower_lucas _ 48 5 [2, 3, 103, 110803616843]
    (prCons pc0 (prCons pc1 (prCons pc26 (prCons pc1626 prNil)))) (by decide +kernel)
private theorem pc1725 : Nat.Prime 339118925161561 :=
  lower_lucas _ 49 11 [2, 3, 5, 647, 751, 5816029]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc115 (prCons pc129 (prCons pc1195 prNil)))))) (by decide +kernel)
private theorem pc1726 : Nat.Prime 426895487936551 :=
  lower_lucas _ 49 3 [2, 3, 5, 316218879953]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc1641 prNil)))) (by decide +kernel)
private theorem pc1727 : Nat.Prime 480548378982283 :=
  lower_lucas _ 49 2 [2, 3, 13, 5021, 1227021839]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc425 (prCons pc1478 prNil))))) (by decide +kernel)
private theorem pc1728 : Nat.Prime 516262962034511 :=
  lower_lucas _ 49 17 [2, 5, 89, 487, 1191110357]
    (prCons pc0 (prCons pc2 (prCons pc23 (prCons pc92 (prCons pc1475 prNil))))) (by decide +kernel)
private theorem pc1729 : Nat.Prime 686618486077439 :=
  lower_lucas _ 50 11 [2, 53, 148783, 43536781]
    (prCons pc0 (prCons pc15 (prCons pc905 (prCons pc1323 prNil)))) (by decide +kernel)
private theorem pc1730 : Nat.Prime 836511655343659 :=
  lower_lucas _ 50 3 [2, 3, 7, 419, 47534472971]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc80 (prCons pc1607 prNil))))) (by decide +kernel)
private theorem pc1731 : Nat.Prime 1245317248516021 :=
  lower_lucas _ 51 6 [2, 3, 5, 17, 41, 1979, 15047009]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc6 (prCons pc12 (prCons pc266 (prCons pc1264 prNil))))))) (by decide +kernel)
private theorem pc1732 : Nat.Prime 1922193515929133 :=
  lower_lucas _ 51 2 [2, 480548378982283]
    (prCons pc0 (prCons pc1727 prNil)) (by decide +kernel)
private theorem pc1733 : Nat.Prime 2775939048609443 :=
  lower_lucas _ 52 2 [2, 23, 397, 13831, 10990261]
    (prCons pc0 (prCons pc8 (prCons pc77 (prCons pc595 (prCons pc1243 prNil))))) (by decide +kernel)
private theorem pc1734 : Nat.Prime 3387402056175271 :=
  lower_lucas _ 52 6 [2, 3, 5, 7, 23, 31, 131, 5783, 29863]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc8 (prCons pc10 (prCons pc31 (prCons pc454 (prCons pc708 prNil))))))))) (by decide +kernel)
private theorem pc1735 : Nat.Prime 3737716064677607 :=
  lower_lucas _ 52 10 [2, 11, 443, 383512832411]
    (prCons pc0 (prCons pc4 (prCons pc85 (prCons pc1644 prNil)))) (by decide +kernel)
private theorem pc1736 : Nat.Prime 3741677594504833 :=
  lower_lucas _ 52 30 [2, 3, 17, 573173651119]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc1653 prNil)))) (by decide +kernel)
private theorem pc1737 : Nat.Prime 5701578936518849 :=
  lower_lucas _ 53 3 [2, 89087170883107]
    (prCons pc0 (prCons pc1718 prNil)) (by decide +kernel)
private theorem pc1738 : Nat.Prime 7306381499003317 :=
  lower_lucas _ 53 2 [2, 3, 29, 6101, 127455421]
    (prCons pc0 (prCons pc1 (prCons pc9 (prCons pc464 (prCons pc1379 prNil))))) (by decide +kernel)
private theorem pc1739 : Nat.Prime 7745804185707209 :=
  lower_lucas _ 53 3 [2, 379, 5441, 469524859]
    (prCons pc0 (prCons pc74 (prCons pc440 (prCons pc1449 prNil)))) (by decide +kernel)
private theorem pc1740 : Nat.Prime 9447290402597521 :=
  lower_lucas _ 54 7 [2, 3, 5, 11, 149, 161187293]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc34 (prCons pc1393 prNil)))))) (by decide +kernel)
private theorem pc1741 : Nat.Prime 12829728287555999 :=
  lower_lucas _ 54 7 [2, 7, 13, 70493012568989]
    (prCons pc0 (prCons pc3 (prCons pc5 (prCons pc1715 prNil)))) (by decide +kernel)
private theorem pc1742 : Nat.Prime 15435530924064761 :=
  lower_lucas _ 54 3 [2, 5, 70457, 5476933067]
    (prCons pc0 (prCons pc2 (prCons pc824 (prCons pc1539 prNil)))) (by decide +kernel)
private theorem pc1743 : Nat.Prime 26214596519809153 :=
  lower_lucas _ 55 5 [2, 3, 7, 13, 601, 1248234233]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc5 (prCons pc108 (prCons pc1480 prNil)))))) (by decide +kernel)
private theorem pc1744 : Nat.Prime 30806368131439297 :=
  lower_lucas _ 55 5 [2, 3, 11, 4153, 1170747937]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc396 (prCons pc1474 prNil))))) (by decide +kernel)
private theorem pc1745 : Nat.Prime 74370613263969203 :=
  lower_lucas _ 57 2 [2, 6179461, 6017564741]
    (prCons pc0 (prCons pc1200 (prCons pc1541 prNil))) (by decide +kernel)
private theorem pc1746 : Nat.Prime 101094061201806157 :=
  lower_lucas _ 57 2 [2, 3, 11, 1962809, 35471617]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc1114 (prCons pc1311 prNil))))) (by decide +kernel)
private theorem pc1747 : Nat.Prime 129755646107650531 :=
  lower_lucas _ 57 2 [2, 3, 5, 11, 40433, 3241567759]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc758 (prCons pc1523 prNil)))))) (by decide +kernel)
private theorem pc1748 : Nat.Prime 136019747654818691 :=
  lower_lucas _ 57 2 [2, 5, 13, 1493, 34127, 20535283]
    (prCons pc0 (prCons pc2 (prCons pc5 (prCons pc223 (prCons pc731 (prCons pc1279 prNil)))))) (by decide +kernel)
private theorem pc1749 : Nat.Prime 143319141234971593 :=
  lower_lucas _ 57 5 [2, 3, 11, 103, 307, 17168196293]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc26 (prCons pc62 (prCons pc1578 prNil)))))) (by decide +kernel)
private theorem pc1750 : Nat.Prime 148058439633896731 :=
  lower_lucas _ 58 7 [2, 3, 5, 89, 36373, 1524553903]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc23 (prCons pc741 (prCons pc1488 prNil)))))) (by decide +kernel)
private theorem pc1751 : Nat.Prime 248350520060373949 :=
  lower_lucas _ 58 2 [2, 3, 7, 367, 652903, 12338747]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc72 (prCons pc1040 (prCons pc1252 prNil)))))) (by decide +kernel)
private theorem pc1752 : Nat.Prime 259358038671717437 :=
  lower_lucas _ 58 2 [2, 11, 37, 14482803142267]
    (prCons pc0 (prCons pc4 (prCons pc11 (prCons pc1706 prNil)))) (by decide +kernel)
private theorem pc1753 : Nat.Prime 402020445467081429 :=
  lower_lucas _ 59 2 [2, 13, 12911, 598804307399]
    (prCons pc0 (prCons pc5 (prCons pc582 (prCons pc1654 prNil)))) (by decide +kernel)
private theorem pc1754 : Nat.Prime 431866492059036271 :=
  lower_lucas _ 59 6 [2, 3, 5, 1151, 12506993688359]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc182 (prCons pc1702 prNil))))) (by decide +kernel)
private theorem pc1755 : Nat.Prime 464568152533578077 :=
  lower_lucas _ 59 2 [2, 9091, 12775496439709]
    (prCons pc0 (prCons pc530 (prCons pc1703 prNil))) (by decide +kernel)
private theorem pc1756 : Nat.Prime 560265483273042299 :=
  lower_lucas _ 59 2 [2, 1613, 3059141, 56771453]
    (prCons pc0 (prCons pc236 (prCons pc1144 (prCons pc1342 prNil)))) (by decide +kernel)
private theorem pc1757 : Nat.Prime 605408048927283991 :=
  lower_lucas _ 60 3 [2, 3, 5, 4597, 427333, 10272733]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc410 (prCons pc1011 (prCons pc1239 prNil)))))) (by decide +kernel)
private theorem pc1758 : Nat.Prime 613499634095436479 :=
  lower_lucas _ 60 29 [2, 13, 199, 118573566697997]
    (prCons pc0 (prCons pc5 (prCons pc45 (prCons pc1720 prNil)))) (by decide +kernel)
private theorem pc1759 : Nat.Prime 724583378312142259 :=
  lower_lucas _ 60 3 [2, 3, 7, 13, 193, 6876040333961]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc5 (prCons pc43 (prCons pc1691 prNil)))))) (by decide +kernel)
private theorem pc1760 : Nat.Prime 743135070084944321 :=
  lower_lucas _ 60 3 [2, 5, 7, 23, 373, 17231, 2244257]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc8 (prCons pc73 (prCons pc625 (prCons pc1123 prNil))))))) (by decide +kernel)
private theorem pc1761 : Nat.Prime 888350637803380387 :=
  lower_lucas _ 60 2 [2, 3, 148058439633896731]
    (prCons pc0 (prCons pc1 (prCons pc1750 prNil))) (by decide +kernel)
private theorem pc1762 : Nat.Prime 924191043943178911 :=
  lower_lucas _ 60 6 [2, 3, 5, 30806368131439297]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc1744 prNil)))) (by decide +kernel)
private theorem pc1763 : Nat.Prime 1100053212784420903 :=
  lower_lucas _ 60 7 [2, 3, 7, 3741677594504833]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc1736 prNil)))) (by decide +kernel)
private theorem pc1764 : Nat.Prime 2097492663018474619 :=
  lower_lucas _ 61 7 [2, 3, 13, 43, 14512109, 43093013]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc13 (prCons pc1262 (prCons pc1322 prNil)))))) (by decide +kernel)
private theorem pc1765 : Nat.Prime 2409185344647505279 :=
  lower_lucas _ 62 6 [2, 3, 43, 719, 947, 1373, 9988519]
    (prCons pc0 (prCons pc1 (prCons pc13 (prCons pc125 (prCons pc155 (prCons pc208 (prCons pc1237 prNil))))))) (by decide +kernel)
private theorem pc1766 : Nat.Prime 2995738584271385263 :=
  lower_lucas _ 62 3 [2, 3, 349, 18794227, 76120699]
    (prCons pc0 (prCons pc1 (prCons pc69 (prCons pc1277 (prCons pc1355 prNil))))) (by decide +kernel)
private theorem pc1767 : Nat.Prime 3139282513055056171 :=
  lower_lucas _ 62 2 [2, 3, 5, 11, 71, 547, 2819, 86891183]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc19 (prCons pc100 (prCons pc322 (prCons pc1361 prNil)))))))) (by decide +kernel)
private theorem pc1768 : Nat.Prime 3149451997729754557 :=
  lower_lucas _ 62 5 [2, 3, 7, 4583, 8180989780373]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc409 (prCons pc1694 prNil))))) (by decide +kernel)
private theorem pc1769 : Nat.Prime 5393022624966865591 :=
  lower_lucas _ 63 3 [2, 3, 5, 13, 14383619, 320463233]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc5 (prCons pc1261 (prCons pc1429 prNil)))))) (by decide +kernel)
private theorem pc1770 : Nat.Prime 7262160692601230497 :=
  lower_lucas _ 63 5 [2, 3, 7649, 466027, 7073879]
    (prCons pc0 (prCons pc1 (prCons pc504 (prCons pc1020 (prCons pc1210 prNil))))) (by decide +kernel)
private theorem pc1771 : Nat.Prime 14614986227973157123 :=
  lower_lucas _ 64 2 [2, 3, 8245577, 295410622931]
    (prCons pc0 (prCons pc1 (prCons pc1222 (prCons pc1639 prNil)))) (by decide +kernel)
private theorem pc1772 : Nat.Prime 16753330047055458743 :=
  lower_lucas _ 64 5 [2, 23, 79, 345803, 13331759321]
    (prCons pc0 (prCons pc8 (prCons pc21 (prCons pc992 (prCons pc1570 prNil))))) (by decide +kernel)
private theorem pc1773 : Nat.Prime 17254211063396975513 :=
  lower_lucas _ 64 3 [2, 13, 31, 2273209, 2354294057]
    (prCons pc0 (prCons pc5 (prCons pc10 (prCons pc1124 (prCons pc1511 prNil))))) (by decide +kernel)
private theorem pc1774 : Nat.Prime 22963365308845304149 :=
  lower_lucas _ 65 2 [2, 3, 13, 2459, 9601, 6234992537]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc300 (prCons pc540 (prCons pc1543 prNil)))))) (by decide +kernel)
private theorem pc1775 : Nat.Prime 24201170681257259867 :=
  lower_lucas _ 65 2 [2, 11, 1100053212784420903]
    (prCons pc0 (prCons pc4 (prCons pc1763 prNil))) (by decide +kernel)
private theorem pc1776 : Nat.Prime 60043128385762075321 :=
  lower_lucas _ 66 7 [2, 3, 5, 13, 12829728287555999]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc5 (prCons pc1741 prNil))))) (by decide +kernel)
private theorem pc1777 : Nat.Prime 65906248853970475787 :=
  lower_lucas _ 66 2 [2, 11, 2995738584271385263]
    (prCons pc0 (prCons pc4 (prCons pc1766 prNil))) (by decide +kernel)
private theorem pc1778 : Nat.Prime 205912633027009093399 :=
  lower_lucas _ 68 3 [2, 3, 1718772721, 6655673891]
    (prCons pc0 (prCons pc1 (prCons pc1495 (prCons pc1547 prNil)))) (by decide +kernel)
private theorem pc1779 : Nat.Prime 214875349954269279337 :=
  lower_lucas _ 68 5 [2, 3, 23, 129755646107650531]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc1747 prNil)))) (by decide +kernel)
private theorem pc1780 : Nat.Prime 326473826661840773051 :=
  lower_lucas _ 69 2 [2, 5, 19, 10139, 181667, 186575063]
    (prCons pc0 (prCons pc2 (prCons pc7 (prCons pc548 (prCons pc931 (prCons pc1400 prNil)))))) (by decide +kernel)
private theorem pc1781 : Nat.Prime 368504545978715801129 :=
  lower_lucas _ 69 3 [2, 8241349, 5589263147009]
    (prCons pc0 (prCons pc1221 (prCons pc1687 prNil))) (by decide +kernel)
private theorem pc1782 : Nat.Prime 566779893486167399221 :=
  lower_lucas _ 69 41 [2, 3, 5, 7, 13, 1777, 6490704764449]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc5 (prCons pc249 (prCons pc1690 prNil))))))) (by decide +kernel)
private theorem pc1783 : Nat.Prime 693750162475859124773 :=
  lower_lucas _ 70 2 [2, 15918401, 10895412209993]
    (prCons pc0 (prCons pc1266 (prCons pc1697 prNil))) (by decide +kernel)
private theorem pc1784 : Nat.Prime 698842361961917381491 :=
  lower_lucas _ 70 3 [2, 3, 5, 19, 289669, 298307, 14188579]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc7 (prCons pc976 (prCons pc978 (prCons pc1260 prNil))))))) (by decide +kernel)
private theorem pc1785 : Nat.Prime 1526066014917200307157 :=
  lower_lucas _ 71 5 [2, 3, 3040727, 4646994248041]
    (prCons pc0 (prCons pc1 (prCons pc1142 (prCons pc1686 prNil)))) (by decide +kernel)
private theorem pc1786 : Nat.Prime 1552112308106655232129 :=
  lower_lucas _ 71 7 [2, 3, 17, 43, 227, 337, 72280106443]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc13 (prCons pc48 (prCons pc67 (prCons pc1617 prNil))))))) (by decide +kernel)
private theorem pc1787 : Nat.Prime 2036489936583647332819 :=
  lower_lucas _ 71 2 [2, 3, 227, 16831, 29612425836373]
    (prCons pc0 (prCons pc1 (prCons pc48 (prCons pc623 (prCons pc1709 prNil))))) (by decide +kernel)
private theorem pc1788 : Nat.Prime 4413397449068991731501 :=
  lower_lucas _ 72 2 [2, 5, 19, 464568152533578077]
    (prCons pc0 (prCons pc2 (prCons pc7 (prCons pc1755 prNil)))) (by decide +kernel)
private theorem pc1789 : Nat.Prime 14464086680161133515063 :=
  lower_lucas _ 74 5 [2, 3, 149, 5393022624966865591]
    (prCons pc0 (prCons pc1 (prCons pc34 (prCons pc1769 prNil)))) (by decide +kernel)
private theorem pc1790 : Nat.Prime 15558685261972222867463 :=
  lower_lucas _ 74 5 [2, 7, 194917, 5701578936518849]
    (prCons pc0 (prCons pc3 (prCons pc937 (prCons pc1737 prNil)))) (by decide +kernel)
private theorem pc1791 : Nat.Prime 34781652783891862792189 :=
  lower_lucas _ 75 2 [2, 3, 7, 1061, 34259, 11391498658493]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc171 (prCons pc733 (prCons pc1699 prNil)))))) (by decide +kernel)
private theorem pc1792 : Nat.Prime 46112149079057595333757 :=
  lower_lucas _ 76 7 [2, 3, 11, 31, 141413, 79687536762061]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc10 (prCons pc901 (prCons pc1717 prNil)))))) (by decide +kernel)
private theorem pc1793 : Nat.Prime 51949169263335328864259 :=
  lower_lucas _ 76 2 [2, 77239, 263573, 1275883582507]
    (prCons pc0 (prCons pc834 (prCons pc967 (prCons pc1666 prNil)))) (by decide +kernel)
private theorem pc1794 : Nat.Prime 155995492085624672311561 :=
  lower_lucas _ 78 7 [2, 3, 5, 181, 227, 1151, 8221, 3343693019]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc41 (prCons pc48 (prCons pc182 (prCons pc513 (prCons pc1525 prNil)))))))) (by decide +kernel)
private theorem pc1795 : Nat.Prime 280702650857856772282379 :=
  lower_lucas _ 78 2 [2, 20847061, 56588743, 118971143]
    (prCons pc0 (prCons pc1281 (prCons pc1341 (prCons pc1374 prNil)))) (by decide +kernel)
private theorem pc1796 : Nat.Prime 294995703111315517372507 :=
  lower_lucas _ 78 2 [2, 3, 31, 101, 12101, 34687, 37410487783]
    (prCons pc0 (prCons pc1 (prCons pc10 (prCons pc25 (prCons pc569 (prCons pc734 (prCons pc1600 prNil))))))) (by decide +kernel)
private theorem pc1797 : Nat.Prime 427868754594171343116229 :=
  lower_lucas _ 79 7 [2, 3, 17, 787, 888350637803380387]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc134 (prCons pc1761 prNil))))) (by decide +kernel)
private theorem pc1798 : Nat.Prime 753076561587213408966893 :=
  lower_lucas _ 80 2 [2, 379, 146647, 3387402056175271]
    (prCons pc0 (prCons pc74 (prCons pc902 (prCons pc1734 prNil)))) (by decide +kernel)
private theorem pc1799 : Nat.Prime 1006566248081261146896919 :=
  lower_lucas _ 80 3 [2, 3, 7, 1787, 2297, 83773, 23231764819]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc250 (prCons pc288 (prCons pc845 (prCons pc1590 prNil))))))) (by decide +kernel)
private theorem pc1800 : Nat.Prime 1331075121795116895482393 :=
  lower_lucas _ 81 3 [2, 23, 211, 461, 74370613263969203]
    (prCons pc0 (prCons pc8 (prCons pc46 (prCons pc88 (prCons pc1745 prNil))))) (by decide +kernel)
private theorem pc1801 : Nat.Prime 1733761813787120827821127 :=
  lower_lucas _ 81 3 [2, 3, 23, 59, 101, 1693, 1245317248516021]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc16 (prCons pc25 (prCons pc242 (prCons pc1731 prNil))))))) (by decide +kernel)
private theorem pc1802 : Nat.Prime 2249305416805932106041683 :=
  lower_lucas _ 81 2 [2, 137, 167, 116341, 272059, 1553050241]
    (prCons pc0 (prCons pc32 (prCons pc38 (prCons pc883 (prCons pc969 (prCons pc1491 prNil)))))) (by decide +kernel)
private theorem pc1803 : Nat.Prime 6078308704333151891588759 :=
  lower_lucas _ 83 17 [2, 47, 125251787, 516262962034511]
    (prCons pc0 (prCons pc14 (prCons pc1376 (prCons pc1728 prNil)))) (by decide +kernel)
private theorem pc1804 : Nat.Prime 6083894127879359122240603 :=
  lower_lucas _ 83 3 [2, 3, 7, 11, 587, 22051, 339118925161561]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc4 (prCons pc105 (prCons pc665 (prCons pc1725 prNil))))))) (by decide +kernel)
private theorem pc1805 : Nat.Prime 6222977492730339643373609 :=
  lower_lucas _ 83 3 [2, 359, 383, 1237, 2767, 11299, 146283773]
    (prCons pc0 (prCons pc71 (prCons pc75 (prCons pc193 (prCons pc317 (prCons pc563 (prCons pc1383 prNil))))))) (by decide +kernel)
private theorem pc1806 : Nat.Prime 15279181968676849374456463 :=
  lower_lucas _ 84 5 [2, 3, 577, 4413397449068991731501]
    (prCons pc0 (prCons pc1 (prCons pc104 (prCons pc1788 prNil)))) (by decide +kernel)
private theorem pc1807 : Nat.Prime 22189336501698823384083367 :=
  lower_lucas _ 85 6 [2, 3, 7, 101, 10499, 411737, 4979658347]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc25 (prCons pc553 (prCons pc1006 (prCons pc1536 prNil))))))) (by decide +kernel)
private theorem pc1808 : Nat.Prime 26005222538901459390151807 :=
  lower_lucas _ 85 3 [2, 3, 258707, 16753330047055458743]
    (prCons pc0 (prCons pc1 (prCons pc965 (prCons pc1772 prNil)))) (by decide +kernel)
private theorem pc1809 : Nat.Prime 37094096776614673497973057 :=
  lower_lucas _ 85 7 [2, 3, 23199167, 2775939048609443]
    (prCons pc0 (prCons pc1 (prCons pc1288 (prCons pc1733 prNil)))) (by decide +kernel)
private theorem pc1810 : Nat.Prime 46155742638136795377954587 :=
  lower_lucas _ 86 2 [2, 33023, 698842361961917381491]
    (prCons pc0 (prCons pc724 (prCons pc1784 prNil))) (by decide +kernel)
private theorem pc1811 : Nat.Prime 63628423667932700362567553 :=
  lower_lucas _ 86 3 [2, 17, 487, 60043128385762075321]
    (prCons pc0 (prCons pc6 (prCons pc92 (prCons pc1776 prNil)))) (by decide +kernel)
private theorem pc1812 : Nat.Prime 72939704451997822699065109 :=
  lower_lucas _ 86 6 [2, 3, 6078308704333151891588759]
    (prCons pc0 (prCons pc1 (prCons pc1803 prNil))) (by decide +kernel)
private theorem pc1813 : Nat.Prime 87932558462357116293774847 :=
  lower_lucas _ 87 3 [2, 3, 11, 13, 4463, 22963365308845304149]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc5 (prCons pc404 (prCons pc1774 prNil)))))) (by decide +kernel)
private theorem pc1814 : Nat.Prime 116817321850437341367310787 :=
  lower_lucas _ 87 2 [2, 499, 8009, 14614986227973157123]
    (prCons pc0 (prCons pc94 (prCons pc509 (prCons pc1771 prNil)))) (by decide +kernel)
private theorem pc1815 : Nat.Prime 249380988768112509456630689 :=
  lower_lucas _ 88 3 [2, 5021, 1552112308106655232129]
    (prCons pc0 (prCons pc425 (prCons pc1786 prNil))) (by decide +kernel)
private theorem pc1816 : Nat.Prime 249616104540893116128350629 :=
  lower_lucas _ 88 6 [2, 3, 71, 563, 739, 8999, 78250283842123]
    (prCons pc0 (prCons pc1 (prCons pc19 (prCons pc102 (prCons pc127 (prCons pc529 (prCons pc1716 prNil))))))) (by decide +kernel)
private theorem pc1817 : Nat.Prime 259719921349564970642914897 :=
  lower_lucas _ 88 5 [2, 3, 11, 23, 47, 3299, 7253, 1597961, 11900891]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc8 (prCons pc14 (prCons pc344 (prCons pc495 (prCons pc1104 (prCons pc1247 prNil))))))))) (by decide +kernel)
private theorem pc1818 : Nat.Prime 267421262629894368544497857 :=
  lower_lucas _ 88 3 [2, 19, 317, 693750162475859124773]
    (prCons pc0 (prCons pc7 (prCons pc65 (prCons pc1783 prNil)))) (by decide +kernel)
private theorem pc1819 : Nat.Prime 367641020543461575680904647 :=
  lower_lucas _ 89 5 [2, 23, 174017, 261223, 175817880893411]
    (prCons pc0 (prCons pc8 (prCons pc924 (prCons pc966 (prCons pc1723 prNil))))) (by decide +kernel)
private theorem pc1820 : Nat.Prime 424422408097079439690957049 :=
  lower_lucas _ 89 13 [2, 3, 7, 280702650857856772282379]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc1795 prNil)))) (by decide +kernel)
private theorem pc1821 : Nat.Prime 561189110820413715855745381 :=
  lower_lucas _ 89 2 [2, 3, 5, 23, 107, 1297, 5581, 17351, 10086688483]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc8 (prCons pc27 (prCons pc201 (prCons pc444 (prCons pc626 (prCons pc1562 prNil))))))))) (by decide +kernel)
private theorem pc1822 : Nat.Prime 852599345308088890164944587 :=
  lower_lucas _ 90 2 [2, 3, 19, 23, 65951, 2079557, 2370937434209]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc8 (prCons pc815 (prCons pc1120 (prCons pc1674 prNil))))))) (by decide +kernel)
private theorem pc1823 : Nat.Prime 1299376498251741287328386713 :=
  lower_lucas _ 91 10 [2, 3, 32211329, 560265483273042299]
    (prCons pc0 (prCons pc1 (prCons pc1305 (prCons pc1756 prNil)))) (by decide +kernel)
private theorem pc1824 : Nat.Prime 1911888041650773925378766051 :=
  lower_lucas _ 91 2 [2, 5, 31, 1063, 2161, 158581, 3386036030477]
    (prCons pc0 (prCons pc2 (prCons pc10 (prCons pc172 (prCons pc281 (prCons pc913 (prCons pc1680 prNil))))))) (by decide +kernel)
private theorem pc1825 : Nat.Prime 2216396644420456681314246233 :=
  lower_lucas _ 91 3 [2, 13, 347, 16150199011, 3802828951399]
    (prCons pc0 (prCons pc5 (prCons pc68 (prCons pc1575 (prCons pc1682 prNil))))) (by decide +kernel)
private theorem pc1826 : Nat.Prime 2888365263387697550354487883 :=
  lower_lucas _ 92 5 [2, 3, 17, 13093, 48871, 16022213, 2762097769]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc584 (prCons pc783 (prCons pc1267 (prCons pc1516 prNil))))))) (by decide +kernel)
private theorem pc1827 : Nat.Prime 2976424017158670552709633393 :=
  lower_lucas _ 92 11 [2, 3, 767203, 291034987, 277714188989]
    (prCons pc0 (prCons pc1 (prCons pc1050 (prCons pc1423 (prCons pc1637 prNil))))) (by decide +kernel)
private theorem pc1828 : Nat.Prime 3206286708177423097423442549 :=
  lower_lucas _ 92 2 [2, 109, 19603, 31657, 6746281, 1756544443]
    (prCons pc0 (prCons pc28 (prCons pc644 (prCons pc719 (prCons pc1206 (prCons pc1497 prNil)))))) (by decide +kernel)
private theorem pc1829 : Nat.Prime 4178500874607109628598578531 :=
  lower_lucas _ 92 2 [2, 5, 7, 59, 6412637873, 157773380192497]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc16 (prCons pc1546 (prCons pc1722 prNil)))))) (by decide +kernel)
private theorem pc1830 : Nat.Prime 4685029848629918023627868681 :=
  lower_lucas _ 92 6 [2, 5, 7, 139, 168732992221, 713410541749]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc33 (prCons pc1633 (prCons pc1656 prNil)))))) (by decide +kernel)
private theorem pc1831 : Nat.Prime 5422800046193306232195269083 :=
  lower_lucas _ 93 13 [2, 3, 7, 97, 1331075121795116895482393]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc24 (prCons pc1800 prNil))))) (by decide +kernel)
private theorem pc1832 : Nat.Prime 5534418531788041724520861623 :=
  lower_lucas _ 93 5 [2, 331, 2613521, 2682569, 1192441586969]
    (prCons pc0 (prCons pc66 (prCons pc1130 (prCons pc1131 (prCons pc1663 prNil))))) (by decide +kernel)
private theorem pc1833 : Nat.Prime 6629956186556949780048864449 :=
  lower_lucas _ 93 3 [2, 11, 29, 47, 8575530017, 27783258143]
    (prCons pc0 (prCons pc4 (prCons pc9 (prCons pc14 (prCons pc1557 (prCons pc1594 prNil)))))) (by decide +kernel)
private theorem pc1834 : Nat.Prime 9451998058735622125187402059 :=
  lower_lucas _ 93 2 [2, 3, 1151, 7727, 2398561019, 8205269629]
    (prCons pc0 (prCons pc1 (prCons pc182 (prCons pc507 (prCons pc1513 (prCons pc1555 prNil)))))) (by decide +kernel)
private theorem pc1835 : Nat.Prime 20572817682397975742925492983 :=
  lower_lucas _ 95 5 [2, 17, 349, 1733761813787120827821127]
    (prCons pc0 (prCons pc6 (prCons pc69 (prCons pc1801 prNil)))) (by decide +kernel)
private theorem pc1836 : Nat.Prime 20991112330607086921342865183 :=
  lower_lucas _ 95 10 [2, 11, 43, 22189336501698823384083367]
    (prCons pc0 (prCons pc4 (prCons pc13 (prCons pc1807 prNil)))) (by decide +kernel)
private theorem pc1837 : Nat.Prime 29710376507738743410561862637 :=
  lower_lucas _ 95 3 [2, 7, 1409, 753076561587213408966893]
    (prCons pc0 (prCons pc3 (prCons pc211 (prCons pc1798 prNil)))) (by decide +kernel)
private theorem pc1838 : Nat.Prime 33510149346057180871173421481 :=
  lower_lucas _ 95 3 [2, 5, 1383783607, 605408048927283991]
    (prCons pc0 (prCons pc2 (prCons pc1485 (prCons pc1757 prNil)))) (by decide +kernel)
private theorem pc1839 : Nat.Prime 72791266875082184197753659877 :=
  lower_lucas _ 96 2 [2, 3, 830224770919, 7306381499003317]
    (prCons pc0 (prCons pc1 (prCons pc1659 (prCons pc1738 prNil)))) (by decide +kernel)
private theorem pc1840 : Nat.Prime 73821345064893335211123361759 :=
  lower_lucas _ 96 6 [2, 3, 353737, 34781652783891862792189]
    (prCons pc0 (prCons pc1 (prCons pc994 (prCons pc1791 prNil)))) (by decide +kernel)
private theorem pc1841 : Nat.Prime 77641559576049425018191010047 :=
  lower_lucas _ 96 6 [2, 3, 11, 19, 867273752953, 7932279368837]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc7 (prCons pc1660 (prCons pc1693 prNil)))))) (by decide +kernel)
private theorem pc1842 : Nat.Prime 84521637364338493127487819391 :=
  lower_lucas _ 97 3 [2, 3, 5, 107, 307, 243911, 475214599, 739951633]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc27 (prCons pc62 (prCons pc958 (prCons pc1450 (prCons pc1461 prNil)))))))) (by decide +kernel)
private theorem pc1843 : Nat.Prime 125557557071476786442531448611 :=
  lower_lucas _ 97 2 [2, 5, 13, 39908291, 24201170681257259867]
    (prCons pc0 (prCons pc2 (prCons pc5 (prCons pc1317 (prCons pc1775 prNil))))) (by decide +kernel)
private theorem pc1844 : Nat.Prime 140550895458897540708836060431 :=
  lower_lucas _ 97 12 [2, 3, 5, 4685029848629918023627868681]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc1830 prNil)))) (by decide +kernel)
private theorem pc1845 : Nat.Prime 154888194586434185576185725157 :=
  lower_lucas _ 97 2 [2, 3, 23, 561189110820413715855745381]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc1821 prNil)))) (by decide +kernel)
private theorem pc1846 : Nat.Prime 334488955201387953375322734503 :=
  lower_lucas _ 99 5 [2, 11, 107, 14159, 3050833, 5327843, 617408903]
    (prCons pc0 (prCons pc4 (prCons pc27 (prCons pc603 (prCons pc1143 (prCons pc1185 (prCons pc1454 prNil))))))) (by decide +kernel)
private theorem pc1847 : Nat.Prime 497809283191877367206322432257 :=
  lower_lucas _ 99 3 [2, 7, 17497, 37191169, 426895487936551]
    (prCons pc0 (prCons pc3 (prCons pc629 (prCons pc1314 (prCons pc1726 prNil))))) (by decide +kernel)
private theorem pc1848 : Nat.Prime 502526348648153546588450623817 :=
  lower_lucas _ 99 3 [2, 7900609, 29027249, 273906540835897]
    (prCons pc0 (prCons pc1218 (prCons pc1299 (prCons pc1724 prNil)))) (by decide +kernel)
private theorem pc1849 : Nat.Prime 619552778345736742304742900629 :=
  lower_lucas _ 99 2 [2, 154888194586434185576185725157]
    (prCons pc0 (prCons pc1845 prNil)) (by decide +kernel)
private theorem pc1850 : Nat.Prime 737500806282289647578556595289 :=
  lower_lucas _ 100 6 [2, 17, 5422800046193306232195269083]
    (prCons pc0 (prCons pc6 (prCons pc1831 prNil))) (by decide +kernel)
private theorem pc1851 : Nat.Prime 756751699007576758192875825347 :=
  lower_lucas _ 100 2 [2, 131, 2888365263387697550354487883]
    (prCons pc0 (prCons pc31 (prCons pc1826 prNil))) (by decide +kernel)
private theorem pc1852 : Nat.Prime 1005717409646847756392171315863 :=
  lower_lucas _ 100 5 [2, 3, 43, 1299376498251741287328386713]
    (prCons pc0 (prCons pc1 (prCons pc13 (prCons pc1823 prNil)))) (by decide +kernel)
private theorem pc1853 : Nat.Prime 5204550720348878112012459418139 :=
  lower_lucas _ 103 2 [2, 56433617, 46112149079057595333757]
    (prCons pc0 (prCons pc1340 (prCons pc1792 prNil))) (by decide +kernel)
private theorem pc1854 : Nat.Prime 7862889828316962037269020476759 :=
  lower_lucas _ 103 3 [2, 3, 389, 2039, 175030043039, 9439554831197]
    (prCons pc0 (prCons pc1 (prCons pc76 (prCons pc273 (prCons pc1635 (prCons pc1695 prNil)))))) (by decide +kernel)
private theorem pc1855 : Nat.Prime 14653116943335557431896406915477 :=
  lower_lucas _ 104 2 [2, 3, 6397, 63628423667932700362567553]
    (prCons pc0 (prCons pc1 (prCons pc475 (prCons pc1811 prNil)))) (by decide +kernel)
private theorem pc1856 : Nat.Prime 33745767317615190090899126684279 :=
  lower_lucas _ 105 13 [2, 19, 59, 34183, 140263, 3139282513055056171]
    (prCons pc0 (prCons pc7 (prCons pc16 (prCons pc732 (prCons pc900 (prCons pc1767 prNil)))))) (by decide +kernel)
private theorem pc1857 : Nat.Prime 37572536546553051245073755184377 :=
  lower_lucas _ 105 3 [2, 3119, 6441511, 3377493709, 69212231587]
    (prCons pc0 (prCons pc335 (prCons pc1203 (prCons pc1526 (prCons pc1613 prNil))))) (by decide +kernel)
private theorem pc1858 : Nat.Prime 61891249113358265460709870055479 :=
  lower_lucas _ 106 6 [2, 3, 2731, 4451229244523, 31427698026563]
    (prCons pc0 (prCons pc1 (prCons pc316 (prCons pc1684 (prCons pc1712 prNil))))) (by decide +kernel)
private theorem pc1859 : Nat.Prime 67508308330873554667616710273211 :=
  lower_lucas _ 106 2 [2, 5, 13397, 978947, 16581352727, 31043489297]
    (prCons pc0 (prCons pc2 (prCons pc589 (prCons pc1066 (prCons pc1577 (prCons pc1595 prNil)))))) (by decide +kernel)
private theorem pc1860 : Nat.Prime 112023531914315466082053616963729 :=
  lower_lucas _ 107 11 [2, 3, 7, 167, 2890061, 6250636913, 110515255183]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc38 (prCons pc1135 (prCons pc1545 (prCons pc1625 prNil))))))) (by decide +kernel)
private theorem pc1861 : Nat.Prime 128981725978496163809914349561993 :=
  lower_lucas _ 107 3 [2, 7, 59, 181, 971, 4096621, 7745804185707209]
    (prCons pc0 (prCons pc3 (prCons pc16 (prCons pc41 (prCons pc158 (prCons pc1173 (prCons pc1739 prNil))))))) (by decide +kernel)
private theorem pc1862 : Nat.Prime 144823306989146076920472669484273 :=
  lower_lucas _ 107 5 [2, 3, 1005717409646847756392171315863]
    (prCons pc0 (prCons pc1 (prCons pc1852 prNil))) (by decide +kernel)
private theorem pc1863 : Nat.Prime 158431535785510869126840324717077 :=
  lower_lucas _ 107 2 [2, 253904029, 155995492085624672311561]
    (prCons pc0 (prCons pc1416 (prCons pc1794 prNil))) (by decide +kernel)
private theorem pc1864 : Nat.Prime 211703101424007380352189332227039 :=
  lower_lucas _ 108 3 [2, 3, 7, 59, 92440899511, 924191043943178911]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc16 (prCons pc1623 (prCons pc1762 prNil)))))) (by decide +kernel)
private theorem pc1865 : Nat.Prime 231218678876786015213339555226997 :=
  lower_lucas _ 108 5 [2, 3, 7, 21613, 207593747, 613499634095436479]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc661 (prCons pc1405 (prCons pc1758 prNil)))))) (by decide +kernel)
private theorem pc1866 : Nat.Prime 453072590942920676230407515269397 :=
  lower_lucas _ 109 2 [2, 423557, 267421262629894368544497857]
    (prCons pc0 (prCons pc1010 (prCons pc1818 prNil))) (by decide +kernel)
private theorem pc1867 : Nat.Prime 492877284131212592156961920266613 :=
  lower_lucas _ 109 2 [2, 208697, 281489471, 2097492663018474619]
    (prCons pc0 (prCons pc944 (prCons pc1420 (prCons pc1764 prNil)))) (by decide +kernel)
private theorem pc1868 : Nat.Prime 540494001909868938437550326756737 :=
  lower_lucas _ 109 15 [2, 3, 16007, 87932558462357116293774847]
    (prCons pc0 (prCons pc1 (prCons pc619 (prCons pc1813 prNil)))) (by decide +kernel)
private theorem pc1869 : Nat.Prime 720847795612863734625331584211733 :=
  lower_lucas _ 110 2 [2, 11, 3203, 147640763, 3149451997729754557]
    (prCons pc0 (prCons pc4 (prCons pc341 (prCons pc1384 (prCons pc1768 prNil))))) (by decide +kernel)
private theorem pc1870 : Nat.Prime 726653100145230028366899602039383 :=
  lower_lucas _ 110 5 [2, 3, 241, 502526348648153546588450623817]
    (prCons pc0 (prCons pc1 (prCons pc52 (prCons pc1848 prNil)))) (by decide +kernel)
private theorem pc1871 : Nat.Prime 726748008480820527030372540211969 :=
  lower_lucas _ 110 14 [2, 3, 13, 72791266875082184197753659877]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc1839 prNil)))) (by decide +kernel)
private theorem pc1872 : Nat.Prime 752520095299354349925389086261583 :=
  lower_lucas _ 110 5 [2, 211, 43936853, 48518203, 836511655343659]
    (prCons pc0 (prCons pc46 (prCons pc1325 (prCons pc1333 (prCons pc1730 prNil))))) (by decide +kernel)
private theorem pc1873 : Nat.Prime 2227919642844158743348741443239897 :=
  lower_lucas _ 111 3 [2, 92867, 173801297, 17254211063396975513]
    (prCons pc0 (prCons pc853 (prCons pc1396 (prCons pc1773 prNil)))) (by decide +kernel)
private theorem pc1874 : Nat.Prime 2835348949896689296039901831474863 :=
  lower_lucas _ 112 10 [2, 3, 7, 67508308330873554667616710273211]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc1859 prNil)))) (by decide +kernel)
private theorem pc1875 : Nat.Prime 6600657864945504641740296343729747 :=
  lower_lucas _ 113 2 [2, 3, 6257, 62497, 20682769, 136019747654818691]
    (prCons pc0 (prCons pc1 (prCons pc468 (prCons pc806 (prCons pc1280 (prCons pc1748 prNil)))))) (by decide +kernel)
private theorem pc1876 : Nat.Prime 7080302365022520650432713714253867 :=
  lower_lucas _ 113 2 [2, 617, 375523, 15279181968676849374456463]
    (prCons pc0 (prCons pc111 (prCons pc1001 (prCons pc1806 prNil)))) (by decide +kernel)
private theorem pc1877 : Nat.Prime 16984650304998655003678836996039191 :=
  lower_lucas _ 114 13 [2, 5, 11, 457, 3159181, 55638589, 1922193515929133]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc87 (prCons pc1149 (prCons pc1339 (prCons pc1732 prNil))))))) (by decide +kernel)
private theorem pc1878 : Nat.Prime 19766261380595553571103465969084759 :=
  lower_lucas _ 114 7 [2, 13, 1061, 1949, 367641020543461575680904647]
    (prCons pc0 (prCons pc5 (prCons pc171 (prCons pc264 (prCons pc1819 prNil))))) (by decide +kernel)
private theorem pc1879 : Nat.Prime 30565258071757768137698739484862741 :=
  lower_lucas _ 115 2 [2, 5, 255511, 13849655177, 431866492059036271]
    (prCons pc0 (prCons pc2 (prCons pc964 (prCons pc1572 (prCons pc1754 prNil))))) (by decide +kernel)
private theorem pc1880 : Nat.Prime 48623961806975361900808618666684211 :=
  lower_lucas _ 116 6 [2, 5, 677, 1019647, 566435749483, 12435440444573]
    (prCons pc0 (prCons pc2 (prCons pc120 (prCons pc1072 (prCons pc1652 (prCons pc1701 prNil)))))) (by decide +kernel)
private theorem pc1881 : Nat.Prime 56945808384103682841806632749101539 :=
  lower_lucas _ 116 10 [2, 3, 19, 307, 1429, 214007, 12483561953, 426206243009]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc62 (prCons pc214 (prCons pc946 (prCons pc1568 (prCons pc1645 prNil)))))))) (by decide +kernel)
private theorem pc1882 : Nat.Prime 105051434142812086269962313296367803 :=
  lower_lucas _ 117 2 [2, 13, 17, 7369, 37171, 6054283, 143319141234971593]
    (prCons pc0 (prCons pc5 (prCons pc6 (prCons pc496 (prCons pc745 (prCons pc1197 (prCons pc1749 prNil))))))) (by decide +kernel)
private theorem pc1883 : Nat.Prime 110572559191207294716011632735133209 :=
  lower_lucas _ 117 11 [2, 3, 22374489114983, 205912633027009093399]
    (prCons pc0 (prCons pc1 (prCons pc1708 (prCons pc1778 prNil)))) (by decide +kernel)
private theorem pc1884 : Nat.Prime 116084073745726686126559067685932083 :=
  lower_lucas _ 117 5 [2, 3, 59, 191, 197, 3037, 43541, 65906248853970475787]
    (prCons pc0 (prCons pc1 (prCons pc16 (prCons pc42 (prCons pc44 (prCons pc332 (prCons pc767 (prCons pc1777 prNil)))))))) (by decide +kernel)
private theorem pc1885 : Nat.Prime 142245496101107342055001633225588199 :=
  lower_lucas _ 117 7 [2, 59, 89, 467551883, 2712575179, 10679598272857]
    (prCons pc0 (prCons pc16 (prCons pc23 (prCons pc1448 (prCons pc1515 (prCons pc1696 prNil)))))) (by decide +kernel)
private theorem pc1886 : Nat.Prime 163542056333719522271758726137662401 :=
  lower_lucas _ 117 13 [2, 3, 5, 347, 2647, 37094096776614673497973057]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc68 (prCons pc308 (prCons pc1809 prNil)))))) (by decide +kernel)
private theorem pc1887 : Nat.Prime 173388091688093714565836259372989773 :=
  lower_lucas _ 118 2 [2, 3, 5051, 183271111, 1485613243, 1167396449383]
    (prCons pc0 (prCons pc1 (prCons pc427 (prCons pc1399 (prCons pc1487 (prCons pc1662 prNil)))))) (by decide +kernel)
private theorem pc1888 : Nat.Prime 272222772583506037434021505657290521 :=
  lower_lucas _ 118 3 [2, 5, 617, 1993, 5534418531788041724520861623]
    (prCons pc0 (prCons pc2 (prCons pc111 (prCons pc267 (prCons pc1832 prNil))))) (by decide +kernel)
private theorem pc1889 : Nat.Prime 291531425681941839071942100124031753 :=
  lower_lucas _ 118 3 [2, 5496481, 6629956186556949780048864449]
    (prCons pc0 (prCons pc1188 (prCons pc1833 prNil))) (by decide +kernel)
private theorem pc1890 : Nat.Prime 343930067410457157750902905021554493 :=
  lower_lucas _ 119 5 [2, 3, 41, 197, 1601, 2216396644420456681314246233]
    (prCons pc0 (prCons pc1 (prCons pc12 (prCons pc44 (prCons pc235 (prCons pc1825 prNil)))))) (by decide +kernel)
private theorem pc1891 : Nat.Prime 839952442293537364683238019994040043 :=
  lower_lucas _ 120 2 [2, 23, 163, 112023531914315466082053616963729]
    (prCons pc0 (prCons pc8 (prCons pc37 (prCons pc1860 prNil)))) (by decide +kernel)
private theorem pc1892 : Nat.Prime 1004548461657097603472651238091696489 :=
  lower_lucas _ 120 13 [2, 3, 7, 107, 757, 73821345064893335211123361759]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc27 (prCons pc130 (prCons pc1840 prNil)))))) (by decide +kernel)
private theorem pc1893 : Nat.Prime 1097750226880369162492969295238611963 :=
  lower_lucas _ 120 2 [2, 13, 2447, 46822367399, 368504545978715801129]
    (prCons pc0 (prCons pc5 (prCons pc299 (prCons pc1606 (prCons pc1781 prNil))))) (by decide +kernel)
private theorem pc1894 : Nat.Prime 1476463849045586920902534192831149033 :=
  lower_lucas _ 121 3 [2, 248350520060373949, 743135070084944321]
    (prCons pc0 (prCons pc1751 (prCons pc1760 prNil))) (by decide +kernel)
private theorem pc1895 : Nat.Prime 1798614354201995050182009738380802263 :=
  lower_lucas _ 121 5 [2, 7, 281, 50839, 147647, 16295803, 3737716064677607]
    (prCons pc0 (prCons pc3 (prCons pc59 (prCons pc787 (prCons pc904 (prCons pc1270 (prCons pc1735 prNil))))))) (by decide +kernel)
private theorem pc1896 : Nat.Prime 2060354090780497720699571819903276183 :=
  lower_lucas _ 121 5 [2, 7, 163, 128981725978496163809914349561993]
    (prCons pc0 (prCons pc3 (prCons pc37 (prCons pc1861 prNil)))) (by decide +kernel)
private theorem pc1897 : Nat.Prime 2367221532558104222974146523018202447 :=
  lower_lucas _ 121 7 [2, 11, 216149, 497809283191877367206322432257]
    (prCons pc0 (prCons pc4 (prCons pc949 (prCons pc1847 prNil)))) (by decide +kernel)
private theorem pc1898 : Nat.Prime 3170693019826919895405387784069164041 :=
  lower_lucas _ 122 3 [2, 5, 1525863197039, 51949169263335328864259]
    (prCons pc0 (prCons pc2 (prCons pc1670 (prCons pc1793 prNil)))) (by decide +kernel)
private theorem pc1899 : Nat.Prime 3983528335718147905359927416078388889 :=
  lower_lucas _ 122 7 [2, 3, 11, 107357, 140550895458897540708836060431]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc874 (prCons pc1844 prNil))))) (by decide +kernel)
private theorem pc1900 : Nat.Prime 7448399900346300898302796490822474063 :=
  lower_lucas _ 123 5 [2, 13, 829, 23891537081, 14464086680161133515063]
    (prCons pc0 (prCons pc5 (prCons pc141 (prCons pc1591 (prCons pc1789 prNil))))) (by decide +kernel)
private theorem pc1901 : Nat.Prime 8510474122609899216160886606985033193 :=
  lower_lucas _ 123 7 [2, 3, 13, 439, 1311043, 1807900511, 26214596519809153]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc84 (prCons pc1088 (prCons pc1499 (prCons pc1743 prNil))))))) (by decide +kernel)
private theorem pc1902 : Nat.Prime 10045484616570976034726512380916964891 :=
  lower_lucas _ 123 2 [2, 5, 1004548461657097603472651238091696489]
    (prCons pc0 (prCons pc2 (prCons pc1892 prNil))) (by decide +kernel)
private theorem pc1903 : Nat.Prime 25698569981599091020729057999142795419 :=
  lower_lucas _ 125 7 [2, 3, 61, 613, 269879, 424422408097079439690957049]
    (prCons pc0 (prCons pc1 (prCons pc17 (prCons pc110 (prCons pc968 (prCons pc1820 prNil)))))) (by decide +kernel)
private theorem pc1904 : Nat.Prime 30235781084019610288087342796565334867 :=
  lower_lucas _ 125 2 [2, 3, 15435530924064761, 326473826661840773051]
    (prCons pc0 (prCons pc1 (prCons pc1742 (prCons pc1780 prNil)))) (by decide +kernel)
private theorem pc1905 : Nat.Prime 43549401603116325939618196812577397401 :=
  lower_lucas _ 126 11 [2, 3, 5, 17, 181, 7862889828316962037269020476759]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc6 (prCons pc41 (prCons pc1854 prNil)))))) (by decide +kernel)
private theorem pc1906 : Nat.Prime 46854846244715523787618309295463224713 :=
  lower_lucas _ 126 5 [2, 3, 7, 563, 1481, 334488955201387953375322734503]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc102 (prCons pc220 (prCons pc1846 prNil)))))) (by decide +kernel)
private theorem pc1907 : Nat.Prime 73534387122296697950616772127977402069 :=
  lower_lucas _ 126 6 [2, 3, 937, 726653100145230028366899602039383]
    (prCons pc0 (prCons pc1 (prCons pc153 (prCons pc1870 prNil)))) (by decide +kernel)
private theorem pc1908 : Nat.Prime 76984312709513609267231299161607459213 :=
  lower_lucas _ 126 2 [2, 3, 37, 173388091688093714565836259372989773]
    (prCons pc0 (prCons pc1 (prCons pc11 (prCons pc1887 prNil)))) (by decide +kernel)
private theorem pc1909 : Nat.Prime 84789611070997084290614863952956788391 :=
  lower_lucas _ 126 3 [2, 3, 5, 17, 149, 6007, 27527, 2249305416805932106041683]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc6 (prCons pc34 (prCons pc461 (prCons pc698 (prCons pc1802 prNil)))))))) (by decide +kernel)
private theorem pc1910 : Nat.Prime 90210317353322476217754700828372899701 :=
  lower_lucas _ 127 2 [2, 5, 2687, 53949859, 6222977492730339643373609]
    (prCons pc0 (prCons pc2 (prCons pc311 (prCons pc1337 (prCons pc1805 prNil))))) (by decide +kernel)
private theorem pc1911 : Nat.Prime 115390704626087523290971618968626563729 :=
  lower_lucas _ 127 7 [2, 3, 251, 443, 3313, 7937, 9157, 17957179, 555572177621]
    (prCons pc0 (prCons pc1 (prCons pc53 (prCons pc85 (prCons pc346 (prCons pc508 (prCons pc531 (prCons pc1276 (prCons pc1651 prNil))))))))) (by decide +kernel)
private theorem pc1912 : Nat.Prime 149214048647136037213815148741944994163 :=
  lower_lucas _ 127 2 [2, 287259536873, 259719921349564970642914897]
    (prCons pc0 (prCons pc1638 (prCons pc1817 prNil))) (by decide +kernel)
private theorem pc1913 : Nat.Prime 236866588726777536840673121638319292127 :=
  lower_lucas _ 128 3 [2, 3, 47, 839952442293537364683238019994040043]
    (prCons pc0 (prCons pc1 (prCons pc14 (prCons pc1891 prNil)))) (by decide +kernel)
private theorem pc1914 : Nat.Prime 320433832320371146239525318257427295343 :=
  lower_lucas _ 128 5 [2, 59, 1715892323, 15654553379, 101094061201806157]
    (prCons pc0 (prCons pc16 (prCons pc1494 (prCons pc1574 (prCons pc1746 prNil))))) (by decide +kernel)
private theorem pc1915 : Nat.Prime 324419888667002202696778130444880835207 :=
  lower_lucas _ 128 3 [2, 3, 163, 110572559191207294716011632735133209]
    (prCons pc0 (prCons pc1 (prCons pc37 (prCons pc1883 prNil)))) (by decide +kernel)
private theorem pc1916 : Nat.Prime 672563214099529992621092285859889165997 :=
  lower_lucas _ 129 2 [2, 131, 135301, 1319286863, 2972264621, 2419212993623]
    (prCons pc0 (prCons pc31 (prCons pc896 (prCons pc1482 (prCons pc1520 (prCons pc1675 prNil)))))) (by decide +kernel)
private theorem pc1917 : Nat.Prime 756419534574528777876732677788122778969 :=
  lower_lucas _ 130 29 [2, 3, 490591, 6175853, 9230633, 96413957, 11688629039]
    (prCons pc0 (prCons pc1 (prCons pc1023 (prCons pc1199 (prCons pc1230 (prCons pc1362 (prCons pc1566 prNil))))))) (by decide +kernel)
private theorem pc1918 : Nat.Prime 973766073032169447146509611801887607517 :=
  lower_lucas _ 130 2 [2, 3, 3865787171, 20991112330607086921342865183]
    (prCons pc0 (prCons pc1 (prCons pc1531 (prCons pc1836 prNil)))) (by decide +kernel)
private theorem pc1919 : Nat.Prime 1921637774971410882817119751413320526671 :=
  lower_lucas _ 131 7 [2, 5, 6287, 30565258071757768137698739484862741]
    (prCons pc0 (prCons pc2 (prCons pc469 (prCons pc1879 prNil)))) (by decide +kernel)
private theorem pc1920 : Nat.Prime 1921933850588492004819795235995961245901 :=
  lower_lucas _ 131 14 [2, 3, 5, 7, 11, 113, 373, 5630039, 704324303, 3386396203739]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc4 (prCons pc29 (prCons pc73 (prCons pc1193 (prCons pc1458 (prCons pc1681 prNil)))))))))) (by decide +kernel)
private theorem pc1921 : Nat.Prime 4292975952181512262792456676798005400647 :=
  lower_lucas _ 132 6 [2, 3, 17, 53, 3643, 4007, 75078490699, 724583378312142259]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc15 (prCons pc370 (prCons pc387 (prCons pc1619 (prCons pc1759 prNil)))))))) (by decide +kernel)
private theorem pc1922 : Nat.Prime 11121078048644176872505344026969346003077 :=
  lower_lucas _ 134 2 [2, 57179, 48623961806975361900808618666684211]
    (prCons pc0 (prCons pc801 (prCons pc1880 prNil))) (by decide +kernel)
private theorem pc1923 : Nat.Prime 11574707367155083756909727366129676584383 :=
  lower_lucas _ 134 3 [2, 3, 277, 38307881, 249380988768112509456630689]
    (prCons pc0 (prCons pc1 (prCons pc58 (prCons pc1316 (prCons pc1815 prNil))))) (by decide +kernel)
private theorem pc1924 : Nat.Prime 13606903965123647214685796523827246401057 :=
  lower_lucas _ 134 10 [2, 3, 11, 53, 71, 4643, 737500806282289647578556595289]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc15 (prCons pc19 (prCons pc413 (prCons pc1850 prNil))))))) (by decide +kernel)
private theorem pc1925 : Nat.Prime 20176896422985899778632768575796674979911 :=
  lower_lucas _ 134 3 [2, 3, 5, 672563214099529992621092285859889165997]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc1916 prNil)))) (by decide +kernel)
private theorem pc1926 : Nat.Prime 42744041427037305103564610865005083253269 :=
  lower_lucas _ 135 2 [2, 3, 525937, 752520095299354349925389086261583]
    (prCons pc0 (prCons pc1 (prCons pc1030 (prCons pc1872 prNil)))) (by decide +kernel)
private theorem pc1927 : Nat.Prime 57462829510135138971171751334582973854927 :=
  lower_lucas _ 136 5 [2, 7, 79, 286367, 467237, 8586959, 57060931, 792489361681]
    (prCons pc0 (prCons pc3 (prCons pc21 (prCons pc974 (prCons pc1021 (prCons pc1224 (prCons pc1344 (prCons pc1658 prNil)))))))) (by decide +kernel)
private theorem pc1928 : Nat.Prime 58831144063920121727454207213924626620861 :=
  lower_lucas _ 136 6 [2, 3, 5, 1423, 6577, 2600089, 51786209, 259358038671717437]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc212 (prCons pc480 (prCons pc1129 (prCons pc1336 (prCons pc1752 prNil)))))))) (by decide +kernel)
private theorem pc1929 : Nat.Prime 70665430122450426649823525567600883166331 :=
  lower_lucas _ 136 10 [2, 5, 41, 7013, 209401, 48715857019, 2409185344647505279]
    (prCons pc0 (prCons pc2 (prCons pc12 (prCons pc489 (prCons pc945 (prCons pc1609 (prCons pc1765 prNil))))))) (by decide +kernel)
private theorem pc1930 : Nat.Prime 86880907686831059986785505635502443854857 :=
  lower_lucas _ 136 5 [2, 3, 809, 17926354679, 249616104540893116128350629]
    (prCons pc0 (prCons pc1 (prCons pc136 (prCons pc1580 (prCons pc1816 prNil))))) (by decide +kernel)
private theorem pc1931 : Nat.Prime 307786488373528372538932383710899352218621 :=
  lower_lucas _ 138 2 [2, 3, 5, 7, 443, 1297, 4229, 33510149346057180871173421481]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc85 (prCons pc201 (prCons pc398 (prCons pc1838 prNil)))))))) (by decide +kernel)
private theorem pc1932 : Nat.Prime 390141377536465263070181626243394197247537 :=
  lower_lucas _ 139 3 [2, 29041277, 2846234189, 294995703111315517372507]
    (prCons pc0 (prCons pc1300 (prCons pc1517 (prCons pc1796 prNil)))) (by decide +kernel)
private theorem pc1933 : Nat.Prime 471760962338618007529949738111220616770011 :=
  lower_lucas _ 139 10 [2, 5, 241, 683, 1979, 144823306989146076920472669484273]
    (prCons pc0 (prCons pc2 (prCons pc52 (prCons pc121 (prCons pc266 (prCons pc1862 prNil)))))) (by decide +kernel)
private theorem pc1934 : Nat.Prime 517849328086587329984046488475217698764273 :=
  lower_lucas _ 139 3 [2, 1361, 33735329, 3280603639, 214875349954269279337]
    (prCons pc0 (prCons pc206 (prCons pc1308 (prCons pc1524 (prCons pc1779 prNil))))) (by decide +kernel)
private theorem pc1935 : Nat.Prime 536718238079411543559592088822216470515031 :=
  lower_lucas _ 139 12 [2, 3, 5, 211, 84789611070997084290614863952956788391]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc46 (prCons pc1909 prNil))))) (by decide +kernel)
private theorem pc1936 : Nat.Prime 683036892614608200666795504578187715346699 :=
  lower_lucas _ 139 2 [2, 53, 199, 152953, 211703101424007380352189332227039]
    (prCons pc0 (prCons pc15 (prCons pc45 (prCons pc908 (prCons pc1864 prNil))))) (by decide +kernel)
private theorem pc1937 : Nat.Prime 2871991913848989467248383063981553214437313 :=
  lower_lucas _ 142 3 [2, 283244579, 158431535785510869126840324717077]
    (prCons pc0 (prCons pc1421 (prCons pc1863 prNil))) (by decide +kernel)
private theorem pc1938 : Nat.Prime 4412092329172208581126939319374760828857811 :=
  lower_lucas _ 142 2 [2, 5, 163, 47533, 56945808384103682841806632749101539]
    (prCons pc0 (prCons pc2 (prCons pc37 (prCons pc777 (prCons pc1881 prNil))))) (by decide +kernel)
private theorem pc1939 : Nat.Prime 5492514215052368194909958383342028724124439 :=
  lower_lucas _ 142 7 [2, 953, 5231, 21183757619, 26005222538901459390151807]
    (prCons pc0 (prCons pc156 (prCons pc434 (prCons pc1587 (prCons pc1808 prNil))))) (by decide +kernel)
private theorem pc1940 : Nat.Prime 8146946875361107979058641212912066924415819 :=
  lower_lucas _ 143 6 [2, 7, 101107, 1377416011, 4178500874607109628598578531]
    (prCons pc0 (prCons pc3 (prCons pc865 (prCons pc1484 (prCons pc1829 prNil))))) (by decide +kernel)
private theorem pc1941 : Nat.Prime 9285730724075222888486873400366810005339147 :=
  lower_lucas _ 143 2 [2, 8747, 238247, 2227919642844158743348741443239897]
    (prCons pc0 (prCons pc523 (prCons pc957 (prCons pc1873 prNil)))) (by decide +kernel)
private theorem pc1942 : Nat.Prime 16414550485884447871398966873764698715394647 :=
  lower_lucas _ 144 5 [2, 13, 1861, 37307, 49590941, 315291143, 363793733, 1598636087]
    (prCons pc0 (prCons pc5 (prCons pc254 (prCons pc746 (prCons pc1334 (prCons pc1428 (prCons pc1435 (prCons pc1492 prNil)))))))) (by decide +kernel)
private theorem pc1943 : Nat.Prime 32543171876625166052992291936993255752220199 :=
  lower_lucas _ 145 7 [2, 482181536581, 33745767317615190090899126684279]
    (prCons pc0 (prCons pc1648 (prCons pc1856 prNil))) (by decide +kernel)
private theorem pc1944 : Nat.Prime 43218949240662175697065478462057173421940293 :=
  lower_lucas _ 145 2 [2, 13, 23, 19031, 1886422863043, 1006566248081261146896919]
    (prCons pc0 (prCons pc5 (prCons pc8 (prCons pc639 (prCons pc1672 (prCons pc1799 prNil)))))) (by decide +kernel)
private theorem pc1945 : Nat.Prime 48034724046971647725353377787961036839419501 :=
  lower_lucas _ 146 10 [2, 3, 5, 257, 38851, 1000291, 3206286708177423097423442549]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc54 (prCons pc752 (prCons pc1070 (prCons pc1828 prNil))))))) (by decide +kernel)
private theorem pc1946 : Nat.Prime 50346257992740741496799863783867841176240169 :=
  lower_lucas _ 146 3 [2, 41, 173, 704269, 45781649, 2132138384149, 12906303027313]
    (prCons pc0 (prCons pc12 (prCons pc39 (prCons pc1047 (prCons pc1327 (prCons pc1673 (prCons pc1704 prNil))))))) (by decide +kernel)
private theorem pc1947 : Nat.Prime 53690752314122801419582109185442303996735627 :=
  lower_lucas _ 146 2 [2, 7, 13, 545804639, 540494001909868938437550326756737]
    (prCons pc0 (prCons pc3 (prCons pc5 (prCons pc1453 (prCons pc1868 prNil))))) (by decide +kernel)
private theorem pc1948 : Nat.Prime 70814637487611394270108842789115771286046421 :=
  lower_lucas _ 146 2 [2, 3, 5, 37, 379, 787, 7451, 11900690505811, 402020445467081429]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc11 (prCons pc74 (prCons pc134 (prCons pc497 (prCons pc1700 (prCons pc1753 prNil))))))))) (by decide +kernel)
private theorem pc1949 : Nat.Prime 133176207589029934328328776567920392178221143 :=
  lower_lucas _ 147 5 [2, 13, 17, 37, 2837, 16984650304998655003678836996039191]
    (prCons pc0 (prCons pc5 (prCons pc6 (prCons pc11 (prCons pc323 (prCons pc1877 prNil)))))) (by decide +kernel)
private theorem pc1950 : Nat.Prime 319272394637661258245387529635082509554401449 :=
  lower_lucas _ 148 3 [2, 7, 419, 13606903965123647214685796523827246401057]
    (prCons pc0 (prCons pc3 (prCons pc80 (prCons pc1924 prNil)))) (by decide +kernel)
private theorem pc1951 : Nat.Prime 452389059226733896738553854822244538787796449 :=
  lower_lucas _ 149 7 [2, 3, 3547, 3637, 12294991, 29710376507738743410561862637]
    (prCons pc0 (prCons pc1 (prCons pc362 (prCons pc369 (prCons pc1251 (prCons pc1837 prNil)))))) (by decide +kernel)
private theorem pc1952 : Nat.Prime 804659285856138917859568354460943929024582971 :=
  lower_lucas _ 150 2 [2, 3, 5, 11, 286513, 8510474122609899216160886606985033193]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc975 (prCons pc1901 prNil)))))) (by decide +kernel)
private theorem pc1953 : Nat.Prime 808924975102280137352293713833696289571814827 :=
  lower_lucas _ 150 11 [2, 3, 449, 11121078048644176872505344026969346003077]
    (prCons pc0 (prCons pc1 (prCons pc86 (prCons pc1922 prNil)))) (by decide +kernel)
private theorem pc1954 : Nat.Prime 820342718028001507010666569724834971373909527 :=
  lower_lucas _ 150 5 [2, 3, 373, 25015272001, 14653116943335557431896406915477]
    (prCons pc0 (prCons pc1 (prCons pc73 (prCons pc1592 (prCons pc1855 prNil))))) (by decide +kernel)
private theorem pc1955 : Nat.Prime 2794343109454475484193993805388421236940566781 :=
  lower_lucas _ 151 10 [2, 3, 5, 47, 104173, 3170693019826919895405387784069164041]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc14 (prCons pc870 (prCons pc1898 prNil)))))) (by decide +kernel)
private theorem pc1956 : Nat.Prime 4918210733578642052479762272193843868558984047 :=
  lower_lucas _ 152 3 [2, 3, 7, 181183, 227947, 2835348949896689296039901831474863]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc930 (prCons pc951 (prCons pc1874 prNil)))))) (by decide +kernel)
private theorem pc1957 : Nat.Prime 5668097437542654431591698578979402347051501119 :=
  lower_lucas _ 152 17 [2, 59, 48034724046971647725353377787961036839419501]
    (prCons pc0 (prCons pc16 (prCons pc1945 prNil))) (by decide +kernel)
private theorem pc1958 : Nat.Prime 6417246781666528449399164582005753749817584707 :=
  lower_lucas _ 153 2 [2, 7, 31, 163909, 90210317353322476217754700828372899701]
    (prCons pc0 (prCons pc3 (prCons pc10 (prCons pc915 (prCons pc1910 prNil))))) (by decide +kernel)
private theorem pc1959 : Nat.Prime 14233887280249963766434124121519851160051856891 :=
  lower_lucas _ 154 2 [2, 3, 5, 19, 46790789, 19766261380595553571103465969084759]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc7 (prCons pc1331 (prCons pc1878 prNil)))))) (by decide +kernel)
private theorem pc1960 : Nat.Prime 15286912165116057981129052339788426467521338961 :=
  lower_lucas _ 154 7 [2, 3, 5, 41, 517849328086587329984046488475217698764273]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc12 (prCons pc1934 prNil))))) (by decide +kernel)
private theorem pc1961 : Nat.Prime 40228941401234014789947033932277772675341748813 :=
  lower_lucas _ 155 2 [2, 3, 59, 149, 16811, 31147, 35401, 20572817682397975742925492983]
    (prCons pc0 (prCons pc1 (prCons pc16 (prCons pc34 (prCons pc622 (prCons pc714 (prCons pc738 (prCons pc1835 prNil)))))))) (by decide +kernel)
private theorem pc1962 : Nat.Prime 44994676449709000252702379076337899308027404289 :=
  lower_lucas _ 155 3 [2, 5492514215052368194909958383342028724124439]
    (prCons pc0 (prCons pc1939 prNil)) (by decide +kernel)
private theorem pc1963 : Nat.Prime 52378070427399026010805484609999362640082378419 :=
  lower_lucas _ 156 2 [2, 41, 163, 1901981, 2060354090780497720699571819903276183]
    (prCons pc0 (prCons pc12 (prCons pc37 (prCons pc1110 (prCons pc1896 prNil))))) (by decide +kernel)
private theorem pc1964 : Nat.Prime 92446688490632340157946327840352142632561819157 :=
  lower_lucas _ 157 2 [2, 3, 17, 431, 17053459, 10134207497, 6083894127879359122240603]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc82 (prCons pc1273 (prCons pc1563 (prCons pc1804 prNil))))))) (by decide +kernel)
private theorem pc1965 : Nat.Prime 124915900370075846432639225641336969885024906981 :=
  lower_lucas _ 157 2 [2, 3, 5, 19, 41, 98081, 43981073, 619552778345736742304742900629]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc7 (prCons pc12 (prCons pc860 (prCons pc1326 (prCons pc1849 prNil)))))))) (by decide +kernel)
private theorem pc1966 : Nat.Prime 191773897041197252109608754401690371838079929059 :=
  lower_lucas _ 158 2 [2, 3, 17, 39733, 54673, 6893221, 125557557071476786442531448611]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc756 (prCons pc795 (prCons pc1209 (prCons pc1843 prNil))))))) (by decide +kernel)
private theorem pc1967 : Nat.Prime 224184803357353798553277742356995960748410316581 :=
  lower_lucas _ 158 2 [2, 5, 7, 37463, 42744041427037305103564610865005083253269]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc747 (prCons pc1926 prNil))))) (by decide +kernel)
private theorem pc1968 : Nat.Prime 228305599561153325039328196316535082749331877167 :=
  lower_lucas _ 158 3 [2, 3, 13, 31, 43, 79, 7591, 97453, 37572536546553051245073755184377]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc10 (prCons pc13 (prCons pc21 (prCons pc502 (prCons pc857 (prCons pc1857 prNil))))))))) (by decide +kernel)
private theorem pc1969 : Nat.Prime 279068966497436367343811627515128006277490856889 :=
  lower_lucas _ 158 11 [2, 3, 31, 577, 87277, 7448399900346300898302796490822474063]
    (prCons pc0 (prCons pc1 (prCons pc10 (prCons pc104 (prCons pc850 (prCons pc1900 prNil)))))) (by decide +kernel)
private theorem pc1970 : Nat.Prime 284275503573749187783057179987004548408057179987 :=
  lower_lucas _ 158 2 [2, 3, 7, 1105568041, 291531425681941839071942100124031753]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc1471 (prCons pc1889 prNil))))) (by decide +kernel)
private theorem pc1971 : Nat.Prime 717710526387560526322966576794954552416316029189 :=
  lower_lucas _ 159 2 [2, 8892727, 20176896422985899778632768575796674979911]
    (prCons pc0 (prCons pc1226 (prCons pc1925 prNil))) (by decide +kernel)
private theorem pc1972 : Nat.Prime 911123959941118496498687460965944220499880387831 :=
  lower_lucas _ 160 6 [2, 3, 5, 17, 439812629, 3164519439871, 427868754594171343116229]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc6 (prCons pc1445 (prCons pc1679 (prCons pc1797 prNil))))))) (by decide +kernel)
private theorem pc1973 : Nat.Prime 1218362006945953282811220734703290381369479130027 :=
  lower_lucas _ 160 2 [2, 7, 1069, 701290517, 116084073745726686126559067685932083]
    (prCons pc0 (prCons pc3 (prCons pc173 (prCons pc1457 (prCons pc1884 prNil))))) (by decide +kernel)
private theorem pc1974 : Nat.Prime 1629153010634179111856118482093847704534307837187 :=
  lower_lucas _ 161 3 [2, 3, 13, 313, 169769, 30235781084019610288087342796565334867]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc64 (prCons pc921 (prCons pc1904 prNil)))))) (by decide +kernel)
private theorem pc1975 : Nat.Prime 3189929096035243028700555426324128407400701589173 :=
  lower_lucas _ 162 2 [2, 3, 367, 2660781833, 272222772583506037434021505657290521]
    (prCons pc0 (prCons pc1 (prCons pc72 (prCons pc1514 (prCons pc1888 prNil))))) (by decide +kernel)
private theorem pc1976 : Nat.Prime 3219615843076173765868676702492627955530488912369 :=
  lower_lucas _ 162 13 [2, 3, 251, 234947, 2510449, 453072590942920676230407515269397]
    (prCons pc0 (prCons pc1 (prCons pc53 (prCons pc956 (prCons pc1128 (prCons pc1866 prNil)))))) (by decide +kernel)
private theorem pc1977 : Nat.Prime 4678047420431091425887565937078390835892225272309 :=
  lower_lucas _ 162 6 [2, 3, 113, 409, 1499, 16361, 343930067410457157750902905021554493]
    (prCons pc0 (prCons pc1 (prCons pc29 (prCons pc79 (prCons pc224 (prCons pc620 (prCons pc1890 prNil))))))) (by decide +kernel)
private theorem pc1978 : Nat.Prime 4804386895679835432500878025100506131550794725731 :=
  lower_lucas _ 162 2 [2, 5, 29, 31, 2239, 1350568669, 1420797949, 9217710553, 13494354956801]
    (prCons pc0 (prCons pc2 (prCons pc9 (prCons pc10 (prCons pc285 (prCons pc1483 (prCons pc1486 (prCons pc1560 (prCons pc1705 prNil))))))))) (by decide +kernel)
private theorem pc1979 : Nat.Prime 7594771762330773161355352490101557606963958810333 :=
  lower_lucas _ 163 2 [2, 3, 8071369, 339127777, 231218678876786015213339555226997]
    (prCons pc0 (prCons pc1 (prCons pc1220 (prCons pc1431 (prCons pc1865 prNil))))) (by decide +kernel)
private theorem pc1980 : Nat.Prime 22827859144466512813817903863773304299755020967281 :=
  lower_lucas _ 164 7 [2, 3, 5, 13, 257, 4111, 9151169201, 756751699007576758192875825347]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc5 (prCons pc54 (prCons pc394 (prCons pc1559 (prCons pc1851 prNil)))))))) (by decide +kernel)
private theorem pc1981 : Nat.Prime 25652392671822629967638527201414112815774940896249 :=
  lower_lucas _ 165 17 [2, 3, 3847, 154474357, 1798614354201995050182009738380802263]
    (prCons pc0 (prCons pc1 (prCons pc380 (prCons pc1389 (prCons pc1895 prNil))))) (by decide +kernel)
private theorem pc1982 : Nat.Prime 37466929368402095155790828989572702590682340470047 :=
  lower_lucas _ 165 5 [2, 13, 293, 4918210733578642052479762272193843868558984047]
    (prCons pc0 (prCons pc5 (prCons pc61 (prCons pc1956 prNil)))) (by decide +kernel)
private theorem pc1983 : Nat.Prime 43756746992273662159972833608629231562907637706347 :=
  lower_lucas _ 165 2 [2, 3, 11, 3191, 173948851, 5123546287, 4345257008369, 17883204223349]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc340 (prCons pc1397 (prCons pc1538 (prCons pc1683 (prCons pc1707 prNil)))))))) (by decide +kernel)
private theorem pc1984 : Nat.Prime 52512105934355794615780774300910826714264166385113 :=
  lower_lucas _ 166 7 [2, 3, 19, 2417, 453540377, 105051434142812086269962313296367803]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc296 (prCons pc1447 (prCons pc1882 prNil)))))) (by decide +kernel)
private theorem pc1985 : Nat.Prime 64814814814814814814537037037037037037037037037037 :=
  lower_lucas _ 166 5 [2, 3, 19, 284275503573749187783057179987004548408057179987]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc1970 prNil)))) (by decide +kernel)
private theorem pc1986 : Nat.Prime 125074332072408937449158726538362327550028163919221 :=
  lower_lucas _ 167 2 [2, 5, 43, 8291, 2062043, 11460613, 486389219, 1526066014917200307157]
    (prCons pc0 (prCons pc2 (prCons pc13 (prCons pc516 (prCons pc1117 (prCons pc1244 (prCons pc1451 (prCons pc1785 prNil)))))))) (by decide +kernel)
private theorem pc1987 : Nat.Prime 193650242814284165063753969403149455915672843498253 :=
  lower_lucas _ 168 2 [2, 3583, 41648923, 324419888667002202696778130444880835207]
    (prCons pc0 (prCons pc365 (prCons pc1318 (prCons pc1915 prNil)))) (by decide +kernel)
private theorem pc1988 : Nat.Prime 333333333333333333333333333333333333333333233323333 :=
  lower_lucas _ 168 5 [2, 3, 11, 37, 43, 349, 401, 1129, 10045484616570976034726512380916964891]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc11 (prCons pc13 (prCons pc69 (prCons pc78 (prCons pc181 (prCons pc1902 prNil))))))))) (by decide +kernel)
private theorem pc1989 : Nat.Prime 361011832368440965604638284880859779985427892331933 :=
  lower_lucas _ 168 2 [2, 59, 373, 673117, 98442083, 61891249113358265460709870055479]
    (prCons pc0 (prCons pc16 (prCons pc73 (prCons pc1044 (prCons pc1363 (prCons pc1858 prNil)))))) (by decide +kernel)
private theorem pc1990 : Nat.Prime 495344090735399001013457709907509421892017962380911 :=
  lower_lucas _ 169 15 [2, 3, 5, 51528484279, 320433832320371146239525318257427295343]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc1610 (prCons pc1914 prNil))))) (by decide +kernel)
private theorem pc1991 : Nat.Prime 2267509505403007607209090142612070577541223836946901 :=
  lower_lucas _ 171 2 [2, 3, 5, 1777, 816181789, 71447910799, 72939704451997822699065109]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc249 (prCons pc1464 (prCons pc1614 (prCons pc1812 prNil))))))) (by decide +kernel)
private theorem pc1992 : Nat.Prime 2333333333333333333323333333333333333333333333333333 :=
  lower_lucas _ 171 5 [2, 3, 64814814814814814814537037037037037037037037037037]
    (prCons pc0 (prCons pc1 (prCons pc1985 prNil))) (by decide +kernel)
private theorem pc1993 : Nat.Prime 3332333333333333333333333333333333333333323333333223 :=
  lower_lucas _ 172 5 [2, 67, 269, 92446688490632340157946327840352142632561819157]
    (prCons pc0 (prCons pc18 (prCons pc56 (prCons pc1964 prNil)))) (by decide +kernel)
private theorem pc1994 : Nat.Prime 7924416513899614789322543217527630336665075465708897 :=
  lower_lucas _ 173 10 [2, 3, 11, 37, 17522321, 11574707367155083756909727366129676584383]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc11 (prCons pc1275 (prCons pc1923 prNil)))))) (by decide +kernel)
private theorem pc1995 : Nat.Prime 8343538692644229731657289398743653072791912571985103 :=
  lower_lucas _ 173 5 [2, 151, 275503, 42362161, 2367221532558104222974146523018202447]
    (prCons pc0 (prCons pc35 (prCons pc970 (prCons pc1321 (prCons pc1897 prNil))))) (by decide +kernel)
private theorem pc1996 : Nat.Prime 11617258326055618030643061067517535117139906500734029 :=
  lower_lucas _ 173 2 [2, 3, 7, 83, 109, 15286912165116057981129052339788426467521338961]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc22 (prCons pc28 (prCons pc1960 prNil)))))) (by decide +kernel)
private theorem pc1997 : Nat.Prime 12840646272930785070022961053684357885572986211207697 :=
  lower_lucas _ 174 10 [2, 3, 11, 13, 163, 499, 1367, 72233296951, 77641559576049425018191010047]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc5 (prCons pc37 (prCons pc94 (prCons pc207 (prCons pc1616 (prCons pc1841 prNil))))))))) (by decide +kernel)
private theorem pc1998 : Nat.Prime 17692852087756546355272464614295824486906758669497523 :=
  lower_lucas _ 174 2 [2, 3, 17, 487, 2411, 16414550485884447871398966873764698715394647]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc92 (prCons pc295 (prCons pc1942 prNil)))))) (by decide +kernel)
private theorem pc1999 : Nat.Prime 33333333333333333333333333333233333333333333333333233 :=
  lower_lucas _ 175 5 [2, 3, 13, 613, 19751, 4412092329172208581126939319374760828857811]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc110 (prCons pc645 (prCons pc1938 prNil)))))) (by decide +kernel)
private theorem pc2000 : Nat.Prime 33333333333333333333333333333333333333333323332333223 :=
  lower_lucas _ 175 5 [2, 11, 31, 17491, 2794343109454475484193993805388421236940566781]
    (prCons pc0 (prCons pc4 (prCons pc10 (prCons pc628 (prCons pc1955 prNil))))) (by decide +kernel)
private theorem pc2001 : Nat.Prime 60255483248975656784767413832849481802844058809351651 :=
  lower_lucas _ 176 2 [2, 3, 5, 13, 863, 151163647, 236866588726777536840673121638319292127]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc5 (prCons pc144 (prCons pc1387 (prCons pc1913 prNil))))))) (by decide +kernel)
private theorem pc2002 : Nat.Prime 91703982028313751014785791872165594554144271666642881 :=
  lower_lucas _ 176 7 [2, 3, 5, 41, 811241, 2871991913848989467248383063981553214437313]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc12 (prCons pc1051 (prCons pc1937 prNil)))))) (by decide +kernel)
private theorem pc2003 : Nat.Prime 103125385573143537780492299916540559697021686093937101 :=
  lower_lucas _ 177 2 [2, 3, 5, 211, 1629153010634179111856118482093847704534307837187]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc46 (prCons pc1974 prNil))))) (by decide +kernel)
private theorem pc2004 : Nat.Prime 105634100467042836915403960354191762294215854096662757 :=
  lower_lucas _ 177 5 [2, 3, 23, 54059, 100189, 70665430122450426649823525567600883166331]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc794 (prCons pc862 (prCons pc1929 prNil)))))) (by decide +kernel)
private theorem pc2005 : Nat.Prime 119575095677625025356183092228405665437396170491581521 :=
  lower_lucas _ 177 3 [2, 5, 11, 17, 41, 241, 808924975102280137352293713833696289571814827]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc6 (prCons pc12 (prCons pc52 (prCons pc1953 prNil))))))) (by decide +kernel)
private theorem pc2006 : Nat.Prime 178702636797331388165156920523245636913993882784235259 :=
  lower_lucas _ 177 2 [2, 641, 911, 1201, 62869, 2788439, 726748008480820527030372540211969]
    (prCons pc0 (prCons pc113 (prCons pc150 (prCons pc187 (prCons pc808 (prCons pc1133 (prCons pc1871 prNil))))))) (by decide +kernel)
private theorem pc2007 : Nat.Prime 234037558685446009389671361502347417840375586150234741 :=
  lower_lucas _ 178 2 [2, 3, 5, 47, 491, 18143, 56966089, 163542056333719522271758726137662401]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc14 (prCons pc93 (prCons pc633 (prCons pc1343 (prCons pc1886 prNil)))))))) (by decide +kernel)
private theorem pc2008 : Nat.Prime 333333333333333333323333333333333333333333333332333223 :=
  lower_lucas _ 178 5 [2, 79, 16889, 124915900370075846432639225641336969885024906981]
    (prCons pc0 (prCons pc21 (prCons pc624 (prCons pc1965 prNil)))) (by decide +kernel)
private theorem pc2009 : Nat.Prime 333333333333333333332333333333333333333333333333333323 :=
  lower_lucas _ 178 5 [2, 3, 19, 79, 193, 191773897041197252109608754401690371838079929059]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc21 (prCons pc43 (prCons pc1966 prNil)))))) (by decide +kernel)
private theorem pc2010 : Nat.Prime 411694910525349429787721270519140881439831064459285921 :=
  lower_lucas _ 179 15 [2, 5, 7, 52512105934355794615780774300910826714264166385113]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc1984 prNil)))) (by decide +kernel)
private theorem pc2011 : Nat.Prime 529544912929094781544055079961954742852062285571547127 :=
  lower_lucas _ 179 3 [2, 3, 36561017, 804659285856138917859568354460943929024582971]
    (prCons pc0 (prCons pc1 (prCons pc1312 (prCons pc1952 prNil)))) (by decide +kernel)
private theorem pc2012 : Nat.Prime 678234908194474552248745866530519371059862602351193159 :=
  lower_lucas _ 179 6 [2, 3, 11, 1777, 3511, 7177, 29453, 23252441, 164548771, 2036489936583647332819]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc249 (prCons pc358 (prCons pc493 (prCons pc707 (prCons pc1289 (prCons pc1394 (prCons pc1787 prNil)))))))))) (by decide +kernel)
private theorem pc2013 : Nat.Prime 704100371848779369722273897270794754944794648736790683 :=
  lower_lucas _ 179 3 [2, 3, 3833, 44187533227, 76984312709513609267231299161607459213]
    (prCons pc0 (prCons pc1 (prCons pc379 (prCons pc1604 (prCons pc1908 prNil))))) (by decide +kernel)
private theorem pc2014 : Nat.Prime 1576843347823328844334736445543645993248462531559978629 :=
  lower_lucas _ 181 2 [2, 29, 157, 8563, 21433, 471760962338618007529949738111220616770011]
    (prCons pc0 (prCons pc9 (prCons pc36 (prCons pc518 (prCons pc658 (prCons pc1933 prNil)))))) (by decide +kernel)
private theorem pc2015 : Nat.Prime 1703445516790732977163392367834560705822215027614957697 :=
  lower_lucas _ 181 3 [2, 191, 211, 26839, 1737738089, 7080302365022520650432713714253867]
    (prCons pc0 (prCons pc42 (prCons pc46 (prCons pc696 (prCons pc1496 (prCons pc1876 prNil)))))) (by decide +kernel)
private theorem pc2016 : Nat.Prime 2502502502502502502502501751751751751001001001001001001 :=
  lower_lucas _ 181 41 [2, 3, 5, 7, 11, 13, 17, 83, 53690752314122801419582109185442303996735627]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc4 (prCons pc5 (prCons pc6 (prCons pc22 (prCons pc1947 prNil))))))))) (by decide +kernel)
private theorem pc2017 : Nat.Prime 2709493922577491752895235584430854000218712822007909269 :=
  lower_lucas _ 181 2 [2, 107, 280681619, 395355817, 100653265880857, 566779893486167399221]
    (prCons pc0 (prCons pc27 (prCons pc1418 (prCons pc1441 (prCons pc1719 (prCons pc1782 prNil)))))) (by decide +kernel)
private theorem pc2018 : Nat.Prime 2991529067034694739048066661144509731165174462301984399 :=
  lower_lucas _ 181 7 [2, 7, 11, 31448581, 155061343, 3983528335718147905359927416078388889]
    (prCons pc0 (prCons pc3 (prCons pc4 (prCons pc1303 (prCons pc1390 (prCons pc1899 prNil)))))) (by decide +kernel)
private theorem pc2019 : Nat.Prime 3333333333333333333333333323333333333333233333333333223 :=
  lower_lucas _ 182 10 [2, 11, 19, 41, 271, 717710526387560526322966576794954552416316029189]
    (prCons pc0 (prCons pc4 (prCons pc7 (prCons pc12 (prCons pc57 (prCons pc1971 prNil)))))) (by decide +kernel)
private theorem pc2020 : Nat.Prime 3333333333333333333333333333333333233333333333333233333 :=
  lower_lucas _ 182 2 [2, 3, 19793, 4678047420431091425887565937078390835892225272309]
    (prCons pc0 (prCons pc1 (prCons pc646 (prCons pc1977 prNil)))) (by decide +kernel)
private theorem pc2021 : Nat.Prime 3368168530952792053977925512854537499110349001702631647 :=
  lower_lucas _ 182 3 [2, 3, 7, 11, 131, 449, 206399, 603101, 142245496101107342055001633225588199]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc4 (prCons pc31 (prCons pc86 (prCons pc943 (prCons pc1035 (prCons pc1885 prNil))))))))) (by decide +kernel)
private theorem pc2022 : Nat.Prime 4125015422925741511219691996661622387880867443757484041 :=
  lower_lucas _ 182 3 [2, 5, 103125385573143537780492299916540559697021686093937101]
    (prCons pc0 (prCons pc2 (prCons pc2003 prNil))) (by decide +kernel)
private theorem pc2023 : Nat.Prime 9266030219489837672004959235976038025193471302847880497 :=
  lower_lucas _ 183 3 [2, 29, 151, 907, 967, 74216218667, 130585003361, 15558685261972222867463]
    (prCons pc0 (prCons pc9 (prCons pc35 (prCons pc149 (prCons pc157 (prCons pc1618 (prCons pc1627 (prCons pc1790 prNil)))))))) (by decide +kernel)
private theorem pc2024 : Nat.Prime 20773609206863600481947733599235531180564211226058409157 :=
  lower_lucas _ 184 2 [2, 7, 11, 359, 172561, 1510360324871, 720847795612863734625331584211733]
    (prCons pc0 (prCons pc3 (prCons pc4 (prCons pc71 (prCons pc923 (prCons pc1669 (prCons pc1869 prNil))))))) (by decide +kernel)
private theorem pc2025 : Nat.Prime 33233333333333333333333333333333333333333333233333333223 :=
  lower_lucas _ 185 5 [2, 71, 234037558685446009389671361502347417840375586150234741]
    (prCons pc0 (prCons pc19 (prCons pc2007 prNil))) (by decide +kernel)
private theorem pc2026 : Nat.Prime 33333333333333333333333323333333333333332333333333333333 :=
  lower_lucas _ 185 2 [2, 3, 157, 17692852087756546355272464614295824486906758669497523]
    (prCons pc0 (prCons pc1 (prCons pc36 (prCons pc1998 prNil)))) (by decide +kernel)
private theorem pc2027 : Nat.Prime 34418229252746571971887242551926730570929040007733768393 :=
  lower_lucas _ 185 5 [2, 3, 23, 509, 383681, 319272394637661258245387529635082509554401449]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc96 (prCons pc1002 (prCons pc1950 prNil)))))) (by decide +kernel)
private theorem pc2028 : Nat.Prime 44508248685643875118358701007341368957433950156703112011 :=
  lower_lucas _ 185 3 [2, 3, 5, 197, 984817, 2322056047, 1097750226880369162492969295238611963]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc44 (prCons pc1068 (prCons pc1510 (prCons pc1893 prNil))))))) (by decide +kernel)
private theorem pc2029 : Nat.Prime 52246603970741901776384534848484848484848484848484848469 :=
  lower_lucas _ 186 2 [2, 7, 20149, 237369287, 390141377536465263070181626243394197247537]
    (prCons pc0 (prCons pc3 (prCons pc648 (prCons pc1413 (prCons pc1932 prNil))))) (by decide +kernel)
private theorem pc2030 : Nat.Prime 84480871649979715783294875260716605711501557661196637453 :=
  lower_lucas _ 186 2 [2, 37, 6449, 102031, 176261, 520705658479, 9451998058735622125187402059]
    (prCons pc0 (prCons pc11 (prCons pc477 (prCons pc868 (prCons pc926 (prCons pc1649 (prCons pc1834 prNil))))))) (by decide +kernel)
private theorem pc2031 : Nat.Prime 166666666666666666666666666616666666666666666666666616611 :=
  lower_lucas _ 187 6 [2, 5, 7, 3104071, 17613143413, 43549401603116325939618196812577397401]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc1147 (prCons pc1579 (prCons pc1905 prNil)))))) (by decide +kernel)
private theorem pc2032 : Nat.Prime 174041045682609564778209674447410354456310516242570434499 :=
  lower_lucas _ 187 2 [2, 3, 4877489, 231416956513, 25698569981599091020729057999142795419]
    (prCons pc0 (prCons pc1 (prCons pc1181 (prCons pc1636 (prCons pc1903 prNil))))) (by decide +kernel)
private theorem pc2033 : Nat.Prime 221101678913488661684803637387940141584671109040936084811 :=
  lower_lucas _ 188 2 [2, 3, 5, 26409443, 279068966497436367343811627515128006277490856889]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc1294 (prCons pc1969 prNil))))) (by decide +kernel)
private theorem pc2034 : Nat.Prime 333333333333333333333333333233333333333333333333333233223 :=
  lower_lucas _ 188 5 [2, 166666666666666666666666666616666666666666666666666616611]
    (prCons pc0 (prCons pc2031 prNil)) (by decide +kernel)
private theorem pc2035 : Nat.Prime 333333333333333333333333333323323333333333333333333333333 :=
  lower_lucas _ 188 6 [2, 3, 461, 60255483248975656784767413832849481802844058809351651]
    (prCons pc0 (prCons pc1 (prCons pc88 (prCons pc2001 prNil)))) (by decide +kernel)
private theorem pc2036 : Nat.Prime 406447558916605902756607414741527802638820131510172163057 :=
  lower_lucas _ 189 3 [2, 7, 136559, 125723683, 375115669, 8201015231, 71862940021, 956117504491]
    (prCons pc0 (prCons pc3 (prCons pc898 (prCons pc1377 (prCons pc1437 (prCons pc1554 (prCons pc1615 (prCons pc1661 prNil)))))))) (by decide +kernel)
private theorem pc2037 : Nat.Prime 413018751032958863662646910623120766851148480092805220717 :=
  lower_lucas _ 189 2 [2, 3, 34418229252746571971887242551926730570929040007733768393]
    (prCons pc0 (prCons pc1 (prCons pc2027 prNil))) (by decide +kernel)
private theorem pc2038 : Nat.Prime 1532251332282501707531024536392386874094460399328720337589 :=
  lower_lucas _ 190 2 [2, 17, 4690111, 4804386895679835432500878025100506131550794725731]
    (prCons pc0 (prCons pc6 (prCons pc1178 (prCons pc1978 prNil)))) (by decide +kernel)
private theorem pc2039 : Nat.Prime 2366866956984576526935358298069075386641674108614983583939 :=
  lower_lucas _ 191 2 [2, 3, 11, 1864189, 62501497, 307786488373528372538932383710899352218621]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc1109 (prCons pc1349 (prCons pc1931 prNil)))))) (by decide +kernel)
private theorem pc2040 : Nat.Prime 3332333333333333333333333333333333333333333333333323332323 :=
  lower_lucas _ 192 2 [2, 15773, 105634100467042836915403960354191762294215854096662757]
    (prCons pc0 (prCons pc616 (prCons pc2004 prNil))) (by decide +kernel)
private theorem pc2041 : Nat.Prime 3333333333333333333333332333333333332333333333333333333333 :=
  lower_lucas _ 192 2 [2, 3, 37, 2502502502502502502502501751751751751001001001001001001]
    (prCons pc0 (prCons pc1 (prCons pc11 (prCons pc2016 prNil)))) (by decide +kernel)
private theorem pc2042 : Nat.Prime 3698170039508417895607132432768315505306088426199137364903 :=
  lower_lucas _ 192 5 [2, 3, 437539, 6404131, 8146946875361107979058641212912066924415819]
    (prCons pc0 (prCons pc1 (prCons pc1016 (prCons pc1201 (prCons pc1940 prNil))))) (by decide +kernel)
private theorem pc2043 : Nat.Prime 5415899504271737856520647473146337415622968360088968091027 :=
  lower_lucas _ 192 3 [2, 3, 2671, 44497, 7594771762330773161355352490101557606963958810333]
    (prCons pc0 (prCons pc1 (prCons pc310 (prCons pc770 (prCons pc1979 prNil))))) (by decide +kernel)
private theorem pc2044 : Nat.Prime 33333333333333333333333333233333333333333333333333333323223 :=
  lower_lucas _ 195 5 [2, 11, 29, 52246603970741901776384534848484848484848484848484848469]
    (prCons pc0 (prCons pc4 (prCons pc9 (prCons pc2029 prNil)))) (by decide +kernel)
private theorem pc2045 : Nat.Prime 41632715187431316428119535185722709796827353959387785927243 :=
  lower_lucas _ 195 2 [2, 3, 11, 1231844381191, 2981520281161, 5204550720348878112012459418139]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc1664 (prCons pc1676 (prCons pc1853 prNil)))))) (by decide +kernel)
private theorem pc2046 : Nat.Prime 61326583744517606532716476791776430750151505896821515909701 :=
  lower_lucas _ 196 2 [2, 3, 5, 11, 23, 29, 3059393, 4738439, 1921933850588492004819795235995961245901]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc8 (prCons pc9 (prCons pc1145 (prCons pc1179 (prCons pc1920 prNil))))))))) (by decide +kernel)
private theorem pc2047 : Nat.Prime 69096085015823003468623260506059726448599422356729267719691 :=
  lower_lucas _ 196 2 [2, 5, 17, 406447558916605902756607414741527802638820131510172163057]
    (prCons pc0 (prCons pc2 (prCons pc6 (prCons pc2036 prNil)))) (by decide +kernel)
private theorem pc2048 : Nat.Prime 72294800902395323680231307170531861270380025701779608713101 :=
  lower_lucas _ 196 7 [2, 5, 193, 5381, 21390793, 32543171876625166052992291936993255752220199]
    (prCons pc0 (prCons pc2 (prCons pc43 (prCons pc438 (prCons pc1283 (prCons pc1943 prNil)))))) (by decide +kernel)
private theorem pc2049 : Nat.Prime 83375020843755210938802734700683675170918790228447557111889 :=
  lower_lucas _ 196 3 [2, 233, 1021, 62918353, 1117787303, 6747952997, 46155742638136795377954587]
    (prCons pc0 (prCons pc50 (prCons pc166 (prCons pc1350 (prCons pc1472 (prCons pc1548 (prCons pc1810 prNil))))))) (by decide +kernel)
private theorem pc2050 : Nat.Prime 333333333333333233333333333333333333333333333333333333323333 :=
  lower_lucas _ 198 5 [2, 3, 7, 13, 37, 9901, 21001, 5668097437542654431591698578979402347051501119]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc5 (prCons pc11 (prCons pc545 (prCons pc653 (prCons pc1957 prNil)))))))) (by decide +kernel)
private theorem pc2051 : Nat.Prime 333333333333333322333333333333333333333333333333333333332223 :=
  lower_lucas _ 198 3 [2, 3, 11, 19, 29, 1229, 4127, 10243, 9285730724075222888486873400366810005339147]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc7 (prCons pc9 (prCons pc191 (prCons pc395 (prCons pc550 (prCons pc1941 prNil))))))))) (by decide +kernel)
private theorem pc2052 : Nat.Prime 333333333333333333333333333333333333323333333333333233333223 :=
  lower_lucas _ 198 5 [2, 71, 113, 20773609206863600481947733599235531180564211226058409157]
    (prCons pc0 (prCons pc19 (prCons pc29 (prCons pc2024 prNil)))) (by decide +kernel)
private theorem pc2053 : Nat.Prime 353382401351236637194338274501920276079342061398373543440439 :=
  lower_lucas _ 198 7 [2, 7, 17, 43, 683777, 1003039, 50346257992740741496799863783867841176240169]
    (prCons pc0 (prCons pc3 (prCons pc6 (prCons pc13 (prCons pc1045 (prCons pc1071 (prCons pc1946 prNil))))))) (by decide +kernel)
private theorem pc2054 : Nat.Prime 391236306729264475731611893583724569640062597797339593114241 :=
  lower_lucas _ 198 11 [2, 3, 5, 13, 769, 525157, 447981043, 45316564451, 1911888041650773925378766051]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc5 (prCons pc132 (prCons pc1029 (prCons pc1446 (prCons pc1605 (prCons pc1824 prNil))))))))) (by decide +kernel)
private theorem pc2055 : Nat.Prime 2040903304432867949260194995214224594695765973740836698951387 :=
  lower_lucas _ 201 2 [2, 29, 89, 151, 1193, 4013, 723028043, 756419534574528777876732677788122778969]
    (prCons pc0 (prCons pc9 (prCons pc23 (prCons pc35 (prCons pc186 (prCons pc388 (prCons pc1460 (prCons pc1917 prNil)))))))) (by decide +kernel)
private theorem pc2056 : Nat.Prime 2958043746588456660159618524889745583859092648861062339814591 :=
  lower_lucas _ 201 7 [2, 5, 103, 179, 409733, 429503, 13812108119, 6600657864945504641740296343729747]
    (prCons pc0 (prCons pc2 (prCons pc26 (prCons pc40 (prCons pc1005 (prCons pc1012 (prCons pc1571 (prCons pc1875 prNil)))))))) (by decide +kernel)
private theorem pc2057 : Nat.Prime 3333333233333333333333333333333333333332333333333333333333223 :=
  lower_lucas _ 202 5 [2, 7, 19, 31, 31481, 12840646272930785070022961053684357885572986211207697]
    (prCons pc0 (prCons pc3 (prCons pc7 (prCons pc10 (prCons pc718 (prCons pc1997 prNil)))))) (by decide +kernel)
private theorem pc2058 : Nat.Prime 3333333333333333333333333333333333233333333333333323333333333 :=
  lower_lucas _ 202 2 [2, 3, 11, 71, 20789, 24979, 228305599561153325039328196316535082749331877167]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc19 (prCons pc652 (prCons pc685 (prCons pc1968 prNil))))))) (by decide +kernel)
private theorem pc2059 : Nat.Prime 5851845001291970339385241211529473379126127132643466346589471 :=
  lower_lucas _ 202 29 [2, 5, 11, 389, 3399475561, 40228941401234014789947033932277772675341748813]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc76 (prCons pc1527 (prCons pc1961 prNil)))))) (by decide +kernel)
private theorem pc2060 : Nat.Prime 12008550087662415639935634171530129448567343948891610826908759 :=
  lower_lucas _ 203 7 [2, 229, 6917, 3797389, 21304321879, 46854846244715523787618309295463224713]
    (prCons pc0 (prCons pc49 (prCons pc488 (prCons pc1165 (prCons pc1588 (prCons pc1906 prNil)))))) (by decide +kernel)
private theorem pc2061 : Nat.Prime 15302819694037259366603438430344487589214291107436598046068649 :=
  lower_lucas _ 204 17 [2, 3, 2707, 1216337, 193650242814284165063753969403149455915672843498253]
    (prCons pc0 (prCons pc1 (prCons pc313 (prCons pc1084 (prCons pc1987 prNil))))) (by decide +kernel)
private theorem pc2062 : Nat.Prime 16666666666666666616666666666666666666666666666661666666666161 :=
  lower_lucas _ 204 3 [2, 5, 233, 22003, 518893, 858479, 30649165524863, 2976424017158670552709633393]
    (prCons pc0 (prCons pc2 (prCons pc50 (prCons pc664 (prCons pc1027 (prCons pc1058 (prCons pc1710 (prCons pc1827 prNil)))))))) (by decide +kernel)
private theorem pc2063 : Nat.Prime 33333333333333333233333333333333333333333333333323333333332323 :=
  lower_lucas _ 205 2 [2, 16666666666666666616666666666666666666666666666661666666666161]
    (prCons pc0 (prCons pc2062 prNil)) (by decide +kernel)
private theorem pc2064 : Nat.Prime 45359610654157643816975466676375615197891024771063091172791073 :=
  lower_lucas _ 205 3 [2, 299305627, 80500237943, 58831144063920121727454207213924626620861]
    (prCons pc0 (prCons pc1426 (prCons pc1621 (prCons pc1928 prNil)))) (by decide +kernel)
private theorem pc2065 : Nat.Prime 77184444839331384627683754802753260966034531358285458604696417 :=
  lower_lucas _ 206 3 [2, 17, 1291, 13444919, 123077159, 2043727391, 4474867389887, 7262160692601230497]
    (prCons pc0 (prCons pc6 (prCons pc200 (prCons pc1258 (prCons pc1375 (prCons pc1504 (prCons pc1685 (prCons pc1770 prNil)))))))) (by decide +kernel)
private theorem pc2066 : Nat.Prime 112649781954568308544354984500716993590038614427812361287234411 :=
  lower_lucas _ 207 6 [2, 5, 71, 12547, 281041837, 44994676449709000252702379076337899308027404289]
    (prCons pc0 (prCons pc2 (prCons pc19 (prCons pc574 (prCons pc1419 (prCons pc1962 prNil)))))) (by decide +kernel)
private theorem pc2067 : Nat.Prime 205269773509836064005623353789609403818800934657854713868502151 :=
  lower_lucas _ 207 13 [2, 5, 373181, 5436979, 1052946467, 1921637774971410882817119751413320526671]
    (prCons pc0 (prCons pc2 (prCons pc999 (prCons pc1186 (prCons pc1469 (prCons pc1919 prNil)))))) (by decide +kernel)
private theorem pc2068 : Nat.Prime 333333333333333333323333333333333333333333333323333333333333333 :=
  lower_lucas _ 208 2 [2, 3, 71, 391236306729264475731611893583724569640062597797339593114241]
    (prCons pc0 (prCons pc1 (prCons pc19 (prCons pc2054 prNil)))) (by decide +kernel)
private theorem pc2069 : Nat.Prime 333333333333333333333333333333333333333333323333333333333332223 :=
  lower_lucas _ 208 5 [2, 1999, 83375020843755210938802734700683675170918790228447557111889]
    (prCons pc0 (prCons pc268 (prCons pc2049 prNil))) (by decide +kernel)
private theorem pc2070 : Nat.Prime 333333333333333333333333333333333333333333333332333323333233223 :=
  lower_lucas _ 208 3 [2, 3, 37, 6791, 221101678913488661684803637387940141584671109040936084811]
    (prCons pc0 (prCons pc1 (prCons pc11 (prCons pc483 (prCons pc2033 prNil))))) (by decide +kernel)
private theorem pc2071 : Nat.Prime 418329065036936459544187175338898517153538258413252602660158669 :=
  lower_lucas _ 209 2 [2, 3, 3167, 406013, 122895805189637, 73534387122296697950616772127977402069]
    (prCons pc0 (prCons pc1 (prCons pc337 (prCons pc1003 (prCons pc1721 (prCons pc1907 prNil)))))) (by decide +kernel)
private theorem pc2072 : Nat.Prime 622517710628867391277281838668123358109538216362255506168963757 :=
  lower_lucas _ 209 2 [2, 3022307, 16142549, 3189929096035243028700555426324128407400701589173]
    (prCons pc0 (prCons pc1139 (prCons pc1268 (prCons pc1975 prNil)))) (by decide +kernel)
private theorem pc2073 : Nat.Prime 1673316260147745838176748701355594068614153033653010410640634677 :=
  lower_lucas _ 211 2 [2, 418329065036936459544187175338898517153538258413252602660158669]
    (prCons pc0 (prCons pc2071 prNil)) (by decide +kernel)
private theorem pc2074 : Nat.Prime 1851851851851851851851851851851851851851851851796296290740740679 :=
  lower_lucas _ 211 7 [2, 8521, 28871, 64969, 2430397, 16144241, 1476463849045586920902534192831149033]
    (prCons pc0 (prCons pc517 (prCons pc705 (prCons pc812 (prCons pc1127 (prCons pc1269 (prCons pc1894 prNil))))))) (by decide +kernel)
private theorem pc2075 : Nat.Prime 3333333333333333333333323333333333323333333333333333333333333223 :=
  lower_lucas _ 212 5 [2, 24121, 69096085015823003468623260506059726448599422356729267719691]
    (prCons pc0 (prCons pc679 (prCons pc2047 prNil))) (by decide +kernel)
private theorem pc2076 : Nat.Prime 8246271773501132225328195015807214019357090545238309603189977097 :=
  lower_lucas _ 213 3 [2, 641, 3906017, 411694910525349429787721270519140881439831064459285921]
    (prCons pc0 (prCons pc113 (prCons pc1167 (prCons pc2010 prNil)))) (by decide +kernel)
private theorem pc2077 : Nat.Prime 16666666666666666666616666666666666666666666666666166666666666161 :=
  lower_lucas _ 214 3 [2, 5, 7, 59, 81421, 12631141, 4250684491, 115390704626087523290971618968626563729]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc16 (prCons pc839 (prCons pc1254 (prCons pc1533 (prCons pc1911 prNil)))))))) (by decide +kernel)
private theorem pc2078 : Nat.Prime 24009108095247012906816329842888478173079739529988096284206376531 :=
  lower_lucas _ 214 10 [2, 3, 5, 167, 36433, 6844027, 2083606051, 109131001663, 84521637364338493127487819391]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc38 (prCons pc742 (prCons pc1208 (prCons pc1505 (prCons pc1624 (prCons pc1842 prNil))))))))) (by decide +kernel)
private theorem pc2079 : Nat.Prime 27769444444361111111111111111111111111111111111111111111111111111 :=
  lower_lucas _ 215 7 [2, 5, 8689, 9851, 22063, 3250427, 452389059226733896738553854822244538787796449]
    (prCons pc0 (prCons pc2 (prCons pc522 (prCons pc544 (prCons pc666 (prCons pc1150 (prCons pc1951 prNil))))))) (by decide +kernel)
private theorem pc2080 : Nat.Prime 33333323333333333333333333333333333233333333333333333333333333333 :=
  lower_lucas _ 215 2 [2, 3, 563, 911, 5415899504271737856520647473146337415622968360088968091027]
    (prCons pc0 (prCons pc1 (prCons pc102 (prCons pc150 (prCons pc2043 prNil))))) (by decide +kernel)
private theorem pc2081 : Nat.Prime 33333333333333333333233333333333333333333333333332333333333332323 :=
  lower_lucas _ 215 2 [2, 16666666666666666666616666666666666666666666666666166666666666161]
    (prCons pc0 (prCons pc2077 prNil)) (by decide +kernel)
private theorem pc2082 : Nat.Prime 33333333333333333333333333333333333333333333332333333233333332223 :=
  lower_lucas _ 215 3 [2, 3, 1851851851851851851851851851851851851851851851796296290740740679]
    (prCons pc0 (prCons pc1 (prCons pc2074 prNil))) (by decide +kernel)
private theorem pc2083 : Nat.Prime 66070622163344240065267630408721081105292612982700111664457463431 :=
  lower_lucas _ 216 3 [2, 3, 5, 7, 43, 2141, 6089, 8629, 748640273, 86880907686831059986785505635502443854857]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc13 (prCons pc279 (prCons pc463 (prCons pc519 (prCons pc1462 (prCons pc1930 prNil)))))))))) (by decide +kernel)
private theorem pc2084 : Nat.Prime 145428080769159528730898519007480726411283221239682032430393465421 :=
  lower_lucas _ 217 2 [2, 3, 5, 31, 1847, 12251887, 187351651, 683036892614608200666795504578187715346699]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc10 (prCons pc253 (prCons pc1250 (prCons pc1401 (prCons pc1936 prNil)))))))) (by decide +kernel)
private theorem pc2085 : Nat.Prime 272776868521549372613202400436442907801418439716303873431533006001 :=
  lower_lucas _ 218 34 [2, 3, 5, 7, 19, 37, 83, 1619, 281081, 71344211, 216273151, 224558183, 8606481929, 431694979501]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc7 (prCons pc11 (prCons pc22 (prCons pc237 (prCons pc971 (prCons pc1352 (prCons pc1408 (prCons pc1411 (prCons pc1558 (prCons pc1647 prNil)))))))))))))) (by decide +kernel)
private theorem pc2086 : Nat.Prime 333233333332333333333333333333333333333333333333333333333333333333 :=
  lower_lucas _ 218 6 [2, 3, 27769444444361111111111111111111111111111111111111111111111111111]
    (prCons pc0 (prCons pc1 (prCons pc2079 prNil))) (by decide +kernel)
private theorem pc2087 : Nat.Prime 333333333333333333333333333333333333233332333333333333333333332323 :=
  lower_lucas _ 218 2 [2, 13879, 12008550087662415639935634171530129448567343948891610826908759]
    (prCons pc0 (prCons pc597 (prCons pc2060 prNil))) (by decide +kernel)
private theorem pc2088 : Nat.Prime 333333333333333333333333333333333333333333333332333333333333333333 :=
  lower_lucas _ 218 2 [2, 17, 19, 6197, 41632715187431316428119535185722709796827353959387785927243]
    (prCons pc0 (prCons pc6 (prCons pc7 (prCons pc466 (prCons pc2045 prNil))))) (by decide +kernel)
private theorem pc2089 : Nat.Prime 955463341843333190236577637346899392257915272876621346658552094481 :=
  lower_lucas _ 220 7 [2, 3, 5, 127, 2393, 104734117, 125074332072408937449158726538362327550028163919221]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc30 (prCons pc293 (prCons pc1365 (prCons pc1986 prNil))))))) (by decide +kernel)
private theorem pc2090 : Nat.Prime 1966754939684324054591414582128573781525333973343156443619720687529 :=
  lower_lucas _ 221 3 [2, 17, 43, 271, 10691, 234341, 495344090735399001013457709907509421892017962380911]
    (prCons pc0 (prCons pc6 (prCons pc13 (prCons pc57 (prCons pc555 (prCons pc954 (prCons pc1990 prNil))))))) (by decide +kernel)
private theorem pc2091 : Nat.Prime 3333333333333333332333333333333333333333333333333333332333333333333 :=
  lower_lucas _ 221 2 [2, 3, 7, 11, 13, 37, 6053, 413018751032958863662646910623120766851148480092805220717]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc4 (prCons pc5 (prCons pc11 (prCons pc462 (prCons pc2037 prNil)))))))) (by decide +kernel)
private theorem pc2092 : Nat.Prime 5641415932434027196514248761091274483267763606231051023160649112113 :=
  lower_lucas _ 222 5 [2, 3, 57587, 2040903304432867949260194995214224594695765973740836698951387]
    (prCons pc0 (prCons pc1 (prCons pc803 (prCons pc2055 prNil)))) (by decide +kernel)
private theorem pc2093 : Nat.Prime 6101586534530708674869639603689568361565355923847318779829131170687 :=
  lower_lucas _ 222 5 [2, 3, 17, 23, 29, 41, 75773, 704100371848779369722273897270794754944794648736790683]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc8 (prCons pc9 (prCons pc12 (prCons pc832 (prCons pc2013 prNil)))))))) (by decide +kernel)
private theorem pc2094 : Nat.Prime 6657715897075434507960889281745652308307474375190486985425489086651 :=
  lower_lucas _ 222 2 [2, 5, 11, 7106149199, 1703445516790732977163392367834560705822215027614957697]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc1551 (prCons pc2015 prNil))))) (by decide +kernel)
private theorem pc2095 : Nat.Prime 29368741069586294805378638714839235116896353101618893551558351156119 :=
  lower_lucas _ 225 3 [2, 3, 17, 543728826367, 529544912929094781544055079961954742852062285571547127]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc1650 (prCons pc2011 prNil))))) (by decide +kernel)
private theorem pc2096 : Nat.Prime 33333333333333333333333333333323333333333333333333333333323333332323 :=
  lower_lucas _ 225 2 [2, 41, 653, 622517710628867391277281838668123358109538216362255506168963757]
    (prCons pc0 (prCons pc12 (prCons pc116 (prCons pc2072 prNil)))) (by decide +kernel)
private theorem pc2097 : Nat.Prime 67701255619920091286078672053473815129901649065115010309253905434217 :=
  lower_lucas _ 226 3 [2, 41227, 205269773509836064005623353789609403818800934657854713868502151]
    (prCons pc0 (prCons pc763 (prCons pc2067 prNil))) (by decide +kernel)
private theorem pc2098 : Nat.Prime 92592592592592592592592589814814814814814814814537037037037037037037 :=
  lower_lucas _ 226 2 [2, 7, 47, 677, 65717, 42209077, 37466929368402095155790828989572702590682340470047]
    (prCons pc0 (prCons pc3 (prCons pc14 (prCons pc120 (prCons pc814 (prCons pc1320 (prCons pc1982 prNil))))))) (by decide +kernel)
private theorem pc2099 : Nat.Prime 105273294260311941381560240493346802784998734860707447694804690168283 :=
  lower_lucas _ 226 2 [2, 3, 181, 185491, 428932741091, 1218362006945953282811220734703290381369479130027]
    (prCons pc0 (prCons pc1 (prCons pc41 (prCons pc932 (prCons pc1646 (prCons pc1973 prNil)))))) (by decide +kernel)
private theorem pc2100 : Nat.Prime 213266725869509768042571877284619800877123390156119774005515930597889 :=
  lower_lucas _ 227 3 [2, 5479, 86837, 110479, 7924416513899614789322543217527630336665075465708897]
    (prCons pc0 (prCons pc442 (prCons pc849 (prCons pc878 (prCons pc1994 prNil))))) (by decide +kernel)
private theorem pc2101 : Nat.Prime 270714970634595429205009909378518228080126138421888630942397061885719 :=
  lower_lucas _ 228 11 [2, 3, 13, 19, 61, 23117, 48821, 824123, 3219615843076173765868676702492627955530488912369]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc7 (prCons pc17 (prCons pc673 (prCons pc782 (prCons pc1054 (prCons pc1976 prNil))))))))) (by decide +kernel)
private theorem pc2102 : Nat.Prime 333333333323333333333333332333333333333333333333333333333333333332223 :=
  lower_lucas _ 228 7 [2, 3, 167, 21739, 15302819694037259366603438430344487589214291107436598046068649]
    (prCons pc0 (prCons pc1 (prCons pc38 (prCons pc662 (prCons pc2061 prNil))))) (by decide +kernel)
private theorem pc2103 : Nat.Prime 333333333333333333333333333333333233333333333333323333333333333333223 :=
  lower_lucas _ 228 5 [2, 13, 47, 272776868521549372613202400436442907801418439716303873431533006001]
    (prCons pc0 (prCons pc5 (prCons pc14 (prCons pc2085 prNil)))) (by decide +kernel)
private theorem pc2104 : Nat.Prime 333333333333333333333333333333333323333333333333333333233333333333333 :=
  lower_lucas _ 228 2 [2, 3, 11, 37, 107, 109, 5851845001291970339385241211529473379126127132643466346589471]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc11 (prCons pc27 (prCons pc28 (prCons pc2059 prNil))))))) (by decide +kernel)
private theorem pc2105 : Nat.Prime 2283104954337899543378995433789954337899543378926940639269406392694057 :=
  lower_lucas _ 231 3 [2, 13, 821, 1031, 7013, 3698170039508417895607132432768315505306088426199137364903]
    (prCons pc0 (prCons pc5 (prCons pc138 (prCons pc167 (prCons pc489 (prCons pc2042 prNil)))))) (by decide +kernel)
private theorem pc2106 : Nat.Prime 3333333333333332333333333333333333333333332333333333333333333333332323 :=
  lower_lucas _ 231 2 [2, 41, 167, 179, 271, 1381, 20333, 178702636797331388165156920523245636913993882784235259]
    (prCons pc0 (prCons pc12 (prCons pc38 (prCons pc40 (prCons pc57 (prCons pc209 (prCons pc649 (prCons pc2006 prNil)))))))) (by decide +kernel)
private theorem pc2107 : Nat.Prime 3333333333333333333333333233333333333333333333323333333333333333333333 :=
  lower_lucas _ 231 2 [2, 3, 92592592592592592592592589814814814814814814814537037037037037037037]
    (prCons pc0 (prCons pc1 (prCons pc2098 prNil))) (by decide +kernel)
private theorem pc2108 : Nat.Prime 4576709083290396316449480209748215677221015163196984529074455514425481 :=
  lower_lucas _ 232 3 [2, 5, 1901, 981437, 61326583744517606532716476791776430750151505896821515909701]
    (prCons pc0 (prCons pc2 (prCons pc260 (prCons pc1067 (prCons pc2046 prNil))))) (by decide +kernel)
private theorem pc2109 : Nat.Prime 5953182553794137290561349664452745970195035994678870066657234086348043 :=
  lower_lucas _ 232 7 [2, 3, 13, 421, 9117649, 1396902550501, 14233887280249963766434124121519851160051856891]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc81 (prCons pc1227 (prCons pc1668 (prCons pc1959 prNil))))))) (by decide +kernel)
private theorem pc2110 : Nat.Prime 6145540214736319079601667363415256891002911035142428501707807071701793 :=
  lower_lucas _ 232 5 [2, 3, 67, 955463341843333190236577637346899392257915272876621346658552094481]
    (prCons pc0 (prCons pc1 (prCons pc18 (prCons pc2089 prNil)))) (by decide +kernel)
private theorem pc2111 : Nat.Prime 13227513227513227513227513227513227513223544973544973544973544973505291 :=
  lower_lucas _ 233 2 [2, 5, 1129, 1252267, 21885187, 321003983, 133176207589029934328328776567920392178221143]
    (prCons pc0 (prCons pc2 (prCons pc181 (prCons pc1087 (prCons pc1284 (prCons pc1430 (prCons pc1949 prNil))))))) (by decide +kernel)
private theorem pc2112 : Nat.Prime 17826516747782835612019003606006725495770398046625123698882643584833489 :=
  lower_lucas _ 234 31 [2, 3, 11, 116804167, 130229293, 38625893833, 57462829510135138971171751334582973854927]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc1372 (prCons pc1381 (prCons pc1602 (prCons pc1927 prNil))))))) (by decide +kernel)
private theorem pc2113 : Nat.Prime 33333323333333333333333333333333333333333333333333332333333333333333333 :=
  lower_lucas _ 235 6 [2, 3, 7, 11, 21559, 1673316260147745838176748701355594068614153033653010410640634677]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc4 (prCons pc660 (prCons pc2073 prNil)))))) (by decide +kernel)
private theorem pc2114 : Nat.Prime 33333333333333333333333333333332333333333333333333333333333333333332223 :=
  lower_lucas _ 235 5 [2, 443, 1567, 24009108095247012906816329842888478173079739529988096284206376531]
    (prCons pc0 (prCons pc85 (prCons pc230 (prCons pc2078 prNil)))) (by decide +kernel)
private theorem pc2115 : Nat.Prime 36515179106047232349028948774519754931820017249733918144000224052082221 :=
  lower_lucas _ 235 22 [2, 3, 5, 41, 547, 3889, 670811, 2094317, 5100536101, 973766073032169447146509611801887607517]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc12 (prCons pc100 (prCons pc382 (prCons pc1043 (prCons pc1121 (prCons pc1537 (prCons pc1918 prNil)))))))))) (by decide +kernel)
private theorem pc2116 : Nat.Prime 47497495083735308966977631444429109316327958103615596157393506435832247 :=
  lower_lucas _ 235 3 [2, 3, 761, 17401, 5679910081, 21788647319, 536718238079411543559592088822216470515031]
    (prCons pc0 (prCons pc1 (prCons pc131 (prCons pc627 (prCons pc1540 (prCons pc1589 (prCons pc1935 prNil))))))) (by decide +kernel)
private theorem pc2117 : Nat.Prime 100339903512814844617144789151035577185859488652021155440590910036354523 :=
  lower_lucas _ 236 2 [2, 3, 11, 773, 1966754939684324054591414582128573781525333973343156443619720687529]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc133 (prCons pc2090 prNil))))) (by decide +kernel)
private theorem pc2118 : Nat.Prime 129378475537182254684046590571033873666244706609435214934295963789977343 :=
  lower_lucas _ 237 5 [2, 17, 47, 71, 107, 3933280753, 2709493922577491752895235584430854000218712822007909269]
    (prCons pc0 (prCons pc6 (prCons pc14 (prCons pc19 (prCons pc27 (prCons pc1532 (prCons pc2017 prNil))))))) (by decide +kernel)
private theorem pc2119 : Nat.Prime 264860266351523117692306254025291201289930489989623874694938563651626777 :=
  lower_lucas _ 238 3 [2, 383, 17095153, 55140013, 91703982028313751014785791872165594554144271666642881]
    (prCons pc0 (prCons pc75 (prCons pc1274 (prCons pc1338 (prCons pc2002 prNil))))) (by decide +kernel)
private theorem pc2120 : Nat.Prime 286861732644865174985656052782558806655192197352266207687894434882386681 :=
  lower_lucas _ 238 7 [2, 3, 5, 13, 2219543, 36537206471, 2267509505403007607209090142612070577541223836946901]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc5 (prCons pc1122 (prCons pc1599 (prCons pc1991 prNil))))))) (by decide +kernel)
private theorem pc2121 : Nat.Prime 333333323333333333333333333333333333333333333323333333333333333333332323 :=
  lower_lucas _ 238 2 [2, 73, 2283104954337899543378995433789954337899543378926940639269406392694057]
    (prCons pc0 (prCons pc20 (prCons pc2105 prNil))) (by decide +kernel)
private theorem pc2122 : Nat.Prime 449320061830590928254262340896969079190405959434443561887199697446213739 :=
  lower_lucas _ 239 2 [2, 3, 23, 257, 1877, 85159, 385781219, 22827859144466512813817903863773304299755020967281]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc54 (prCons pc257 (prCons pc847 (prCons pc1438 (prCons pc1980 prNil)))))))) (by decide +kernel)
private theorem pc2123 : Nat.Prime 1224531237484131274896685583754955534862236460185870696752162982876907107 :=
  lower_lucas _ 240 2 [2, 3, 1117, 5647, 149183, 72294800902395323680231307170531861270380025701779608713101]
    (prCons pc0 (prCons pc1 (prCons pc179 (prCons pc447 (prCons pc907 (prCons pc2048 prNil)))))) (by decide +kernel)
private theorem pc2124 : Nat.Prime 1666666666666666666666166666666666666666666666666666666666616666666666611 :=
  lower_lucas _ 240 2 [2, 5, 11, 196302703, 77184444839331384627683754802753260966034531358285458604696417]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc1404 (prCons pc2065 prNil))))) (by decide +kernel)
private theorem pc2125 : Nat.Prime 2777777777777777777777776944444444444444444444444444444436111111111111111 :=
  lower_lucas _ 241 14 [2, 3, 5, 11, 29, 73, 101, 137, 28403327, 1121149517, 820342718028001507010666569724834971373909527]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc9 (prCons pc20 (prCons pc25 (prCons pc32 (prCons pc1298 (prCons pc1473 (prCons pc1954 prNil))))))))))) (by decide +kernel)
private theorem pc2126 : Nat.Prime 3333333333333333333332333333333333333333333333333333333333233333333333223 :=
  lower_lucas _ 241 5 [2, 1666666666666666666666166666666666666666666666666666666666616666666666611]
    (prCons pc0 (prCons pc2124 prNil)) (by decide +kernel)
private theorem pc2127 : Nat.Prime 3333333333333333333333333333333233333333323333333333333333333333333332223 :=
  lower_lucas _ 241 5 [2, 3, 83, 1097, 6101586534530708674869639603689568361565355923847318779829131170687]
    (prCons pc0 (prCons pc1 (prCons pc22 (prCons pc177 (prCons pc2093 prNil))))) (by decide +kernel)
private theorem pc2128 : Nat.Prime 3333333333333333333333333333333333333332333333333333333333333333323333333 :=
  lower_lucas _ 241 2 [2, 3, 7, 13227513227513227513227513227513227513223544973544973544973544973505291]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc2111 prNil)))) (by decide +kernel)
private theorem pc2129 : Nat.Prime 3712591301675615875415628122961566310987324249549552569598484672658130977 :=
  lower_lucas _ 242 3 [2, 1889, 2131, 4533733, 6977154649, 911123959941118496498687460965944220499880387831]
    (prCons pc0 (prCons pc259 (prCons pc278 (prCons pc1176 (prCons pc1550 (prCons pc1972 prNil)))))) (by decide +kernel)
private theorem pc2130 : Nat.Prime 6120025948910023378499124836289305866656874625148410629261068066928585417 :=
  lower_lucas _ 242 5 [2, 3, 97, 2903, 306139, 2958043746588456660159618524889745583859092648861062339814591]
    (prCons pc0 (prCons pc1 (prCons pc24 (prCons pc327 (prCons pc981 (prCons pc2056 prNil)))))) (by decide +kernel)
private theorem pc2131 : Nat.Prime 14096263976534420654664399046024504285840726702646712349549322984430481481 :=
  lower_lucas _ 243 6 [2, 5, 7, 11, 4576709083290396316449480209748215677221015163196984529074455514425481]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc4 (prCons pc2108 prNil))))) (by decide +kernel)
private theorem pc2132 : Nat.Prime 16666666666666666666666666666666666666666666666616666666666666666666616161 :=
  lower_lucas _ 244 3 [2, 5, 7, 3587251, 5523437, 103911341, 1199819779, 7065381151723, 852599345308088890164944587]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc1158 (prCons pc1189 (prCons pc1364 (prCons pc1477 (prCons pc1692 (prCons pc1822 prNil))))))))) (by decide +kernel)
private theorem pc2133 : Nat.Prime 18097527794454649640367737421376647811576358736145386923877413065539147251 :=
  lower_lucas _ 244 6 [2, 5, 11, 13, 67, 149, 11897, 124781, 152366693, 224184803357353798553277742356995960748410316581]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc5 (prCons pc18 (prCons pc34 (prCons pc568 (prCons pc885 (prCons pc1388 (prCons pc1967 prNil)))))))))) (by decide +kernel)
private theorem pc2134 : Nat.Prime 33333333333333333333333323333333333333333333333333333333233333333333333333 :=
  lower_lucas _ 245 2 [2, 3, 2777777777777777777777776944444444444444444444444444444436111111111111111]
    (prCons pc0 (prCons pc1 (prCons pc2125 prNil))) (by decide +kernel)
private theorem pc2135 : Nat.Prime 33333333333333333333333333333333333333333333333233333333333333333333232323 :=
  lower_lucas _ 245 2 [2, 16666666666666666666666666666666666666666666666616666666666666666666616161]
    (prCons pc0 (prCons pc2132 prNil)) (by decide +kernel)
private theorem pc2136 : Nat.Prime 76220043572984749455337690631808278867102396514161220043572984749455337687 :=
  lower_lucas _ 246 5 [2, 1087, 1178833, 18861178177, 1576843347823328844334736445543645993248462531559978629]
    (prCons pc0 (prCons pc174 (prCons pc1081 (prCons pc1583 (prCons pc2014 prNil))))) (by decide +kernel)
private theorem pc2137 : Nat.Prime 121251042444015435784417651541742034101818305682955824408612160163207317559 :=
  lower_lucas _ 247 7 [2, 3, 67, 23188271, 159699167, 12692280721, 6417246781666528449399164582005753749817584707]
    (prCons pc0 (prCons pc1 (prCons pc18 (prCons pc1287 (prCons pc1392 (prCons pc1569 (prCons pc1958 prNil))))))) (by decide +kernel)
private theorem pc2138 : Nat.Prime 180094837947757698520192854074879152143412631600333819188539981595648461457 :=
  lower_lucas _ 247 5 [2, 3, 29, 129378475537182254684046590571033873666244706609435214934295963789977343]
    (prCons pc0 (prCons pc1 (prCons pc9 (prCons pc2118 prNil)))) (by decide +kernel)
private theorem pc2139 : Nat.Prime 333333333333333333333323333333333333333333333333333333333333333333333332333 :=
  lower_lucas _ 248 5 [2, 3, 7, 23, 809, 213266725869509768042571877284619800877123390156119774005515930597889]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc8 (prCons pc136 (prCons pc2100 prNil)))))) (by decide +kernel)
private theorem pc2140 : Nat.Prime 333333333333333333333332333333333333333333333323333333333333333333333323323 :=
  lower_lucas _ 248 2 [2, 7, 83, 286861732644865174985656052782558806655192197352266207687894434882386681]
    (prCons pc0 (prCons pc3 (prCons pc22 (prCons pc2120 prNil)))) (by decide +kernel)
private theorem pc2141 : Nat.Prime 673512156962478901233239458021624624957580924987572225624979086069400650457 :=
  lower_lucas _ 249 3 [2, 131, 563, 3449, 20868091, 362455603, 43756746992273662159972833608629231562907637706347]
    (prCons pc0 (prCons pc31 (prCons pc102 (prCons pc352 (prCons pc1282 (prCons pc1434 (prCons pc1983 prNil))))))) (by decide +kernel)
private theorem pc2142 : Nat.Prime 712220275465435950030625471845718843924048829822087375183396720937851658761 :=
  lower_lucas _ 249 3 [2, 5, 7, 137, 28657, 422838967, 1532251332282501707531024536392386874094460399328720337589]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc32 (prCons pc701 (prCons pc1443 (prCons pc2038 prNil))))))) (by decide +kernel)
private theorem pc2143 : Nat.Prime 752785305630834086118638964167419451972297500752785305630585666967780788919 :=
  lower_lucas _ 249 7 [2, 2531, 22993, 118819, 80257813, 678234908194474552248745866530519371059862602351193159]
    (prCons pc0 (prCons pc302 (prCons pc671 (prCons pc884 (prCons pc1359 (prCons pc2012 prNil)))))) (by decide +kernel)
private theorem pc2144 : Nat.Prime 770077282158829316005722937970585618232273834627454985283443409349546372513 :=
  lower_lucas _ 249 10 [2, 3, 15908423, 2897238611, 174041045682609564778209674447410354456310516242570434499]
    (prCons pc0 (prCons pc1 (prCons pc1265 (prCons pc1519 (prCons pc2032 prNil))))) (by decide +kernel)
private theorem pc2145 : Nat.Prime 833249975003333249975003333249975003333249975003333000000003333000000003333 :=
  lower_lucas _ 249 3 [2, 29, 1078927, 6657715897075434507960889281745652308307474375190486985425489086651]
    (prCons pc0 (prCons pc9 (prCons pc1076 (prCons pc2094 prNil)))) (by decide +kernel)
private theorem pc2146 : Nat.Prime 1347229585330122949561512935478415385297488363206631293260534038055893335737 :=
  lower_lucas _ 250 3 [2, 101, 967, 1193, 1289, 134387888771, 8343538692644229731657289398743653072791912571985103]
    (prCons pc0 (prCons pc25 (prCons pc157 (prCons pc186 (prCons pc199 (prCons pc1629 (prCons pc1995 prNil))))))) (by decide +kernel)
private theorem pc2147 : Nat.Prime 2773203421618407209185307168016093156763185581629385663967796532638031197109 :=
  lower_lucas _ 251 2 [2, 1543, 449320061830590928254262340896969079190405959434443561887199697446213739]
    (prCons pc0 (prCons pc227 (prCons pc2122 prNil))) (by decide +kernel)
private theorem pc2148 : Nat.Prime 3159541232312922146580414391639792225055153251907671438718313293522848404727 :=
  lower_lucas _ 251 5 [2, 3, 37, 433, 1201, 3854295853, 2366866956984576526935358298069075386641674108614983583939]
    (prCons pc0 (prCons pc1 (prCons pc11 (prCons pc83 (prCons pc187 (prCons pc1530 (prCons pc2039 prNil))))))) (by decide +kernel)
private theorem pc2149 : Nat.Prime 3233333333333333333333333333333323333333333333333333333333333333333333332323 :=
  lower_lucas _ 251 2 [2, 7, 8147, 27847, 145428080769159528730898519007480726411283221239682032430393465421]
    (prCons pc0 (prCons pc3 (prCons pc511 (prCons pc699 (prCons pc2084 prNil))))) (by decide +kernel)
private theorem pc2150 : Nat.Prime 5934101893747869910657942830392244034771730158880531132756546419550006490221 :=
  lower_lucas _ 252 2 [2, 5, 2957, 100339903512814844617144789151035577185859488652021155440590910036354523]
    (prCons pc0 (prCons pc2 (prCons pc328 (prCons pc2117 prNil)))) (by decide +kernel)
private theorem pc2151 : Nat.Prime 10594333649425228879239791977795741845941264350948243348665098857749151163459 :=
  lower_lucas _ 253 2 [2, 563, 1531, 6145540214736319079601667363415256891002911035142428501707807071701793]
    (prCons pc0 (prCons pc102 (prCons pc226 (prCons pc2110 prNil)))) (by decide +kernel)
private theorem pc2152 : Nat.Prime 11519376833191068673650750609967791699335132050448925911585181080908157315081 :=
  lower_lucas _ 253 3 [2, 5, 11, 379, 433471, 2220493241, 1660555486871, 43218949240662175697065478462057173421940293]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc74 (prCons pc1015 (prCons pc1507 (prCons pc1671 (prCons pc1944 prNil)))))))) (by decide +kernel)
private theorem pc2153 : Nat.Prime 16661666666666666666666666666666666666666666616666666666666666666666666666161 :=
  lower_lucas _ 254 3 [2, 5, 6046853, 2135577901, 307917328661, 52378070427399026010805484609999362640082378419]
    (prCons pc0 (prCons pc2 (prCons pc1196 (prCons pc1506 (prCons pc1640 (prCons pc1963 prNil)))))) (by decide +kernel)
private theorem pc2154 : Nat.Prime 23323333333333333333333333333333333333333333333333333333333333333333333332223 :=
  lower_lucas _ 254 3 [2, 3, 17, 76220043572984749455337690631808278867102396514161220043572984749455337687]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc2136 prNil)))) (by decide +kernel)
private theorem pc2155 : Nat.Prime 33323333333333333333333333333333333333333333233333333333333333333333333332323 :=
  lower_lucas _ 255 2 [2, 16661666666666666666666666666666666666666666616666666666666666666666666666161]
    (prCons pc0 (prCons pc2153 prNil)) (by decide +kernel)
private theorem pc2156 : Nat.Prime 42735042734914529914529914529914529914529914528632478632478632478632478632349 :=
  lower_lucas _ 255 2 [2, 3, 11, 53, 229, 283, 23071, 3106079609, 119575095677625025356183092228405665437396170491581521]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc15 (prCons pc49 (prCons pc60 (prCons pc672 (prCons pc1522 (prCons pc2005 prNil))))))))) (by decide +kernel)
private theorem pc2157 : Nat.Prime 72463768115942028985507246376811594181159420289855070289855072463768115942007 :=
  lower_lucas _ 256 5 [2, 3, 7, 11, 2543, 160861, 195047, 657127, 2991529067034694739048066661144509731165174462301984399]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc4 (prCons pc303 (prCons pc914 (prCons pc938 (prCons pc1041 (prCons pc2018 prNil))))))))) (by decide +kernel)
private theorem pc2158 : Nat.Prime 88240870058226038126878649226550508079546722763293765474216783699738457061337 :=
  lower_lucas _ 256 3 [2, 2971, 3712591301675615875415628122961566310987324249549552569598484672658130977]
    (prCons pc0 (prCons pc331 (prCons pc2129 prNil))) (by decide +kernel)
private theorem pc2159 : Nat.Prime 184882927463903255562406104385129501929148347524830350674487346623125057180779 :=
  lower_lucas _ 257 2 [2, 3, 37, 47, 157295254847, 112649781954568308544354984500716993590038614427812361287234411]
    (prCons pc0 (prCons pc1 (prCons pc11 (prCons pc14 (prCons pc1632 (prCons pc2066 prNil)))))) (by decide +kernel)
private theorem pc2160 : Nat.Prime 333333333333333333333333333333333333333333333233333333333333333333323333323223 :=
  lower_lucas _ 258 3 [2, 3, 97, 191, 197, 659, 2801, 8246271773501132225328195015807214019357090545238309603189977097]
    (prCons pc0 (prCons pc1 (prCons pc24 (prCons pc42 (prCons pc44 (prCons pc117 (prCons pc320 (prCons pc2076 prNil)))))))) (by decide +kernel)
private theorem pc2161 : Nat.Prime 333333333333333333333333333333333333333333333333333333333333333333332333322323 :=
  lower_lucas _ 258 2 [2, 113, 241, 6120025948910023378499124836289305866656874625148410629261068066928585417]
    (prCons pc0 (prCons pc29 (prCons pc52 (prCons pc2130 prNil)))) (by decide +kernel)
private theorem pc2162 : Nat.Prime 465898174831892411143131604226703650336215177713736791546589817483189241114313 :=
  lower_lucas _ 259 5 [2, 3, 7, 2773203421618407209185307168016093156763185581629385663967796532638031197109]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc2147 prNil)))) (by decide +kernel)
private theorem pc2163 : Nat.Prime 750525525525525525503003003003003003003003003003003003003003003003003003003003 :=
  lower_lucas _ 259 2 [2, 11, 2081, 4049, 4519, 2030474143, 6231033533827, 70814637487611394270108842789115771286046421]
    (prCons pc0 (prCons pc4 (prCons pc276 (prCons pc391 (prCons pc408 (prCons pc1503 (prCons pc1688 (prCons pc1948 prNil)))))))) (by decide +kernel)
private theorem pc2164 : Nat.Prime 1101810699540223803440938365690757151977891492498617308261170281205911720999737 :=
  lower_lucas _ 260 3 [2, 13, 10594333649425228879239791977795741845941264350948243348665098857749151163459]
    (prCons pc0 (prCons pc5 (prCons pc2151 prNil))) (by decide +kernel)
private theorem pc2165 : Nat.Prime 1953318263296570160145271203555450119562160848447506859409651263220629953736749 :=
  lower_lucas _ 261 2 [2, 17, 641, 11119, 13147, 24281, 96517, 100733, 2071339, 1271983678481, 492877284131212592156961920266613]
    (prCons pc0 (prCons pc6 (prCons pc113 (prCons pc562 (prCons pc585 (prCons pc681 (prCons pc855 (prCons pc863 (prCons pc1119 (prCons pc1665 (prCons pc1867 prNil))))))))))) (by decide +kernel)
private theorem pc2166 : Nat.Prime 3333333333323333333333333333333333333333333333233333333333333333333333333323223 :=
  lower_lucas _ 261 3 [2, 3, 13, 42735042734914529914529914529914529914529914528632478632478632478632478632349]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc2156 prNil)))) (by decide +kernel)
private theorem pc2167 : Nat.Prime 3333333333333333333333333333333333332333333333333333233333333333333333333332323 :=
  lower_lucas _ 261 2 [2, 23, 72463768115942028985507246376811594181159420289855070289855072463768115942007]
    (prCons pc0 (prCons pc8 (prCons pc2157 prNil))) (by decide +kernel)
private theorem pc2168 : Nat.Prime 3333333333333333333333333333333333333333333333333333333332233333333333333333333 :=
  lower_lucas _ 261 6 [2, 3, 41, 752785305630834086118638964167419451972297500752785305630585666967780788919]
    (prCons pc0 (prCons pc1 (prCons pc12 (prCons pc2143 prNil)))) (by decide +kernel)
private theorem pc2169 : Nat.Prime 5580598138198164861816398267128733050730056975764212245487780574952152174476053 :=
  lower_lucas _ 262 5 [2, 3, 7, 1571, 14096263976534420654664399046024504285840726702646712349549322984430481481]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc231 (prCons pc2131 prNil))))) (by decide +kernel)
private theorem pc2170 : Nat.Prime 10351966873395445134575569358178053519668737060041407867494824016563146997926501 :=
  lower_lucas _ 263 10 [2, 3, 5, 1399, 12829, 715296161, 1531924981, 27246956101, 4292975952181512262792456676798005400647]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc210 (prCons pc581 (prCons pc1459 (prCons pc1489 (prCons pc1593 (prCons pc1921 prNil))))))))) (by decide +kernel)
private theorem pc2171 : Nat.Prime 20152559451833937928254735993550987505038291011688835147118097541313986295847843 :=
  lower_lucas _ 264 2 [2, 3, 131, 797, 881, 36515179106047232349028948774519754931820017249733918144000224052082221]
    (prCons pc0 (prCons pc1 (prCons pc31 (prCons pc135 (prCons pc146 (prCons pc2115 prNil)))))) (by decide +kernel)
private theorem pc2172 : Nat.Prime 33333333332333333333333333333323333333333333333333333333333333333333333333332323 :=
  lower_lucas _ 265 2 [2, 7, 3343, 712220275465435950030625471845718843924048829822087375183396720937851658761]
    (prCons pc0 (prCons pc3 (prCons pc349 (prCons pc2142 prNil)))) (by decide +kernel)
private theorem pc2173 : Nat.Prime 133934355316755956683593558411089593217521367418341093891706733798851652187425273 :=
  lower_lucas _ 267 5 [2, 3, 5580598138198164861816398267128733050730056975764212245487780574952152174476053]
    (prCons pc0 (prCons pc1 (prCons pc2169 prNil))) (by decide +kernel)
private theorem pc2174 : Nat.Prime 171127169853137513672274569394679295460641813072189272258400101542899181090639319 :=
  lower_lucas _ 267 3 [2, 3, 7, 907, 5531321, 270714970634595429205009909378518228080126138421888630942397061885719]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc149 (prCons pc1190 (prCons pc2101 prNil)))))) (by decide +kernel)
private theorem pc2175 : Nat.Prime 179955661199166501720740062602644566504381933312769780586284353288022426828284543 :=
  lower_lucas _ 267 3 [2, 3, 7, 47, 3343, 11119, 6940189691, 353382401351236637194338274501920276079342061398373543440439]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc14 (prCons pc349 (prCons pc562 (prCons pc1549 (prCons pc2053 prNil)))))))) (by decide +kernel)
private theorem pc2176 : Nat.Prime 323333333333333333333333333333332333333333333333333333333333333333333333333333223 :=
  lower_lucas _ 268 5 [2, 347, 465898174831892411143131604226703650336215177713736791546589817483189241114313]
    (prCons pc0 (prCons pc68 (prCons pc2162 prNil))) (by decide +kernel)
private theorem pc2177 : Nat.Prime 325832474276014904620037302604985015289363022927722406893207559391602997372020987 :=
  lower_lucas _ 268 2 [2, 491, 1657, 24049, 5028641, 401409031, 4125015422925741511219691996661622387880867443757484041]
    (prCons pc0 (prCons pc93 (prCons pc239 (prCons pc678 (prCons pc1183 (prCons pc1442 (prCons pc2022 prNil))))))) (by decide +kernel)
private theorem pc2178 : Nat.Prime 333233333333333333323333333333333333333333333333333333333333333333333333333333333 :=
  lower_lucas _ 268 2 [2, 3, 37, 750525525525525525503003003003003003003003003003003003003003003003003003003003]
    (prCons pc0 (prCons pc1 (prCons pc11 (prCons pc2163 prNil)))) (by decide +kernel)
private theorem pc2179 : Nat.Prime 333333333333333333333333333333333333333333333333333233333333233333333333333233223 :=
  lower_lucas _ 268 3 [2, 3, 7, 23, 829, 18097527794454649640367737421376647811576358736145386923877413065539147251]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc8 (prCons pc141 (prCons pc2133 prNil)))))) (by decide +kernel)
private theorem pc2180 : Nat.Prime 544222669756155568301941319678598108090046019947288538177235279498941960682562651 :=
  lower_lucas _ 269 10 [2, 3, 5, 23689, 2235233477, 2260369429, 3368168530952792053977925512854537499110349001702631647]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc676 (prCons pc1508 (prCons pc1509 (prCons pc2021 prNil))))))) (by decide +kernel)
private theorem pc2181 : Nat.Prime 1332299468945431678350933009318102445835365090023475116243128665488913936118905063 :=
  lower_lucas _ 270 5 [2, 3, 23, 107, 167, 180094837947757698520192854074879152143412631600333819188539981595648461457]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc27 (prCons pc38 (prCons pc2138 prNil)))))) (by decide +kernel)
private theorem pc2182 : Nat.Prime 1341107357172803667810604420187925082417082081376087728591409729943089036412486321 :=
  lower_lucas _ 270 7 [2, 3, 5, 337, 2221, 13063, 61678983084319, 9266030219489837672004959235976038025193471302847880497]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc67 (prCons pc283 (prCons pc583 (prCons pc1713 (prCons pc2023 prNil)))))))) (by decide +kernel)
private theorem pc2183 : Nat.Prime 2777777777777777777777777777777776944444444444444444444444444444444444444444444361 :=
  lower_lucas _ 271 23 [2, 3, 5, 15817, 22062169, 76320703, 1942599553, 2998531190483, 149214048647136037213815148741944994163]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc617 (prCons pc1285 (prCons pc1356 (prCons pc1502 (prCons pc1677 (prCons pc1912 prNil))))))))) (by decide +kernel)
private theorem pc2184 : Nat.Prime 2805836139169472502805836130751122334455667789001122334455667789001122334455667789 :=
  lower_lucas _ 271 7 [2, 3, 109, 379, 3931, 52889, 299134799, 3547742851, 25652392671822629967638527201414112815774940896249]
    (prCons pc0 (prCons pc1 (prCons pc28 (prCons pc74 (prCons pc384 (prCons pc791 (prCons pc1425 (prCons pc1528 (prCons pc1981 prNil))))))))) (by decide +kernel)
private theorem pc2185 : Nat.Prime 3333333333233333333333333333333333233333333333333333333333333333333333333332333323 :=
  lower_lucas _ 271 2 [2, 7, 23, 10351966873395445134575569358178053519668737060041407867494824016563146997926501]
    (prCons pc0 (prCons pc3 (prCons pc8 (prCons pc2170 prNil)))) (by decide +kernel)
private theorem pc2186 : Nat.Prime 9213155466602042345314463518878653695421940221845647697659506956722952211011886603 :=
  lower_lucas _ 273 2 [2, 17, 41, 2777, 3323, 1434149, 347726527, 84480871649979715783294875260716605711501557661196637453]
    (prCons pc0 (prCons pc6 (prCons pc12 (prCons pc318 (prCons pc347 (prCons pc1094 (prCons pc1432 (prCons pc2030 prNil)))))))) (by decide +kernel)
private theorem pc2187 : Nat.Prime 23145532695107241907093923372132769099102802395440205281122780197881936690667729559 :=
  lower_lucas _ 274 11 [2, 638286529, 146760716777, 342208068911, 361011832368440965604638284880859779985427892331933]
    (prCons pc0 (prCons pc1455 (prCons pc1631 (prCons pc1642 (prCons pc1989 prNil))))) (by decide +kernel)
private theorem pc2188 : Nat.Prime 31885721573879216886678145526432305656527007206173075696703016389260888973917479743 :=
  lower_lucas _ 275 5 [2, 11, 467, 523, 5934101893747869910657942830392244034771730158880531132756546419550006490221]
    (prCons pc0 (prCons pc4 (prCons pc90 (prCons pc98 (prCons pc2150 prNil))))) (by decide +kernel)
private theorem pc2189 : Nat.Prime 33332333333333333333333333333333333333333333333333333333333333333333333333332332323 :=
  lower_lucas _ 275 2 [2, 827, 20152559451833937928254735993550987505038291011688835147118097541313986295847843]
    (prCons pc0 (prCons pc140 (prCons pc2171 prNil))) (by decide +kernel)
private theorem pc2190 : Nat.Prime 33333333333333333333333333333333323333333333333333333333333333333333333333333332333 :=
  lower_lucas _ 275 5 [2, 3, 2777777777777777777777777777777776944444444444444444444444444444444444444444444361]
    (prCons pc0 (prCons pc1 (prCons pc2183 prNil))) (by decide +kernel)
private theorem pc2191 : Nat.Prime 33333333333333333333333333333333333333333333333333333333333333333333333233333223223 :=
  lower_lucas _ 275 6 [2, 3, 7, 89, 577, 601, 1224531237484131274896685583754955534862236460185870696752162982876907107]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc23 (prCons pc104 (prCons pc108 (prCons pc2123 prNil))))))) (by decide +kernel)
private theorem pc2192 : Nat.Prime 191056997197144176298623676213353027736978511311313624650030867741638162204555334537 :=
  lower_lucas _ 277 5 [2, 3, 11, 137, 1307, 1347229585330122949561512935478415385297488363206631293260534038055893335737]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc32 (prCons pc202 (prCons pc2146 prNil)))))) (by decide +kernel)
private theorem pc2193 : Nat.Prime 333333323333333333333333333333333333333333333333333233333333333333333333333333333333 :=
  lower_lucas _ 278 5 [2, 3, 7, 13, 37, 9901, 833249975003333249975003333249975003333249975003333000000003333000000003333]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc5 (prCons pc11 (prCons pc545 (prCons pc2145 prNil))))))) (by decide +kernel)
private theorem pc2194 : Nat.Prime 333333333333333333333333333333233333333333233333333333333333333333333333333333333223 :=
  lower_lucas _ 278 5 [2, 19, 139, 461, 1129, 121251042444015435784417651541742034101818305682955824408612160163207317559]
    (prCons pc0 (prCons pc7 (prCons pc33 (prCons pc88 (prCons pc181 (prCons pc2137 prNil)))))) (by decide +kernel)
private theorem pc2195 : Nat.Prime 2147100783927984096158435022361206819599497656616891395031798248826223578876726657799 :=
  lower_lucas _ 281 11 [2, 191, 5881, 9421, 1535438719, 66070622163344240065267630408721081105292612982700111664457463431]
    (prCons pc0 (prCons pc42 (prCons pc460 (prCons pc538 (prCons pc1490 (prCons pc2083 prNil)))))) (by decide +kernel)
private theorem pc2196 : Nat.Prime 3333333333333333333333233323333333333333333333333333333333333333333333333333333332323 :=
  lower_lucas _ 281 2 [2, 211, 1399, 1787, 3159541232312922146580414391639792225055153251907671438718313293522848404727]
    (prCons pc0 (prCons pc46 (prCons pc210 (prCons pc250 (prCons pc2148 prNil))))) (by decide +kernel)
private theorem pc2197 : Nat.Prime 3333333333333333333333333323332333333333333333333333333333333333333333333333333333333 :=
  lower_lucas _ 281 21 [2, 3, 11, 2805836139169472502805836130751122334455667789001122334455667789001122334455667789]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc2184 prNil)))) (by decide +kernel)
private theorem pc2198 : Nat.Prime 4734579474651061492718216767986667424185178872412552317103194894229494536295286252533 :=
  lower_lucas _ 282 2 [2, 3, 73, 37930218427, 47497495083735308966977631444429109316327958103615596157393506435832247]
    (prCons pc0 (prCons pc1 (prCons pc20 (prCons pc1601 (prCons pc2116 prNil))))) (by decide +kernel)
private theorem pc2199 : Nat.Prime 11993726809495214857388246802936152151818805860841327005393990332743483051290231170123 :=
  lower_lucas _ 283 3 [2, 3, 19, 127, 167, 857, 2521, 78179, 29368741069586294805378638714839235116896353101618893551558351156119]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc30 (prCons pc38 (prCons pc143 (prCons pc301 (prCons pc835 (prCons pc2095 prNil))))))))) (by decide +kernel)
private theorem pc2200 : Nat.Prime 24480031882793524150285853332288035971938049852116127396044247168027511631687149109343 :=
  lower_lucas _ 284 5 [2, 686618486077439, 17826516747782835612019003606006725495770398046625123698882643584833489]
    (prCons pc0 (prCons pc1729 (prCons pc2112 prNil))) (by decide +kernel)
private theorem pc2201 : Nat.Prime 28330132018811264094282962207490509377301830132018811264094282962207490509377300980217 :=
  lower_lucas _ 284 10 [2, 3, 17, 23145532695107241907093923372132769099102802395440205281122780197881936690667729559]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc2187 prNil)))) (by decide +kernel)
private theorem pc2202 : Nat.Prime 33333333333333333333333333333333333333333333233333333333333332333333333333333333332323 :=
  lower_lucas _ 285 2 [2, 17, 67, 139, 1193, 88240870058226038126878649226550508079546722763293765474216783699738457061337]
    (prCons pc0 (prCons pc6 (prCons pc18 (prCons pc33 (prCons pc186 (prCons pc2158 prNil)))))) (by decide +kernel)
private theorem pc2203 : Nat.Prime 39752760093762450067551865227330519473962856452067751742105081968998730416100885508631 :=
  lower_lucas _ 285 11 [2, 5, 11, 73, 2351, 353712097, 5953182553794137290561349664452745970195035994678870066657234086348043]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc20 (prCons pc292 (prCons pc1433 (prCons pc2109 prNil))))))) (by decide +kernel)
private theorem pc2204 : Nat.Prime 75719742491494076866833894293429174270782030794228554179882353239619154464709948383743 :=
  lower_lucas _ 286 5 [2, 53, 927617539, 770077282158829316005722937970585618232273834627454985283443409349546372513]
    (prCons pc0 (prCons pc15 (prCons pc1467 (prCons pc2144 prNil)))) (by decide +kernel)
private theorem pc2205 : Nat.Prime 223915350682562730893112798208784673907820409319880857328886016204216532048757836309549 :=
  lower_lucas _ 287 2 [2, 1592401, 6231366773899, 5641415932434027196514248761091274483267763606231051023160649112113]
    (prCons pc0 (prCons pc1103 (prCons pc1689 (prCons pc2092 prNil)))) (by decide +kernel)
private theorem pc2206 : Nat.Prime 333333333333333333333333333333323323333333333333333333333333333333333333333333333233323 :=
  lower_lucas _ 288 2 [2, 5227, 31885721573879216886678145526432305656527007206173075696703016389260888973917479743]
    (prCons pc0 (prCons pc433 (prCons pc2188 prNil))) (by decide +kernel)
private theorem pc2207 : Nat.Prime 333333333333333333333333333333333323333333333333333333233333333333333333333333333332223 :=
  lower_lucas _ 288 10 [2, 3, 7, 23, 37, 1332299468945431678350933009318102445835365090023475116243128665488913936118905063]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc8 (prCons pc11 (prCons pc2181 prNil)))))) (by decide +kernel)
private theorem pc2208 : Nat.Prime 442884915292129847402133727485077464916695631966808927097050500286463415124256831418107 :=
  lower_lucas _ 288 2 [2, 3, 19, 43, 7550089, 245643869, 677991620953, 65105959521593, 9447290402597521, 116817321850437341367310787]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc13 (prCons pc1214 (prCons pc1414 (prCons pc1655 (prCons pc1714 (prCons pc1740 (prCons pc1814 prNil)))))))))) (by decide +kernel)
private theorem pc2209 : Nat.Prime 3333333323333333333333333333333333333333333333333333333333333333333333333233333333323223 :=
  lower_lucas _ 291 7 [2, 3, 7, 101, 5867, 133934355316755956683593558411089593217521367418341093891706733798851652187425273]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc25 (prCons pc459 (prCons pc2173 prNil)))))) (by decide +kernel)
private theorem pc2210 : Nat.Prime 3333333333333333333333333333333333333323333333333323333333333333333333333333233333333323 :=
  lower_lucas _ 291 5 [2, 7, 163, 4483, 325832474276014904620037302604985015289363022927722406893207559391602997372020987]
    (prCons pc0 (prCons pc3 (prCons pc37 (prCons pc405 (prCons pc2177 prNil))))) (by decide +kernel)
private theorem pc2211 : Nat.Prime 5445151971510827545254264048533013076925737860821962460448871611065541305285764951235843 :=
  lower_lucas _ 292 2 [2, 227, 11993726809495214857388246802936152151818805860841327005393990332743483051290231170123]
    (prCons pc0 (prCons pc48 (prCons pc2199 prNil))) (by decide +kernel)
private theorem pc2212 : Nat.Prime 33333333333333323333333333333333333333333333333333333333333233333333333333333333332333323 :=
  lower_lucas _ 295 5 [2, 7, 349, 5087, 1341107357172803667810604420187925082417082081376087728591409729943089036412486321]
    (prCons pc0 (prCons pc3 (prCons pc69 (prCons pc428 (prCons pc2182 prNil))))) (by decide +kernel)
private theorem pc2213 : Nat.Prime 33333333333333333333333333333333333333333333333332333323333333333333333333333333333323223 :=
  lower_lucas _ 295 3 [2, 3, 7, 367, 821, 1583, 184882927463903255562406104385129501929148347524830350674487346623125057180779]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc72 (prCons pc138 (prCons pc233 (prCons pc2159 prNil))))))) (by decide +kernel)
private theorem pc2214 : Nat.Prime 88931576045390676413567401238816854312292122440991231346601924479305622254237589598296071 :=
  lower_lucas _ 296 3 [2, 3, 5, 214371613, 131355797411, 105273294260311941381560240493346802784998734860707447694804690168283]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc1407 (prCons pc1628 (prCons pc2099 prNil)))))) (by decide +kernel)
private theorem pc2215 : Nat.Prime 333332333333333333333333333333333333333333333333333333333333333333333333333333323333233223 :=
  lower_lucas _ 298 3 [2, 3, 37, 53, 28330132018811264094282962207490509377301830132018811264094282962207490509377300980217]
    (prCons pc0 (prCons pc1 (prCons pc11 (prCons pc15 (prCons pc2201 prNil))))) (by decide +kernel)
private theorem pc2216 : Nat.Prime 333333333332333333333333333333333333333333333333333333323333333333333333333333333333333223 :=
  lower_lucas _ 298 5 [2, 41, 271, 409, 431, 12343, 26029, 264860266351523117692306254025291201289930489989623874694938563651626777]
    (prCons pc0 (prCons pc12 (prCons pc57 (prCons pc79 (prCons pc82 (prCons pc572 (prCons pc692 (prCons pc2119 prNil)))))))) (by decide +kernel)
private theorem pc2217 : Nat.Prime 333333333333333333333333333333333333332333333333333333333333333333333333333333333323333333 :=
  lower_lucas _ 298 2 [2, 3, 5867, 4734579474651061492718216767986667424185178872412552317103194894229494536295286252533]
    (prCons pc0 (prCons pc1 (prCons pc459 (prCons pc2198 prNil)))) (by decide +kernel)
private theorem pc2218 : Nat.Prime 554831653603072601699604681217300866386880144633813738745942822883622007202612269013191163 :=
  lower_lucas _ 299 2 [2, 83, 1021, 50027309, 966548239, 67701255619920091286078672053473815129901649065115010309253905434217]
    (prCons pc0 (prCons pc22 (prCons pc166 (prCons pc1335 (prCons pc1468 (prCons pc2097 prNil)))))) (by decide +kernel)
private theorem pc2219 : Nat.Prime 1464338953466236736749928979560756887518267628444491303290955364020020002430802662753952983 :=
  lower_lucas _ 300 5 [2, 17, 251677117, 171127169853137513672274569394679295460641813072189272258400101542899181090639319]
    (prCons pc0 (prCons pc6 (prCons pc1415 (prCons pc2174 prNil)))) (by decide +kernel)
private theorem pc2220 : Nat.Prime 1666666666666666666666666666666666666666666666666666666666666666666666166166666661666666661 :=
  lower_lucas _ 300 2 [2, 5, 7, 11, 13, 15473, 7289497937, 16272085421, 45359610654157643816975466676375615197891024771063091172791073]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc4 (prCons pc5 (prCons pc613 (prCons pc1552 (prCons pc1576 (prCons pc2064 prNil))))))))) (by decide +kernel)
private theorem pc2221 : Nat.Prime 3333333333333333333333333333333333333333333333333333333333333333333332332333333323333333323 :=
  lower_lucas _ 301 2 [2, 1666666666666666666666666666666666666666666666666666666666666666666666166166666661666666661]
    (prCons pc0 (prCons pc2220 prNil)) (by decide +kernel)
private theorem pc2222 : Nat.Prime 8851979815481932205409462215121447274941117471205496655986699907408822248847915269614017263 :=
  lower_lucas _ 303 5 [2, 7, 11, 521, 1753, 1186769, 11983333, 43805053, 1242311017, 11617258326055618030643061067517535117139906500734029]
    (prCons pc0 (prCons pc3 (prCons pc4 (prCons pc97 (prCons pc248 (prCons pc1083 (prCons pc1248 (prCons pc1324 (prCons pc1479 (prCons pc1996 prNil)))))))))) (by decide +kernel)
private theorem pc2223 : Nat.Prime 19677292404565131837859110586377410468319559228650137741046831955922864423455332546235733963 :=
  lower_lucas _ 304 2 [2, 7, 31, 167, 173, 15013, 155203, 673512156962478901233239458021624624957580924987572225624979086069400650457]
    (prCons pc0 (prCons pc3 (prCons pc10 (prCons pc38 (prCons pc39 (prCons pc609 (prCons pc911 (prCons pc2141 prNil)))))))) (by decide +kernel)
private theorem pc2224 : Nat.Prime 33333333333333333333333333333323333333333333333333333333333233333333333323333333333333333323 :=
  lower_lucas _ 305 2 [2, 7, 19, 5119, 24480031882793524150285853332288035971938049852116127396044247168027511631687149109343]
    (prCons pc0 (prCons pc3 (prCons pc7 (prCons pc429 (prCons pc2200 prNil))))) (by decide +kernel)
private theorem pc2225 : Nat.Prime 33333333333333333333333333333333333323333333333333333333323333333333333333333333333333323223 :=
  lower_lucas _ 305 5 [2, 3, 101, 10663, 191056997197144176298623676213353027736978511311313624650030867741638162204555334537]
    (prCons pc0 (prCons pc1 (prCons pc25 (prCons pc554 (prCons pc2192 prNil))))) (by decide +kernel)
private theorem pc2226 : Nat.Prime 333333233333333333333333333333332333333333333333333333333333333333333333333333333333333332323 :=
  lower_lucas _ 308 2 [2, 23, 503, 8663, 9241, 179955661199166501720740062602644566504381933312769780586284353288022426828284543]
    (prCons pc0 (prCons pc8 (prCons pc95 (prCons pc520 (prCons pc534 (prCons pc2175 prNil)))))) (by decide +kernel)
private theorem pc2227 : Nat.Prime 333333333333333333333333333333333233333333333333333333333333333333333332333333333333323333223 :=
  lower_lucas _ 308 3 [2, 3, 37, 107, 353, 39752760093762450067551865227330519473962856452067751742105081968998730416100885508631]
    (prCons pc0 (prCons pc1 (prCons pc11 (prCons pc27 (prCons pc70 (prCons pc2203 prNil)))))) (by decide +kernel)
private theorem pc2228 : Nat.Prime 340226317526418573635182123148318261307421696912786385503637019345258265798409101734473771953 :=
  lower_lucas _ 308 5 [2, 3, 33739, 190672243, 1101810699540223803440938365690757151977891492498617308261170281205911720999737]
    (prCons pc0 (prCons pc1 (prCons pc728 (prCons pc1402 (prCons pc2164 prNil))))) (by decide +kernel)
private theorem pc2229 : Nat.Prime 1023109569244065877534071032164702797617406986704752534247518565397398981281617024060324504573 :=
  lower_lucas _ 309 2 [2, 461, 554831653603072601699604681217300866386880144633813738745942822883622007202612269013191163]
    (prCons pc0 (prCons pc88 (prCons pc2218 prNil))) (by decide +kernel)
private theorem pc2230 : Nat.Prime 1845699520118069398301956441491325206718346253229974160206718346253229974160206718346253224437 :=
  lower_lucas _ 310 5 [2, 3, 7, 2384917243, 9213155466602042345314463518878653695421940221845647697659506956722952211011886603]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc1512 (prCons pc2186 prNil))))) (by decide +kernel)
private theorem pc2231 : Nat.Prime 3333333333333323333333333333333333333333333333332333333333333333333333333233333333333333333323 :=
  lower_lucas _ 311 2 [2, 7, 131, 8117, 223915350682562730893112798208784673907820409319880857328886016204216532048757836309549]
    (prCons pc0 (prCons pc3 (prCons pc31 (prCons pc510 (prCons pc2205 prNil))))) (by decide +kernel)
private theorem pc2232 : Nat.Prime 3333333333333333333333333333233333333333333333333233333333333333333333333333333333323333333223 :=
  lower_lucas _ 311 3 [2, 3, 6247, 88931576045390676413567401238816854312292122440991231346601924479305622254237589598296071]
    (prCons pc0 (prCons pc1 (prCons pc467 (prCons pc2214 prNil)))) (by decide +kernel)
private theorem pc2233 : Nat.Prime 3674366916162445493512439003371646255687437195782136355793113020209460289675736565729559371541 :=
  lower_lucas _ 311 2 [2, 5, 11, 13, 29, 281, 383, 9519691, 18094092257, 53692452181, 44508248685643875118358701007341368957433950156703112011]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc5 (prCons pc9 (prCons pc59 (prCons pc75 (prCons pc1233 (prCons pc1581 (prCons pc1611 (prCons pc2028 prNil))))))))))) (by decide +kernel)
private theorem pc2234 : Nat.Prime 33333333333333333333333333333323333333333333333333333333333333333333332333333333333323333333323 :=
  lower_lucas _ 314 2 [2, 7, 11, 19677292404565131837859110586377410468319559228650137741046831955922864423455332546235733963]
    (prCons pc0 (prCons pc3 (prCons pc4 (prCons pc2223 prNil)))) (by decide +kernel)
private theorem pc2235 : Nat.Prime 33333333333333333333333333333333333333333333333333333333333333333332333323333333333333332333223 :=
  lower_lucas _ 314 5 [2, 3, 43, 653, 1877, 21521, 544222669756155568301941319678598108090046019947288538177235279498941960682562651]
    (prCons pc0 (prCons pc1 (prCons pc13 (prCons pc116 (prCons pc257 (prCons pc659 (prCons pc2180 prNil))))))) (by decide +kernel)
private theorem pc2236 : Nat.Prime 333333333333333333333333333333333333333333233333333333333333333333333333333333332333333233333323 :=
  lower_lucas _ 318 2 [2, 41, 5233, 10259, 75719742491494076866833894293429174270782030794228554179882353239619154464709948383743]
    (prCons pc0 (prCons pc12 (prCons pc435 (prCons pc551 (prCons pc2204 prNil))))) (by decide +kernel)
private theorem pc2237 : Nat.Prime 333333333333333333333333333333333333333333333333333333333333333333333233233333333333333333332223 :=
  lower_lucas _ 318 17 [2, 3, 11, 3449, 1464338953466236736749928979560756887518267628444491303290955364020020002430802662753952983]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc352 (prCons pc2219 prNil))))) (by decide +kernel)
private theorem pc2238 : Nat.Prime 3333333333333233333333333333333333323333333333333333333333333333333333333333333333333333323333223 :=
  lower_lucas _ 321 5 [2, 3, 7, 43, 1845699520118069398301956441491325206718346253229974160206718346253229974160206718346253224437]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc13 (prCons pc2230 prNil))))) (by decide +kernel)
private theorem pc2239 : Nat.Prime 3333333333333333333333333333333333333333333323333333233333333333333333333333333333333333333233323 :=
  lower_lucas _ 321 2 [2, 83, 401, 1039, 22447, 2147100783927984096158435022361206819599497656616891395031798248826223578876726657799]
    (prCons pc0 (prCons pc22 (prCons pc78 (prCons pc169 (prCons pc670 (prCons pc2195 prNil)))))) (by decide +kernel)
private theorem pc2240 : Nat.Prime 7936507936507936507936507936507936507936507936505555555555555553174603174603174600793650793650791 :=
  lower_lucas _ 322 11 [2, 5, 23, 155567311, 19255477303, 11519376833191068673650750609967791699335132050448925911585181080908157315081]
    (prCons pc0 (prCons pc2 (prCons pc8 (prCons pc1391 (prCons pc1584 (prCons pc2152 prNil)))))) (by decide +kernel)
private theorem pc2241 : Nat.Prime 23809523809523809523802380952380952380952309523809523809523809523809523809523809523808809523809523 :=
  lower_lucas _ 324 2 [2, 191, 16791569, 1900303891, 1953318263296570160145271203555450119562160848447506859409651263220629953736749]
    (prCons pc0 (prCons pc42 (prCons pc1272 (prCons pc1500 (prCons pc2165 prNil))))) (by decide +kernel)
private theorem pc2242 : Nat.Prime 33333333233333333333333333333333333333333333333333333333333333333332333333333333333333333333323223 :=
  lower_lucas _ 324 3 [2, 3, 5443, 340226317526418573635182123148318261307421696912786385503637019345258265798409101734473771953]
    (prCons pc0 (prCons pc1 (prCons pc441 (prCons pc2228 prNil)))) (by decide +kernel)
private theorem pc2243 : Nat.Prime 33333333333333333333333333333333333333333333333333333333333333333333333333333333333332233333233323 :=
  lower_lucas _ 324 5 [2, 13, 17, 89, 107, 17881, 442884915292129847402133727485077464916695631966808927097050500286463415124256831418107]
    (prCons pc0 (prCons pc5 (prCons pc6 (prCons pc23 (prCons pc27 (prCons pc631 (prCons pc2208 prNil))))))) (by decide +kernel)
private theorem pc2244 : Nat.Prime 333333333333333333333233333333333333333332333333333333333333333333333333333333333333323333333333323 :=
  lower_lucas _ 328 2 [2, 7, 23809523809523809523802380952380952380952309523809523809523809523809523809523809523808809523809523]
    (prCons pc0 (prCons pc3 (prCons pc2241 prNil))) (by decide +kernel)
private theorem pc2245 : Nat.Prime 333333333333333333333333333333333333333333333333233333333333333233333333333333333233333333333333223 :=
  lower_lucas _ 328 5 [2, 3, 7, 7936507936507936507936507936507936507936507936505555555555555553174603174603174600793650793650791]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc2240 prNil)))) (by decide +kernel)
private theorem pc2246 : Nat.Prime 3333333333333333233333333333333333332333333333333333333333333333333333333333333333333333333333323223 :=
  lower_lucas _ 331 3 [2, 3, 11, 757, 7537, 8851979815481932205409462215121447274941117471205496655986699907408822248847915269614017263]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc130 (prCons pc500 (prCons pc2222 prNil)))))) (by decide +kernel)
private theorem pc2247 : Nat.Prime 3333333333333333333333333333333333333333333332333333333333333333333333333333333333333323333333233323 :=
  lower_lucas _ 331 2 [2, 19, 149, 311, 509, 683, 5445151971510827545254264048533013076925737860821962460448871611065541305285764951235843]
    (prCons pc0 (prCons pc7 (prCons pc34 (prCons pc63 (prCons pc96 (prCons pc121 (prCons pc2211 prNil))))))) (by decide +kernel)
private theorem pc2248 : Nat.Prime 33233333333333333333333333332333333333333333333333333333333333333333333333333333323333333333333333323 :=
  lower_lucas _ 334 2 [2, 1123, 4027, 3674366916162445493512439003371646255687437195782136355793113020209460289675736565729559371541]
    (prCons pc0 (prCons pc180 (prCons pc390 (prCons pc2233 prNil)))) (by decide +kernel)
private theorem pc2249 : Nat.Prime 33333333333333333333333333333333333333333333233333333333333333333333333333333333233333333333333233223 :=
  lower_lucas _ 334 3 [2, 3, 547, 1103, 1023109569244065877534071032164702797617406986704752534247518565397398981281617024060324504573]
    (prCons pc0 (prCons pc1 (prCons pc100 (prCons pc178 (prCons pc2229 prNil))))) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem block151 (n : ℕ) (hl : 151 ≤ n) (hu : n ≤ 165) (h : n % 3 ≠ 0) :
    ∃ q : ℕ, (10*q+3).Prime ∧ (∀ d ∈ Nat.digits 10 q, d = 2 ∨ d = 3) ∧ (Nat.digits 10 q).sum = n-3 := by
  interval_cases n
  · exact digit_witness 151 33333333333333333333333333333333333333333323332333 333333333333333333333333333333333333333333233323333 pc1988 (by decide +kernel)
  · exact digit_witness 152 333233333333333333333333333333333333333332333333322 3332333333333333333333333333333333333333323333333223 pc1993 (by decide +kernel)
  · exact (h (by decide)).elim
  · exact digit_witness 154 233333333333333333332333333333333333333333333333333 2333333333333333333323333333333333333333333333333333 pc1992 (by decide +kernel)
  · exact digit_witness 155 3333333333333333333333333333333333333333332333233322 33333333333333333333333333333333333333333323332333223 pc2000 (by decide +kernel)
  · exact (h (by decide)).elim
  · exact digit_witness 157 3333333333333333333333333333323333333333333333333323 33333333333333333333333333333233333333333333333333233 pc1999 (by decide +kernel)
  · exact digit_witness 158 33333333333333333332333333333333333333333333333233322 333333333333333333323333333333333333333333333332333223 pc2008 (by decide +kernel)
  · exact (h (by decide)).elim
  · exact digit_witness 160 33333333333333333333233333333333333333333333333333332 333333333333333333332333333333333333333333333333333323 pc2009 (by decide +kernel)
  · exact digit_witness 161 333333333333333333333333332333333333333323333333333322 3333333333333333333333333323333333333333233333333333223 pc2019 (by decide +kernel)
  · exact (h (by decide)).elim
  · exact digit_witness 163 333333333333333333333333333333333323333333333333323333 3333333333333333333333333333333333233333333333333233333 pc2020 (by decide +kernel)
  · exact digit_witness 164 3323333333333333333333333333333333333333333323333333322 33233333333333333333333333333333333333333333233333333223 pc2025 (by decide +kernel)
  · exact (h (by decide)).elim

set_option maxHeartbeats 3000000 in
private theorem block166 (n : ℕ) (hl : 166 ≤ n) (hu : n ≤ 180) (h : n % 3 ≠ 0) :
    ∃ q : ℕ, (10*q+3).Prime ∧ (∀ d ∈ Nat.digits 10 q, d = 2 ∨ d = 3) ∧ (Nat.digits 10 q).sum = n-3 := by
  interval_cases n
  · exact digit_witness 166 3333333333333333333333332333333333333333233333333333333 33333333333333333333333323333333333333332333333333333333 pc2026 (by decide +kernel)
  · exact digit_witness 167 33333333333333333333333333323333333333333333333333323322 333333333333333333333333333233333333333333333333333233223 pc2034 (by decide +kernel)
  · exact (h (by decide)).elim
  · exact digit_witness 169 33333333333333333333333333332332333333333333333333333333 333333333333333333333333333323323333333333333333333333333 pc2035 (by decide +kernel)
  · exact digit_witness 170 333233333333333333333333333333333333333333333333332333232 3332333333333333333333333333333333333333333333333323332323 pc2040 (by decide +kernel)
  · exact (h (by decide)).elim
  · exact digit_witness 172 333333333333333333333333233333333333233333333333333333333 3333333333333333333333332333333333332333333333333333333333 pc2041 (by decide +kernel)
  · exact digit_witness 173 3333333333333333333333333323333333333333333333333333332322 33333333333333333333333333233333333333333333333333333323223 pc2044 (by decide +kernel)
  · exact (h (by decide)).elim
  · exact digit_witness 175 33333333333333332233333333333333333333333333333333333333222 333333333333333322333333333333333333333333333333333333332223 pc2051 (by decide +kernel)
  · exact digit_witness 176 33333333333333333333333333333333333332333333333333323333322 333333333333333333333333333333333333323333333333333233333223 pc2052 (by decide +kernel)
  · exact (h (by decide)).elim
  · exact digit_witness 178 33333333333333323333333333333333333333333333333333333332333 333333333333333233333333333333333333333333333333333333323333 pc2050 (by decide +kernel)
  · exact digit_witness 179 333333323333333333333333333333333333333233333333333333333322 3333333233333333333333333333333333333332333333333333333333223 pc2057 (by decide +kernel)
  · exact (h (by decide)).elim

set_option maxHeartbeats 3000000 in
private theorem block181 (n : ℕ) (hl : 181 ≤ n) (hu : n ≤ 195) (h : n % 3 ≠ 0) :
    ∃ q : ℕ, (10*q+3).Prime ∧ (∀ d ∈ Nat.digits 10 q, d = 2 ∨ d = 3) ∧ (Nat.digits 10 q).sum = n-3 := by
  interval_cases n
  · exact digit_witness 181 333333333333333333333333333333333323333333333333332333333333 3333333333333333333333333333333333233333333333333323333333333 pc2058 (by decide +kernel)
  · exact digit_witness 182 3333333333333333323333333333333333333333333333332333333333232 33333333333333333233333333333333333333333333333323333333332323 pc2063 (by decide +kernel)
  · exact (h (by decide)).elim
  · exact digit_witness 184 33333333333333333333333333333333333333333333333233332333323322 333333333333333333333333333333333333333333333332333323333233223 pc2070 (by decide +kernel)
  · exact digit_witness 185 33333333333333333333333333333333333333333332333333333333333222 333333333333333333333333333333333333333333323333333333333332223 pc2069 (by decide +kernel)
  · exact (h (by decide)).elim
  · exact digit_witness 187 33333333333333333332333333333333333333333333332333333333333333 333333333333333333323333333333333333333333333323333333333333333 pc2068 (by decide +kernel)
  · exact digit_witness 188 333333333333333333333332333333333332333333333333333333333333322 3333333333333333333333323333333333323333333333333333333333333223 pc2075 (by decide +kernel)
  · exact (h (by decide)).elim
  · exact digit_witness 190 3333333333333333333333333333333333333333333333233333323333333222 33333333333333333333333333333333333333333333332333333233333332223 pc2082 (by decide +kernel)
  · exact digit_witness 191 3333333333333333333323333333333333333333333333333233333333333232 33333333333333333333233333333333333333333333333332333333333332323 pc2081 (by decide +kernel)
  · exact (h (by decide)).elim
  · exact digit_witness 193 3333332333333333333333333333333333323333333333333333333333333333 33333323333333333333333333333333333233333333333333333333333333333 pc2080 (by decide +kernel)
  · exact digit_witness 194 33333333333333333333333333333333333323333233333333333333333333232 333333333333333333333333333333333333233332333333333333333333332323 pc2087 (by decide +kernel)
  · exact (h (by decide)).elim

set_option maxHeartbeats 3000000 in
private theorem block196 (n : ℕ) (hl : 196 ≤ n) (hu : n ≤ 210) (h : n % 3 ≠ 0) :
    ∃ q : ℕ, (10*q+3).Prime ∧ (∀ d ∈ Nat.digits 10 q, d = 2 ∨ d = 3) ∧ (Nat.digits 10 q).sum = n-3 := by
  interval_cases n
  · exact digit_witness 196 33323333333233333333333333333333333333333333333333333333333333333 333233333332333333333333333333333333333333333333333333333333333333 pc2086 (by decide +kernel)
  · exact digit_witness 197 33333333333333333333333333333333333333333333333233333333333333333 333333333333333333333333333333333333333333333332333333333333333333 pc2088 (by decide +kernel)
  · exact (h (by decide)).elim
  · exact digit_witness 199 333333333333333333233333333333333333333333333333333333233333333333 3333333333333333332333333333333333333333333333333333332333333333333 pc2091 (by decide +kernel)
  · exact digit_witness 200 3333333333333333333333333333332333333333333333333333333332333333232 33333333333333333333333333333323333333333333333333333333323333332323 pc2096 (by decide +kernel)
  · exact (h (by decide)).elim
  · exact digit_witness 202 33333333332333333333333333233333333333333333333333333333333333333222 333333333323333333333333332333333333333333333333333333333333333332223 pc2102 (by decide +kernel)
  · exact digit_witness 203 33333333333333333333333333333333323333333333333332333333333333333322 333333333333333333333333333333333233333333333333323333333333333333223 pc2103 (by decide +kernel)
  · exact (h (by decide)).elim
  · exact digit_witness 205 33333333333333333333333333333333332333333333333333333323333333333333 333333333333333333333333333333333323333333333333333333233333333333333 pc2104 (by decide +kernel)
  · exact digit_witness 206 333333333333333233333333333333333333333333233333333333333333333333232 3333333333333332333333333333333333333333332333333333333333333333332323 pc2106 (by decide +kernel)
  · exact (h (by decide)).elim
  · exact digit_witness 208 333333333333333333333333323333333333333333333332333333333333333333333 3333333333333333333333333233333333333333333333323333333333333333333333 pc2107 (by decide +kernel)
  · exact digit_witness 209 3333333333333333333333333333333233333333333333333333333333333333333222 33333333333333333333333333333332333333333333333333333333333333333332223 pc2114 (by decide +kernel)
  · exact (h (by decide)).elim

set_option maxHeartbeats 3000000 in
private theorem block211 (n : ℕ) (hl : 211 ≤ n) (hu : n ≤ 225) (h : n % 3 ≠ 0) :
    ∃ q : ℕ, (10*q+3).Prime ∧ (∀ d ∈ Nat.digits 10 q, d = 2 ∨ d = 3) ∧ (Nat.digits 10 q).sum = n-3 := by
  interval_cases n
  · exact digit_witness 211 3333332333333333333333333333333333333333333333333333233333333333333333 33333323333333333333333333333333333333333333333333332333333333333333333 pc2113 (by decide +kernel)
  · exact digit_witness 212 33333332333333333333333333333333333333333333332333333333333333333333232 333333323333333333333333333333333333333333333323333333333333333333332323 pc2121 (by decide +kernel)
  · exact (h (by decide)).elim
  · exact digit_witness 214 333333333333333333333333333333323333333332333333333333333333333333333222 3333333333333333333333333333333233333333323333333333333333333333333332223 pc2127 (by decide +kernel)
  · exact digit_witness 215 333333333333333333333233333333333333333333333333333333333323333333333322 3333333333333333333332333333333333333333333333333333333333233333333333223 pc2126 (by decide +kernel)
  · exact (h (by decide)).elim
  · exact digit_witness 217 333333333333333333333333333333333333333233333333333333333333333332333333 3333333333333333333333333333333333333332333333333333333333333333323333333 pc2128 (by decide +kernel)
  · exact digit_witness 218 3333333333333333333333333333333333333333333333323333333333333333333323232 33333333333333333333333333333333333333333333333233333333333333333333232323 pc2135 (by decide +kernel)
  · exact (h (by decide)).elim
  · exact digit_witness 220 3333333333333333333333332333333333333333333333333333333323333333333333333 33333333333333333333333323333333333333333333333333333333233333333333333333 pc2134 (by decide +kernel)
  · exact digit_witness 221 33333333333333333333333233333333333333333333332333333333333333333333332332 333333333333333333333332333333333333333333333323333333333333333333333323323 pc2140 (by decide +kernel)
  · exact (h (by decide)).elim
  · exact digit_witness 223 33333333333333333333332333333333333333333333333333333333333333333333333233 333333333333333333333323333333333333333333333333333333333333333333333332333 pc2139 (by decide +kernel)
  · exact digit_witness 224 323333333333333333333333333333332333333333333333333333333333333333333333232 3233333333333333333333333333333323333333333333333333333333333333333333332323 pc2149 (by decide +kernel)
  · exact (h (by decide)).elim

set_option maxHeartbeats 3000000 in
private theorem block226 (n : ℕ) (hl : 226 ≤ n) (hu : n ≤ 240) (h : n % 3 ≠ 0) :
    ∃ q : ℕ, (10*q+3).Prime ∧ (∀ d ∈ Nat.digits 10 q, d = 2 ∨ d = 3) ∧ (Nat.digits 10 q).sum = n-3 := by
  interval_cases n
  · exact digit_witness 226 2332333333333333333333333333333333333333333333333333333333333333333333333222 23323333333333333333333333333333333333333333333333333333333333333333333332223 pc2154 (by decide +kernel)
  · exact digit_witness 227 3332333333333333333333333333333333333333333323333333333333333333333333333232 33323333333333333333333333333333333333333333233333333333333333333333333332323 pc2155 (by decide +kernel)
  · exact (h (by decide)).elim
  · exact digit_witness 229 33333333333333333333333333333333333333333333323333333333333333333332333332322 333333333333333333333333333333333333333333333233333333333333333333323333323223 pc2160 (by decide +kernel)
  · exact digit_witness 230 33333333333333333333333333333333333333333333333333333333333333333333233332232 333333333333333333333333333333333333333333333333333333333333333333332333322323 pc2161 (by decide +kernel)
  · exact (h (by decide)).elim
  · exact digit_witness 232 333333333332333333333333333333333333333333333323333333333333333333333333332322 3333333333323333333333333333333333333333333333233333333333333333333333333323223 pc2166 (by decide +kernel)
  · exact digit_witness 233 333333333333333333333333333333333333233333333333333323333333333333333333333232 3333333333333333333333333333333333332333333333333333233333333333333333333332323 pc2167 (by decide +kernel)
  · exact (h (by decide)).elim
  · exact digit_witness 235 333333333333333333333333333333333333333333333333333333333223333333333333333333 3333333333333333333333333333333333333333333333333333333332233333333333333333333 pc2168 (by decide +kernel)
  · exact digit_witness 236 3333333333233333333333333333332333333333333333333333333333333333333333333333232 33333333332333333333333333333323333333333333333333333333333333333333333333332323 pc2172 (by decide +kernel)
  · exact (h (by decide)).elim
  · exact digit_witness 238 33333333333333333333333333333333333333333333333333323333333323333333333333323322 333333333333333333333333333333333333333333333333333233333333233333333333333233223 pc2179 (by decide +kernel)
  · exact digit_witness 239 32333333333333333333333333333333233333333333333333333333333333333333333333333322 323333333333333333333333333333332333333333333333333333333333333333333333333333223 pc2176 (by decide +kernel)
  · exact (h (by decide)).elim

set_option maxHeartbeats 3000000 in
private theorem block241 (n : ℕ) (hl : 241 ≤ n) (hu : n ≤ 255) (h : n % 3 ≠ 0) :
    ∃ q : ℕ, (10*q+3).Prime ∧ (∀ d ∈ Nat.digits 10 q, d = 2 ∨ d = 3) ∧ (Nat.digits 10 q).sum = n-3 := by
  interval_cases n
  · exact digit_witness 241 33323333333333333332333333333333333333333333333333333333333333333333333333333333 333233333333333333323333333333333333333333333333333333333333333333333333333333333 pc2178 (by decide +kernel)
  · exact digit_witness 242 333333333323333333333333333333333323333333333333333333333333333333333333333233332 3333333333233333333333333333333333233333333333333333333333333333333333333332333323 pc2185 (by decide +kernel)
  · exact (h (by decide)).elim
  · exact digit_witness 244 3333333333333333333333333333333333333333333333333333333333333333333333323333322322 33333333333333333333333333333333333333333333333333333333333333333333333233333223223 pc2191 (by decide +kernel)
  · exact digit_witness 245 3333233333333333333333333333333333333333333333333333333333333333333333333333233232 33332333333333333333333333333333333333333333333333333333333333333333333333332332323 pc2189 (by decide +kernel)
  · exact (h (by decide)).elim
  · exact digit_witness 247 3333333333333333333333333333333332333333333333333333333333333333333333333333333233 33333333333333333333333333333333323333333333333333333333333333333333333333333332333 pc2190 (by decide +kernel)
  · exact digit_witness 248 33333333333333333333333333333323333333333323333333333333333333333333333333333333322 333333333333333333333333333333233333333333233333333333333333333333333333333333333223 pc2194 (by decide +kernel)
  · exact (h (by decide)).elim
  · exact digit_witness 250 33333332333333333333333333333333333333333333333333323333333333333333333333333333333 333333323333333333333333333333333333333333333333333233333333333333333333333333333333 pc2193 (by decide +kernel)
  · exact digit_witness 251 333333333333333333333323332333333333333333333333333333333333333333333333333333333232 3333333333333333333333233323333333333333333333333333333333333333333333333333333332323 pc2196 (by decide +kernel)
  · exact (h (by decide)).elim
  · exact digit_witness 253 333333333333333333333333332333233333333333333333333333333333333333333333333333333333 3333333333333333333333333323332333333333333333333333333333333333333333333333333333333 pc2197 (by decide +kernel)
  · exact digit_witness 254 3333333333333333333333333333333333333333333323333333333333333233333333333333333333232 33333333333333333333333333333333333333333333233333333333333332333333333333333333332323 pc2202 (by decide +kernel)
  · exact (h (by decide)).elim

set_option maxHeartbeats 3000000 in
private theorem block256 (n : ℕ) (hl : 256 ≤ n) (hu : n ≤ 270) (h : n % 3 ≠ 0) :
    ∃ q : ℕ, (10*q+3).Prime ∧ (∀ d ∈ Nat.digits 10 q, d = 2 ∨ d = 3) ∧ (Nat.digits 10 q).sum = n-3 := by
  interval_cases n
  · exact digit_witness 256 33333333333333333333333333333333332333333333333333333323333333333333333333333333333222 333333333333333333333333333333333323333333333333333333233333333333333333333333333332223 pc2207 (by decide +kernel)
  · exact digit_witness 257 33333333333333333333333333333332332333333333333333333333333333333333333333333333323332 333333333333333333333333333333323323333333333333333333333333333333333333333333333233323 pc2206 (by decide +kernel)
  · exact (h (by decide)).elim
  · exact digit_witness 259 333333332333333333333333333333333333333333333333333333333333333333333333323333333332322 3333333323333333333333333333333333333333333333333333333333333333333333333233333333323223 pc2209 (by decide +kernel)
  · exact digit_witness 260 333333333333333333333333333333333333332333333333332333333333333333333333333323333333332 3333333333333333333333333333333333333323333333333323333333333333333333333333233333333323 pc2210 (by decide +kernel)
  · exact (h (by decide)).elim
  · exact digit_witness 262 3333333333333333333333333333333333333333333333333233332333333333333333333333333333332322 33333333333333333333333333333333333333333333333332333323333333333333333333333333333323223 pc2213 (by decide +kernel)
  · exact digit_witness 263 3333333333333332333333333333333333333333333333333333333333323333333333333333333333233332 33333333333333323333333333333333333333333333333333333333333233333333333333333333332333323 pc2212 (by decide +kernel)
  · exact (h (by decide)).elim
  · exact digit_witness 265 33333233333333333333333333333333333333333333333333333333333333333333333333333332333323322 333332333333333333333333333333333333333333333333333333333333333333333333333333323333233223 pc2215 (by decide +kernel)
  · exact digit_witness 266 33333333333233333333333333333333333333333333333333333332333333333333333333333333333333322 333333333332333333333333333333333333333333333333333333323333333333333333333333333333333223 pc2216 (by decide +kernel)
  · exact (h (by decide)).elim
  · exact digit_witness 268 33333333333333333333333333333333333333233333333333333333333333333333333333333333332333333 333333333333333333333333333333333333332333333333333333333333333333333333333333333323333333 pc2217 (by decide +kernel)
  · exact digit_witness 269 333333333333333333333333333333333333333333333333333333333333333333333233233333332333333332 3333333333333333333333333333333333333333333333333333333333333333333332332333333323333333323 pc2221 (by decide +kernel)
  · exact (h (by decide)).elim

set_option maxHeartbeats 3000000 in
private theorem block271 (n : ℕ) (hl : 271 ≤ n) (hu : n ≤ 285) (h : n % 3 ≠ 0) :
    ∃ q : ℕ, (10*q+3).Prime ∧ (∀ d ∈ Nat.digits 10 q, d = 2 ∨ d = 3) ∧ (Nat.digits 10 q).sum = n-3 := by
  interval_cases n
  · exact digit_witness 271 3333333333333333333333333333333333332333333333333333333332333333333333333333333333333332322 33333333333333333333333333333333333323333333333333333333323333333333333333333333333333323223 pc2225 (by decide +kernel)
  · exact digit_witness 272 3333333333333333333333333333332333333333333333333333333333323333333333332333333333333333332 33333333333333333333333333333323333333333333333333333333333233333333333323333333333333333323 pc2224 (by decide +kernel)
  · exact (h (by decide)).elim
  · exact digit_witness 274 33333333333333333333333333333333323333333333333333333333333333333333333233333333333332333322 333333333333333333333333333333333233333333333333333333333333333333333332333333333333323333223 pc2227 (by decide +kernel)
  · exact digit_witness 275 33333323333333333333333333333333233333333333333333333333333333333333333333333333333333333232 333333233333333333333333333333332333333333333333333333333333333333333333333333333333333332323 pc2226 (by decide +kernel)
  · exact (h (by decide)).elim
  · exact digit_witness 277 333333333333333333333333333323333333333333333333323333333333333333333333333333333332333333322 3333333333333333333333333333233333333333333333333233333333333333333333333333333333323333333223 pc2232 (by decide +kernel)
  · exact digit_witness 278 333333333333332333333333333333333333333333333333233333333333333333333333323333333333333333332 3333333333333323333333333333333333333333333333332333333333333333333333333233333333333333333323 pc2231 (by decide +kernel)
  · exact (h (by decide)).elim
  · exact digit_witness 280 3333333333333333333333333333333333333333333333333333333333333333333233332333333333333333233322 33333333333333333333333333333333333333333333333333333333333333333332333323333333333333332333223 pc2235 (by decide +kernel)
  · exact digit_witness 281 3333333333333333333333333333332333333333333333333333333333333333333333233333333333332333333332 33333333333333333333333333333323333333333333333333333333333333333333332333333333333323333333323 pc2234 (by decide +kernel)
  · exact (h (by decide)).elim
  · exact digit_witness 283 33333333333333333333333333333333333333333333333333333333333333333333323323333333333333333333222 333333333333333333333333333333333333333333333333333333333333333333333233233333333333333333332223 pc2237 (by decide +kernel)
  · exact digit_witness 284 33333333333333333333333333333333333333333323333333333333333333333333333333333333233333323333332 333333333333333333333333333333333333333333233333333333333333333333333333333333332333333233333323 pc2236 (by decide +kernel)
  · exact (h (by decide)).elim

set_option maxHeartbeats 3000000 in
private theorem block286 (n : ℕ) (hl : 286 ≤ n) (hu : n ≤ 300) (h : n % 3 ≠ 0) :
    ∃ q : ℕ, (10*q+3).Prime ∧ (∀ d ∈ Nat.digits 10 q, d = 2 ∨ d = 3) ∧ (Nat.digits 10 q).sum = n-3 := by
  interval_cases n
  · exact digit_witness 286 333333333333323333333333333333333332333333333333333333333333333333333333333333333333333332333322 3333333333333233333333333333333333323333333333333333333333333333333333333333333333333333323333223 pc2238 (by decide +kernel)
  · exact digit_witness 287 333333333333333333333333333333333333333333332333333323333333333333333333333333333333333333323332 3333333333333333333333333333333333333333333323333333233333333333333333333333333333333333333233323 pc2239 (by decide +kernel)
  · exact (h (by decide)).elim
  · exact digit_witness 289 3333333323333333333333333333333333333333333333333333333333333333333233333333333333333333333332322 33333333233333333333333333333333333333333333333333333333333333333332333333333333333333333333323223 pc2242 (by decide +kernel)
  · exact digit_witness 290 3333333333333333333333333333333333333333333333333333333333333333333333333333333333333223333323332 33333333333333333333333333333333333333333333333333333333333333333333333333333333333332233333233323 pc2243 (by decide +kernel)
  · exact (h (by decide)).elim
  · exact digit_witness 292 33333333333333333333333333333333333333333333333323333333333333323333333333333333323333333333333322 333333333333333333333333333333333333333333333333233333333333333233333333333333333233333333333333223 pc2245 (by decide +kernel)
  · exact digit_witness 293 33333333333333333333323333333333333333333233333333333333333333333333333333333333333332333333333332 333333333333333333333233333333333333333332333333333333333333333333333333333333333333323333333333323 pc2244 (by decide +kernel)
  · exact (h (by decide)).elim
  · exact digit_witness 295 333333333333333323333333333333333333233333333333333333333333333333333333333333333333333333333332322 3333333333333333233333333333333333332333333333333333333333333333333333333333333333333333333333323223 pc2246 (by decide +kernel)
  · exact digit_witness 296 333333333333333333333333333333333333333333333233333333333333333333333333333333333333332333333323332 3333333333333333333333333333333333333333333332333333333333333333333333333333333333333323333333233323 pc2247 (by decide +kernel)
  · exact (h (by decide)).elim
  · exact digit_witness 298 3333333333333333333333333333333333333333333323333333333333333333333333333333333323333333333333323322 33333333333333333333333333333333333333333333233333333333333333333333333333333333233333333333333233223 pc2249 (by decide +kernel)
  · exact digit_witness 299 3323333333333333333333333333233333333333333333333333333333333333333333333333333332333333333333333332 33233333333333333333333333332333333333333333333333333333333333333333333333333333323333333333333333323 pc2248 (by decide +kernel)
  · exact (h (by decide)).elim

theorem small_witness (n : ℕ) (hn : 150 < n) (hm : n ≤ 300) (h : n % 3 ≠ 0) :
    ∃ q : ℕ, (10*q+3).Prime ∧ (∀ d ∈ Nat.digits 10 q, d = 2 ∨ d = 3) ∧ (Nat.digits 10 q).sum = n-3 := by
  by_cases hn165 : n ≤ 165
  · exact block151 n (by omega) hn165 h
  by_cases hn180 : n ≤ 180
  · exact block166 n (by omega) hn180 h
  by_cases hn195 : n ≤ 195
  · exact block181 n (by omega) hn195 h
  by_cases hn210 : n ≤ 210
  · exact block196 n (by omega) hn210 h
  by_cases hn225 : n ≤ 225
  · exact block211 n (by omega) hn225 h
  by_cases hn240 : n ≤ 240
  · exact block226 n (by omega) hn240 h
  by_cases hn255 : n ≤ 255
  · exact block241 n (by omega) hn255 h
  by_cases hn270 : n ≤ 270
  · exact block256 n (by omega) hn270 h
  by_cases hn285 : n ≤ 285
  · exact block271 n (by omega) hn285 h
  exact block286 n (by omega) hm h

/-- Cubes may occur only in these two nonzero residue classes.
The prime-power count need not distinguish primes from higher powers. -/
def H1 : Prop := ∀ s : ℕ, 300 < s → (s % 9 = 1 ∨ s % 9 = 8) →
    ∃ A : Finset ℕ, 2^(s/4) ≤ A.card ∧ ∀ q ∈ A, IsPrimePow (10*q+3) ∧
        (∀ d ∈ Nat.digits 10 q, d = 2 ∨ d = 3) ∧ (Nat.digits 10 q).sum = s - 3

/-- Without cubes a smaller count suffices. -/
def H2 : Prop := ∀ s : ℕ, 300 < s → ¬ 3 ∣ s → s % 9 ≠ 1 → s % 9 ≠ 8 →
    ∃ A : Finset ℕ, 2^(s/5) ≤ A.card ∧ ∀ q ∈ A, IsPrimePow (10*q+3) ∧
        (∀ d ∈ Nat.digits 10 q, d = 2 ∨ d = 3) ∧ (Nat.digits 10 q).sum = s - 3

theorem main : H1 → H2 → OMA.R_oeis_a133223_R1.H2 := by
  intro h₁ h₂ s hs hn
  by_cases hu : s ≤ 300
  · exact small_witness s hs hu (by simpa [Nat.dvd_iff_mod_eq_zero] using hn)
  by_cases hr : s%9 = 1 ∨ s%9 = 8
  · obtain ⟨A,hc,h⟩ := h₁ s (by omega) hr
    exact power_to_prime s 3 (by omega) hn (.inl rfl) (by omega) A hc h
  obtain ⟨A,hc,h⟩ := h₂ s (by omega) hn (by omega) (by omega)
  exact power_to_prime s 5 (by omega) hn (.inr rfl) (by omega) A hc h

end OMA.R_oeis_a133223_R1_H2_R1
