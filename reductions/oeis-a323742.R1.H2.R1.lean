import OMAReductions.R_oeis_a323742_R1

/-!
# A323742, fifteen digits: a four-digit CRT sieve

Use the *smallest* base for the final interval. It is shorter than the CRT
period even after the loss of a factor 16 when both outer bases are even.
Each choice of two more digits in the smallest base leaves only two binary
prefix adjustments and no progression index. Only seven inner digits remain.

Based on the two-digit synchronization of @PanoramicaSystems in oeis-a323742.R1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a323742.R1.H3.lean
-- Credit: @dywsy21 for pair_bound, ends, the digit decomposition in lift_four
-- and the extraction of two-digit congruences from the parent in main.
-/

namespace OMA.R_oeis_a323742_R1_H2_R1

lemma pair_bound {q x y : ℕ} (hx : x < q) (hy : y < q) : x + q*y < q^2 := by
  have h := Nat.mul_le_mul_left q (show y+1 ≤ q from hy)
  rw [Nat.mul_add, Nat.mul_one] at h
  rw [sq]
  omega

lemma ends {q x y a b : ℕ} (hx : x < q) (hy : y < q) (ha : a < q) (hb : b < q)
    (he : x + q*y ≡ (b+q*a)/q + q*((b+q*a)%q) [MOD q^2]) : x = a ∧ y = b := by
  have hq : 0 < q := by omega
  rw [Nat.add_mul_div_left _ _ hq, Nat.add_mul_mod_self_left, Nat.div_eq_of_lt hb,
    Nat.mod_eq_of_lt hb, zero_add] at he
  have e := he.eq_of_lt_of_lt (pair_bound hx hy) (pair_bound ha hb)
  have h := congrArg (· % q) e
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt ha] at h
  exact ⟨h, Nat.eq_of_mul_eq_mul_left hq (by omega)⟩

set_option maxHeartbeats 1600000 in
lemma lift_four {q N : ℕ} (hq : 2 ≤ q)
    (lo : q^14 ≤ N) (hi : N < q^15)
    (hs : N ≡ (N/q^13)/q + q*((N/q^13)%q) [MOD q^2])
    (hp : (((q.digits N).drop 2).take 11).reverse = ((q.digits N).drop 2).take 11) :
    N % q^4 = Nat.ofDigits q (q.digits (N/q^11)).reverse := by
  have hl : (q.digits N).length = 15 := by
    have l := (Nat.lt_digits_length_iff (by omega : 1 < q) N).mpr lo
    have u := (Nat.digits_length_le_iff (by omega : 1 < q) N).mpr hi
    omega
  have shape : ∃ a b c d e f g h i j k l m n o, q.digits N = [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o] := by
    match hd : q.digits N, hl with
    | [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o], _ => exact ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,rfl⟩
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,hd⟩ := shape
  have bounds : ∀ u ∈ [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o], u < q := by
    rw [← hd]
    exact fun _ hu => Nat.digits_lt_base hq hu
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true] at bounds
  have ht : N/q^13 = n+q*o := by
    rw [Nat.self_div_pow_eq_ofDigits_drop 13 N hq, hd]
    change Nat.ofDigits q [n,o] = _
    simp [Nat.ofDigits_cons]
  have hb : N%q^2 = a+q*b := by
    rw [Nat.self_mod_pow_eq_ofDigits_take 2 N hq, hd]
    change Nat.ofDigits q [a,b] = _
    simp [Nat.ofDigits_cons]
  have he := (Nat.mod_modEq N (q^2)).trans hs
  rw [ht,hb] at he
  obtain ⟨hao,hbn⟩ := ends (by omega) (by omega) (by omega) (by omega) he
  subst o n
  rw [hd] at hp
  change [m,l,k,j,i,h,g,f,e,d,c] = [c,d,e,f,g,h,i,j,k,l,m] at hp
  simp only [List.cons.injEq] at hp
  obtain ⟨hmc,hld,_⟩ := hp
  subst m l
  have hn : 0 < N := (show 0 < q^14 by positivity).trans_le lo
  have nz := Nat.getLast_digit_ne_zero q hn.ne'
  simp only [hd] at nz
  change a ≠ 0 at nz
  rw [Nat.self_div_pow_eq_ofDigits_drop 11 N hq, Nat.self_mod_pow_eq_ofDigits_take 4 N hq, hd]
  change Nat.ofDigits q [a,b,c,d] = Nat.ofDigits q (q.digits (Nat.ofDigits q [d,c,b,a])).reverse
  have valid : ∀ x ∈ [d,c,b,a], x < q := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    omega
  rw [Nat.digits_ofDigits q hq [d,c,b,a] valid (fun _ => nz)]
  rfl

lemma adjacent (b : ℕ) : (b^4).Coprime ((b+1)^4) :=
  (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right b)).pow 4 4

lemma odd_moduli (b : ℕ) (hb : b%2 = 1) :
    (b^4*(b+1)^4).Coprime ((b+2)^4) := by
  have co : b.Coprime (b+2) := by
    apply Nat.coprime_self_add_right.mpr
    change b.gcd 2 = 1
    rw [Nat.gcd_comm, Nat.gcd_rec, hb]
    decide
  exact (co.pow 4 4).mul_left (adjacent (b+1))

lemma even_moduli (b : ℕ) (hb : b%2 = 0) :
    Nat.gcd (b^4*(b+1)^4) ((b+2)^4) = 16 := by
  rw [(adjacent (b+1)).gcd_mul_right_cancel]
  obtain ⟨m, hm⟩ : ∃ m, b = 2*m := ⟨b/2, by omega⟩
  rw [hm, show 2*m+2 = 2*(m+1) by ring, mul_pow, mul_pow, Nat.gcd_mul_left,
    (adjacent m).gcd_eq_one]
  rfl

lemma period_bound (b : ℕ) (hb : 2 ≤ b) :
    b^11 ≤ Nat.lcm (b^4*(b+1)^4) ((b+2)^4) := by
  have hg : Nat.gcd (b^4*(b+1)^4) ((b+2)^4) ≤ 16 := by
    rcases show b%2 = 0 ∨ b%2 = 1 by omega with h|h
    · exact (even_moduli b h).le
    · rw [(odd_moduli b h).gcd_eq_one]
      decide
  have h : 16*b^11 ≤ b^4*(b+1)^4*(b+2)^4 := by
    obtain ⟨t, rfl⟩ : ∃ t, b = t+2 := ⟨b-2, by omega⟩
    ring_nf
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 16 by decide)
  exact h.trans (by rw [← Nat.gcd_mul_lcm]; exact Nat.mul_le_mul_right _ hg)

lemma offset {N L D : ℕ} (hD : 0 < D) (lo : L ≤ N) (hi : N < L + D) :
    ∃ u ≤ 1, N/D = L/D + u := by
  have h₁ := Nat.div_le_div_right (c := D) lo
  have h₂ := Nat.div_le_div_right (c := D) hi.le
  rw [Nat.add_div_right _ hD] at h₂
  exact ⟨N/D - L/D, by omega, by omega⟩

lemma reconstruct {N L P r : ℕ} (hl : L ≤ N) (hu : N < L+P) (hr : N ≡ r [MOD P]) :
    N = L + (r + P - L%P)%P := by
  have hP : 0 < P := by omega
  have h₁ : N ≡ r + P [MOD P] := hr.trans (by simp [Nat.ModEq])
  have hs := h₁.sub hl (show L%P ≤ r+P by have := Nat.mod_lt L hP; omega)
    (Nat.mod_modEq L P).symm
  change (N-L)%P = _ at hs
  rw [Nat.mod_eq_of_lt (show N-L < P by omega)] at hs
  omega

lemma core {q N : ℕ} (hq : 2 ≤ q) (lo : q^14 ≤ N) (hi : N < q^15)
    (hp : (((q.digits N).drop 2).take 11).reverse = ((q.digits N).drop 2).take 11) :
    (((q.digits N).drop 4).take 7).reverse = ((q.digits N).drop 4).take 7 := by
  have hl : (q.digits N).length = 15 := by
    have l := (Nat.lt_digits_length_iff (by omega : 1 < q) N).mpr lo
    have u := (Nat.digits_length_le_iff (by omega : 1 < q) N).mpr hi
    omega
  match hd : q.digits N, hl with
  | [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o], _ =>
    rw [hd] at hp
    change [m,l,k,j,i,h,g,f,e,d,c] = [c,d,e,f,g,h,i,j,k,l,m] at hp
    simp only [List.cons.injEq] at hp
    obtain ⟨_,_,hke,hjf,hig,_⟩ := hp
    subst k j i
    rfl

/-- Pairwise coprime moduli: one ordinary CRT candidate. -/
def H1 : Prop :=
  ∀ b : ℕ, 2 ≤ b → b < 9834 → ∀ hb : b%2 = 1,
    let B := b+1
    let C := b+2
    let d := if 42 ≤ b then 2 else B^13 / b^13 + 1
    ∀ j e t u f v z : ℕ, 0 < j → j < 14 → e ≤ 2 → t ≤ 14 → u ≤ d →
    f < b^2 → v ≤ 1 → z ≤ 1 →
    let x := (B*j+7)/14-e
    let y := (7*x+t)%B
    let A := (((B*x+y)*B^13)/b^13+u)*b^2+f
    let L := A*b^11
    let M := L/B^11+v
    let D := L/C^11+z
    let rev := fun q a : ℕ => Nat.ofDigits q (q.digits a).reverse
    let R := (Nat.chineseRemainder (adjacent b) (rev b A) (rev B M)).val
    let r := (Nat.chineseRemainder (odd_moduli b hb) R (rev C D)).val
    let P := b^4*B^4*C^4
    let N := L + (r+P-L%P)%P
    (C^14 ≤ N ∧ N < b^15) → N/b^11 = A → N/B^11 = M → N/C^11 = D →
    ¬ ∀ i < 3,
      let inner := (((b+i).digits N).drop 4).take 7
      inner.reverse = inner

/-- Even outer bases: enforce compatibility modulo 16 and use the shorter period. -/
def H2 : Prop :=
  ∀ b : ℕ, 2 ≤ b → b < 9834 → ∀ hb : b%2 = 0,
    let B := b+1
    let C := b+2
    let d := if 42 ≤ b then 2 else B^13 / b^13 + 1
    ∀ j e t u f v z : ℕ, 0 < j → j < 14 → e ≤ 2 → t ≤ 14 → u ≤ d →
    f < b^2 → v ≤ 1 → z ≤ 1 →
    let x := (B*j+7)/14-e
    let y := (7*x+t)%B
    let A := (((B*x+y)*B^13)/b^13+u)*b^2+f
    let L := A*b^11
    let M := L/B^11+v
    let D := L/C^11+z
    let rev := fun q a : ℕ => Nat.ofDigits q (q.digits a).reverse
    let R := (Nat.chineseRemainder (adjacent b) (rev b A) (rev B M)).val
    ∀ h : R ≡ rev C D [MOD 16],
    let r := (Nat.chineseRemainder' (m := C^4) (n := b^4*B^4)
      (a := R) (b := rev C D) (by rw [even_moduli b hb]; exact h)).val
    let P := b^4*B^4*C^4/16
    let N := L + (r+P-L%P)%P
    (C^14 ≤ N ∧ N < b^15) → N/b^11 = A → N/B^11 = M → N/C^11 = D →
    ¬ ∀ i < 3,
      let inner := (((b+i).digits N).drop 4).take 7
      inner.reverse = inner

set_option maxHeartbeats 2400000 in
theorem main : H1 → H2 → OMA.R_oeis_a323742_R1.H2 := by
  intro oddCase evenCase b hb htop k B C p d j e t u v hj hj' he ht hu _ x y L A D R r w
    _ hr₁ hr₂ N hN _ _ ha hm hc hp
  have hn : N ≡ r [MOD Nat.lcm (b^2*B^2) (C^2)] := Nat.add_mul_mod_self_left _ _ _
  have hR : N ≡ R [MOD b^2*B^2] := (hn.of_dvd (Nat.dvd_lcm_left _ _)).trans hr₁
  have crt := (Nat.chineseRemainder (OMA.R_oeis_a323742_R1.squares b)
    (A/b+b*(A%b)) (x+B*y)).property
  have ha' := (hR.of_dvd (dvd_mul_right (b^2) (B^2))).trans crt.1
  have hm' := (hR.of_dvd (dvd_mul_left (B^2) (b^2))).trans crt.2
  have hc' := (hn.of_dvd (Nat.dvd_lcm_right _ _)).trans hr₂
  change N/b^13 = A at ha
  change N/B^13 = B*x+y at hm
  change N/C^13 = D at hc
  rw [← ha] at ha'
  rw [← hc] at hc'
  have hB : 0 < B := by dsimp [B]; omega
  have hy : y < B := Nat.mod_lt _ hB
  have mid : N ≡ (N/B^13)/B+B*((N/B^13)%B) [MOD B^2] := by
    rw [hm, Nat.mul_add_div hB, Nat.mul_add_mod, Nat.div_eq_of_lt hy, Nat.mod_eq_of_lt hy, add_zero]
    exact hm'
  change C^14 ≤ N ∧ N < b^15 at hN
  have lo : ∀ q : ℕ, q ≤ b+2 → q^14 ≤ N :=
    fun _ h => (Nat.pow_le_pow_left h 14).trans hN.1
  have hi : ∀ q : ℕ, b ≤ q → N < q^15 :=
    fun _ h => hN.2.trans_le (Nat.pow_le_pow_left h 15)
  have hC : 0 < C := by dsimp [C]; omega
  let f := N/b^11 % b^2
  have hf : f < b^2 := Nat.mod_lt _ (by positivity)
  let a := A*b^2+f
  have ea : N/b^11 = a := by
    have h : N/b^11/b^2 = A := by rw [Nat.div_div_eq_div_mul, ← pow_add]; exact ha
    have et := Nat.div_add_mod (N/b^11) (b^2)
    rw [h, mul_comm] at et
    exact et.symm
  let T := a*b^11
  have low : T ≤ N := by
    change a*b^11 ≤ N
    rw [← ea]
    exact Nat.div_mul_le_self _ _
  have high : N < T+b^11 := by
    have h := (Nat.div_lt_iff_lt_mul (by positivity : 0 < b^11)).mp (Nat.lt_succ_self (N/b^11))
    rw [ea, Nat.succ_mul] at h
    exact h
  obtain ⟨s,hs,em⟩ := offset (show 0 < B^11 by positivity) low
    (high.trans_le (Nat.add_le_add_left (Nat.pow_le_pow_left (Nat.le_succ b) 11) T))
  obtain ⟨z,hz,ec⟩ := offset (show 0 < C^11 by positivity) low
    (high.trans_le (Nat.add_le_add_left (Nat.pow_le_pow_left (show b ≤ C by dsimp [C]; omega) 11) T))
  let m := T/B^11+s
  let c := T/C^11+z
  let rev := fun q a : ℕ => Nat.ofDigits q (q.digits a).reverse
  have ha4 := lift_four hb (lo b (by omega)) (hi b le_rfl) ha' (hp 0 (by decide))
  have hm4 := lift_four (q := B) (by dsimp [B]; omega) (lo B (by dsimp [B]; omega))
    (hi B (Nat.le_succ _)) mid (hp 1 (by decide))
  have hc4 := lift_four (q := C) (by dsimp [C]; omega) (lo C le_rfl)
    (hi C (by dsimp [C]; omega)) hc' (hp 2 (by decide))
  rw [ea] at ha4
  rw [em] at hm4
  rw [ec] at hc4
  let S := (Nat.chineseRemainder (adjacent b) (rev b a) (rev B m)).val
  have hS : N ≡ S [MOD b^4*B^4] :=
    Nat.chineseRemainder_modEq_unique (adjacent b)
      ((Nat.mod_modEq N _).symm.trans (congrArg (· % b^4) ha4))
      ((Nat.mod_modEq N _).symm.trans (congrArg (· % B^4) hm4))
  have hU : N ≡ rev C c [MOD C^4] :=
    (Nat.mod_modEq N _).symm.trans (congrArg (· % C^4) hc4)
  let P := Nat.lcm (b^4*B^4) (C^4)
  have upper : N < T+P := high.trans_le (Nat.add_le_add_left (period_bound b hb) T)
  have inner : ∀ i < 3,
      let l := (((b+i).digits N).drop 4).take 7
      l.reverse = l := by
    intro i hi'
    exact core (by omega) (lo _ (by omega)) (hi _ (by omega)) (hp i hi')
  have exclude (K : ℕ) (heq : N = K)
      (rule : (C^14 ≤ K ∧ K < b^15) → K/b^11 = a → K/B^11 = m → K/C^11 = c →
        ¬ ∀ i < 3,
          let l := (((b+i).digits K).drop 4).take 7
          l.reverse = l) : False := by
    rw [← heq] at rule
    exact rule hN ea em ec inner
  rcases show b%2 = 1 ∨ b%2 = 0 by omega with h|h
  · have g := odd_moduli b h
    have hp' : P = b^4*B^4*C^4 := by
      have hh := Nat.gcd_mul_lcm (b^4*B^4) (C^4)
      rw [g.gcd_eq_one, one_mul] at hh
      exact hh
    have eq := reconstruct low upper (Nat.mod_lcm
      (hS.trans (Nat.chineseRemainder g S (rev C c)).property.1.symm)
      (hU.trans (Nat.chineseRemainder g S (rev C c)).property.2.symm))
    rw [hp'] at eq
    have rule := oddCase b hb htop h j e t u f s z hj hj' he ht hu hf hs hz
    exact exclude _ eq rule
  · have g : Nat.gcd (b^4*B^4) (C^4) = 16 := even_moduli b h
    have compat := (hS.symm.of_dvd (Nat.gcd_dvd_left _ (C^4))).trans
      (hU.of_dvd (Nat.gcd_dvd_right _ _))
    have h16 : S ≡ rev C c [MOD 16] := by rw [← g]; exact compat
    have hp' : P = b^4*B^4*C^4/16 := by
      rw [← Nat.gcd_mul_lcm, g, Nat.mul_div_cancel_left _ (by decide : 0 < 16)]
    have eq := reconstruct low upper (Nat.mod_lcm
      (hS.trans (Nat.chineseRemainder' compat).property.1.symm)
      (hU.trans (Nat.chineseRemainder' compat).property.2.symm))
    rw [hp'] at eq
    have rule := evenCase b hb htop h j e t u f s z hj hj' he ht hu hf hs hz h16
    exact exclude _ eq rule

end OMA.R_oeis_a323742_R1_H2_R1
