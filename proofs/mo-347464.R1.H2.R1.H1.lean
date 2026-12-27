-- Credit: @longvvy
import OMAReductions.R_mo_347464_R1_H2_R1

/-!
Sort each side and put the smaller minimum first, giving pairs (p,s) and (q,r).
For p < q write P = p² - 1, and likewise Q, R, S. With m = PQ and n = Q - P,
the equation implies mR = S(m - nR) with nR < m. Thus Q < 2P and r² ≤ m / n + 1.
We check the possible even p,q,r directly. Only when m - nR divides mR do
we need to test whether the resulting S + 1 is a square.
-/

namespace SmallEven

private def den (a : ℕ) : ℕ := a * a - 1

private def allBelow (n : ℕ) (test : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun k prev => test k && prev) n

private def exclude (m n R : ℕ) : Bool :=
  let t := Nat.sub m (Nat.mul n R)
  let u := Nat.mul m R
  !(Nat.beq (Nat.mod u t) 0 && (let x := u / t + 1; Nat.beq (Nat.sqrt x ^ 2) x))

-- The indices i, j, j + k are half of p, q, r. The case k = 0 includes q = r.
private def row (i : ℕ) : Bool :=
  let P := den (2 * i)
  allBelow (212 - i) fun h =>
    let j := i + 1 + h
    let Q := den (2 * j)
    let m := P * Q
    let n := Q - P
    Nat.ble (2 * P) Q ||
      allBelow (Nat.sqrt (m / n + 1) / 2 + 1 - j) fun k =>
        exclude m n (den (2 * (j + k)))

private def block (lo len : ℕ) : Bool :=
  allBelow len fun k => row (lo + k)

private theorem allBelow_spec {n : ℕ} {f : ℕ → Bool} (h : allBelow n f = true)
    {i : ℕ} (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (f n && allBelow n f) = true at h
    rw [Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact ih h.2 hlt
    · exact h.1

private theorem block_spec {lo len i : ℕ} (h : block lo len = true)
    (hlo : lo ≤ i) (hhi : i < lo + len) : row i = true := by
  have hu := allBelow_spec h (show i - lo < len by omega)
  simpa only [Nat.add_sub_of_le hlo] using hu

private theorem no_square {m n R s : ℕ} (hs : 14 ≤ s)
    (ht : n * R < m) (he : m * R = den s * (m - n * R))
    (hx : exclude m n R = true) : False := by
  have ht' := Nat.sub_pos_of_lt ht
  have hs' : den s + 1 = s * s := Nat.sub_add_cancel (by nlinarith)
  change (!(Nat.beq ((m * R) % (m - n * R)) 0 &&
    Nat.beq (Nat.sqrt (m * R / (m - n * R) + 1) ^ 2)
      (m * R / (m - n * R) + 1))) = true at hx
  rw [he, Nat.mul_mod_left, Nat.mul_div_cancel _ ht', hs', Nat.sqrt_eq, pow_two,
    Nat.beq_refl, Nat.beq_refl] at hx
  contradiction

private theorem row_spec {i j k : ℕ} (hi : row i = true) (hij : i < j) (hj : j ≤ 212)
    (hjk : j ≤ k)
    (hq : den (2*j) < 2 * den (2*i))
    (hn : den (2*i) < den (2*j))
    (hr : (den (2*j) - den (2*i)) * den (2*k) < den (2*i) * den (2*j)) :
    exclude (den (2*i) * den (2*j)) (den (2*j) - den (2*i)) (den (2*k)) = true := by
  have h := allBelow_spec hi (show j - (i + 1) < 212 - i by omega)
  dsimp only at h
  rw [Nat.add_sub_of_le hij, Bool.or_eq_true, Nat.ble_eq] at h
  replace h := h.resolve_left hq.not_ge
  have hdiv := (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hn)).mpr
    ((Nat.mul_comm ..).le.trans hr.le)
  have hroot := Nat.le_sqrt.mpr (show 2*k * (2*k) ≤
      den (2*i) * den (2*j) / (den (2*j) - den (2*i)) + 1 from
    le_trans (b := den (2*k) + 1) (by unfold den; omega) (Nat.add_le_add_right hdiv 1))
  have hx := allBelow_spec h (i := k - j) (by omega)
  simpa only [Nat.add_sub_of_le hjk] using hx

-- Each block covers between 54,000 and 60,000 triples.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 64000000 in
private theorem checked {i : ℕ} (hlo : 7 ≤ i) (hhi : i ≤ 150) : row i = true := by
  have part7 : block 7 71 = true := by decide +kernel
  have part78 : block 78 19 = true := by decide +kernel
  have part97 : block 97 13 = true := by decide +kernel
  have part110 : block 110 11 = true := by decide +kernel
  have part121 : block 121 9 = true := by decide +kernel
  have part130 : block 130 8 = true := by decide +kernel
  have part138 : block 138 7 = true := by decide +kernel
  have part145 : block 145 6 = true := by decide +kernel
  by_cases h7 : i < 78
  · exact block_spec part7 (by omega) (by omega)
  by_cases h78 : i < 97
  · exact block_spec part78 (by omega) (by omega)
  by_cases h97 : i < 110
  · exact block_spec part97 (by omega) (by omega)
  by_cases h110 : i < 121
  · exact block_spec part110 (by omega) (by omega)
  by_cases h121 : i < 130
  · exact block_spec part121 (by omega) (by omega)
  by_cases h130 : i < 138
  · exact block_spec part130 (by omega) (by omega)
  by_cases h138 : i < 145
  · exact block_spec part138 (by omega) (by omega)
  exact block_spec part145 (by omega) (by omega)

private def balance (p s q r : ℕ) : Prop :=
  (den p + den s) * den q * den r = (den q + den r) * den p * den s

private theorem den_pos {a : ℕ} (ha : 14 ≤ a) : 0 < den a :=
  Nat.sub_pos_of_lt (by nlinarith)

private theorem den_mono {a b : ℕ} (h : a ≤ b) : den a ≤ den b :=
  Nat.sub_le_sub_right (Nat.mul_self_le_mul_self h) 1

-- Move the two terms containing S to the same side, without signed subtraction.
private theorem split_eq {P Q R S : ℕ} (hle : P ≤ Q)
    (h : (P + S) * Q * R = (Q + R) * P * S) :
    P * Q * R + S * ((Q - P) * R) = S * (P * Q) := by
  apply Nat.add_right_cancel (m := S * (P * R))
  calc
    _ = P * Q * R + S * (((Q - P) + P) * R) := by ring
    _ = (P + S) * Q * R := by rw [Nat.sub_add_cancel hle]; ring
    _ = (Q + R) * P * S := h
    _ = _ := by ring

private theorem ordered {p s q r : ℕ}
    (hp : 14 ≤ p) (hs : 14 ≤ s) (hle : p ≤ q) (hqr : q ≤ r) (hmax : p ≤ 300)
    (ep : Even p) (eq : Even q) (er : Even r) (h : balance p s q r) :
    p = q ∧ s = r := by
  have hP := den_pos hp
  have hQ := den_pos (hp.trans hle)
  have hR := den_pos ((hp.trans hle).trans hqr)
  have he := split_eq (den_mono hle) (S := den s) (R := den r) h
  rcases hle.eq_or_lt with heq | hpq
  · subst q
    rw [Nat.sub_self, Nat.zero_mul, Nat.mul_zero, Nat.add_zero, Nat.mul_comm (den s)] at he
    have hr := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hP hP) he
    have hS := den_pos hs
    refine ⟨rfl, Nat.mul_self_inj.mp ?_⟩
    unfold den at hr hS hR
    omega
  have hPQ : den p < den q := by
    have hlt := Nat.mul_self_lt_mul_self hpq
    unfold den at hP ⊢
    omega
  have ht : (den q - den p) * den r < den p * den q := by
    by_contra! hle'
    have := Nat.mul_le_mul_left (den s) hle'
    have := Nat.mul_pos (Nat.mul_pos hP hQ) hR
    omega
  have hcert : den p * den q * den r =
      den s * (den p * den q - (den q - den p) * den r) := by
    rw [Nat.mul_sub, ← he, Nat.add_sub_cancel]
  have h2 : den q < 2 * den p := by
    by_contra! hlarge
    exact ht.not_ge (Nat.mul_le_mul (by omega) (den_mono hqr))
  have hbound : q ≤ 424 := by
    by_contra! hg
    have hu := den_mono hmax
    have hl := den_mono (show 425 ≤ q by omega)
    norm_num [den] at hu hl h2
    omega
  obtain ⟨i, rfl⟩ := even_iff_two_dvd.mp ep
  obtain ⟨j, rfl⟩ := even_iff_two_dvd.mp eq
  obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp er
  exact (no_square hs ht hcert (row_spec (i := i) (j := j) (k := k)
    (checked (by omega) (by omega)) (by omega) (by omega) (by omega) h2 hPQ ht)).elim

private theorem sort_balance (a b c d : ℕ) :
    balance (min a b) (max a b) (min c d) (max c d) ↔ balance a b c d := by
  rcases le_total a b with hab | hab <;> rcases le_total c d with hcd | hcd <;>
    simp [balance, hab, hcd, add_comm, mul_assoc, mul_comm, mul_left_comm]

private theorem sort_even {a b : ℕ} (ha : Even a) (hb : Even b) :
    Even (min a b) ∧ Even (max a b) := by
  rcases le_total a b with hab | hab <;> simp [hab, ha, hb]

private theorem sum_den {a b : ℕ} (ha : 14 ≤ a) (hb : 14 ≤ b) :
    a ^ 2 + b ^ 2 - 2 = den a + den b := by
  have ha' := den_pos ha
  have hb' := den_pos hb
  unfold den at *
  rw [pow_two, pow_two]
  omega

end SmallEven

open SmallEven in
theorem OMA.solution : OMA.R_mo_347464_R1_H2_R1.H1 := by
  intro a b c d hmax ha hb hc hd ea eb ec ed h
  rw [sum_den ha hb, sum_den hc hd] at h
  simp only [pow_two] at h
  have hsort := (sort_balance a b c d).mpr h
  obtain ⟨e₁, e₂⟩ := sort_even ea eb
  obtain ⟨e₃, e₄⟩ := sort_even ec ed
  have hab := (min_le_left a b).trans (le_max_left a b)
  have hcd := (min_le_left c d).trans (le_max_left c d)
  have hu := (min_le_left a b).trans hmax
  have same : min a b = min c d ∧ max a b = max c d := by
    rcases le_total (min a b) (min c d) with hle | hle
    · exact ordered (le_min ha hb) (ha.trans (le_max_left ..)) hle hcd hu e₁ e₃ e₄ hsort
    · obtain ⟨h₁, h₂⟩ := ordered (le_min hc hd) (hc.trans (le_max_left c d))
        hle hab (hle.trans hu) e₃ e₁ e₂ (Eq.symm hsort)
      exact ⟨h₁.symm, h₂.symm⟩
  clear * - same
  omega
