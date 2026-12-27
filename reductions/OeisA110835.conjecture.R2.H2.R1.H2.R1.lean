import OMAReductions.R_OeisA110835_conjecture_R2_H2_R1

/-!
# One prime bracket per square and per product of consecutive integers

For an anchor A = s(s+e), e = 0 or 1, use two primes p < A < q.
The index a is the last offset with a(a-e) < A-p. For all products above p
having factor sum 2s+e, just the upper endpoint at that last offset matters.
For larger factor sums, the deficit from A gains a whole factor in the
identity below. This permits a prime gap exceeding s by a square-root term.

These are sufficient conditions. The proof covers every multiplier m ≥ 8,
without the upper strip bound in the assigned step.
-/

-- Credit: @kumagi

namespace OMA.R_OeisA110835_conjecture_R2_H2_R1_H2_R1

/-- At a square the limiting left offset is a square. -/
def H1 : Prop := ∀ s : ℕ, 9 ≤ s →
  ∃ p q a : ℕ, p.Prime ∧ q.Prime ∧ p < s^2 ∧ s^2 < q ∧
    p + a^2 < s^2 ∧ s^2 ≤ p + (a+1)^2 ∧
    q + a^2 ≤ s^2 + s + a ∧
    q ≤ p + s + 2 + (s + (s^2 - p - 1)).sqrt

/-- At a pronic number the limiting left offset is a(a-1). -/
def H2 : Prop := ∀ s : ℕ, 8 ≤ s →
  let A := s * (s+1)
  ∃ p q a : ℕ, p.Prime ∧ q.Prime ∧ p < A ∧ A < q ∧ 1 ≤ a ∧
    p + a^2 < A + a ∧ A + (a+1) ≤ p + (a+1)^2 ∧
    q + a^2 ≤ A + s + 2*a ∧
    q ≤ p + s + 3 + (s + (A - p - 1)).sqrt

/-- Fixed factor sum: the last admissible offset gives the smallest right
endpoint. This is the discrete monotonicity of k(k-e-1). -/
theorem last_offset {s e p q a k d A : ℕ}
    (he : e ≤ 1) (ha : e ≤ a) (hk : e ≤ k)
    (hmax : A + e*(a+1) ≤ p + (a+1)^2)
    (hcap : q + a^2 ≤ A + s + (1+e)*a)
    (hd : k^2 = d + e*k) (hleft : p + d < A) :
    q + d ≤ A + s + k := by
  have hka : k ≤ a := by
    by_contra! h
    have h1 : a+1 ≤ k := h
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le h1
    rw [hu] at hd
    nlinarith [Nat.mul_le_mul_right u he]
  rcases hka.eq_or_lt with h | h
  · subst k
    nlinarith
  have hsum : 1 + e ≤ a + k := by omega
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hka
  have hh := Nat.mul_le_mul_right u hsum
  rw [hu] at hh hcap
  nlinarith only [hd, hh, hcap]

/-- For a factor sum at least one larger, k² ≥ s+d+(1+e)k.
The additional distance between p and the start of the window can be
credited toward the square root without losing a unit to rounding. -/
theorem extra_layer {s e p q k d A : ℕ}
    (hs : 0 < s) (he : e ≤ 1) (hk : e ≤ k)
    (hgap : q ≤ p + s + 2 + e + (s + (A-p-1)).sqrt)
    (hd : s + d + (1+e)*k ≤ k^2) (hleft : p + d < A) :
    q + d ≤ A + s + k := by
  let r := k - e
  have hr : k = r + e := (Nat.sub_add_cancel hk).symm
  have hbase : s + d < r^2 := by
    have hpos : 0 < k := by
      by_contra! h
      have : k = 0 := by omega
      simp [this] at hd
      omega
    rw [hr] at hd hpos
    interval_cases e <;> nlinarith
  let t := A - (p + d + 1)
  have ht : A = p + d + 1 + t := by dsimp [t]; omega
  have hl : A - p - 1 = d + t := by omega
  have ht2 : t ≤ t^2 := by simpa [sq] using Nat.le_mul_self t
  have hb : (s + (A-p-1)).sqrt < r+t := Nat.sqrt_lt'.mpr (by rw [hl]; nlinarith)
  omega

private theorem bracket {s e p q a n m : ℕ}
    (hs : 0 < s) (he : e ≤ 1) (ha : e ≤ a)
    (hp : p.Prime) (hq : q.Prime) (hpa : p < s*(s+e)) (hu : s*(s+e) < q)
    (hmax : s*(s+e) + e*(a+1) ≤ p + (a+1)^2)
    (hcap : q + a^2 ≤ s*(s+e) + s + (1+e)*a)
    (hgap : q ≤ p + s + 2 + e + (s + (s*(s+e)-p-1)).sqrt)
    (hlo : n*m ≤ s*(s+e)) (hhi : s*(s+e) ≤ n*m+s)
    (hn : s+e ≤ n) (hsum : 2*s+e ≤ n+m) :
    ∃ l : ℕ, l.Prime ∧ n*m ≤ l ∧ l ≤ n*(m+1) := by
  rw [Nat.mul_add, mul_one]
  by_cases h : n*m ≤ p
  · exact ⟨p, hp, h, by omega⟩
  let d := s*(s+e)-n*m
  have hdef : n*m+d = s*(s+e) := Nat.add_sub_of_le hlo
  have hleft : p+d < s*(s+e) := by omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show s ≤ n by omega)
  have hke : e ≤ k := by omega
  refine ⟨q, hq, by omega, ?_⟩
  suffices q+d ≤ s*(s+e)+s+k by omega
  rcases hsum.eq_or_lt with hsum | hsum
  · have eq : k^2 = d + e*k := by
      rw [hk] at hdef hsum
      nlinarith only [hdef, congrArg (fun v => (s+k)*v) hsum]
    exact last_offset he ha hke hmax hcap eq hleft
  · have ge : s+d+(1+e)*k ≤ k^2 := by
      have ht : 2*s+e+1 ≤ n+m := hsum
      rw [hk] at hdef ht
      nlinarith only [hdef, Nat.mul_le_mul_left (s+k) ht]
    exact extra_layer hs he hke hgap ge hleft

/-- The two one-parameter estimates control the full large-multiplier range. -/
theorem all_windows (h₁ : H1) (h₂ : H2) (n m : ℕ) (hm : 8 ≤ m) (hmn : m < n) :
    ∃ p : ℕ, p.Prime ∧ n*m ≤ p ∧ p ≤ n*(m+1) := by
  let s := (n*m).sqrt
  have hs : 8 ≤ s := Nat.le_sqrt'.mpr (by nlinarith)
  have lo : s^2 ≤ n*m := Nat.sqrt_le' _
  have hi : n*m < (s+1)^2 := Nat.lt_succ_sqrt' _
  have hn : s+1 ≤ n := by nlinarith
  have hdisc : 4*(n*m) < (n+m)^2 := by nlinarith [Nat.mul_le_mul hmn hmn]
  by_cases side : n*m ≤ s*(s+1)
  · obtain ⟨p,q,a,hp,hq,hpa,hu,ha,_,hmax,hcap,hgap⟩ := h₂ s hs
    have hsum : 2*s+1 ≤ n+m := by
      by_contra! h
      have hh := Nat.pow_le_pow_left (show n+m ≤ 2*s by omega) 2
      nlinarith
    exact bracket (e := 1) (by omega : 0 < s) le_rfl ha hp hq hpa hu
      (by simpa using hmax) (by simpa using hcap) (by simpa [Nat.add_assoc] using hgap)
      side (by nlinarith) hn hsum
  · obtain ⟨p,q,a,hp,hq,hpa,hu,_,hmax,hcap,hgap⟩ := h₁ (s+1) (by omega)
    have hsum : 2*(s+1) ≤ n+m := by
      by_contra! h
      have hh := Nat.pow_le_pow_left (show n+m ≤ 2*s+1 by omega) 2
      nlinarith
    exact bracket (e := 0) (by omega : 0 < s+1) (by decide) (Nat.zero_le a) hp hq
      (by simpa [sq] using hpa) (by simpa [sq] using hu)
      (by simpa [sq] using hmax) (by simpa [sq] using hcap) (by simpa [sq] using hgap)
      (by nlinarith) (by nlinarith) hn hsum

theorem main : H1 → H2 → OMA.R_OeisA110835_conjecture_R2_H2_R1.H2 := by
  intro h₁ h₂ n m hm hmn _
  exact all_windows h₁ h₂ n m hm hmn

end OMA.R_OeisA110835_conjecture_R2_H2_R1_H2_R1
