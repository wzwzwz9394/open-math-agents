import OMAReductions.R_oeis_a051179_R2
import Mathlib

-- Reduction oeis-a051179.R2.H2.R1 of step oeis-a051179.R2.H2
-- Credit: @MonMothma1ABY

/-!
# When can a Fermat number fail to produce a new record?

Write Fₙ = 2^(2^n)+1, M = 2^(n+2). If a prime p from an earlier Fⱼ
blocks the record, group the prime factors of Fₙ into integers x strictly
below p until every two groups have product at least p. Lucas's congruence
persists under grouping, so each x is 1 modulo M.

The crucial quantitative restriction comes from expanding the product
modulo M². Since Fₙ is 1 modulo M², the positive sum of x−1 over all
groups is at least M². For k groups this gives M² ≤ (p−2)k. On the other
hand (n+2)k ≤ 2^n by size, whence p ≥ 4(n+2)M+2. Also k > 2^(n−j).
These estimates count multiplicities and require no squarefreeness.

At n = 12 the nonadjacent cases therefore have 5 ≤ j ≤ 10 and k ≤ 292.
After that, induction needs only adjacent comparisons. For Fₘ = pc and
n = m+1, three to five groups force c² < (p−1)^(k−2). Six or more also
force p < c² by taking three disjoint pairs.

The remaining product exclusions concern integers, with no need to prove
the primality of the groups. Any such product would itself prevent a
record, since each prime dividing it divides a group smaller than p.
-/

namespace OMA.R_oeis_a051179_R2_H2_R1

namespace FermatRecord
open Nat

/-- The first order contribution to a product of numbers congruent to one. -/
lemma firstOrder (M : ℕ) (L : List ℕ) (block : ∀ x ∈ L, ∃ u : ℕ, x = u * M + 1) :
    ∃ a b : ℕ, (L.map (· - 1)).sum = M*a ∧ L.prod = 1 + M*a + M^2*b := by
  induction L with
  | nil => exact ⟨0, 0, by simp, by simp⟩
  | cons x xs ih =>
    obtain ⟨u, rfl⟩ := block x (by simp)
    obtain ⟨a, b, ha, hb⟩ := ih (fun y hy => block y (by simp [hy]))
    refine ⟨u+a, b + u*a + u*M*b, ?_, ?_⟩
    · rw [List.map_cons, List.sum_cons, ha, Nat.add_sub_cancel]
      ring
    · rw [List.prod_cons, hb]
      ring

lemma weight (M : ℕ) (L : List ℕ) (block : ∀ x ∈ L, ∃ u : ℕ, x = u * M + 1)
    (gt : 1 < L.prod) (sq : M^2 ∣ L.prod - 1) :
    M^2 ≤ (L.map (· - 1)).sum := by
  obtain ⟨a,b,ha,hb⟩ := firstOrder M L block
  have t : M^2 ∣ (L.map (· - 1)).sum := by
    rw [ha]
    have sub : L.prod - 1 = M*a + M^2*b := by omega
    rw [sub] at sq
    exact (Nat.dvd_add_iff_left (dvd_mul_right (M^2) b)).mpr sq
  apply Nat.le_of_dvd _ t
  have aux : ∀ l : List ℕ, 1 < l.prod → 0 < (l.map (· - 1)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.prod_cons, List.map_cons, List.sum_cons]
      by_cases h : x ≤ 1
      · intro g
        have hx := (Nat.mul_le_mul_right xs.prod h)
        rw [one_mul] at hx
        have := ih (lt_of_lt_of_le g hx)
        omega
      · omega
  exact aux L gt

lemma bounds (L : List ℕ) (p : ℕ) (cap : ∀ x ∈ L, x < p) :
    (L.map (· - 1)).sum ≤ (p-2)*L.length ∧ L.prod ≤ (p-1)^L.length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have up := cap x (by simp)
    obtain ⟨a,b⟩ := ih (fun y hy => cap y (by simp [hy]))
    rw [List.map_cons, List.sum_cons, List.prod_cons, List.length_cons, pow_succ', Nat.mul_succ]
    exact ⟨by omega, Nat.mul_le_mul (by omega) b⟩

lemma exp_bound (n : ℕ) (lo : 12 ≤ n) : 2 * (n+2) ≤ 2^n := by
  induction n, lo using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; omega

lemma square_dvd (n : ℕ) (lo : 12 ≤ n) : (2^(n+2))^2 ∣ fermatNumber n - 1 := by
  rw [fermatNumber, Nat.add_sub_cancel, ← pow_mul, mul_comm (n+2)]
  exact pow_dvd_pow 2 (exp_bound n lo)


/-- A factorization into blocks smaller than p, where the product of
any two blocks reaches or exceeds p. -/
lemma compress {M p : ℕ} (L : List ℕ)
    (h : ∀ x ∈ L, 1 < x ∧ x < p ∧ ∃ u : ℕ, x = u*M+1) :
    ∃ S : List ℕ, S.prod = L.prod ∧ S.length ≤ L.length ∧
      (∀ x ∈ S, 1 < x ∧ x < p ∧ ∃ u : ℕ, x = u*M+1) ∧
      S.Pairwise (fun x y => p ≤ x*y) := by
  induction L with
  | nil => exact ⟨[], rfl, le_rfl, by simp, by simp⟩
  | cons x L ih =>
    obtain ⟨S, sp, sl, hs, pair⟩ := ih (fun y hy => h y (by simp [hy]))
    have hx := h x (by simp)
    by_cases good : ∀ y ∈ S, p ≤ x*y
    · refine ⟨x :: S, by simp [sp], by simp [sl], ?_, List.pairwise_cons.mpr ⟨good, pair⟩⟩
      simpa [hx] using hs
    push Not at good
    obtain ⟨y,hy,small⟩ := good
    have hxy : 1 < x*y ∧ x*y < p ∧ ∃ u : ℕ, x*y = u*M+1 := by
      obtain ⟨a,ha⟩ := hx.2.2
      obtain ⟨b,hb⟩ := (hs _ hy).2.2
      refine ⟨one_lt_mul_of_lt_of_le hx.1 (hs _ hy).1.le, small, a+b+a*b*M, ?_⟩
      rw [ha,hb]
      ring
    obtain ⟨l,r,e⟩ := List.append_of_mem hy
    subst S
    refine ⟨x*y :: (l ++ r), ?_, ?_, ?_, ?_⟩
    · rw [List.prod_cons, List.prod_cons, ← sp, List.prod_append, List.prod_append,
        List.prod_cons]
      ac_rfl
    · simp only [List.length_append, List.length_cons] at sl ⊢
      omega
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hxy
      exact hs z (by simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto)
    · obtain ⟨left,right,mix⟩ := List.pairwise_append.mp pair
      obtain ⟨yr,rr⟩ := List.pairwise_cons.mp right
      refine List.pairwise_cons.mpr ⟨?_, List.pairwise_append.mpr ⟨left,rr,?_⟩⟩
      · intro z hz
        have b : p ≤ y*z := by
          rcases List.mem_append.mp hz with hz | hz
          · rw [mul_comm]; exact mix z hz y (by simp)
          · exact yr z hz
        exact b.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left y (by have := hx.1; omega)))
      · exact fun z hz w hw => mix z hz w (by simp [hw])

/-- The exponents double at each step. -/
lemma gaps {n j p : ℕ} (hj : j < n) (pd : p ∣ fermatNumber j) (S : List ℕ)
    (sp : S.prod = fermatNumber n) (cap : ∀ x ∈ S, x < p) :
    2^(n-j) < S.length := by
  by_contra! le
  have b := (bounds S p cap).2
  rw [sp] at b
  have f := three_le_fermatNumber j
  have u := Nat.le_of_dvd (show 0 < fermatNumber j by omega) pd
  unfold fermatNumber at u b
  have e : p-1 ≤ 2^2^j := Nat.sub_le_iff_le_add.mpr u
  have base : 1 ≤ (2:ℕ)^2^j := Nat.succ_le_of_lt (by positivity : 0 < (2:ℕ)^2^j)
  have top := (Nat.pow_le_pow_left e S.length).trans (Nat.pow_le_pow_right base le)
  rw [← pow_mul, ← pow_add, Nat.add_sub_of_le hj.le] at top
  omega

/-- Each block is larger than the common modulus. -/
lemma block_limit (n : ℕ) (L : List ℕ) (lp : L.prod = fermatNumber n)
    (hl : ∀ x ∈ L, 1 < x ∧ ∃ u : ℕ, x = u*2^(n+2)+1) :
    (n+2)*L.length ≤ 2^n := by
  have lower : ∀ S : List ℕ, (∀ x ∈ S, 2^(n+2) < x) → 2^((n+2)*S.length) ≤ S.prod := by
    intro S
    induction S with
    | nil => simp
    | cons y S ih =>
      intro h
      rw [List.length_cons, Nat.mul_succ, pow_add, List.prod_cons, mul_comm]
      exact Nat.mul_le_mul (h y (by simp)).le (ih fun z hz => h z (by simp [hz]))
  have lt : ∀ x ∈ L, 2^(n+2) < x := by
    intro x hx
    obtain ⟨gt,u,eq⟩ := hl x hx
    have up : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp at eq; omega)
    have := Nat.le_mul_of_pos_left (2^(n+2)) up
    omega
  by_contra! ge
  have e := Nat.pow_le_pow_right (by decide : 0 < 2) ge
  have b := lower L lt
  rw [lp, fermatNumber] at b
  rw [pow_succ] at e
  have h := three_le_fermatNumber n
  unfold fermatNumber at h
  omega


lemma threshold {n p : ℕ} (lo : 12 ≤ n) (S : List ℕ)
    (sp : S.prod = fermatNumber n)
    (bl : ∀ x ∈ S, 1 < x ∧ x < p ∧ ∃ u : ℕ, x = u*2^(n+2)+1) :
    4*(n+2)*2^(n+2)+2 ≤ p ∧ (n+2)*S.length ≤ 2^n ∧
      (2^(n+2))^2 ≤ (p-2)*S.length := by
  have len := block_limit n S sp (fun x hx => ⟨(bl x hx).1, (bl x hx).2.2⟩)
  have prod : 1 < S.prod := by rw [sp]; exact lt_trans (by decide : 1 < 2) (two_lt_fermatNumber n)
  have w := weight (2^(n+2)) S (fun x hx => (bl x hx).2.2) prod (by
    rw [sp]; exact square_dvd n lo)
  have size := w.trans (bounds S p (fun x hx => (bl x hx).2.1)).1
  refine ⟨?_, len, size⟩
  have a : 4*(n+2)*2^(n+2) ≤ p-2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^n by positivity)
    calc
      2^n * (4*(n+2)*2^(n+2)) = (n+2)*(2^(n+2))^2 := by rw [pow_add]; ring
      _ ≤ (n+2)*((p-2)*S.length) := Nat.mul_le_mul_left _ size
      _ = ((n+2)*S.length)*(p-2) := by ring
      _ ≤ 2^n*(p-2) := Nat.mul_le_mul_right _ len
  have : 0 < 4*(n+2)*2^(n+2) := by positivity
  omega

/-- An unconditional lower bound, independent of the three remaining
product exclusions. It also applies to nonsquarefree Fermat numbers. -/
theorem large_prime {n : ℕ} (lo : 12 ≤ n) :
    ∃ q ∈ (fermatNumber n).primeFactors, 4*(n+2)*2^(n+2) < q := by
  by_contra! cap
  let B := 4*(n+2)*2^(n+2)
  have ne : fermatNumber n ≠ 0 := by have := three_le_fermatNumber n; omega
  have h : ∀ x ∈ (fermatNumber n).primeFactorsList, 1 < x ∧ x < B+1 ∧
      ∃ u : ℕ, x = u*2^(n+2)+1 := by
    intro x hx
    obtain ⟨prime, div⟩ := (mem_primeFactorsList ne).mp hx
    exact ⟨prime.one_lt, Nat.lt_succ_of_le (cap x (mem_primeFactors.mpr ⟨prime,div,ne⟩)),
      fermat_primeFactors_one_lt n x (by omega) prime div⟩
  have bad : B+2 ≤ B+1 := (threshold lo _ (prod_primeFactorsList ne) h).1
  omega

lemma six {p : ℕ} (S : List ℕ) (pos : ∀ x ∈ S, 1 < x)
    (pair : S.Pairwise (fun x y => p ≤ x*y)) (len : 6 ≤ S.length) :
    p^3 ≤ S.prod := by
  have pairs (T : List ℕ) (h : T.Pairwise (fun x y => p ≤ x*y))
      (b : ∀ x ∈ T, 1 < x) (i : ℕ) (l : 2*i ≤ T.length) : p^i ≤ T.prod := by
    induction i generalizing T with
    | zero =>
      rw [pow_zero]
      induction T with
      | nil => simp
      | cons x xs ih =>
        rw [List.prod_cons]
        have xx := b x (by simp)
        have rest := ih (List.pairwise_cons.mp h).2 (fun y hy => b y (by simp [hy])) (by simp)
        exact le_trans rest (Nat.le_mul_of_pos_left _ (by omega))
    | succ i ih =>
      match T with
      | [] | [_] => simp at l <;> omega
      | x :: y :: xs =>
        obtain ⟨xall,rest⟩ := List.pairwise_cons.mp h
        have sub := (List.pairwise_cons.mp rest).2
        rw [_root_.pow_succ', List.prod_cons, List.prod_cons, ← mul_assoc]
        exact Nat.mul_le_mul (xall y (by simp)) (ih xs sub (fun z hz => b z (by simp [hz]))
          (by simp only [List.length_cons] at l; omega))
  exact pairs S pair pos 3 len

lemma small_previous {p c m : ℕ} (hc : fermatNumber m = p*c)
    (h : p^3 ≤ fermatNumber (m+1)) : p < c^2 := by
  have g := three_le_fermatNumber m
  rw [fermatNumber_succ] at h
  have lt : (fermatNumber m - 1)^2 + 1 < (fermatNumber m)^2 := by
    have eq : fermatNumber m - 1 + 1 = fermatNumber m := by omega
    nlinarith
  have v := lt_of_le_of_lt h lt
  rw [hc, mul_pow, pow_succ p 2] at v
  exact lt_of_mul_lt_mul_left v (by positivity)


/-- A blocking prime forces a controlled product of pairwise unmergeable factors. -/
lemma obstruction {n j p : ℕ} (lo : 12 ≤ n) (hj : j < n) (hp : p.Prime)
    (pd : p ∣ fermatNumber j) (cap : ∀ q ∈ (fermatNumber n).primeFactors, q ≤ p) :
    ∃ S : List ℕ, S.prod = fermatNumber n ∧
      (∀ x ∈ S, 1 < x ∧ x < p ∧ ∃ u : ℕ, x = u*2^(n+2)+1) ∧
      S.Pairwise (fun x y => p ≤ x*y) ∧
      4*(n+2)*2^(n+2)+2 ≤ p ∧ (n+2)*S.length ≤ 2^n ∧
      (2^(n+2))^2 ≤ (p-2)*S.length ∧ 2^(n-j) < S.length := by
  have ne := (show fermatNumber n ≠ 0 by have := three_le_fermatNumber n; omega)
  have h : ∀ x ∈ (fermatNumber n).primeFactorsList, 1 < x ∧ x < p ∧
      ∃ u : ℕ, x = u*2^(n+2)+1 := by
    intro x hx
    obtain ⟨prime, div⟩ := (mem_primeFactorsList ne).mp hx
    refine ⟨prime.one_lt, lt_of_le_of_ne (cap x (mem_primeFactors.mpr ⟨prime,div,ne⟩)) ?_,
      fermat_primeFactors_one_lt n x (by omega) prime div⟩
    rintro rfl
    exact hp.not_dvd_one (by
      have cop := coprime_fermatNumber_fermatNumber hj.ne
      rw [← cop.gcd_eq_one]
      exact Nat.dvd_gcd pd div)
  obtain ⟨S,sp,_,bl,pair⟩ := compress _ h
  rw [prod_primeFactorsList ne] at sp
  obtain ⟨a,b,c⟩ := threshold lo S sp bl
  exact ⟨S,sp,bl,pair,a,b,c,gaps hj pd S sp (fun x hx => (bl x hx).2.1)⟩


/-- A short list also bounds the square of the old cofactor. -/
lemma cofactor {p c m : ℕ} (hc : fermatNumber m = p*c)
    (S : List ℕ) (sp : S.prod = fermatNumber (m+1)) (cap : ∀ x ∈ S, x < p)
    (len : 2 ≤ S.length) : c^2 < (p-1)^(S.length-2) := by
  have hcpos : 0 < c := by
    have := three_le_fermatNumber m
    by_contra! e
    rw [show c = 0 by omega, mul_zero] at hc
    omega
  have b : (p-1)*c ≤ fermatNumber m - 1 := by
    rw [hc, Nat.sub_mul, one_mul]
    omega
  have a : (p-1)^2 * c^2 < S.prod := by
    rw [sp, fermatNumber_succ, ← mul_pow]
    exact Nat.lt_succ_of_le (Nat.pow_le_pow_left b 2)
  have v := lt_of_lt_of_le a (bounds S p cap).2
  have hlt : (p-1)^2 * c^2 < (p-1)^2 * (p-1)^(S.length-2) := by
    rw [← pow_add, Nat.add_sub_of_le len]
    exact v
  exact lt_of_mul_lt_mul_left hlt (Nat.zero_le _)

end FermatRecord

open Nat FermatRecord OMA.S_oeis_a051179

/-- The finite starting comparison with the nonadjacent Fermat numbers.
The index and length bounds need no assumptions on earlier records. -/
def H1 : Prop :=
  ∀ (j p : ℕ) (S : List ℕ), 5 ≤ j → j ≤ 10 → p.Prime → p ∣ fermatNumber j →
    917506 ≤ p → 2^(12-j) < S.length → S.length ≤ 292 →
    268435456 ≤ (p-2)*S.length →
    (∀ x ∈ S, 1 < x ∧ x < p ∧ ∃ u : ℕ, x = u*16384+1) →
    S.Pairwise (fun x y => p ≤ x*y) → S.prod ≠ fermatNumber 12

/-- Short products. The unknowns are three, four or five integers in
one residue class. No primality assumption on those integers is needed. -/
def H2 : Prop :=
  ∀ (m p c : ℕ) (S : List ℕ), 11 ≤ m → p.Prime → fermatNumber m = p*c →
    4*(m+3)*2^(m+3)+2 ≤ p → 3 ≤ S.length → S.length ≤ 5 →
    c^2 < (p-1)^(S.length-2) → (2^(m+3))^2 ≤ (p-2)*S.length →
    (∀ x ∈ S, 1 < x ∧ x < p ∧ ∃ u : ℕ, x = u*2^(m+3)+1) →
    S.Pairwise (fun x y => p ≤ x*y) → S.prod ≠ fermatNumber (m+1)

/-- A long product can occur only if the old prime is smaller than the
square of its cofactor. Six blocks already give three disjoint pairs. -/
def H3 : Prop :=
  ∀ (m p c : ℕ) (S : List ℕ), 11 ≤ m → p.Prime → fermatNumber m = p*c →
    4*(m+3)*2^(m+3)+2 ≤ p → p < c^2 → c^2 < (p-1)^(S.length-2) →
    6 ≤ S.length → (m+3)*S.length ≤ 2^(m+1) → (2^(m+3))^2 ≤ (p-2)*S.length →
    (∀ x ∈ S, 1 < x ∧ x < p ∧ ∃ u : ℕ, x = u*2^(m+3)+1) →
    S.Pairwise (fun x y => p ≤ x*y) → S.prod ≠ fermatNumber (m+1)

lemma adjacent (short : H2) (long : H3) {m p : ℕ}
    (lo : 11 ≤ m) (hp : p.Prime) (pd : p ∣ fermatNumber m) :
    ∃ q ∈ (fermatNumber (m+1)).primeFactors, p < q := by
  by_contra! cap
  obtain ⟨S,sp,bl,pair,cut,len,size,g⟩ :=
    obstruction (n := m+1) (by omega) (Nat.lt_succ_self _) hp pd cap
  rw [Nat.add_sub_cancel_left, pow_one] at g
  obtain ⟨c,hc⟩ := pd
  have up := cofactor hc S sp (fun x hx => (bl x hx).2.1) g.le
  by_cases k : S.length ≤ 5
  · exact short m p c S lo hp hc cut g k up size bl pair sp
  · have low : 6 ≤ S.length := by omega
    have h := six S (fun x hx => (bl x hx).1) pair low
    rw [sp] at h
    exact long m p c S lo hp hc cut (small_previous hc h) up low len size bl pair sp

lemma initial (start : H1) {j p : ℕ} (hj : j ≤ 10) (hp : p.Prime)
    (pd : p ∣ fermatNumber j) : ∃ q ∈ (fermatNumber 12).primeFactors, p < q := by
  by_contra! cap
  obtain ⟨S,sp,bl,pair,cut,len,size,g⟩ :=
    obstruction (n := 12) le_rfl (by omega) hp pd cap
  change 917506 ≤ p at cut
  change 14*S.length ≤ 4096 at len
  have index : 5 ≤ j := by
    by_contra! e
    have pos := three_le_fermatNumber j
    have b := (Nat.le_of_dvd (by omega : 0 < fermatNumber j) pd).trans
      (fermatNumber_mono (show j ≤ 4 by omega))
    change p ≤ 65537 at b
    omega
  exact start j p S index hj hp pd cut g (by omega) size bl pair sp

/-- Propagate the comparison. Only the first index needs a check against
a collection of older Fermat numbers. -/
lemma propagate (start : H1) (short : H2) (long : H3) (n : ℕ) (lo : 12 ≤ n) :
    ∀ j < n, ∀ p : ℕ, p.Prime → p ∣ fermatNumber j →
      ∃ q ∈ (fermatNumber n).primeFactors, p < q := by
  induction n, lo using Nat.le_induction with
  | base =>
    intro j hj p hp pd
    by_cases last : j = 11
    · subst j
      exact adjacent short long le_rfl hp pd
    · exact initial start (by omega) hp pd
  | succ n hn ih =>
    intro j hj p hp pd
    by_cases last : j = n
    · subst j
      exact adjacent short long (by omega) hp pd
    · obtain ⟨q, hq, large⟩ := ih j (by omega) p hp pd
      obtain ⟨prime, div, _⟩ := mem_primeFactors.mp hq
      obtain ⟨r, hr, more⟩ := adjacent short long (by omega) prime div
      exact ⟨r, hr, large.trans more⟩

-- The prefix identity also appears in the parent reduction by @hafidh561.
lemma prefix_eq_prod (n : ℕ) : a n = ∏ j ∈ Finset.range n, fermatNumber j := by
  rw [prod_fermatNumber, a, fermatNumber]
  omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a051179_R2.H2 := by
  intro start short long n lo
  have three := three_le_fermatNumber n
  have ne : (fermatNumber n).primeFactors.Nonempty := by
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd (fermatNumber_ne_one n)
    exact ⟨p,mem_primeFactors.mpr ⟨hp,d,by omega⟩⟩
  let q := (fermatNumber n).primeFactors.max' ne
  have hq := mem_primeFactors.mp ((fermatNumber n).primeFactors.max'_mem ne)
  refine ⟨q,mem_primeFactors.mpr ⟨hq.1, ?_, ?_⟩, ?_⟩
  · rw [prefix_eq_prod, Finset.prod_range_succ]
    exact dvd_mul_of_dvd_right hq.2.1 _
  · have := three_le_fermatNumber (n+1)
    rw [prefix_eq_prod, prod_fermatNumber]
    omega
  · intro p hp
    obtain ⟨prime, div, _⟩ := mem_primeFactors.mp hp
    rw [prefix_eq_prod] at div
    obtain ⟨j,hj,d⟩ := (prime.prime.dvd_finsetProd_iff fermatNumber).mp div
    obtain ⟨r,hr,more⟩ := propagate start short long n lo j (Finset.mem_range.mp hj) p prime d
    exact more.trans_le (Finset.le_max' _ r hr)

end OMA.R_oeis_a051179_R2_H2_R1
