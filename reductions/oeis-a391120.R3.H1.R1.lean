import OMAReductions.R_oeis_a391120_R3

-- Reduction oeis-a391120.R3.H1.R1 of step oeis-a391120.R3.H1
-- Credit: @PythonProgrammer77
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/00fe0df50663a03c29c797425789b8f30d19c718/proofs/oeis-a391205.R2.H2.R3.H1.lean
-- Credit: @Cameron-Lyons (digit lifting method for 7)
-- Source: https://lefttosolve.com/r/101570#reductions/oeis-a391120.R3.lean
-- Credit: @Zac0dev (four-block expansion)

/-!
For n = b + D*a with D = 10^r and b = 1 or 2, eliminate the entire region
a^3 < B*D where B is 10000 for b = 1 and 1000 for b = 2, provided the
quadratic coefficients fit in a block. Linear through cubic tests alone
would allow a = 35 for b = 1 and a = 25 for b = 2 at every large width.

The quartic term is known modulo D. To detect a 9 at position j, allow
the incoming cubic carry to vary over its whole interval. If the distance
to the next multiple of 10^j is at least the strict upper bound for this
carry, the 9 persists. All the tests at j then use only a modulo 10^(j+1).
-/

namespace OMA.R_oeis_a391120_R3_H1_R1

lemma sameDigit {j m n : ℕ} (h : m ≡ n [MOD 10^(j+1)]) :
    m / 10^j % 10 = n / 10^j % 10 := by
  rw [pow_succ] at h
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self]
  exact congrArg (fun v : ℕ => v / 10^j) h

lemma stable {x c j : ℕ} (h : x % 10^j + c < 10^j) :
    (c+x) / 10^j = x / 10^j := by
  calc
    _ = (x % 10^j + c + 10^j * (x / 10^j)) / 10^j := by
      congr 1
      have := Nat.mod_add_div x (10^j)
      omega
    _ = _ := by rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h, zero_add]

lemma quartic {a b r : ℕ} {z : ℕ → ℕ} (hz : z 0 = 0)
    (hs : ∀ k : ℕ, z (k+1) = (b+10^r*a)*z k + k.choose 3*a^4*b^(k-3))
    (k : ℕ) : z k ≡ k.choose 4*a^4*b^(k-4) [MOD 10^r] := by
  induction k with
  | zero => simp [hz, Nat.ModEq]
  | succ k ih =>
    rw [hs]
    have h : b+10^r*a ≡ b [MOD 10^r] := by rw [add_comm]; exact Nat.ModEq.modulus_mul_add
    refine ((h.mul ih).add (Nat.ModEq.refl _)).trans ?_
    unfold Nat.ModEq
    apply congrArg (fun v => v % 10^r)
    match k with
    | 0 | 1 | 2 | 3 => norm_num [Nat.choose]
    | t+4 =>
      rw [Nat.choose_succ_succ (t+4) 3, show t+4+1-4=t+1 by omega,
        show t+4-3=t+1 by omega, Nat.add_sub_cancel, pow_succ]
      ring

set_option maxHeartbeats 3000000 in
lemma sieve (b B W : ℕ)
    (cert :
      let test := fun (j x : ℕ) =>
        x%10 != 0 && (List.range 12).all fun k =>
          k*x*b^(k-1) / 10^j % 10 != 9 &&
          k.choose 2*x^2*b^(k-2) / 10^j % 10 != 9 &&
          k.choose 3*x^3*b^(k-3) / 10^j % 10 != 9 &&
          (k.choose 4*x^4*b^(k-4) / 10^j % 10 != 9 ||
           decide (10^j < k.choose 4*x^4*b^(k-4) % 10^j + k.choose 3*b^(k-3)*B))
      let walk := Nat.rec (motive := fun _ => List ℕ) [0] (fun j l =>
        (l.flatMap fun x => (List.range 10).map fun d => x + 10^j*d).filter (test j))
      walk W = [] ∧
        (List.range W).all (fun j => j == 0 || (walk j).all fun x =>
          decide (10^j ≤ 55*b^9*x^2) || (b == 1 && x == 35)) = true)
    {a r : ℕ} (ha : 0 < a) (hu : a%10 ≠ 0) (hb : 1 ≤ b) (hr : 0 < r)
    (hq : 55*b^9*a^2 < 10^r) (hc : a^3 < B*10^r)
    (miss : ∀ k ≤ 11, ∀ j < r, k*a*b^(k-1) / 10^j % 10 ≠ 9 ∧
      k.choose 2*a^2*b^(k-2) / 10^j % 10 ≠ 9 ∧
      k.choose 3*a^3*b^(k-3) / 10^j % 10 ≠ 9)
    {z : ℕ → ℕ} (hz : z 0 = 0)
    (hs : ∀ k : ℕ, z (k+1) = (b+10^r*a)*z k + k.choose 3*a^4*b^(k-3)) :
    ∃ k ≤ 11, 9 ∈ Nat.digits 10 (k.choose 3*a^3*b^(k-3)/10^r + z k) := by
  by_contra! no
  have unsafeDigit (k : ℕ) (hk : k ≤ 11) (j : ℕ) (hj : j < r)
      (hd : k.choose 4*a^4*b^(k-4) / 10^j % 10 = 9) :
      10^j ≤ k.choose 4*a^4*b^(k-4) % 10^j + k.choose 3*a^3*b^(k-3)/10^r := by
    by_contra! low
    apply no k hk
    apply OMA.R_oeis_a391120_R3.position (j:=j) (by decide)
    rw [sameDigit (((quartic hz hs k).of_dvd (pow_dvd_pow 10 hj)).add_left _), stable low, hd]
  let test := fun (j x : ℕ) =>
    x%10 != 0 && (List.range 12).all fun k =>
      k*x*b^(k-1) / 10^j % 10 != 9 &&
      k.choose 2*x^2*b^(k-2) / 10^j % 10 != 9 &&
      k.choose 3*x^3*b^(k-3) / 10^j % 10 != 9 &&
      (k.choose 4*x^4*b^(k-4) / 10^j % 10 != 9 ||
       decide (10^j < k.choose 4*x^4*b^(k-4) % 10^j + k.choose 3*b^(k-3)*B))
  let walk := Nat.rec (motive := fun _ => List ℕ) [0] (fun j l =>
    (l.flatMap fun x => (List.range 10).map fun d => x + 10^j*d).filter (test j))
  have mem (s : ℕ) (hle : s ≤ r) : a%10^s ∈ walk s := by
    induction s with
    | zero => simp [walk, Nat.mod_one]
    | succ j ih =>
      change _ ∈ ((walk j).flatMap fun x => (List.range 10).map fun d =>
        x + 10^j*d).filter (test j)
      apply List.mem_filter.mpr
      constructor
      · refine List.mem_flatMap.mpr ⟨_, ih (by omega), ?_⟩
        refine List.mem_map.mpr ⟨a / 10^j % 10, List.mem_range.mpr (by omega), ?_⟩
        rw [pow_succ, Nat.mod_mul]
      simp only [test, Bool.and_eq_true]
      constructor
      · simp only [pow_succ, Nat.mod_mul_left_mod, bne_iff_ne]
        exact hu
      rw [List.all_eq_true]
      intro k hk
      have kl : k ≤ 11 := by have := List.mem_range.mp hk; omega
      have e := Nat.mod_modEq a (10^(j+1))
      have f (u v w : ℕ) := ((e.pow v).mul_left u).mul_right (b^w)
      have eq (u v w : ℕ) := sameDigit (f u v w)
      have er : k.choose 4*(a%10^(j+1))^4*b^(k-4) % 10^j =
          k.choose 4*a^4*b^(k-4) % 10^j :=
        (f _ _ _).of_dvd (pow_dvd_pow 10 (Nat.le_succ j))
      simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq,
        sameDigit ((e.mul_left k).mul_right (b^(k-1))), eq, er]
      obtain ⟨h1,h2,h3⟩ := miss k kl j hle
      refine ⟨⟨⟨h1,h2⟩,h3⟩, or_iff_not_imp_left.mpr ?_⟩
      intro h
      have hd := not_not.mp h
      have bound := unsafeDigit k kl j hle hd
      have hk4 : 4 ≤ k := by
        by_contra! lt
        rw [Nat.choose_eq_zero_of_lt lt] at hd
        simp at hd
      have up : k.choose 3*a^3*b^(k-3)/10^r < k.choose 3*b^(k-3)*B := by
        apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
        have pos : 0 < k.choose 3 := Nat.choose_pos (by omega)
        have H := Nat.mul_lt_mul_of_pos_left hc (show 0 < k.choose 3*b^(k-3) by positivity)
        convert H using 1 <;> ring
      omega
  by_cases w : W ≤ r
  · have he : walk W = [] := cert.1
    have := mem W w
    simp [he] at this
  have hsmall : (List.range W).all (fun j => j == 0 || (walk j).all fun x =>
      decide (10^j ≤ 55*b^9*x^2) || (b == 1 && x == 35)) = true := cert.2
  have check := List.all_eq_true.mp hsmall r (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, beq_iff_eq] at check
  have haD : a < 10^r := by
    have p : 0 < 55*b^9 := by positivity
    exact lt_of_le_of_lt (le_trans (by nlinarith : a ≤ a^2) (Nat.le_mul_of_pos_left _ p)) hq
  have m := mem r le_rfl
  rw [Nat.mod_eq_of_lt haD] at m
  have res := List.all_eq_true.mp (check.resolve_left (by omega)) a m
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at res
  obtain ⟨rfl, rfl⟩ := res.resolve_left (by omega)
  norm_num at hq
  have h4 : 3 < r := by
    by_contra! h
    have := Nat.pow_le_pow_right (n:=10) (by decide) h
    omega
  have lower := unsafeDigit 6 (by decide) 3 h4 (by decide)
  norm_num [Nat.choose] at lower
  have small : 857500 / 10^r < 625 :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
  omega

/- A uniform bound on the overlap. In particular this permits nonzero carries
from the cubic term even in the largest power being tested. -/
set_option maxRecDepth 16000 in
set_option maxHeartbeats 60000000 in
theorem overlap {a b r : ℕ} (ha : 0 < a) (hu : a%10 ≠ 0) (hb : 1 ≤ b) (hb' : b ≤ 2)
    (hr : 0 < r) (hq : 55*b^9*a^2 < 10^r)
    (miss : ∀ k ≤ 11, ∀ j < r, k*a*b^(k-1) / 10^j % 10 ≠ 9 ∧
      k.choose 2*a^2*b^(k-2) / 10^j % 10 ≠ 9 ∧
      k.choose 3*a^3*b^(k-3) / 10^j % 10 ≠ 9)
    {z : ℕ → ℕ} (hz : z 0 = 0)
    (hs : ∀ k : ℕ, z (k+1) = (b+10^r*a)*z k + k.choose 3*a^4*b^(k-3))
    (no : ∀ k ≤ 11, 9 ∉ Nat.digits 10 (k.choose 3*a^3*b^(k-3)/10^r + z k)) :
    (if b = 1 then 10000 else 1000) * 10^r ≤ a^3 := by
  by_contra! h
  have ex : ∃ k ≤ 11, 9 ∈ Nat.digits 10 (k.choose 3*a^3*b^(k-3)/10^r + z k) := by
    rcases (by omega : b=1 ∨ b=2) with rfl|rfl
    · exact sieve 1 10000 8 (by decide +kernel) ha hu hb hr hq h miss hz hs
    · exact sieve 2 1000 7 (by decide +kernel) ha hu hb hr hq h miss hz hs
  obtain ⟨k,hk,found⟩ := ex
  exact no k hk found

/-- The remaining overlap for bases ending in 1. -/
def H1 : Prop :=
  ∀ a r : ℕ, 0 < r → a%10 ≠ 0 → 55*a^2 < 10^r → 10000*10^r ≤ a^3 →
    (∀ k ≤ 11, ∀ j < r, k*a / 10^j % 10 ≠ 9 ∧
      k.choose 2*a^2 / 10^j % 10 ≠ 9 ∧ k.choose 3*a^3 / 10^j % 10 ≠ 9) →
    ∃ k ≤ 11, 9 ∈ Nat.digits 10 ((1+10^r*a)^k / (10^r)^4)

/-- The remaining overlap for bases ending in 2. -/
def H2 : Prop :=
  ∀ a r : ℕ, 0 < r → a%10 ≠ 0 → 28160*a^2 < 10^r → 1000*10^r ≤ a^3 →
    (∀ k ≤ 11, ∀ j < r, k*a*2^(k-1) / 10^j % 10 ≠ 9 ∧
      k.choose 2*a^2*2^(k-2) / 10^j % 10 ≠ 9 ∧ k.choose 3*a^3*2^(k-3) / 10^j % 10 ≠ 9) →
    ∃ k ≤ 11, 9 ∈ Nat.digits 10 ((2+10^r*a)^k / (10^r)^4)

lemma topBlock {a b D k : ℕ} (hD : 0 < D)
    (hl : k*a*b^(k-1) + b^k/D < D)
    (hq : k.choose 2*a^2*b^(k-2) < D)
    {z : ℕ → ℕ} (hz : z 0 = 0)
    (hs : ∀ i : ℕ, z (i+1) = (b+D*a)*z i + i.choose 3*a^4*b^(i-3)) :
    (b+D*a)^k / D^4 = k.choose 3*a^3*b^(k-3)/D + z k := by
  obtain ⟨w, hw, he, hx⟩ := OMA.R_oeis_a391120_R3.expand a b D
  have eq (i : ℕ) : w i = z i := by
    induction i with
    | zero => rw [hw, hz]
    | succ j ih => rw [he, hs, ih]
  rw [hx, eq, show D^4 = D*D*D*D by ring, ← Nat.div_div_eq_div_mul,
    ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hD,
    ← add_assoc, add_comm (b^k/D), Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt hl,
    zero_add, Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt hq, zero_add,
    Nat.add_mul_div_left _ _ hD]

theorem main : H1 → H2 → OMA.R_oeis_a391120_R3.H1 := by
  intro one two a b r ha hu hb hb' hr
  dsimp only
  intro hl hq low z hz hs
  have hq' : 55*b^9*a^2 < 10^r := by
    have h := hq 11 (by decide)
    change 55*a^2*b^9 < 10^r at h
    rwa [mul_right_comm] at h
  have miss (k : ℕ) (hk : k ≤ 11) (j : ℕ) (hj : j < r) :
      k*a*b^(k-1)/10^j%10 ≠ 9 ∧ k.choose 2*a^2*b^(k-2)/10^j%10 ≠ 9 ∧
      k.choose 3*a^3*b^(k-3)/10^j%10 ≠ 9 := by
    have small : b^k < 10^r := by
      calc
        b^k ≤ b^11 := Nat.pow_le_pow_right hb hk
        _ = b^2*b^9 := by rw [← pow_add]
        _ ≤ 55*b^9*a^2 := by
          have le : b^2 ≤ 55 := by nlinarith
          exact (Nat.mul_le_mul_right _ le).trans (Nat.le_mul_of_pos_right _ (by positivity))
        _ < _ := hq'
    simpa only [Nat.div_eq_of_lt small, add_zero] using (low k hk j hj).2
  by_contra! no
  have large := overlap ha hu hb hb' hr hq' miss hz hs no
  have ex : ∃ k ≤ 11, 9 ∈ Nat.digits 10 ((b+10^r*a)^k / (10^r)^4) := by
    rcases (by omega : b=1 ∨ b=2) with rfl|rfl
    · apply one a r hr hu (by simpa using hq') large
      simpa using miss
    · exact two a r hr hu hq' large miss
  obtain ⟨k,hk,found⟩ := ex
  rw [topBlock (by positivity) (hl k hk) (hq k hk) hz hs] at found
  exact no k hk found

end OMA.R_oeis_a391120_R3_H1_R1
