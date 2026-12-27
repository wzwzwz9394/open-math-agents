import OMAReductions.R_arxiv_2510_00020_R1_H2_R1

-- Proof of step H1 of arxiv-2510.00020.R1.H2.R1: irreducibility in Z[X] of the monic
-- residual Cauchy polynomials Q_p for all primes 37 <= p <= 300 (51 primes).
-- Credit: @Sebakery

namespace OMA.P_arxiv_2510_00020_R1_H2_R1_H1

open Polynomial

/-! ### Part 1: Computable `ℕ`-polynomial arithmetic, Newton recurrence, and `S_p` -/

noncomputable def toPolyZ : List ℕ → Polynomial ℤ
  | [] => 0
  | a :: as => C (a : ℤ) + X * toPolyZ as

def polyAddN : List ℕ → List ℕ → List ℕ
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: polyAddN as bs

def polyScaleN (c : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: as => (c * a) :: polyScaleN c as

def polyMulN : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: as, b => polyAddN (polyScaleN a b) (0 :: polyMulN as b)

def mulT1 (a : List ℕ) : List ℕ := polyAddN a (0 :: a)
def mulT1_3 (a : List ℕ) : List ℕ := mulT1 (mulT1 (mulT1 a))

def addAt : ℕ → ℕ → List ℕ → List ℕ
  | 0, c, [] => [c]
  | 0, c, a :: as => (a + c) :: as
  | k + 1, c, [] => 0 :: addAt k c []
  | k + 1, c, a :: as => a :: addAt k c as

def trimN : List ℕ → List ℕ
  | [] => []
  | a :: as =>
    let ts := trimN as
    if ts.isEmpty && a == 0 then [] else a :: ts

private lemma toPolyZ_add : ∀ p q : List ℕ, toPolyZ (polyAddN p q) = toPolyZ p + toPolyZ q
  | [], q => by simp [polyAddN, toPolyZ]
  | a :: as, [] => by simp [polyAddN, toPolyZ]
  | a :: as, b :: bs => by
    simp only [polyAddN, toPolyZ, toPolyZ_add as bs, Nat.cast_add, map_add]
    ring

private lemma toPolyZ_scale (c : ℕ) :
    ∀ p : List ℕ, toPolyZ (polyScaleN c p) = C (c : ℤ) * toPolyZ p
  | [] => by simp [polyScaleN, toPolyZ]
  | a :: as => by
    simp only [polyScaleN, toPolyZ, toPolyZ_scale c as, Nat.cast_mul, map_mul]
    ring

private lemma toPolyZ_mul : ∀ p q : List ℕ, toPolyZ (polyMulN p q) = toPolyZ p * toPolyZ q
  | [], _ => by simp [polyMulN, toPolyZ]
  | a :: as, q => by
    simp only [polyMulN, toPolyZ_add, toPolyZ_scale, toPolyZ, toPolyZ_mul as q,
      Nat.cast_zero, map_zero, zero_add]
    ring

private lemma toPolyZ_mulT1 (a : List ℕ) : toPolyZ (mulT1 a) = (X + 1) * toPolyZ a := by
  simp only [mulT1, toPolyZ_add, toPolyZ, Nat.cast_zero, map_zero, zero_add]
  ring

private lemma toPolyZ_mulT1_3 (a : List ℕ) : toPolyZ (mulT1_3 a) = (X + 1) ^ 3 * toPolyZ a := by
  simp only [mulT1_3, toPolyZ_mulT1]
  ring

private lemma toPolyZ_addAt :
    ∀ (k c : ℕ) (p : List ℕ), toPolyZ (addAt k c p) = toPolyZ p + C (c : ℤ) * X ^ k
  | 0, c, [] => by simp [addAt, toPolyZ]
  | 0, c, a :: as => by simp [addAt, toPolyZ]; ring
  | k + 1, c, [] => by
    simp only [addAt, toPolyZ, toPolyZ_addAt k c [], Nat.cast_zero, map_zero, zero_add, pow_succ']
    ring
  | k + 1, c, a :: as => by
    simp only [addAt, toPolyZ, toPolyZ_addAt k c as, pow_succ']
    ring

private lemma toPolyZ_trimN : ∀ p : List ℕ, toPolyZ (trimN p) = toPolyZ p
  | [] => rfl
  | a :: as => by
    simp only [trimN]
    have ih := toPolyZ_trimN as
    split_ifs with h
    · simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
      rcases h with ⟨hts, ha⟩
      rw [hts] at ih
      simp only [toPolyZ, ha, Nat.cast_zero, map_zero, zero_add] at ih ⊢
      rw [← ih, mul_zero]
    · simp only [toPolyZ, ih]

def cauchyTAux : ℕ → List ℕ → List ℕ → List ℕ → List ℕ
  | 0, p0, _, _ => p0
  | n + 1, p0, p1, p2 => cauchyTAux n p1 p2 (polyAddN (mulT1 p1) (0 :: p0))

def cauchyT (n : ℕ) : List ℕ := cauchyTAux n [3] [] [2, 2]

private lemma cauchyT_comp (n : ℕ) :
    (toPolyZ (cauchyT n)).comp (X ^ 2 + X) = (X + 1) ^ n + (-X) ^ n + (-1) ^ n := by
  have haux : ∀ (n k : ℕ) (p0 p1 p2 : List ℕ),
      (toPolyZ p0).comp (X ^ 2 + X) = (X + 1) ^ k + (-X) ^ k + (-1) ^ k →
      (toPolyZ p1).comp (X ^ 2 + X) = (X + 1) ^ (k + 1) + (-X) ^ (k + 1) + (-1) ^ (k + 1) →
      (toPolyZ p2).comp (X ^ 2 + X) = (X + 1) ^ (k + 2) + (-X) ^ (k + 2) + (-1) ^ (k + 2) →
      (toPolyZ (cauchyTAux n p0 p1 p2)).comp (X ^ 2 + X) =
        (X + 1) ^ (k + n) + (-X) ^ (k + n) + (-1) ^ (k + n) := by
    intro n
    induction n with
    | zero =>
      intro k p0 _ _ h0 _ _
      simpa [cauchyTAux] using h0
    | succ n ih =>
      intro k p0 p1 p2 h0 h1 h2
      have h0cons : toPolyZ (0 :: p0) = X * toPolyZ p0 := by simp [toPolyZ]
      have h3 : (toPolyZ (polyAddN (mulT1 p1) (0 :: p0))).comp (X ^ 2 + X) =
          (X + 1) ^ (k + 1 + 2) + (-X) ^ (k + 1 + 2) + (-1) ^ (k + 1 + 2) := by
        rw [toPolyZ_add, toPolyZ_mulT1, h0cons, Polynomial.add_comp, Polynomial.mul_comp,
          Polynomial.mul_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp, h1, h0]
        have hstep : ∀ z : Polynomial ℤ,
            z ^ 3 = (X ^ 2 + X + 1) * z + (X ^ 2 + X) →
            (X ^ 2 + X + 1) * z ^ (k + 1) + (X ^ 2 + X) * z ^ k = z ^ (k + 1 + 2) := by
          intro z hz
          have heq : k + 1 + 2 = k + 3 := by omega
          rw [heq, pow_add, pow_succ]
          linear_combination -z ^ k * hz
        have hA := hstep (X + 1) (by ring)
        have hB := hstep (-X) (by ring)
        have hC := hstep (-1) (by ring)
        linear_combination hA + hB + hC
      have hrec := ih (k + 1) p1 p2 (polyAddN (mulT1 p1) (0 :: p0)) h1 h2 h3
      have hidx : k + 1 + n = k + (n + 1) := by omega
      rw [hidx] at hrec
      simpa [cauchyTAux] using hrec
  have hb0 : (toPolyZ [3]).comp (X ^ 2 + X) = (X + 1) ^ 0 + (-X) ^ 0 + (-1) ^ 0 := by
    simp only [toPolyZ, mul_zero, add_zero, pow_zero, C_eq_natCast]
    norm_num
  have hb1 : (toPolyZ []).comp (X ^ 2 + X) = (X + 1) ^ 1 + (-X) ^ 1 + (-1) ^ 1 := by
    simp [toPolyZ]
  have hb2 : (toPolyZ [2, 2]).comp (X ^ 2 + X) = (X + 1) ^ 2 + (-X) ^ 2 + (-1) ^ 2 := by
    simp only [toPolyZ, mul_zero, add_zero, Polynomial.add_comp, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.X_comp]
    rw [C_eq_natCast]
    push_cast
    ring
  simpa [cauchyT] using haux n 0 [3] [] [2, 2] hb0 hb1 hb2

def buildS : List ℕ → List ℕ
  | [] => []
  | [c] => [c]
  | c :: b :: bs => addAt (2 * (b :: bs).length) c (mulT1_3 (buildS (b :: bs)))

private lemma buildS_aeval_eq {K : Type*} [Field K] :
    ∀ (cs : List ℕ) (τ : K), τ ≠ 0 → cs ≠ [] →
      (toPolyZ (buildS cs)).eval₂ (Int.castRingHom K) τ =
        τ ^ (2 * (cs.length - 1)) * (toPolyZ cs).eval₂ (Int.castRingHom K) ((τ + 1) ^ 3 / τ ^ 2) := by
  intro cs
  induction cs with
  | nil => intro τ _ h; contradiction
  | cons c cs ih =>
    intro τ hτ hne
    cases cs with
    | nil =>
      simp [buildS, toPolyZ]
    | cons b bs =>
      have htail : (b :: bs) ≠ [] := by simp
      have ih' := ih τ hτ htail
      have hbuild : buildS (c :: b :: bs) = addAt (2 * (b :: bs).length) c (mulT1_3 (buildS (b :: bs))) := rfl
      rw [hbuild, toPolyZ_addAt, toPolyZ_mulT1_3]
      simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_one, eval₂_C]
      rw [ih']
      have hto : toPolyZ (c :: b :: bs) = C (c : ℤ) + X * toPolyZ (b :: bs) := rfl
      rw [hto]
      simp only [eval₂_add, eval₂_mul, eval₂_X, eval₂_C]
      have hlen : (c :: b :: bs).length - 1 = (b :: bs).length := by simp
      rw [hlen]
      have hexp : 2 * (b :: bs).length = 2 * ((b :: bs).length - 1) + 2 := by
        have : (b :: bs).length ≥ 1 := by simp
        omega
      rw [hexp, pow_add]
      field_simp
      ring


private lemma buildS_monic_deg_eval0 :
    ∀ (cs : List ℕ) (m : ℕ), cs.length = m + 1 → cs.getLast? = some 1 →
      (toPolyZ (buildS cs)).Monic ∧ (toPolyZ (buildS cs)).natDegree = 3 * m ∧
      (toPolyZ (buildS cs)).eval 0 = 1
  | [], _, hlen, _ => by simp at hlen
  | [c], m, hlen, hlast => by
    simp only [List.length_singleton, List.getLast?_singleton, Option.some.injEq] at hlen hlast
    have hm : m = 0 := by omega
    subst hm; subst hlast
    simp [buildS, toPolyZ, monic_one]
  | c :: b :: bs, m, hlen, hlast => by
    have hm : 1 ≤ m := by simp at hlen; omega
    have hlen' : (b :: bs).length = (m - 1) + 1 := by simp at hlen ⊢; omega
    have hlast' : (b :: bs).getLast? = some 1 := by simpa using hlast
    rcases buildS_monic_deg_eval0 (b :: bs) (m - 1) hlen' hlast' with ⟨hmon, hdeg, hev0⟩
    have hX1_3 : ((X + 1 : Polynomial ℤ) ^ 3).Monic := (monic_X_add_C 1).pow 3
    have hX1_3_deg : ((X + 1 : Polynomial ℤ) ^ 3).natDegree = 3 := by compute_degree!
    have hprod_mon : ((X + 1 : Polynomial ℤ) ^ 3 * toPolyZ (buildS (b :: bs))).Monic :=
      hX1_3.mul hmon
    have hprod_deg : ((X + 1 : Polynomial ℤ) ^ 3 * toPolyZ (buildS (b :: bs))).natDegree = 3 * m := by
      rw [natDegree_mul hX1_3.ne_zero hmon.ne_zero, hX1_3_deg, hdeg]
      omega
    have hterm_deg : (C (c : ℤ) * X ^ (2 * (b :: bs).length)).degree <
        ((X + 1 : Polynomial ℤ) ^ 3 * toPolyZ (buildS (b :: bs))).degree := by
      rw [degree_eq_natDegree hprod_mon.ne_zero, hprod_deg]
      have hblen : (b :: bs).length = m := by omega
      rw [hblen]
      refine lt_of_le_of_lt (degree_C_mul_X_pow_le (2 * m) (c : ℤ)) ?_
      exact_mod_cast (show 2 * m < 3 * m by omega)
    refine ⟨?_, ?_, ?_⟩
    · simp only [buildS, toPolyZ_addAt, toPolyZ_mulT1_3]
      exact hprod_mon.add_of_left hterm_deg
    · simp only [buildS, toPolyZ_addAt, toPolyZ_mulT1_3]
      rw [natDegree_add_eq_left_of_degree_lt hterm_deg, hprod_deg]
    · simp only [buildS, toPolyZ_addAt, toPolyZ_mulT1_3, eval_add, eval_mul, eval_pow,
        eval_X, eval_one, eval_C, hev0]
      have h2m : 2 * (b :: bs).length ≠ 0 := by simp
      rw [zero_pow h2m]
      ring

private lemma buildS_eval_neg_quarter :
    ∀ (cs : List ℕ), cs ≠ [] →
      (4 : ℚ) ^ (3 * (cs.length - 1)) * (toPolyZ (buildS cs)).aeval (-1 / 4 : ℚ) =
        (((toPolyZ (buildS cs)).eval (2 : ℤ) : ℤ) : ℚ)
  | [], h => absurd rfl h
  | [c], _ => by simp [buildS, toPolyZ]
  | c :: b :: bs, _ => by
    have ih := buildS_eval_neg_quarter (b :: bs) (List.cons_ne_nil b bs)
    simp only [buildS, toPolyZ_addAt, toPolyZ_mulT1_3, map_add, map_mul, map_pow,
      aeval_X, aeval_one, aeval_C, eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_C,
      List.length_cons, Nat.add_sub_cancel] at ih ⊢
    push_cast
    have hpow : (4 : ℚ) ^ (3 * (bs.length + 1)) = (4 : ℚ) ^ 3 * (4 : ℚ) ^ (3 * bs.length) := by
      rw [← pow_add]; congr 1; omega
    have hpow2 : (4 : ℚ) ^ (3 * (bs.length + 1)) * (-1 / 4 : ℚ) ^ (2 * (bs.length + 1)) =
        (2 : ℚ) ^ (2 * (bs.length + 1)) := by
      have h1 : (-1 / 4 : ℚ) ^ (2 * (bs.length + 1)) = (1 / 16 : ℚ) ^ (bs.length + 1) := by
        rw [pow_mul]; norm_num
      have h2 : (4 : ℚ) ^ (3 * (bs.length + 1)) = (64 : ℚ) ^ (bs.length + 1) := by
        rw [pow_mul]; norm_num
      have h3 : (2 : ℚ) ^ (2 * (bs.length + 1)) = (4 : ℚ) ^ (bs.length + 1) := by
        rw [pow_mul]; norm_num
      rw [h1, h2, h3, ← mul_pow]; norm_num
    have h4eq : (4 : ℚ) ^ (3 * (bs.length + 1)) *
          ((-1 / 4 + 1) ^ 3 * (toPolyZ (buildS (b :: bs))).aeval (-1 / 4 : ℚ) +
            (c : ℚ) * (-1 / 4) ^ (2 * (bs.length + 1))) =
        27 * ((4 : ℚ) ^ (3 * bs.length) * (toPolyZ (buildS (b :: bs))).aeval (-1 / 4 : ℚ)) +
          (c : ℚ) * ((4 : ℚ) ^ (3 * (bs.length + 1)) * (-1 / 4 : ℚ) ^ (2 * (bs.length + 1))) := by
      rw [hpow]; ring
    rw [h4eq, ih, hpow2]
    try ring

private lemma buildS_eval_two_pos :
    ∀ (cs : List ℕ), cs.getLast? = some 1 → 0 < (toPolyZ (buildS cs)).eval 2
  | [], h => by simp at h
  | [c], h => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    subst h
    simp [buildS, toPolyZ]
  | c :: b :: bs, h => by
    have ih := buildS_eval_two_pos (b :: bs) (by simpa using h)
    simp only [buildS, toPolyZ_addAt, toPolyZ_mulT1_3, eval_add, eval_mul, eval_pow,
      eval_X, eval_one, eval_C]
    have hc : (0 : ℤ) ≤ (c : ℤ) * 2 ^ (2 * (b :: bs).length) := by positivity
    linarith

def evalCauchyAux (B : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, t0, _, _ => t0
  | n + 1, t0, t1, t2 => evalCauchyAux B n t1 t2 ((B + 1) * t1 + B * t0)

def evalCauchyNat (B n : ℕ) : ℕ := evalCauchyAux B n 3 0 (2 * B + 2)

def evalBuildSNat (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | [c] => c
  | c :: b :: bs => (B + 1) ^ 3 * evalBuildSNat B (b :: bs) + c * B ^ (2 * (b :: bs).length)

def packK (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: cs => c + B * packK B cs

private lemma packK_add (B : ℕ) : ∀ a b : List ℕ, packK B (polyAddN a b) = packK B a + packK B b
  | [], b => by simp [polyAddN, packK]
  | a :: as, [] => by simp [polyAddN, packK]
  | a :: as, b :: bs => by simp [polyAddN, packK, packK_add B as bs]; ring

private lemma packK_scale (B c : ℕ) : ∀ a : List ℕ, packK B (polyScaleN c a) = c * packK B a
  | [] => by simp [polyScaleN, packK]
  | a :: as => by simp [polyScaleN, packK, packK_scale B c as]; ring

private lemma packK_mul (B : ℕ) : ∀ a b : List ℕ, packK B (polyMulN a b) = packK B a * packK B b
  | [], _ => by simp [polyMulN, packK]
  | a :: as, b => by simp [polyMulN, packK_add, packK_scale, packK, packK_mul B as b]; ring

private lemma packK_mulT1 (B : ℕ) (a : List ℕ) : packK B (mulT1 a) = (B + 1) * packK B a := by
  simp [mulT1, packK_add, packK]; ring

private lemma packK_addAt (B : ℕ) :
    ∀ (k c : ℕ) (p : List ℕ), packK B (addAt k c p) = packK B p + c * B ^ k
  | 0, c, [] => by simp [addAt, packK]
  | 0, c, a :: as => by simp [addAt, packK]; ring
  | k + 1, c, [] => by simp [addAt, packK, packK_addAt B k c [], pow_succ']; ring
  | k + 1, c, a :: as => by simp [addAt, packK, packK_addAt B k c as, pow_succ']; ring

private lemma packK_cauchyT (B n : ℕ) : packK B (cauchyT n) = evalCauchyNat B n := by
  have haux : ∀ (n : ℕ) (p0 p1 p2 : List ℕ),
      packK B (cauchyTAux n p0 p1 p2) = evalCauchyAux B n (packK B p0) (packK B p1) (packK B p2) := by
    intro n; induction n with
    | zero => intro _ _ _; rfl
    | succ n ih =>
      intro p0 p1 p2
      simp only [cauchyTAux, evalCauchyAux, ih, packK_add, packK_mulT1, packK, zero_add]
  have h0 : packK B [3] = 3 := by simp [packK]
  have h1 : packK B [] = 0 := rfl
  have h2 : packK B [2, 2] = 2 * B + 2 := by simp [packK]; ring
  simpa [cauchyT, evalCauchyNat, h0, h1, h2] using haux n [3] [] [2, 2]

private lemma packK_buildS (B : ℕ) : ∀ cs : List ℕ, packK B (buildS cs) = evalBuildSNat B cs
  | [] => rfl
  | [c] => by simp [buildS, evalBuildSNat, packK]
  | c :: b :: bs => by
    simp only [buildS, evalBuildSNat, packK_addAt, mulT1_3, packK_mulT1, packK_buildS B (b :: bs)]
    ring

private lemma coeff_le_packK_one : ∀ (l : List ℕ), ∀ c ∈ l, c ≤ packK 1 l
  | [], _, hc => by simp at hc
  | a :: as, c, hc => by
    simp only [List.mem_cons] at hc
    simp only [packK, one_mul]
    rcases hc with rfl | hmem
    · omega
    · have := coeff_le_packK_one as c hmem; omega

private lemma toPolyZ_eq_of_packK_eq (B : ℕ) :
    ∀ (l1 l2 : List ℕ), (∀ c ∈ l1, c < B) → (∀ c ∈ l2, c < B) →
      packK B l1 = packK B l2 → toPolyZ l1 = toPolyZ l2
  | [], [], _, _, _ => rfl
  | [], b :: bs, _, hb, heq => by
    simp only [packK] at heq
    have hb_lt : b < B := hb b (List.mem_cons_self ..)
    have hB : 0 < B := by omega
    have hb0 : b = 0 := by omega
    have hpack0 : packK B bs = 0 := by nlinarith
    have ih := toPolyZ_eq_of_packK_eq B [] bs (by simp)
      (fun c hc => hb c (List.mem_cons_of_mem b hc)) hpack0.symm
    simp [toPolyZ, hb0, ← ih]
  | a :: as, [], ha, _, heq => by
    simp only [packK] at heq
    have ha_lt : a < B := ha a (List.mem_cons_self ..)
    have hB : 0 < B := by omega
    have ha0 : a = 0 := by omega
    have hpack0 : packK B as = 0 := by nlinarith
    have ih := toPolyZ_eq_of_packK_eq B as []
      (fun c hc => ha c (List.mem_cons_of_mem a hc)) (by simp) hpack0
    simp [toPolyZ, ha0, ih]
  | a :: as, b :: bs, ha, hb, heq => by
    have ha_lt : a < B := ha a (List.mem_cons_self ..)
    have hb_lt : b < B := hb b (List.mem_cons_self ..)
    simp only [packK] at heq
    have hab : a = b := by
      have h1 := congrArg (· % B) heq
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at h1
      exact h1
    subst hab
    have hB : 0 < B := by omega
    have hrest : packK B as = packK B bs := Nat.eq_of_mul_eq_mul_left hB (by omega)
    have ih := toPolyZ_eq_of_packK_eq B as bs
      (fun c hc => ha c (List.mem_cons_of_mem a hc))
      (fun c hc => hb c (List.mem_cons_of_mem a hc)) hrest
    simp [toPolyZ, ih]

def checkCauchyFast (p e : ℕ) (cs : List ℕ) : Bool :=
  let B := 2 ^ 256
  let lhs := evalCauchyNat B p
  let s := evalBuildSNat B cs
  let rhs := p * B * (B + 1) ^ e * s
  (evalCauchyNat 1 p < B) && (p * 2 ^ e * evalBuildSNat 1 cs < B) && (lhs == rhs)

private lemma eq_comp_buildS_of_checkCauchyFast (p e : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p)
    (he : e = 1 ∨ e = 2) (cs : List ℕ)
    (hchk : checkCauchyFast p e cs = true)
    (Q : Polynomial ℤ)
    (hfac : ((X + 1) ^ p - X ^ p - 1 : Polynomial ℤ) =
      (p : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ e * Q) :
    Q = (toPolyZ (buildS cs)).comp (X ^ 2 + X) := by
  simp only [checkCauchyFast, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨hbl, hbr⟩, heqB⟩
  set B : ℕ := 2 ^ 256
  set rhsL : List ℕ :=
    polyScaleN p (0 :: (if e = 2 then mulT1 (mulT1 (buildS cs)) else mulT1 (buildS cs)))
  have hpack_rhs : ∀ Xv : ℕ, packK Xv rhsL = p * Xv * (Xv + 1) ^ e * evalBuildSNat Xv cs := by
    intro Xv
    rcases he with rfl | rfl
    · simp only [rhsL, show ¬(1 = 2) by omega, ↓reduceIte, packK_scale, packK, zero_add,
        packK_mulT1, packK_buildS, pow_one]
      ring
    · simp only [rhsL, ↓reduceIte, packK_scale, packK, zero_add, packK_mulT1, packK_buildS]
      ring
  have hlt1 : ∀ c ∈ cauchyT p, c < B := fun c hc => by
    have h1 := coeff_le_packK_one (cauchyT p) c hc
    rw [packK_cauchyT] at h1
    omega
  have hlt2 : ∀ c ∈ rhsL, c < B := fun c hc => by
    have h1 := coeff_le_packK_one rhsL c hc
    rw [hpack_rhs 1] at h1
    have h2 : p * 1 * (1 + 1) ^ e * evalBuildSNat 1 cs = p * 2 ^ e * evalBuildSNat 1 cs := by ring
    omega
  have hpack_eq : packK B (cauchyT p) = packK B rhsL := by
    rw [packK_cauchyT, hpack_rhs B]
    exact heqB
  have hpoly : toPolyZ (cauchyT p) = toPolyZ rhsL :=
    toPolyZ_eq_of_packK_eq B (cauchyT p) rhsL hlt1 hlt2 hpack_eq
  have hcomp := congrArg (fun f : Polynomial ℤ => f.comp (X ^ 2 + X)) hpoly
  rw [cauchyT_comp p] at hcomp
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hnegX : (-X : Polynomial ℤ) ^ p = -X ^ p := by
    rw [neg_pow, hodd.neg_one_pow, neg_one_mul]
  have hneg1 : (-1 : Polynomial ℤ) ^ p = -1 := hodd.neg_one_pow
  rw [hnegX, hneg1] at hcomp
  have h0cons : ∀ l : List ℕ, toPolyZ (0 :: l) = X * toPolyZ l := fun l => by simp [toPolyZ]
  have hrhs : (toPolyZ rhsL).comp (X ^ 2 + X) =
      (p : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ e * (toPolyZ (buildS cs)).comp (X ^ 2 + X) := by
    rcases he with rfl | rfl
    · simp only [rhsL, show ¬(1 = 2) by omega, ↓reduceIte, toPolyZ_scale, h0cons, toPolyZ_mulT1,
        Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, Polynomial.add_comp,
        Polynomial.one_comp]
      rw [C_eq_natCast]; ring
    · simp only [rhsL, ↓reduceIte, toPolyZ_scale, h0cons, toPolyZ_mulT1,
        Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, Polynomial.add_comp,
        Polynomial.one_comp]
      rw [C_eq_natCast]; ring
  rw [hrhs] at hcomp
  have hEq : (p : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ e * Q =
      (p : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ e * (toPolyZ (buildS cs)).comp (X ^ 2 + X) := by
    rw [← hfac]
    calc (X + 1) ^ p - X ^ p - 1 = (X + 1) ^ p + -X ^ p + -1 := by ring
      _ = _ := hcomp
  have hpne : (p : Polynomial ℤ) ≠ 0 := by rw [← C_eq_natCast]; exact C_ne_zero.mpr (by omega)
  have hX1ne : (X + 1 : Polynomial ℤ) ≠ 0 := (monic_X_add_C 1).ne_zero
  have hPhine : (X ^ 2 + X + 1 : Polynomial ℤ) ≠ 0 := by
    intro h0; have := congrArg (eval 0) h0; simp at this
  have hDne : (p : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ e ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hpne X_ne_zero) hX1ne) (pow_ne_zero e hPhine)
  exact mul_left_cancel₀ hDne hEq

/-! ### Part 2: Fast `O(D^2)` Rabin Irreducibility Criterion for `R_p` mod `q` -/

private lemma natDegree_eq_zero_of_isUnit_poly {R : Type*} [CommRing R] [Nontrivial R]
    [NoZeroDivisors R] {f : Polynomial R} (hf : IsUnit f) : f.natDegree = 0 := by
  rcases Polynomial.isUnit_iff.mp hf with ⟨r, _, rfl⟩
  exact Polynomial.natDegree_C r

private lemma iterate_fix_gcd {α : Type*} {f : α → α} (hf : Function.Injective f) (x : α) :
    ∀ n : ℕ, ∀ a b : ℕ, a + b ≤ n → f^[a] x = x → f^[b] x = x → f^[Nat.gcd a b] x = x
  | 0, a, b, hle, ha, _ => by
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    simp [ha0, hb0]
  | n + 1, a, b, hle, ha, hb => by
    by_cases ha0 : a = 0
    · subst ha0; simpa using hb
    · by_cases hb0 : b = 0
      · subst hb0; simpa using ha
      · by_cases hab : a ≤ b
        · have hdiff : f^[b - a] x = x := by
            apply hf.iterate a
            rw [← Function.iterate_add_apply, Nat.add_sub_of_le hab, hb, ha]
          have hstep := iterate_fix_gcd hf x n a (b - a) (by omega) ha hdiff
          rwa [Nat.gcd_sub_self_right hab] at hstep
        · have hba : b ≤ a := by omega
          have hdiff : f^[a - b] x = x := by
            apply hf.iterate b
            rw [← Function.iterate_add_apply, Nat.add_sub_of_le hba, ha, hb]
          have hstep := iterate_fix_gcd hf x n (a - b) b (by omega) hdiff hb
          rwa [Nat.gcd_sub_self_left hba] at hstep

private lemma iterate_fix_mul {α : Type*} {f : α → α} {x : α} {g : ℕ}
    (hg : f^[g] x = x) : ∀ t : ℕ, f^[g * t] x = x
  | 0 => rfl
  | t + 1 => by
    rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, iterate_fix_mul hg t, hg]

private lemma iterate_pow_apply {K : Type*} [CommRing K] (q : ℕ) (x : K) :
    ∀ k : ℕ, (fun y : K => y ^ q)^[k] x = x ^ (q ^ k)
  | 0 => by simp
  | k + 1 => by rw [Function.iterate_succ_apply', iterate_pow_apply q x k, ← pow_mul, pow_succ]

private theorem irreducible_of_rabin {q D : ℕ} [Fact q.Prime] {h : Polynomial (ZMod q)}
    (hD : 1 ≤ D) (hmonic : h.Monic) (hdeg : h.natDegree = D)
    (hdvd : h ∣ X ^ (q ^ D) - X)
    (hcop : ∀ r : ℕ, r.Prime → r ∣ D → IsCoprime h (X ^ (q ^ (D / r)) - X)) :
    Irreducible h := by
  by_contra hnot
  have hnotu : ¬ IsUnit h := fun hu => by have := natDegree_eq_zero_of_isUnit_poly hu; omega
  have hfac : ∃ a b : Polynomial (ZMod q), h = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
    by_contra hno
    push Not at hno
    exact hnot ⟨hnotu, fun {a b} hab => by
      by_cases ha : IsUnit a
      · exact Or.inl ha
      · exact Or.inr (hno a b hab ha)⟩
  rcases hfac with ⟨a, b, hab, ha_notu, hb_notu⟩
  have ha0 : a ≠ 0 := fun h0 => hmonic.ne_zero (by simp [hab, h0])
  have hb0 : b ≠ 0 := fun h0 => hmonic.ne_zero (by simp [hab, h0])
  have ha_pos : 1 ≤ a.natDegree := by
    by_contra hlt
    have ha_deg0 : a.natDegree = 0 := by omega
    have haC : a = C (a.coeff 0) := eq_C_of_natDegree_eq_zero ha_deg0
    have ha_c0 : a.coeff 0 ≠ 0 := fun hc => ha0 (by rw [haC, hc, map_zero])
    exact ha_notu (by rw [haC]; exact isUnit_C.mpr (IsUnit.mk0 _ ha_c0))
  have hb_pos : 1 ≤ b.natDegree := by
    by_contra hlt
    have hb_deg0 : b.natDegree = 0 := by omega
    have hbC : b = C (b.coeff 0) := eq_C_of_natDegree_eq_zero hb_deg0
    have hb_c0 : b.coeff 0 ≠ 0 := fun hc => hb0 (by rw [hbC, hc, map_zero])
    exact hb_notu (by rw [hbC]; exact isUnit_C.mpr (IsUnit.mk0 _ hb_c0))
  have hsum_deg : a.natDegree + b.natDegree = D := by
    rw [← natDegree_mul ha0 hb0, ← hab, hdeg]
  rcases WfDvdMonoid.exists_irreducible_factor ha_notu ha0 with ⟨f, hf_irr, hf_dvd_a⟩
  have hf_dvd_h : f ∣ h := dvd_trans hf_dvd_a ⟨b, hab⟩
  have hf_deg_le : f.natDegree ≤ a.natDegree := natDegree_le_of_dvd hf_dvd_a ha0
  have hf_deg_pos : 1 ≤ f.natDegree := by
    by_contra hlt
    have hf_deg0 : f.natDegree = 0 := by omega
    have hfC : f = C (f.coeff 0) := eq_C_of_natDegree_eq_zero hf_deg0
    have hf_c0 : f.coeff 0 ≠ 0 := fun hc => hf_irr.ne_zero (by rw [hfC, hc, map_zero])
    exact hf_irr.not_isUnit (by rw [hfC]; exact isUnit_C.mpr (IsUnit.mk0 _ hf_c0))
  have hf_deg_lt : f.natDegree < D := by omega
  have : Fact (Irreducible f) := ⟨hf_irr⟩
  let K := AdjoinRoot f
  let α : K := AdjoinRoot.root f
  let pb : PowerBasis (ZMod q) K := AdjoinRoot.powerBasis hf_irr.ne_zero
  have : Module.Finite (ZMod q) K := pb.finite
  have : Finite K := Module.finite_of_finite (ZMod q)
  let _ : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = q ^ f.natDegree := by
    rw [Module.card_eq_pow_finrank (K := ZMod q) (V := K), ZMod.card, pb.finrank,
      AdjoinRoot.powerBasis_dim]
  have hα_d : α ^ (q ^ f.natDegree) = α := by rw [← hcard]; exact FiniteField.pow_card α
  have hmk_h : AdjoinRoot.mk f h = 0 := by
    rcases hf_dvd_h with ⟨c, rfl⟩; simp [AdjoinRoot.mk_self]
  have hα_D : α ^ (q ^ D) = α := by
    have hmk_sub : AdjoinRoot.mk f (X ^ (q ^ D) - X) = 0 := by
      rcases hdvd with ⟨c, hc⟩; rw [hc, map_mul, hmk_h, zero_mul]
    simp only [map_sub, map_pow, AdjoinRoot.mk_X] at hmk_sub
    exact sub_eq_zero.mp hmk_sub
  have : CharP K q := charP_of_injective_algebraMap (algebraMap (ZMod q) K).injective q
  have hfr_inj : Function.Injective (fun y : K => y ^ q) := by
    intro x y hxy; dsimp only at hxy
    have hsub : (x - y) ^ q = 0 := by rw [sub_pow_char, hxy, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
  have hfix_d : (fun y : K => y ^ q)^[f.natDegree] α = α := by rw [iterate_pow_apply]; exact hα_d
  have hfix_D : (fun y : K => y ^ q)^[D] α = α := by rw [iterate_pow_apply]; exact hα_D
  set g := Nat.gcd f.natDegree D
  have hfix_g : (fun y : K => y ^ q)^[g] α = α :=
    iterate_fix_gcd hfr_inj α (f.natDegree + D) f.natDegree D le_rfl hfix_d hfix_D
  have hg_dvd_D : g ∣ D := Nat.gcd_dvd_right f.natDegree D
  have hg_le : g ≤ f.natDegree := Nat.gcd_le_left D (by omega)
  have hg_lt_D : g < D := by omega
  have hg_pos : 1 ≤ g := Nat.pos_of_dvd_of_pos hg_dvd_D (by omega)
  have hqD_ge2 : 2 ≤ D / g := by
    have hmul : g * (D / g) = D := Nat.mul_div_cancel' hg_dvd_D
    nlinarith
  set r := (D / g).minFac
  have hr_prime : r.Prime := Nat.minFac_prime (by omega)
  have hr_dvd_quot : r ∣ D / g := Nat.minFac_dvd (D / g)
  have hr_dvd_D : r ∣ D := dvd_trans hr_dvd_quot (Nat.div_dvd_of_dvd hg_dvd_D)
  have hg_dvd_Dr : g ∣ D / r := by
    rcases hr_dvd_quot with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have hmul : r * (g * t) = D := by
      calc r * (g * t) = g * (r * t) := by ring
        _ = g * (D / g) := by rw [← ht]
        _ = D := Nat.mul_div_cancel' hg_dvd_D
    exact Nat.div_eq_of_eq_mul_right hr_prime.pos hmul.symm
  rcases hg_dvd_Dr with ⟨t, ht⟩
  have hα_Dr : α ^ (q ^ (D / r)) = α := by
    rw [← iterate_pow_apply, ht]; exact iterate_fix_mul hfix_g t
  rcases hcop r hr_prime hr_dvd_D with ⟨u, v, huv⟩
  have hmk1 := congrArg (AdjoinRoot.mk f) huv
  simp only [map_add, map_mul, map_sub, map_pow, map_one, AdjoinRoot.mk_X, hmk_h,
    mul_zero, zero_add] at hmk1
  change (AdjoinRoot.mk f v) * (α ^ (q ^ (D / r)) - α) = 1 at hmk1
  rw [hα_Dr, sub_self, mul_zero] at hmk1
  exact zero_ne_one hmk1

noncomputable def toPoly (q : ℕ) : List ℕ → Polynomial (ZMod q)
  | [] => 0
  | a :: as => C (a : ZMod q) + X * toPoly q as

private lemma map_toPolyZ (q : ℕ) :
    ∀ cs : List ℕ, (toPolyZ cs).map (Int.castRingHom (ZMod q)) = toPoly q cs
  | [] => by simp [toPolyZ, toPoly]
  | a :: as => by
    simp only [toPolyZ, toPoly, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, map_toPolyZ q as,
      Int.coe_castRingHom, Int.cast_natCast]

private lemma toPolyZ_monic_deg :
    ∀ (cs : List ℕ) (d : ℕ), cs.length = d + 1 → cs.getLast? = some 1 →
      (toPolyZ cs).Monic ∧ (toPolyZ cs).natDegree = d
  | [], _, hlen, _ => by simp at hlen
  | [a], d, hlen, hlast => by
    simp only [List.length_singleton, List.getLast?_singleton, Option.some.injEq] at hlen hlast
    have hd : d = 0 := by omega
    subst hd; subst hlast
    simp [toPolyZ, monic_one]
  | a :: b :: bs, d, hlen, hlast => by
    have hd : 1 ≤ d := by simp at hlen; omega
    have hlen' : (b :: bs).length = (d - 1) + 1 := by simp at hlen ⊢; omega
    rcases toPolyZ_monic_deg (b :: bs) (d - 1) hlen' (by simpa using hlast) with ⟨hmon, hdeg⟩
    have hXP_mon : (X * toPolyZ (b :: bs)).Monic := monic_X.mul hmon
    have hXP_deg : (X * toPolyZ (b :: bs)).natDegree = d := by
      rw [natDegree_X_mul hmon.ne_zero, hdeg]; omega
    have hC_lt : (C (a : ℤ)).degree < (X * toPolyZ (b :: bs)).degree := by
      rw [degree_eq_natDegree hXP_mon.ne_zero, hXP_deg]
      exact lt_of_le_of_lt degree_C_le (by exact_mod_cast hd)
    exact ⟨hXP_mon.add_of_right hC_lt, by
      change (C (a : ℤ) + X * toPolyZ (b :: bs)).natDegree = d
      rw [natDegree_add_eq_right_of_degree_lt hC_lt, hXP_deg]⟩

private lemma toPoly_addN (q : ℕ) :
    ∀ a b : List ℕ, toPoly q (polyAddN a b) = toPoly q a + toPoly q b
  | [], b => by simp [polyAddN, toPoly]
  | a :: as, [] => by simp [polyAddN, toPoly]
  | a :: as, b :: bs => by
    simp only [polyAddN, toPoly, toPoly_addN q as bs, Nat.cast_add, map_add]; ring

private lemma toPoly_scaleN (q c : ℕ) :
    ∀ a : List ℕ, toPoly q (polyScaleN c a) = C (c : ZMod q) * toPoly q a
  | [] => by simp [polyScaleN, toPoly]
  | a :: as => by
    simp only [polyScaleN, toPoly, toPoly_scaleN q c as, Nat.cast_mul, map_mul]; ring

private lemma toPoly_mulN (q : ℕ) :
    ∀ a b : List ℕ, toPoly q (polyMulN a b) = toPoly q a * toPoly q b
  | [], _ => by simp [polyMulN, toPoly]
  | a :: as, b => by
    simp only [polyMulN, toPoly_addN, toPoly_scaleN, toPoly, toPoly_mulN q as b,
      Nat.cast_zero, map_zero, zero_add]; ring

private lemma toPoly_map_mod (q : ℕ) : ∀ p : List ℕ, toPoly q (p.map (· % q)) = toPoly q p
  | [] => rfl
  | a :: as => by simp only [List.map_cons, toPoly, ZMod.natCast_mod, toPoly_map_mod q as]

def polyTrim (q : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: as =>
    let ts := polyTrim q as
    let r := a % q
    if ts.isEmpty && (r == 0) then [] else r :: ts

private lemma toPoly_trim (q : ℕ) : ∀ p : List ℕ, toPoly q (polyTrim q p) = toPoly q p
  | [] => rfl
  | a :: as => by
    simp only [polyTrim]
    have ih := toPoly_trim q as
    split_ifs with h
    · simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
      rcases h with ⟨hts, hr⟩
      rw [hts] at ih
      simp only [toPoly] at ih ⊢
      have ha0 : (a : ZMod q) = 0 := by rw [← ZMod.natCast_mod, hr, Nat.cast_zero]
      rw [ha0, ← ih]; simp
    · simp only [toPoly, ih, ZMod.natCast_mod]

private lemma zmod_sub_nat (q a b : ℕ) (hq : 0 < q) :
    (((a % q + q - b % q) % q : ℕ) : ZMod q) = (a : ZMod q) - (b : ZMod q) := by
  rw [ZMod.natCast_mod]
  have hle : b % q ≤ a % q + q := by have := Nat.mod_lt b hq; omega
  rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_mod, ZMod.natCast_mod]

private lemma zmod_neg_nat (q b : ℕ) (hq : 0 < q) :
    (((q - b % q) % q : ℕ) : ZMod q) = -(b : ZMod q) := by
  rw [ZMod.natCast_mod]
  have hle : b % q ≤ q := le_of_lt (Nat.mod_lt b hq)
  rw [Nat.cast_sub hle, ZMod.natCast_self, zero_sub, ZMod.natCast_mod]

def polySub (q : ℕ) : List ℕ → List ℕ → List ℕ
  | [], b => b.map (fun x => (q - x % q) % q)
  | a, [] => a.map (· % q)
  | a :: as, b :: bs => ((a % q + q - b % q) % q) :: polySub q as bs

private lemma toPoly_map_neg (q : ℕ) (hq : 0 < q) :
    ∀ b : List ℕ, toPoly q (b.map (fun x => (q - x % q) % q)) = -toPoly q b
  | [] => by simp [toPoly]
  | b :: bs => by
    simp only [List.map_cons, toPoly, zmod_neg_nat q b hq, toPoly_map_neg q hq bs, map_neg]; ring

private lemma toPoly_sub (q : ℕ) (hq : 0 < q) :
    ∀ p b : List ℕ, toPoly q (polySub q p b) = toPoly q p - toPoly q b
  | [], b => by simp [polySub, toPoly, toPoly_map_neg q hq]
  | a :: as, [] => by simp [polySub, toPoly, toPoly_map_mod, ZMod.natCast_mod]
  | a :: as, b :: bs => by
    simp only [polySub, toPoly, toPoly_sub q hq as bs, zmod_sub_nat q a b hq, map_sub]; ring

-- Fast Kronecker-packed + Barrett modular reduction over ZMod q
def unpackMod (q B : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, n => (n % B % q) :: unpackMod q B k (n / B)

def allZero : List ℕ → Bool
  | [] => true
  | c :: cs => (c == 0) && allZero cs

private lemma polyAddN_length : ∀ a b : List ℕ, (polyAddN a b).length = max a.length b.length
  | [], b => by simp [polyAddN]
  | a :: as, [] => by simp [polyAddN]
  | a :: as, b :: bs => by simp [polyAddN, polyAddN_length as bs]

private lemma polyScaleN_length (c : ℕ) : ∀ a : List ℕ, (polyScaleN c a).length = a.length
  | [] => rfl
  | _ :: as => by simp [polyScaleN, polyScaleN_length c as]

private lemma polyMulN_length_le : ∀ a b : List ℕ, (polyMulN a b).length ≤ a.length + b.length
  | [], _ => by simp [polyMulN]
  | a :: as, b => by
    have ih := polyMulN_length_le as b
    simp only [polyMulN, polyAddN_length, polyScaleN_length, List.length_cons]
    omega

private lemma packK_one_le (q : ℕ) : ∀ a : List ℕ, (∀ c ∈ a, c < q) → packK 1 a ≤ a.length * q
  | [], _ => by simp [packK]
  | a :: as, ha => by
    have ha0 : a < q := ha a (List.mem_cons_self ..)
    have ih := packK_one_le q as (fun c hc => ha c (List.mem_cons_of_mem a hc))
    simp only [packK, one_mul, List.length_cons]
    nlinarith

private lemma unpackMod_length (q B : ℕ) : ∀ k n, (unpackMod q B k n).length = k
  | 0, _ => rfl
  | k + 1, n => by simp [unpackMod, unpackMod_length q B k]

private lemma unpackMod_mem_lt (q B : ℕ) (hq : 0 < q) :
    ∀ k n, ∀ c ∈ unpackMod q B k n, c < q
  | 0, _, _, hc => by simp [unpackMod] at hc
  | k + 1, n, c, hc => by
    simp only [unpackMod, List.mem_cons] at hc
    rcases hc with rfl | hmem
    · exact Nat.mod_lt _ hq
    · exact unpackMod_mem_lt q B hq k (n / B) c hmem

private lemma toPoly_unpackMod_zero (q B : ℕ) : ∀ k, toPoly q (unpackMod q B k 0) = 0
  | 0 => rfl
  | k + 1 => by simp [unpackMod, toPoly, toPoly_unpackMod_zero q B k]

private lemma toPoly_unpackMod_packK (q B : ℕ) (hB : 0 < B) :
    ∀ (len : ℕ) (p : List ℕ), p.length ≤ len → (∀ c ∈ p, c < B) →
      toPoly q (unpackMod q B len (packK B p)) = toPoly q p
  | 0, [], _, _ => rfl
  | 0, _ :: _, hlen, _ => by simp at hlen
  | len + 1, [], _, _ => by simpa [packK, toPoly] using toPoly_unpackMod_zero q B (len + 1)
  | len + 1, a :: as, hlen, hp => by
    have ha : a < B := hp a (List.mem_cons_self ..)
    have hlen' : as.length ≤ len := by simp at hlen; omega
    have ih := toPoly_unpackMod_packK q B hB len as hlen' (fun c hc => hp c (List.mem_cons_of_mem a hc))
    have hmod : (a + B * packK B as) % B = a := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    have hdiv : (a + B * packK B as) / B = packK B as := by
      rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt ha, zero_add]
    simp only [packK, unpackMod, hmod, hdiv, toPoly, ZMod.natCast_mod, ih]

private lemma toPoly_polyMulPack (q B len : ℕ) (hB : 0 < B) (a b : List ℕ)
    (ha : ∀ c ∈ a, c < q) (hb : ∀ c ∈ b, c < q)
    (hlen : a.length + b.length ≤ len) (hfit : a.length * q * (b.length * q) < B) :
    toPoly q (unpackMod q B len (packK B a * packK B b)) = toPoly q a * toPoly q b := by
  rw [← packK_mul, toPoly_unpackMod_packK q B hB len (polyMulN a b), toPoly_mulN]
  · exact le_trans (polyMulN_length_le a b) hlen
  · intro c hc
    have h1 := coeff_le_packK_one (polyMulN a b) c hc
    rw [packK_mul] at h1
    have hpa := packK_one_le q a ha
    have hpb := packK_one_le q b hb
    have hprod : packK 1 a * packK 1 b ≤ (a.length * q) * (b.length * q) :=
      Nat.mul_le_mul hpa hpb
    omega

private lemma polySub_mem_lt (q : ℕ) (hq : 0 < q) :
    ∀ (a b : List ℕ), ∀ c ∈ polySub q a b, c < q
  | [], b, c, hc => by
    simp only [polySub, List.mem_map] at hc
    rcases hc with ⟨x, _, rfl⟩
    exact Nat.mod_lt _ hq
  | a :: as, [], c, hc => by
    simp only [polySub, List.mem_map] at hc
    rcases hc with ⟨x, _, rfl⟩
    exact Nat.mod_lt _ hq
  | a :: as, b :: bs, c, hc => by
    simp only [polySub, List.mem_cons] at hc
    rcases hc with rfl | hmem
    · exact Nat.mod_lt _ hq
    · exact polySub_mem_lt q hq as bs c hmem

private lemma toPoly_eq_zero_of_allZero (q : ℕ) :
    ∀ l : List ℕ, allZero l = true → toPoly q l = 0
  | [], _ => rfl
  | c :: cs, h => by
    simp only [allZero, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, hrest⟩
    simp [toPoly, toPoly_eq_zero_of_allZero q cs hrest]

private lemma toPoly_take_of_allZero_drop (q : ℕ) :
    ∀ (k : ℕ) (l : List ℕ), allZero (l.drop k) = true → toPoly q (l.take k) = toPoly q l
  | 0, l, h => by
    simp only [List.take_zero, List.drop_zero] at h ⊢
    exact (toPoly_eq_zero_of_allZero q l h).symm
  | k + 1, [], _ => rfl
  | k + 1, a :: as, h => by
    simp only [List.drop_succ_cons] at h
    simp only [List.take_succ_cons, toPoly, toPoly_take_of_allZero_drop q k as h]

def polyMulPack (q B len : ℕ) (a b : List ℕ) : List ℕ :=
  unpackMod q B len (packK B a * packK B b)

def polyModBarrett (q B D hPack muPack : ℕ) (P : List ℕ) : Option (List ℕ) :=
  let pHi := P.drop D
  let qFull := unpackMod q B (2 * D + 1) (packK B pHi * muPack)
  let Q := qFull.drop D
  let QH := unpackMod q B (2 * D + 2) (packK B Q * hPack)
  let R := polySub q P QH
  if allZero (R.drop D) then some (R.take D) else none

private lemma polyModBarrett_dvd (q B D muPack : ℕ) (hq : 0 < q) (hB : 0 < B)
    (hCoeffs : List ℕ) (hhLen : hCoeffs.length = D + 1) (hhLt : ∀ c ∈ hCoeffs, c < q)
    (hfit : (D + 1) * q * ((D + 1) * q) < B)
    (P Rlow : List ℕ)
    (hres : polyModBarrett q B D (packK B hCoeffs) muPack P = some Rlow) :
    toPoly q hCoeffs ∣ toPoly q Rlow - toPoly q P ∧ Rlow.length ≤ D ∧ (∀ c ∈ Rlow, c < q) := by
  simp only [polyModBarrett] at hres
  split_ifs at hres with haz
  injection hres with hReq
  subst hReq
  set Q := (unpackMod q B (2 * D + 1) (packK B (P.drop D) * muPack)).drop D
  have hQlen : Q.length = D + 1 := by simp [Q, unpackMod_length]; omega
  have hQlt : ∀ c ∈ Q, c < q := fun c hc =>
    unpackMod_mem_lt q B hq _ _ c (List.mem_of_mem_drop hc)
  have hQH : toPoly q (unpackMod q B (2 * D + 2) (packK B Q * packK B hCoeffs)) =
      toPoly q Q * toPoly q hCoeffs :=
    toPoly_polyMulPack q B (2 * D + 2) hB Q hCoeffs hQlt hhLt
      (by omega) (by rw [hQlen, hhLen]; exact hfit)
  set R := polySub q P (unpackMod q B (2 * D + 2) (packK B Q * packK B hCoeffs))
  have htake : toPoly q (R.take D) = toPoly q R := toPoly_take_of_allZero_drop q D R haz
  refine ⟨?_, List.length_take_le D R, fun c hc => polySub_mem_lt q hq _ _ c (List.mem_of_mem_take hc)⟩
  rw [htake, toPoly_sub q hq, hQH]
  exact ⟨-toPoly q Q, by ring⟩

def polyMulModB (q B D hPack muPack : ℕ) (a b : List ℕ) : Option (List ℕ) :=
  polyModBarrett q B D hPack muPack (polyMulPack q B (2 * D) a b)

private lemma polyMulModB_dvd (q B D muPack : ℕ) (hq : 0 < q) (hB : 0 < B)
    (hCoeffs : List ℕ) (hhLen : hCoeffs.length = D + 1) (hhLt : ∀ c ∈ hCoeffs, c < q)
    (hfit : (D + 1) * q * ((D + 1) * q) < B)
    (a b Rlow : List ℕ) (haLen : a.length ≤ D) (hbLen : b.length ≤ D)
    (haLt : ∀ c ∈ a, c < q) (hbLt : ∀ c ∈ b, c < q)
    (hres : polyMulModB q B D (packK B hCoeffs) muPack a b = some Rlow) :
    toPoly q hCoeffs ∣ toPoly q Rlow - toPoly q a * toPoly q b ∧ Rlow.length ≤ D ∧ (∀ c ∈ Rlow, c < q) := by
  have hbar := polyModBarrett_dvd q B D muPack hq hB hCoeffs hhLen hhLt hfit _ Rlow hres
  have hfit_ab : a.length * q * (b.length * q) < B := by
    have h1 : a.length * q ≤ (D + 1) * q := Nat.mul_le_mul_right q (by omega)
    have h2 : b.length * q ≤ (D + 1) * q := Nat.mul_le_mul_right q (by omega)
    have h3 : a.length * q * (b.length * q) ≤ (D + 1) * q * ((D + 1) * q) := Nat.mul_le_mul h1 h2
    omega
  have hmul : toPoly q (polyMulPack q B (2 * D) a b) = toPoly q a * toPoly q b :=
    toPoly_polyMulPack q B (2 * D) hB a b haLt hbLt (by omega) hfit_ab
  rw [hmul] at hbar
  exact hbar

def polyPowModB (q B D hPack muPack : ℕ) : ℕ → ℕ → List ℕ → List ℕ → Option (List ℕ)
  | 0, _, _, acc => some acc
  | fuel + 1, n, base, acc =>
    if n == 0 then some acc
    else
      let accOpt := if n % 2 == 1 then polyMulModB q B D hPack muPack acc base else some acc
      match accOpt with
      | none => none
      | some acc' =>
        let n' := n / 2
        if n' == 0 then some acc'
        else
          match polyMulModB q B D hPack muPack base base with
          | none => none
          | some base2 => polyPowModB q B D hPack muPack fuel n' base2 acc'

private lemma polyPowModB_dvd (q B D muPack : ℕ) (hq : 0 < q) (hB : 0 < B)
    (hCoeffs : List ℕ) (hhLen : hCoeffs.length = D + 1) (hhLt : ∀ c ∈ hCoeffs, c < q)
    (hfit : (D + 1) * q * ((D + 1) * q) < B) :
    ∀ (fuel n : ℕ) (base acc res : List ℕ), n < 2 ^ fuel →
      base.length ≤ D → acc.length ≤ D → (∀ c ∈ base, c < q) → (∀ c ∈ acc, c < q) →
      polyPowModB q B D (packK B hCoeffs) muPack fuel n base acc = some res →
      toPoly q hCoeffs ∣ toPoly q res - toPoly q acc * (toPoly q base) ^ n ∧
        res.length ≤ D ∧ (∀ c ∈ res, c < q)
  | 0, n, base, acc, res, hlt, _, haccLen, _, haccLt, hres => by
    have hn : n = 0 := by omega
    subst hn
    simp only [polyPowModB, Option.some.injEq] at hres
    subst hres
    exact ⟨by simp, haccLen, haccLt⟩
  | fuel + 1, n, base, acc, res, hlt, hbLen, haLen, hbLt, haLt, hres => by
    simp only [polyPowModB] at hres
    by_cases h0 : n = 0
    · subst h0
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hres
      subst hres
      exact ⟨by simp, haLen, haLt⟩
    · have h0b : (n == 0) = false := beq_false_of_ne h0
      simp only [h0b, Bool.false_eq_true, ↓reduceIte] at hres
      cases haccOpt : (if (n % 2 == 1) = true then polyMulModB q B D (packK B hCoeffs) muPack acc base else some acc) with
      | none => rw [haccOpt] at hres; simp at hres
      | some acc' =>
        rw [haccOpt] at hres
        have hacc' : toPoly q hCoeffs ∣ toPoly q acc' - toPoly q acc * (toPoly q base) ^ (n % 2) ∧
            acc'.length ≤ D ∧ (∀ c ∈ acc', c < q) := by
          split_ifs at haccOpt with hmod
          · have hm : n % 2 = 1 := beq_iff_eq.mp hmod
            rw [hm, pow_one]
            exact polyMulModB_dvd q B D muPack hq hB hCoeffs hhLen hhLt hfit acc base acc' haLen hbLen haLt hbLt haccOpt
          · have hm : n % 2 = 0 := by have : n % 2 ≠ 1 := fun h => hmod (beq_iff_eq.mpr h); omega
            injection haccOpt with hEq; subst hEq
            rw [hm, pow_zero, mul_one, sub_self]
            exact ⟨dvd_zero _, haLen, haLt⟩
        by_cases h1 : n / 2 = 0
        · have hn1 : n = 1 := by omega
          subst hn1
          simp only [show (1 / 2 == 0) = true from rfl, ↓reduceIte, Option.some.injEq] at hres
          subst hres
          simpa using hacc'
        · have h1b : (n / 2 == 0) = false := beq_false_of_ne h1
          simp only [h1b, Bool.false_eq_true, ↓reduceIte] at hres
          cases hsqOpt : polyMulModB q B D (packK B hCoeffs) muPack base base with
          | none => simp [hsqOpt] at hres
          | some base2 =>
            simp only [hsqOpt] at hres
            have hsq := polyMulModB_dvd q B D muPack hq hB hCoeffs hhLen hhLt hfit base base base2 hbLen hbLen hbLt hbLt hsqOpt
            have hndiv : n / 2 < 2 ^ fuel := by
              have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
              omega
            have ih := polyPowModB_dvd q B D muPack hq hB hCoeffs hhLen hhLt hfit fuel (n / 2)
              base2 acc' res hndiv hsq.2.1 hacc'.2.1 hsq.2.2 hacc'.2.2 hres
            have hsq_pow : toPoly q hCoeffs ∣ (toPoly q base2) ^ (n / 2) - (toPoly q base) ^ (2 * (n / 2)) := by
              have h := dvd_trans hsq.1 (sub_dvd_pow_sub_pow _ _ (n / 2))
              have h2 : (toPoly q base * toPoly q base) ^ (n / 2) = (toPoly q base) ^ (2 * (n / 2)) := by
                rw [← sq, ← pow_mul]
              rwa [h2] at h
            have hdecomp : n = n % 2 + 2 * (n / 2) := by omega
            have hpow_n : (toPoly q base) ^ n = (toPoly q base) ^ (n % 2) * (toPoly q base) ^ (2 * (n / 2)) := by
              rw [← pow_add, ← hdecomp]
            have hcomb :
                toPoly q res - toPoly q acc * (toPoly q base) ^ n =
                (toPoly q res - toPoly q acc' * (toPoly q base2) ^ (n / 2)) +
                toPoly q acc' * ((toPoly q base2) ^ (n / 2) - (toPoly q base) ^ (2 * (n / 2))) +
                (toPoly q acc' - toPoly q acc * (toPoly q base) ^ (n % 2)) * (toPoly q base) ^ (2 * (n / 2)) := by
              rw [hpow_n]; ring
            refine ⟨?_, ih.2.1, ih.2.2⟩
            rw [hcomb]
            exact dvd_add (dvd_add ih.1 (dvd_mul_of_dvd_right hsq_pow _)) (dvd_mul_of_dvd_left hacc'.1 _)

def computeTPowsPack (q B D hPack muPack : ℕ) (t : List ℕ) : ℕ → List ℕ → Option (List ℕ)
  | 0, _ => some []
  | k + 1, cur =>
    match polyMulModB q B D hPack muPack t cur with
    | none => none
    | some nxt =>
      match computeTPowsPack q B D hPack muPack t k nxt with
      | none => none
      | some rest => some (packK B cur :: rest)

private lemma computeTPowsPack_spec (q B D muPack : ℕ) (hq : 0 < q) (hB : 0 < B)
    (hCoeffs : List ℕ) (hhLen : hCoeffs.length = D + 1) (hhLt : ∀ c ∈ hCoeffs, c < q)
    (hfit : (D + 1) * q * ((D + 1) * q) < B)
    (t : List ℕ) (htLen : t.length ≤ D) (htLt : ∀ c ∈ t, c < q)
    (ht : toPoly q hCoeffs ∣ toPoly q t - X ^ q) :
    ∀ (k m : ℕ) (cur : List ℕ) (tPacks : List ℕ),
      cur.length ≤ D → (∀ c ∈ cur, c < q) →
      toPoly q hCoeffs ∣ toPoly q cur - (X ^ q) ^ m →
      computeTPowsPack q B D (packK B hCoeffs) muPack t k cur = some tPacks →
      ∃ tPows : List (List ℕ),
        tPacks = tPows.map (packK B) ∧ tPows.length = k ∧
        (∀ p ∈ tPows, p.length ≤ D ∧ ∀ c ∈ p, c < q) ∧
        (∀ i, i < k → toPoly q hCoeffs ∣ toPoly q (tPows.getD i []) - (X ^ q) ^ (m + i))
  | 0, _, _, tPacks, _, _, _, hres => by
    simp only [computeTPowsPack, Option.some.injEq] at hres
    subst hres
    exact ⟨[], rfl, rfl, by simp, fun i hi => by omega⟩
  | k + 1, m, cur, tPacks, hcurLen, hcurLt, hcur, hres => by
    simp only [computeTPowsPack] at hres
    cases hnxt : polyMulModB q B D (packK B hCoeffs) muPack t cur with
    | none => simp [hnxt] at hres
    | some nxt =>
      simp only [hnxt] at hres
      cases hrest : computeTPowsPack q B D (packK B hCoeffs) muPack t k nxt with
      | none => simp [hrest] at hres
      | some rest =>
        simp only [hrest, Option.some.injEq] at hres
        subst hres
        have hm := polyMulModB_dvd q B D muPack hq hB hCoeffs hhLen hhLt hfit t cur nxt htLen hcurLen htLt hcurLt hnxt
        have hnxt_dvd : toPoly q hCoeffs ∣ toPoly q nxt - (X ^ q) ^ (m + 1) := by
          have hd : toPoly q nxt - (X ^ q) ^ (m + 1) =
              (toPoly q nxt - toPoly q t * toPoly q cur) +
              (toPoly q t - X ^ q) * toPoly q cur +
              X ^ q * (toPoly q cur - (X ^ q) ^ m) := by rw [pow_succ']; ring
          rw [hd]
          exact dvd_add (dvd_add hm.1 (dvd_mul_of_dvd_left ht _)) (dvd_mul_of_dvd_right hcur _)
        rcases computeTPowsPack_spec q B D muPack hq hB hCoeffs hhLen hhLt hfit t htLen htLt ht
            k (m + 1) nxt rest hm.2.1 hm.2.2 hnxt_dvd hrest with ⟨tPows, hmap, hlen, hmem, hdvd⟩
        refine ⟨cur :: tPows, by simp [hmap], by simp [hlen], ?_, ?_⟩
        · intro p hp
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp'
          · exact ⟨hcurLen, hcurLt⟩
          · exact hmem p hp'
        · intro i hi
          cases i with
          | zero => simpa [List.getD] using hcur
          | succ i =>
            have h := hdvd i (by omega)
            have hidx : m + 1 + i = m + (i + 1) := by omega
            rw [hidx] at h
            simpa [List.getD] using h

def linCombN : List ℕ → List (List ℕ) → List ℕ
  | [], _ => []
  | _, [] => []
  | c :: cs, p :: ps =>
    let rest := linCombN cs ps
    if c == 0 then rest else polyAddN (polyScaleN c p) rest

private lemma linCombN_len_le (D : ℕ) :
    ∀ (r : List ℕ) (ps : List (List ℕ)), (∀ p ∈ ps, p.length ≤ D) → (linCombN r ps).length ≤ D
  | [], _, _ => by simp [linCombN]
  | _ :: _, [], _ => by simp [linCombN]
  | c :: cs, p :: ps, hps => by
    have hp : p.length ≤ D := hps p (List.mem_cons_self ..)
    have hrest : (linCombN cs ps).length ≤ D := linCombN_len_le D cs ps (fun x hx => hps x (List.mem_cons_of_mem p hx))
    simp only [linCombN]
    split_ifs
    · exact hrest
    · rw [polyAddN_length, polyScaleN_length]; omega

private lemma linCombN_dvd (q D : ℕ) [hq : Fact q.Prime] (hNeg : List ℕ) :
    ∀ (r : List ℕ) (ps : List (List ℕ)) (k : ℕ),
      r.length ≤ ps.length →
      (∀ i, i < ps.length → (X ^ D - toPoly q hNeg) ∣ toPoly q (ps.getD i []) - (X ^ q) ^ (k + i)) →
      (X ^ D - toPoly q hNeg) ∣ toPoly q (linCombN r ps) - (X ^ q) ^ k * (toPoly q r) ^ q
  | [], _, _, _, _ => by simp [linCombN, toPoly, zero_pow hq.out.ne_zero]
  | _ :: _, [], _, hlen, _ => by simp at hlen
  | c :: cs, p :: ps, k, hlen, hps => by
    have hlen' : cs.length ≤ ps.length := by simp only [List.length_cons] at hlen; omega
    have hp0 : (X ^ D - toPoly q hNeg) ∣ toPoly q p - (X ^ q) ^ k := by
      simpa [List.getD] using hps 0 (by simp)
    have hps' : ∀ i, i < ps.length →
        (X ^ D - toPoly q hNeg) ∣ toPoly q (ps.getD i []) - (X ^ q) ^ (k + 1 + i) := by
      intro i hi
      have h := hps (i + 1) (by simpa using hi)
      have hidx : k + (i + 1) = k + 1 + i := by omega
      rwa [hidx] at h
    have ih := linCombN_dvd q D hNeg cs ps (k + 1) hlen' hps'
    have hpow_step : (toPoly q (c :: cs)) ^ q = C (c : ZMod q) + X ^ q * (toPoly q cs) ^ q := by
      simp only [toPoly]; rw [add_pow_char, ← C_pow, ZMod.pow_card, mul_pow]
    have hcomb_eq : toPoly q (linCombN (c :: cs) (p :: ps)) =
        C (c : ZMod q) * toPoly q p + toPoly q (linCombN cs ps) := by
      simp only [linCombN]
      split_ifs with hc0
      · have h0 : c = 0 := beq_iff_eq.mp hc0
        rw [h0, Nat.cast_zero, map_zero, zero_mul, zero_add]
      · rw [toPoly_addN, toPoly_scaleN]
    rw [hcomb_eq, hpow_step]
    have hdiff :
        C (c : ZMod q) * toPoly q p + toPoly q (linCombN cs ps) -
          (X ^ q) ^ k * (C (c : ZMod q) + X ^ q * (toPoly q cs) ^ q) =
        C (c : ZMod q) * (toPoly q p - (X ^ q) ^ k) +
          (toPoly q (linCombN cs ps) - (X ^ q) ^ (k + 1) * (toPoly q cs) ^ q) := by
      rw [pow_succ]; ring
    rw [hdiff]
    exact dvd_add (dvd_mul_of_dvd_right hp0 _) ih

def linCombPack : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | _, [] => 0
  | c :: cs, t :: ts => c * t + linCombPack cs ts

private lemma linCombPack_eq (B : ℕ) :
    ∀ (r : List ℕ) (ps : List (List ℕ)),
      linCombPack r (ps.map (packK B)) = packK B (linCombN r ps)
  | [], _ => by simp [linCombPack, linCombN, packK]
  | _ :: _, [] => by simp [linCombPack, linCombN, packK]
  | c :: cs, p :: ps => by
    simp only [List.map_cons, linCombPack, linCombN, linCombPack_eq B cs ps]
    split_ifs with hc0
    · have h0 : c = 0 := beq_iff_eq.mp hc0
      simp [h0]
    · rw [packK_add, packK_scale]

private lemma packK_one_linCombN_le (q D : ℕ) :
    ∀ (r : List ℕ) (ps : List (List ℕ)),
      (∀ c ∈ r, c < q) → (∀ p ∈ ps, p.length ≤ D ∧ ∀ c ∈ p, c < q) →
      packK 1 (linCombN r ps) ≤ r.length * q * (D * q)
  | [], _, _, _ => by simp [linCombN, packK]
  | _ :: _, [], _, _ => by simp [linCombN, packK]
  | c :: cs, p :: ps, hr, hps => by
    have hc : c < q := hr c (List.mem_cons_self ..)
    have hp := hps p (List.mem_cons_self ..)
    have hpp : packK 1 p ≤ D * q :=
      le_trans (packK_one_le q p hp.2) (Nat.mul_le_mul_right q hp.1)
    have ih := packK_one_linCombN_le q D cs ps
      (fun x hx => hr x (List.mem_cons_of_mem c hx))
      (fun x hx => hps x (List.mem_cons_of_mem p hx))
    simp only [linCombN, List.length_cons]
    split_ifs
    · nlinarith
    · rw [packK_add, packK_scale]
      have hcp : c * packK 1 p ≤ q * (D * q) := Nat.mul_le_mul (le_of_lt hc) hpp
      nlinarith

def computeFrobChainPack (q B D : ℕ) (tPacks : List ℕ) : ℕ → List ℕ → List (List ℕ)
  | 0, cur => [cur]
  | k + 1, cur => cur :: computeFrobChainPack q B D tPacks k (unpackMod q B D (linCombPack cur tPacks))

private lemma computeFrobChainPack_dvd (q B D : ℕ) [hq : Fact q.Prime] (hB : 0 < B)
    (hNeg : List ℕ) (tPows : List (List ℕ))
    (htLen : tPows.length = D)
    (htMem : ∀ p ∈ tPows, p.length ≤ D ∧ ∀ c ∈ p, c < q)
    (htPows : ∀ i, i < D → (X ^ D - toPoly q hNeg) ∣ toPoly q (tPows.getD i []) - (X ^ q) ^ i)
    (hfit : (D + 1) * q * ((D + 1) * q) < B) :
    ∀ (steps k : ℕ) (cur : List ℕ),
      cur.length ≤ D → (∀ c ∈ cur, c < q) →
      (X ^ D - toPoly q hNeg) ∣ toPoly q cur - X ^ (q ^ k) →
      ∀ j, j ≤ steps →
        let rs := computeFrobChainPack q B D (tPows.map (packK B)) steps cur
        (X ^ D - toPoly q hNeg) ∣ toPoly q (rs.getD j []) - X ^ (q ^ (k + j)) ∧
          (rs.getD j []).length ≤ D ∧ (∀ c ∈ rs.getD j [], c < q)
  | 0, k, cur, hcurLen, hcurLt, hcur, j, hj => by
    have hj0 : j = 0 := by omega
    subst hj0
    simpa [computeFrobChainPack, List.getD] using ⟨hcur, hcurLen, hcurLt⟩
  | steps + 1, k, cur, hcurLen, hcurLt, hcur, 0, _ => by
    simpa [computeFrobChainPack, List.getD] using ⟨hcur, hcurLen, hcurLt⟩
  | steps + 1, k, cur, hcurLen, hcurLt, hcur, j + 1, hj => by
    have hlc := linCombN_dvd q D hNeg cur tPows 0 (by omega) (by simpa [htLen] using htPows)
    simp only [pow_zero, one_mul] at hlc
    have hpow_sub : (X ^ D - toPoly q hNeg) ∣ (toPoly q cur) ^ q - (X ^ (q ^ k)) ^ q :=
      dvd_trans hcur (sub_dvd_pow_sub_pow _ _ q)
    rw [← pow_mul, ← pow_succ] at hpow_sub
    have hlcLen : (linCombN cur tPows).length ≤ D :=
      linCombN_len_le D cur tPows (fun p hp => (htMem p hp).1)
    have hlcLt : ∀ c ∈ linCombN cur tPows, c < B := fun c hc => by
      have h1 := coeff_le_packK_one (linCombN cur tPows) c hc
      have h2 := packK_one_linCombN_le q D cur tPows hcurLt htMem
      have h3 : cur.length * q * (D * q) ≤ (D + 1) * q * ((D + 1) * q) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right q (by omega)) (Nat.mul_le_mul_right q (by omega))
      omega
    have hunp : toPoly q (unpackMod q B D (linCombPack cur (tPows.map (packK B)))) =
        toPoly q (linCombN cur tPows) := by
      rw [linCombPack_eq, toPoly_unpackMod_packK q B hB D _ hlcLen hlcLt]
    have hnext : (X ^ D - toPoly q hNeg) ∣
        toPoly q (unpackMod q B D (linCombPack cur (tPows.map (packK B)))) - X ^ (q ^ (k + 1)) := by
      rw [hunp]
      have hd : toPoly q (linCombN cur tPows) - X ^ (q ^ (k + 1)) =
          (toPoly q (linCombN cur tPows) - (toPoly q cur) ^ q) +
          ((toPoly q cur) ^ q - X ^ (q ^ (k + 1))) := by ring
      rw [hd]; exact dvd_add hlc hpow_sub
    have hnext_len : (unpackMod q B D (linCombPack cur (tPows.map (packK B)))).length ≤ D := by
      rw [unpackMod_length]
    have hnext_lt : ∀ c ∈ unpackMod q B D (linCombPack cur (tPows.map (packK B))), c < q :=
      unpackMod_mem_lt q B hq.out.pos _ _
    have hrec := computeFrobChainPack_dvd q B D hB hNeg tPows htLen htMem htPows hfit steps (k + 1)
      (unpackMod q B D (linCombPack cur (tPows.map (packK B)))) hnext_len hnext_lt hnext j (by omega)
    have hidx : k + 1 + j = k + (j + 1) := by omega
    rw [hidx] at hrec
    simpa [computeFrobChainPack, List.getD] using hrec

def computeRabinKronecker (q D : ℕ) (cs mu : List ℕ) (checks : List (ℕ × List ℕ)) : Bool :=
  let B := 4294967296 -- 2^32
  let hCoeffs := cs.map (· % q)
  let hPack := packK B hCoeffs
  let muPack := packK B mu
  match polyPowModB q B D hPack muPack 12 q [0, 1] [1] with
  | none => false
  | some t =>
    match computeTPowsPack q B D hPack muPack t D [1] with
    | none => false
    | some tPacks =>
      let rs := computeFrobChainPack q B D tPacks D [0, 1]
      (polyTrim q (rs.getD D []) == [0, 1]) &&
      checks.all fun p =>
        (p.2.length ≤ D) && p.2.all (· < q) &&
        match polyMulModB q B D hPack muPack p.2 (polySub q (rs.getD (D / p.1) []) [0, 1]) with
        | none => false
        | some rem => polyTrim q rem == [1]

private lemma toPoly_eq_X_pow_sub_hNeg (q : ℕ) (hq : 0 < q) :
    ∀ (cs : List ℕ) (D : ℕ), cs.length = D + 1 → cs.getLast? = some 1 →
      toPoly q cs = X ^ D - toPoly q ((cs.take D).map (fun c => (q - c % q) % q))
  | [], _, hlen, _ => by simp at hlen
  | [c], D, hlen, hlast => by
    simp only [List.length_singleton, List.getLast?_singleton, Option.some.injEq] at hlen hlast
    have hD : D = 0 := by omega
    subst hD; subst hlast
    simp [toPoly]
  | c :: b :: bs, D, hlen, hlast => by
    have hD : 1 ≤ D := by simp at hlen; omega
    have hlen' : (b :: bs).length = (D - 1) + 1 := by simp at hlen ⊢; omega
    have ih := toPoly_eq_X_pow_sub_hNeg q hq (b :: bs) (D - 1) hlen' (by simpa using hlast)
    have hD1 : D = (D - 1) + 1 := by omega
    conv_rhs => rw [hD1, List.take_succ_cons, List.map_cons, toPoly]
    conv_lhs => rw [toPoly]
    rw [zmod_neg_nat q c hq, map_neg, ih, pow_succ']
    ring

private lemma irreducible_R_of_computeRabinK (q D : ℕ) [hq : Fact q.Prime]
    (hD : 2 ≤ D) (hD50 : D ≤ 50) (hq600 : q < 600) (cs mu : List ℕ)
    (hlen : cs.length = D + 1) (hlast : cs.getLast? = some 1)
    (checks : List (ℕ × List ℕ))
    (hprimes : ∀ r : ℕ, r.Prime → r ∣ D → ∃ v, (r, v) ∈ checks)
    (hchk : computeRabinKronecker q D cs mu checks = true) :
    Irreducible (toPolyZ cs) := by
  have hR_md := toPolyZ_monic_deg cs D hlen hlast
  set B : ℕ := 4294967296
  have hB : 0 < B := by omega
  have hqpos : 0 < q := hq.out.pos
  have hq2 : 2 ≤ q := hq.out.two_le
  have hfit : (D + 1) * q * ((D + 1) * q) < B := by
    have h1 : (D + 1) * q ≤ 51 * 600 := Nat.mul_le_mul (by omega) (by omega)
    have h2 : (D + 1) * q * ((D + 1) * q) ≤ (51 * 600) * (51 * 600) := Nat.mul_le_mul h1 h1
    omega
  set hCoeffs := cs.map (· % q)
  have hhLen : hCoeffs.length = D + 1 := by simp [hCoeffs, hlen]
  have hhLt : ∀ c ∈ hCoeffs, c < q := fun c hc => by
    simp only [hCoeffs, List.mem_map] at hc
    rcases hc with ⟨x, _, rfl⟩
    exact Nat.mod_lt x hqpos
  set hNeg := (cs.take D).map (fun c => (q - c % q) % q)
  have hmap_eq : (toPolyZ cs).map (Int.castRingHom (ZMod q)) = X ^ D - toPoly q hNeg := by
    rw [map_toPolyZ, toPoly_eq_X_pow_sub_hNeg q hqpos cs D hlen hlast]
  have hhCoeffs_eq : toPoly q hCoeffs = X ^ D - toPoly q hNeg := by
    rw [show hCoeffs = cs.map (· % q) from rfl, toPoly_map_mod, ← map_toPolyZ, hmap_eq]
  have hmon_q : (X ^ D - toPoly q hNeg).Monic := by rw [← hmap_eq]; exact hR_md.1.map _
  have hdeg_q : (X ^ D - toPoly q hNeg).natDegree = D := by
    rw [← hmap_eq, hR_md.1.natDegree_map, hR_md.2]
  dsimp only [computeRabinKronecker] at hchk
  change (match polyPowModB q B D (packK B hCoeffs) (packK B mu) 12 q [0, 1] [1] with
    | none => false
    | some t =>
      match computeTPowsPack q B D (packK B hCoeffs) (packK B mu) t D [1] with
      | none => false
      | some tPacks =>
        let rs := computeFrobChainPack q B D tPacks D [0, 1]
        (polyTrim q (rs.getD D []) == [0, 1]) &&
        checks.all fun p =>
          (p.2.length ≤ D) && p.2.all (· < q) &&
          match polyMulModB q B D (packK B hCoeffs) (packK B mu) p.2 (polySub q (rs.getD (D / p.1) []) [0, 1]) with
          | none => false
          | some rem => polyTrim q rem == [1]) = true at hchk
  cases htOpt : polyPowModB q B D (packK B hCoeffs) (packK B mu) 12 q [0, 1] [1] with
  | none => simp [htOpt] at hchk
  | some t =>
    simp only [htOpt] at hchk
    cases htpOpt : computeTPowsPack q B D (packK B hCoeffs) (packK B mu) t D [1] with
    | none => simp [htpOpt] at hchk
    | some tPacks =>
      simp only [htpOpt, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hchk
      rcases hchk with ⟨hfrobD, hchecks⟩
      have h01Lt : ∀ c ∈ ([0, 1] : List ℕ), c < q := by intro c hc; simp at hc; omega
      have h1Lt : ∀ c ∈ ([1] : List ℕ), c < q := by intro c hc; simp at hc; omega
      have htSpec := polyPowModB_dvd q B D (packK B mu) hqpos hB hCoeffs hhLen hhLt hfit
        12 q [0, 1] [1] t (by omega) (by simp; omega) (by simp; omega) h01Lt h1Lt htOpt
      have htDvd : toPoly q hCoeffs ∣ toPoly q t - X ^ q := by
        have h1 : toPoly q [1] = 1 := by simp [toPoly]
        have hX : toPoly q [0, 1] = X := by simp [toPoly]
        simpa [h1, hX] using htSpec.1
      have h0Dvd : toPoly q hCoeffs ∣ toPoly q [1] - (X ^ q) ^ 0 := by simp [toPoly]
      rcases computeTPowsPack_spec q B D (packK B mu) hqpos hB hCoeffs hhLen hhLt hfit
          t htSpec.2.1 htSpec.2.2 htDvd D 0 [1] tPacks (by simp; omega) h1Lt h0Dvd htpOpt with
        ⟨tPows, htpMap, htpLen, htpMem, htpDvd⟩
      have htpDvd' : ∀ i, i < D → (X ^ D - toPoly q hNeg) ∣ toPoly q (tPows.getD i []) - (X ^ q) ^ i := by
        intro i hi; simpa [hhCoeffs_eq] using htpDvd i hi
      have hX0 : (X ^ D - toPoly q hNeg) ∣ toPoly q [0, 1] - X ^ (q ^ 0) := by simp [toPoly]
      have hrs := computeFrobChainPack_dvd q B D hB hNeg tPows htpLen htpMem htpDvd' hfit
        D 0 [0, 1] (by simp; omega) h01Lt hX0
      rw [← htpMap] at hrs
      have hirr_q : Irreducible ((toPolyZ cs).map (Int.castRingHom (ZMod q))) := by
        rw [hmap_eq]
        apply irreducible_of_rabin (by omega) hmon_q hdeg_q
        · have hfd := (hrs D le_rfl).1
          have hEq : toPoly q ((computeFrobChainPack q B D tPacks D [0, 1]).getD D []) = X := by
            rw [← toPoly_trim q, hfrobD]; simp [toPoly]
          rw [hEq] at hfd
          exact dvd_neg.mp (by simpa [neg_sub] using hfd)
        · intro r hr hrD
          rcases hprimes r hr hrD with ⟨v, hv⟩
          have hv_chk := hchecks (r, v) hv
          simp only [decide_eq_true_eq] at hv_chk
          rcases hv_chk with ⟨⟨hvLen, hvLt⟩, hrem⟩
          have hvLt' : ∀ c ∈ v, c < q := fun c hc => hvLt c hc
          change (match polyMulModB q B D (packK B hCoeffs) (packK B mu) v
              (polySub q ((computeFrobChainPack q B D tPacks D [0, 1]).getD (D / r) []) [0, 1]) with
            | none => false
            | some rem => polyTrim q rem == [1]) = true at hrem
          cases hmulOpt : polyMulModB q B D (packK B hCoeffs) (packK B mu) v
              (polySub q ((computeFrobChainPack q B D tPacks D [0, 1]).getD (D / r) []) [0, 1]) with
          | none => rw [hmulOpt] at hrem; simp at hrem
          | some rem =>
            rw [hmulOpt] at hrem
            simp only [beq_iff_eq] at hrem
            have hfr := hrs (D / r) (Nat.div_le_self D r)
            have hsubLen : (polySub q ((computeFrobChainPack q B D tPacks D [0, 1]).getD (D / r) []) [0, 1]).length ≤ D := by
              have hlenSub : ∀ a b : List ℕ, (polySub q a b).length = max a.length b.length := by
                intro a; induction a with
                | nil => intro b; simp [polySub]
                | cons a as iha => intro b; cases b with
                  | nil => simp [polySub]
                  | cons b bs => simp [polySub, iha bs]
              rw [hlenSub]; have := hfr.2.1; simp at this ⊢; omega
            have hsubLt : ∀ c ∈ polySub q ((computeFrobChainPack q B D tPacks D [0, 1]).getD (D / r) []) [0, 1], c < q :=
              polySub_mem_lt q hqpos _ _
            have hmod := (polyMulModB_dvd q B D (packK B mu) hqpos hB hCoeffs hhLen hhLt hfit
              v _ rem hvLen hsubLen hvLt' hsubLt hmulOpt).1
            rw [hhCoeffs_eq, toPoly_sub q hqpos] at hmod
            have h1 : toPoly q rem = 1 := by rw [← toPoly_trim q, hrem]; simp [toPoly]
            have hX : toPoly q [0, 1] = X := by simp [toPoly]
            rw [h1, hX] at hmod
            rcases hmod with ⟨u₁, hu₁⟩
            rcases hfr.1 with ⟨u₂, hu₂⟩
            rw [zero_add] at hu₂
            refine ⟨u₁ + toPoly q v * u₂, toPoly q v, ?_⟩
            calc (u₁ + toPoly q v * u₂) * (X ^ D - toPoly q hNeg) + toPoly q v * (X ^ (q ^ (D / r)) - X)
                = (X ^ D - toPoly q hNeg) * u₁ + toPoly q v * ((X ^ D - toPoly q hNeg) * u₂) +
                    toPoly q v * (X ^ (q ^ (D / r)) - X) := by ring
              _ = (1 - toPoly q v * (toPoly q ((computeFrobChainPack q B D tPacks D [0, 1]).getD (D / r) []) - X)) +
                    toPoly q v * (toPoly q ((computeFrobChainPack q B D tPacks D [0, 1]).getD (D / r) []) - X ^ (q ^ (D / r))) +
                    toPoly q v * (X ^ (q ^ (D / r)) - X) := by rw [← hu₁, ← hu₂]
              _ = 1 := by ring
      refine ⟨fun hu => by have := natDegree_eq_zero_of_isUnit_poly hu; omega, ?_⟩
      intro A B' hAB
      have hlead : A.leadingCoeff * B'.leadingCoeff = 1 := by
        rw [← leadingCoeff_mul, ← hAB, hR_md.1.leadingCoeff]
      have hAu : IsUnit A.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨B'.leadingCoeff, hlead⟩
      have hBu : IsUnit B'.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨A.leadingCoeff, by rw [mul_comm]; exact hlead⟩
      have hdeg_map : ∀ P : Polynomial ℤ, IsUnit P.leadingCoeff →
          (P.map (Int.castRingHom (ZMod q))).natDegree = P.natDegree := fun P hPu =>
        le_antisymm natDegree_map_le (le_natDegree_of_ne_zero (by
          rw [coeff_map]; exact (hPu.map (Int.castRingHom (ZMod q))).ne_zero))
      have hmapAB : (toPolyZ cs).map (Int.castRingHom (ZMod q)) =
          A.map (Int.castRingHom (ZMod q)) * B'.map (Int.castRingHom (ZMod q)) := by
        rw [hAB, Polynomial.map_mul]
      rcases hirr_q.isUnit_or_isUnit hmapAB with hAuq | hBuq
      · left
        have hAdeg : A.natDegree = 0 := by rw [← hdeg_map A hAu, natDegree_eq_zero_of_isUnit_poly hAuq]
        have hAC : A = C A.leadingCoeff := by rw [leadingCoeff, hAdeg]; exact eq_C_of_natDegree_eq_zero hAdeg
        rw [hAC]; exact isUnit_C.mpr hAu
      · right
        have hBdeg : B'.natDegree = 0 := by rw [← hdeg_map B' hBu, natDegree_eq_zero_of_isUnit_poly hBuq]
        have hBC : B' = C B'.leadingCoeff := by rw [leadingCoeff, hBdeg]; exact eq_C_of_natDegree_eq_zero hBdeg
        rw [hBC]; exact isUnit_C.mpr hBu

/-! ### Part 3: Lifting `Irreducible R` to `Irreducible S` via Hensel's Lemma in `ℤ_[ℓ]` -/

def evalMod (l x : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: cs => (c % l + x * evalMod l x cs) % l

def evalDerivModAux (l x : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | k, c :: cs => ((k * (c % l)) % l + x * evalDerivModAux l x (k + 1) cs) % l

def evalDerivMod (l x : ℕ) : List ℕ → ℕ
  | [] => 0
  | _ :: cs => evalDerivModAux l x 1 cs

def cubicNoRoot (l b0 : ℕ) : Bool :=
  (List.range l).all fun t => (t * t * t + (3 + l - b0 % l) * t * t + 3 * t + 1) % l != 0

def checkHensel (l b0 : ℕ) (cs : List ℕ) : Bool :=
  (evalMod l b0 cs == 0) && (evalDerivMod l b0 cs != 0) && cubicNoRoot l b0

private lemma evalMod_eq_eval_toPoly (l x : ℕ) :
    ∀ cs : List ℕ, ((evalMod l x cs : ℕ) : ZMod l) = (toPoly l cs).eval (x : ZMod l)
  | [] => by simp [evalMod, toPoly]
  | c :: cs => by
    simp only [evalMod, toPoly, eval_add, eval_mul, eval_C, eval_X, ZMod.natCast_mod,
      Nat.cast_add, Nat.cast_mul, evalMod_eq_eval_toPoly l x cs]

private lemma evalDerivModAux_eq (l x : ℕ) :
    ∀ (k : ℕ) (cs : List ℕ),
      ((evalDerivModAux l x k cs : ℕ) : ZMod l) =
        (k : ZMod l) * (toPoly l cs).eval (x : ZMod l) +
          (x : ZMod l) * (Polynomial.derivative (toPoly l cs)).eval (x : ZMod l)
  | _, [] => by simp [evalDerivModAux, toPoly]
  | k, c :: cs => by
    have ih := evalDerivModAux_eq l x (k + 1) cs
    simp only [evalDerivModAux, toPoly, derivative_add, derivative_C, derivative_mul,
      derivative_X, eval_add, eval_mul, eval_C, eval_X, ZMod.natCast_mod,
      Nat.cast_add, Nat.cast_mul, Nat.cast_one, zero_add, one_mul] at ih ⊢
    rw [ih]
    ring

private lemma evalDerivMod_eq_eval_deriv (l x : ℕ) :
    ∀ cs : List ℕ,
      ((evalDerivMod l x cs : ℕ) : ZMod l) = (Polynomial.derivative (toPoly l cs)).eval (x : ZMod l)
  | [] => by simp [evalDerivMod, toPoly]
  | c :: cs => by
    simp only [evalDerivMod, toPoly, derivative_add, derivative_C, derivative_mul,
      derivative_X, eval_add, eval_mul, eval_X, zero_add, one_mul]
    simpa using evalDerivModAux_eq l x 1 cs

private lemma hensel_lift_root (l b0 : ℕ) [Fact l.Prime] (cs : List ℕ)
    (heval : (toPoly l cs).eval (b0 : ZMod l) = 0)
    (hderiv : (Polynomial.derivative (toPoly l cs)).eval (b0 : ZMod l) ≠ 0) :
    ∃ z : ℤ_[l], (toPolyZ cs).aeval z = 0 ∧ PadicInt.toZMod z = (b0 : ZMod l) := by
  set F : Polynomial ℤ := toPolyZ cs
  set a : ℤ_[l] := (b0 : ℤ_[l])
  have hcast : ∀ P : Polynomial ℤ, P.aeval a = ((P.eval (b0 : ℤ) : ℤ) : ℤ_[l]) := fun P => by
    change P.eval₂ (algebraMap ℤ ℤ_[l]) a = (Int.castRingHom ℤ_[l]) (P.eval₂ (RingHom.id ℤ) (b0 : ℤ))
    rw [Polynomial.hom_eval₂]
    simp [a]
  have hmod : ∀ P : Polynomial ℤ,
      ((P.eval (b0 : ℤ) : ℤ) : ZMod l) = (P.map (Int.castRingHom (ZMod l))).eval (b0 : ZMod l) := fun P => by
    change (Int.castRingHom (ZMod l)) (P.eval₂ (RingHom.id ℤ) (b0 : ℤ)) =
      (P.map (Int.castRingHom (ZMod l))).eval (b0 : ZMod l)
    rw [Polynomial.eval_map, Polynomial.hom_eval₂]
    simp
  have hF_mod : ((F.eval (b0 : ℤ) : ℤ) : ZMod l) = 0 := by
    rw [hmod F, show F.map (Int.castRingHom (ZMod l)) = toPoly l cs from map_toPolyZ l cs]
    exact heval
  have hFd_mod : ((F.derivative.eval (b0 : ℤ) : ℤ) : ZMod l) ≠ 0 := by
    rw [hmod F.derivative, ← Polynomial.derivative_map,
      show F.map (Int.castRingHom (ZMod l)) = toPoly l cs from map_toPolyZ l cs]
    exact hderiv
  have hF_lt : ‖F.aeval a‖ < 1 := by
    rw [hcast F, PadicInt.norm_intCast_lt_one_iff]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mp hF_mod
  have hFd_eq : ‖F.derivative.aeval a‖ = 1 := by
    rw [hcast F.derivative]
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp fun hlt => ?_)
    have hdvd : (l : ℤ) ∣ F.derivative.eval (b0 : ℤ) :=
      (PadicInt.norm_intCast_lt_one_iff).mp hlt
    exact hFd_mod ((ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mpr hdvd)
  have hcond : ‖F.aeval a‖ < ‖F.derivative.aeval a‖ ^ 2 := by
    rw [hFd_eq, one_pow]; exact hF_lt
  rcases hensels_lemma hcond with ⟨z, hz_root, hz_dist, _, _⟩
  rw [hFd_eq] at hz_dist
  have hdvd_z : (l : ℤ_[l]) ∣ z - a := (PadicInt.norm_lt_one_iff_dvd (z - a)).mp hz_dist
  rcases hdvd_z with ⟨c, hc⟩
  have htoz : PadicInt.toZMod (z - a) = 0 := by
    rw [hc, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  rw [map_sub] at htoz
  refine ⟨z, hz_root, ?_⟩
  have hsub := sub_eq_zero.mp htoz
  simpa [a] using hsub

private lemma padic_norm_le_one_of_cubic (l : ℕ) [Fact l.Prime] (β : ℤ_[l]) (t : ℚ_[l])
    (ht : t ^ 3 + (3 - (β : ℚ_[l])) * t ^ 2 + 3 * t + 1 = 0) :
    ‖t‖ ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have h3eq : t ^ 3 = -(((3 - (β : ℚ_[l])) * t ^ 2 + (3 : ℚ_[l]) * t) + 1) := by
    linear_combination ht
  have h3b : ‖(3 : ℚ_[l]) - (β : ℚ_[l])‖ ≤ 1 := by
    have heq : (3 : ℚ_[l]) - (β : ℚ_[l]) = (((3 : ℤ_[l]) - β : ℤ_[l]) : ℚ_[l]) := by
      push_cast; rfl
    rw [heq]
    exact PadicInt.norm_le_one ((3 : ℤ_[l]) - β)
  have h3n : ‖(3 : ℚ_[l])‖ ≤ 1 := by
    have heq : (3 : ℚ_[l]) = (((3 : ℤ_[l]) : ℤ_[l]) : ℚ_[l]) := rfl
    rw [heq]
    exact PadicInt.norm_le_one (3 : ℤ_[l])
  have hA : ‖(3 - (β : ℚ_[l])) * t ^ 2‖ ≤ ‖t‖ ^ 2 := by
    rw [norm_mul, norm_pow]
    have hnn : 0 ≤ ‖t‖ ^ 2 := sq_nonneg _
    nlinarith
  have hB : ‖(3 : ℚ_[l]) * t‖ ≤ ‖t‖ ^ 2 := by
    rw [norm_mul]
    have hnn : 0 ≤ ‖t‖ := norm_nonneg t
    nlinarith
  have hC : ‖(1 : ℚ_[l])‖ ≤ ‖t‖ ^ 2 := by
    rw [norm_one]; nlinarith
  have hbound : ‖t‖ ^ 3 ≤ ‖t‖ ^ 2 := by
    calc ‖t‖ ^ 3 = ‖t ^ 3‖ := (norm_pow t 3).symm
      _ = ‖((3 - (β : ℚ_[l])) * t ^ 2 + (3 : ℚ_[l]) * t) + 1‖ := by rw [h3eq, norm_neg]
      _ ≤ max ‖(3 - (β : ℚ_[l])) * t ^ 2 + (3 : ℚ_[l]) * t‖ ‖(1 : ℚ_[l])‖ :=
          Padic.nonarchimedean _ _
      _ ≤ max (max ‖(3 - (β : ℚ_[l])) * t ^ 2‖ ‖(3 : ℚ_[l]) * t‖) ‖(1 : ℚ_[l])‖ :=
          max_le_max_right _ (Padic.nonarchimedean _ _)
      _ ≤ ‖t‖ ^ 2 := max_le (max_le hA hB) hC
  have hsq : 0 < ‖t‖ ^ 2 := by positivity
  nlinarith

private lemma cubic_root_of_reducible_S (cs : List ℕ) (m : ℕ) (hm : 1 ≤ m)
    (hlen : cs.length = m + 1) (hlast : cs.getLast? = some 1)
    (hRirr : Irreducible ((toPolyZ cs).map (Int.castRingHom ℚ)))
    (hSred : ¬ Irreducible ((toPolyZ (buildS cs)).map (Int.castRingHom ℚ))) :
    ∃ t0 : AdjoinRoot ((toPolyZ cs).map (Int.castRingHom ℚ)),
      t0 ^ 3 + (3 - AdjoinRoot.root ((toPolyZ cs).map (Int.castRingHom ℚ))) * t0 ^ 2 + 3 * t0 + 1 = 0 := by
  set Rq := (toPolyZ cs).map (Int.castRingHom ℚ)
  set Sq := (toPolyZ (buildS cs)).map (Int.castRingHom ℚ)
  have hR_md := toPolyZ_monic_deg cs m hlen hlast
  have hS_md := buildS_monic_deg_eval0 cs m hlen hlast
  have hRq_mon : Rq.Monic := hR_md.1.map _
  have hRq_deg : Rq.natDegree = m := by rw [hR_md.1.natDegree_map, hR_md.2]
  have hSq_mon : Sq.Monic := hS_md.1.map _
  have hSq_deg : Sq.natDegree = 3 * m := by rw [hS_md.1.natDegree_map, hS_md.2.1]
  have hSq_notu : ¬ IsUnit Sq := fun hu => by have := natDegree_eq_zero_of_isUnit_poly hu; omega
  have hfac : ∃ a b : Polynomial ℚ, Sq = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
    by_contra hno
    exact hSred ⟨hSq_notu, fun {a b} hab => by
      by_cases ha : IsUnit a
      · exact Or.inl ha
      · by_cases hb : IsUnit b
        · exact Or.inr hb
        · exact absurd ⟨a, b, hab, ha, hb⟩ hno⟩
  rcases hfac with ⟨a, b, hab, ha_notu, hb_notu⟩
  have ha0 : a ≠ 0 := fun h => hSq_mon.ne_zero (by simp [hab, h])
  have hb0 : b ≠ 0 := fun h => hSq_mon.ne_zero (by simp [hab, h])
  have ha_pos : 1 ≤ a.natDegree := by
    by_contra hlt; have h0 : a.natDegree = 0 := by omega
    have hC : a = C (a.coeff 0) := eq_C_of_natDegree_eq_zero h0
    have hc0 : a.coeff 0 ≠ 0 := fun hc => ha0 (by rw [hC, hc, map_zero])
    exact ha_notu (by rw [hC]; exact isUnit_C.mpr (IsUnit.mk0 _ hc0))
  have hb_pos : 1 ≤ b.natDegree := by
    by_contra hlt; have h0 : b.natDegree = 0 := by omega
    have hC : b = C (b.coeff 0) := eq_C_of_natDegree_eq_zero h0
    have hc0 : b.coeff 0 ≠ 0 := fun hc => hb0 (by rw [hC, hc, map_zero])
    exact hb_notu (by rw [hC]; exact isUnit_C.mpr (IsUnit.mk0 _ hc0))
  have hsum : a.natDegree + b.natDegree = 3 * m := by rw [← natDegree_mul ha0 hb0, ← hab, hSq_deg]
  rcases WfDvdMonoid.exists_irreducible_factor ha_notu ha0 with ⟨A, hA_irr, hA_dvd_a⟩
  have hA_dvd_S : A ∣ Sq := dvd_trans hA_dvd_a ⟨b, hab⟩
  have hA_deg_lt : A.natDegree < 3 * m := by
    have := natDegree_le_of_dvd hA_dvd_a ha0; omega
  have : Fact (Irreducible A) := ⟨hA_irr⟩
  have : Fact (Irreducible Rq) := ⟨hRirr⟩
  let K := AdjoinRoot A
  let F := AdjoinRoot Rq
  let τ : K := AdjoinRoot.root A
  have hSτ : Sq.eval₂ (algebraMap ℚ K) τ = 0 := by
    rcases hA_dvd_S with ⟨c, hc⟩
    rw [hc, Polynomial.eval₂_mul, show algebraMap ℚ K = AdjoinRoot.of A from rfl,
      AdjoinRoot.eval₂_root, zero_mul]
  have hSτZ : (toPolyZ (buildS cs)).eval₂ (Int.castRingHom K) τ = 0 := by
    have hhom : Int.castRingHom K = (algebraMap ℚ K).comp (Int.castRingHom ℚ) := RingHom.ext_int _ _
    rw [hhom, ← Polynomial.eval₂_map]
    exact hSτ
  have hτ0 : τ ≠ 0 := by
    intro h0
    rw [h0] at hSτZ
    have hev : (toPolyZ (buildS cs)).eval₂ (Int.castRingHom K) (0 : K) = (((toPolyZ (buildS cs)).eval 0 : ℤ) : K) := by
      rw [eval₂_at_zero, ← coeff_zero_eq_eval_zero]; rfl
    rw [hS_md.2.2, Int.cast_one] at hev
    exact one_ne_zero (hev.symm.trans hSτZ)
  let β : K := (τ + 1) ^ 3 / τ ^ 2
  have hRβ : Rq.eval₂ (algebraMap ℚ K) β = 0 := by
    have hrel := buildS_aeval_eq cs τ hτ0 (by intro h; simp [h] at hlen)
    rw [hSτZ] at hrel
    have hpow0 : τ ^ (2 * (cs.length - 1)) ≠ 0 := pow_ne_zero _ hτ0
    have hRZ : (toPolyZ cs).eval₂ (Int.castRingHom K) β = 0 := (mul_eq_zero.mp hrel.symm).resolve_left hpow0
    have hhom : Int.castRingHom K = (algebraMap ℚ K).comp (Int.castRingHom ℚ) := RingHom.ext_int _ _
    rw [hhom, ← Polynomial.eval₂_map] at hRZ
    exact hRZ
  let φ : F →+* K := AdjoinRoot.lift (algebraMap ℚ K) β hRβ
  let _ : Algebra F K := φ.toAlgebra
  have : IsScalarTower ℚ F K := IsScalarTower.of_algebraMap_eq (fun q => by
    change algebraMap ℚ K q = AdjoinRoot.lift (algebraMap ℚ K) β hRβ (AdjoinRoot.of Rq q)
    exact (AdjoinRoot.lift_of hRβ).symm)
  have hF_dim : Module.finrank ℚ F = m := by
    rw [(AdjoinRoot.powerBasis hRirr.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hRq_deg]
  have hK_dim : Module.finrank ℚ K = A.natDegree := by
    rw [(AdjoinRoot.powerBasis hA_irr.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
  have hmul_dim : Module.finrank ℚ F * Module.finrank F K = Module.finrank ℚ K :=
    Module.finrank_mul_finrank ℚ F K
  have hFK_le2 : Module.finrank F K ≤ 2 := by
    rw [hF_dim, hK_dim] at hmul_dim
    nlinarith
  have : Module.Finite F K := Module.finite_of_finrank_pos (by
    rw [hF_dim, hK_dim] at hmul_dim
    have hA_pos : 1 ≤ A.natDegree := by
      by_contra hlt; have h0 : A.natDegree = 0 := by omega
      have hC : A = C (A.coeff 0) := eq_C_of_natDegree_eq_zero h0
      have hc0 : A.coeff 0 ≠ 0 := fun hc => hA_irr.ne_zero (by rw [hC, hc, map_zero])
      exact hA_irr.not_isUnit (by rw [hC]; exact isUnit_C.mpr (IsUnit.mk0 _ hc0))
    nlinarith)
  set hY : Polynomial F := X ^ 3 + C (3 - AdjoinRoot.root Rq) * X ^ 2 + C 3 * X + 1
  have hY_root : aeval τ hY = 0 := by
    have hφY : φ (AdjoinRoot.root Rq) = β := AdjoinRoot.lift_root hRβ
    have hτ2 : τ ^ 2 ≠ 0 := pow_ne_zero 2 hτ0
    have hcalc : τ ^ 3 + (3 - β) * τ ^ 2 + 3 * τ + 1 = 0 := by
      have hβ : β * τ ^ 2 = (τ + 1) ^ 3 := div_mul_cancel₀ _ hτ2
      linear_combination -hβ
    have halg : ∀ x : F, algebraMap F K x = φ x := fun _ => rfl
    simp only [hY, map_add, map_mul, map_pow, map_one, aeval_X, aeval_C, halg,
      map_sub, map_ofNat, hφY]
    exact hcalc
  have hmin_dvd : minpoly F τ ∣ hY := minpoly.dvd F τ hY_root
  have hint : IsIntegral F τ := Algebra.IsIntegral.isIntegral τ
  have hmin_deg_le : (minpoly F τ).natDegree ≤ 2 := by
    have h1 : (minpoly F τ).natDegree ≤ Module.finrank F K := minpoly.natDegree_le τ
    omega
  have hmin_deg_pos : 1 ≤ (minpoly F τ).natDegree := minpoly.natDegree_pos hint
  have hY_deg : hY.natDegree = 3 := by
    have h1 : (C (3 - AdjoinRoot.root Rq) * X ^ 2 + C 3 * X + 1 : Polynomial F).degree < (X ^ 3 : Polynomial F).degree := by
      rw [degree_X_pow]
      refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ (lt_of_le_of_lt degree_one_le (by decide)))
      refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt (degree_C_mul_X_pow_le 2 _) (by decide)
      · exact lt_of_le_of_lt (degree_C_mul_X_le _) (by decide)
    have heq : hY = X ^ 3 + (C (3 - AdjoinRoot.root Rq) * X ^ 2 + C 3 * X + 1) := by simp [hY]; ring
    rw [heq, natDegree_add_eq_left_of_degree_lt h1, natDegree_X_pow]
  have hY_ne : hY ≠ 0 := fun h0 => by rw [h0] at hY_deg; simp at hY_deg
  rcases hmin_dvd with ⟨g, hg⟩
  have hmin_ne : minpoly F τ ≠ 0 := minpoly.ne_zero hint
  have hg_ne : g ≠ 0 := fun h0 => hY_ne (by simp [hg, h0])
  have hdeg_sum : (minpoly F τ).natDegree + g.natDegree = 3 := by
    rw [← natDegree_mul hmin_ne hg_ne, ← hg, hY_deg]
  have hlin : ∃ L : Polynomial F, L ∣ hY ∧ L.natDegree = 1 := by
    by_cases h1 : (minpoly F τ).natDegree = 1
    · exact ⟨minpoly F τ, ⟨g, hg⟩, h1⟩
    · exact ⟨g, ⟨minpoly F τ, by rw [mul_comm]; exact hg⟩, by omega⟩
  rcases hlin with ⟨L, ⟨M, hLM⟩, hLdeg⟩
  have hLlc : L.coeff 1 ≠ 0 := by
    rw [← hLdeg]; exact leadingCoeff_ne_zero.mpr (fun h0 => by rw [h0] at hLdeg; simp at hLdeg)
  let t0 : F := -(L.coeff 0) / L.coeff 1
  have hLt0 : L.eval t0 = 0 := by
    have hLform : L = C (L.coeff 0) + C (L.coeff 1) * X := by
      ext i
      rcases i with _ | _ | i
      · simp
      · simp
      · simp only [coeff_add, coeff_C, coeff_mul_X, ↓reduceIte, zero_add, Nat.succ_ne_zero]
        exact coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hLform]
    simp only [eval_add, eval_C, eval_mul, eval_X, t0]
    have hmul : L.coeff 1 * (-(L.coeff 0) / L.coeff 1) = -L.coeff 0 := mul_div_cancel₀ _ hLlc
    linear_combination hmul
  refine ⟨t0, ?_⟩
  have hYt0 : hY.eval t0 = 0 := by rw [hLM, eval_mul, hLt0, zero_mul]
  simpa [hY] using hYt0

private lemma irred_S_of_hensel (cs : List ℕ) (m l b0 : ℕ) [Fact l.Prime]
    (hm : 1 ≤ m) (hlen : cs.length = m + 1) (hlast : cs.getLast? = some 1)
    (hRirrZ : Irreducible (toPolyZ cs))
    (hHensel : checkHensel l b0 cs = true) :
    Irreducible ((toPolyZ (buildS cs)).map (Int.castRingHom ℚ)) := by
  have hR_md := toPolyZ_monic_deg cs m hlen hlast
  have hRirr : Irreducible ((toPolyZ cs).map (Int.castRingHom ℚ)) := by
    have hprim := hR_md.1.isPrimitive
    simpa [Int.castRingHom] using
      (IsPrimitive.irreducible_iff_irreducible_map_fraction_map (K := ℚ) hprim).mp hRirrZ
  simp only [checkHensel, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, cubicNoRoot,
    List.all_eq_true, List.mem_range] at hHensel
  rcases hHensel with ⟨⟨hev0, hder0⟩, hnoroot⟩
  have hevZ : (toPoly l cs).eval (b0 : ZMod l) = 0 := by
    rw [← evalMod_eq_eval_toPoly, hev0, Nat.cast_zero]
  have hderZ : (Polynomial.derivative (toPoly l cs)).eval (b0 : ZMod l) ≠ 0 := by
    rw [← evalDerivMod_eq_eval_deriv]
    intro h0
    have hlpos : 0 < l := (Fact.out : l.Prime).pos
    have hlt : evalDerivMod l b0 cs < l := by
      cases cs with
      | nil => simp [evalDerivMod, hlpos]
      | cons _ xs =>
        cases xs with
        | nil => simp [evalDerivMod, evalDerivModAux, hlpos]
        | cons _ _ => exact Nat.mod_lt _ hlpos
    have hdvd : l ∣ evalDerivMod l b0 cs := (ZMod.natCast_eq_zero_iff _ _).mp h0
    have hzero : evalDerivMod l b0 cs = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    exact hder0 hzero
  rcases hensel_lift_root l b0 cs hevZ hderZ with ⟨z, hz_root, hz_mod⟩
  by_contra hSred
  rcases cubic_root_of_reducible_S cs m hm hlen hlast hRirr hSred with ⟨t0, ht0⟩
  have hz_rootQ : ((toPolyZ cs).map (Int.castRingHom ℚ)).eval₂ (algebraMap ℚ ℚ_[l]) (z : ℚ_[l]) = 0 := by
    have h1 := congrArg (PadicInt.Coe.ringHom (p := l)) hz_root
    simp only [map_zero, aeval_def] at h1
    rw [Polynomial.eval₂_map]
    rw [← h1, Polynomial.hom_eval₂]
    rfl
  let ψ : AdjoinRoot ((toPolyZ cs).map (Int.castRingHom ℚ)) →+* ℚ_[l] :=
    AdjoinRoot.lift (algebraMap ℚ ℚ_[l]) (z : ℚ_[l]) hz_rootQ
  have hψr : ψ (AdjoinRoot.root ((toPolyZ cs).map (Int.castRingHom ℚ))) = (z : ℚ_[l]) :=
    AdjoinRoot.lift_root hz_rootQ
  have ht_eq := congrArg ψ ht0
  simp only [map_add, map_mul, map_sub, map_pow, map_ofNat, map_one, map_zero, hψr] at ht_eq
  have hnorm : ‖ψ t0‖ ≤ 1 := padic_norm_le_one_of_cubic l z (ψ t0) ht_eq
  let tz : ℤ_[l] := ⟨ψ t0, hnorm⟩
  have htz_eq : tz ^ 3 + (3 - z) * tz ^ 2 + 3 * tz + 1 = 0 := by
    apply Subtype.ext
    change (tz : ℚ_[l]) ^ 3 + (3 - (z : ℚ_[l])) * (tz : ℚ_[l]) ^ 2 + 3 * (tz : ℚ_[l]) + 1 = 0
    exact ht_eq
  have hmod_eq := congrArg (PadicInt.toZMod (p := l)) htz_eq
  simp only [map_add, map_mul, map_sub, map_pow, map_ofNat, map_one, map_zero, hz_mod] at hmod_eq
  set tn : ℕ := (PadicInt.toZMod tz).val
  have htn_lt : tn < l := ZMod.val_lt _
  have htn_cast : (tn : ZMod l) = PadicInt.toZMod tz := ZMod.natCast_zmod_val _
  have hfail := hnoroot tn htn_lt
  have hzero_mod : ((tn * tn * tn + (3 + l - b0 % l) * tn * tn + 3 * tn + 1 : ℕ) : ZMod l) = 0 := by
    have hle : b0 % l ≤ 3 + l := by have := Nat.mod_lt b0 (Fact.out : l.Prime).pos; omega
    push_cast [Nat.cast_sub hle]
    rw [ZMod.natCast_self, ZMod.natCast_mod, htn_cast]
    linear_combination hmod_eq
  have hdvd : l ∣ tn * tn * tn + (3 + l - b0 % l) * tn * tn + 3 * tn + 1 :=
    (ZMod.natCast_eq_zero_iff _ _).mp hzero_mod
  exact hfail (Nat.mod_eq_zero_of_dvd hdvd)

/-! ### Part 4: Lifting `Irreducible S` to `Irreducible Q` via `Algebra.norm ℚ (4 * τ + 1)` -/

private lemma norm_four_root_add_one {S : Polynomial ℚ} {m : ℕ}
    (hSmon : S.Monic) (hSdeg : S.natDegree = 3 * m) (hSirr : Irreducible S) :
    letI : Fact (Irreducible S) := ⟨hSirr⟩
    Algebra.norm ℚ (4 * AdjoinRoot.root S + 1 : AdjoinRoot S) =
      (-1 : ℚ) ^ m * ((4 : ℚ) ^ (3 * m) * S.eval (-1 / 4 : ℚ)) := by
  let L := AdjoinRoot S
  let τ : L := AdjoinRoot.root S
  let pb : PowerBasis ℚ L := AdjoinRoot.powerBasis hSirr.ne_zero
  have : Module.Finite ℚ L := pb.finite
  have hdim : Module.finrank ℚ L = 3 * m := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, hSdeg]
  let f : Module.End ℚ L := Algebra.lmul ℚ L τ
  have hmin : minpoly ℚ τ = S := by
    rw [AdjoinRoot.minpoly_root hSirr.ne_zero, hSmon.leadingCoeff, inv_one, map_one, mul_one]
  have hdvd : S ∣ f.charpoly := by
    conv_lhs => rw [← hmin]
    exact minpoly.dvd ℚ τ (Algebra.aeval_self_charpoly_lmul τ)
  have hchar_mon : f.charpoly.Monic := LinearMap.charpoly_monic f
  have hchar_deg : f.charpoly.natDegree = 3 * m := by
    rw [LinearMap.charpoly_natDegree, hdim]
  have hchar : f.charpoly = S :=
    (Polynomial.eq_of_monic_of_associated hSmon hchar_mon
      (Polynomial.associated_of_dvd_of_natDegree_le hdvd hchar_mon.ne_zero (by omega))).symm
  have hev : S.eval (-1 / 4 : ℚ) = Algebra.norm ℚ (algebraMap ℚ L (-1 / 4) - τ) := by
    conv_lhs => rw [← hchar]
    rw [LinearMap.eval_charpoly, Algebra.norm_apply]
    congr 1
    ext x
    simp [f, Algebra.smul_def]
  have hnorm_neg4 : Algebra.norm ℚ (algebraMap ℚ L (-4)) = (-4 : ℚ) ^ (3 * m) := by
    rw [Algebra.norm_algebraMap, hdim]
  have hprod_el : algebraMap ℚ L (-4) * (algebraMap ℚ L (-1 / 4) - τ) = 4 * τ + 1 := by
    rw [mul_sub, ← map_mul, show (-4 : ℚ) * (-1 / 4 : ℚ) = 1 by norm_num, map_one,
      map_neg, map_ofNat]
    ring
  have hnorm_eq : Algebra.norm ℚ (4 * τ + 1) = (-4 : ℚ) ^ (3 * m) * S.eval (-1 / 4 : ℚ) := by
    rw [← hprod_el, map_mul, hnorm_neg4, hev]
  have hsign : (-4 : ℚ) ^ (3 * m) = (-1 : ℚ) ^ m * (4 : ℚ) ^ (3 * m) := by
    have h1 : (-4 : ℚ) ^ (3 * m) = ((-1 : ℚ) * 4) ^ (3 * m) := by norm_num
    rw [h1, mul_pow, pow_mul]
    norm_num
  change Algebra.norm ℚ (4 * τ + 1) = _
  rw [hnorm_eq, hsign, mul_assoc]

private lemma not_rat_sq_of_odd_padicVal {r v N : ℕ} (hr : r.Prime) (hv : Odd v)
    (hN0 : N ≠ 0) (hrv : r ^ v ∣ N) (hrv1 : ¬ r ^ (v + 1) ∣ N) :
    ∀ x : ℚ, x ^ 2 ≠ (N : ℚ) := by
  have : Fact r.Prime := ⟨hr⟩
  intro x hx
  have hval := congrArg (padicValRat r) hx
  rw [padicValRat.pow, padicValRat.of_nat] at hval
  rcases hrv with ⟨k, hk⟩
  have hk0 : k ≠ 0 := by
    intro hkz
    apply hN0
    rw [hk, hkz, mul_zero]
  have hnotdvd : ¬ r ∣ k := by
    intro hrdvd
    apply hrv1
    rw [hk, pow_succ]
    exact mul_dvd_mul_left (r ^ v) hrdvd
  have hvN : padicValNat r N = v := by
    rw [hk, padicValNat.mul (pow_ne_zero v hr.ne_zero) hk0,
      padicValNat.pow r v, padicValNat.self hr.one_lt, mul_one,
      padicValNat.eq_zero_of_not_dvd hnotdvd, add_zero]
  rw [hvN] at hval
  rcases hv with ⟨t, rfl⟩
  omega


def checkNonSq (p e m r v : ℕ) : Bool :=
  if m % 2 == 1 then true
  else
    let q1 := (2 ^ (p - 1) - 1) / (p * 3 ^ e)
    (p * 3 ^ e * q1 == 2 ^ (p - 1) - 1) && (v % 2 == 1) && (q1 % (r ^ v) == 0) && ((q1 / (r ^ v)) % r != 0)

private lemma irred_Q_of_irred_S (p e m r v : ℕ) (_hp : p.Prime) (hp3 : 3 ≤ p)
    (_he : e = 1 ∨ e = 2) (hm : 1 ≤ m) (cs : List ℕ)
    (hlen : cs.length = m + 1) (hlast : cs.getLast? = some 1)
    (hSirr : Irreducible ((toPolyZ (buildS cs)).map (Int.castRingHom ℚ)))
    (hrp : m % 2 = 0 → r.Prime)
    (hNonSq : checkNonSq p e m r v = true)
    (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hQeq : Q = (toPolyZ (buildS cs)).comp (X ^ 2 + X))
    (hfac : ((X + 1) ^ p - X ^ p - 1 : Polynomial ℤ) =
      (p : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ e * Q) :
    Irreducible Q := by
  have hS_md := buildS_monic_deg_eval0 cs m hlen hlast
  set Sq := (toPolyZ (buildS cs)).map (Int.castRingHom ℚ)
  set Qq := Q.map (Int.castRingHom ℚ)
  have hSq_mon : Sq.Monic := hS_md.1.map _
  have hSq_deg : Sq.natDegree = 3 * m := by rw [hS_md.1.natDegree_map, hS_md.2.1]
  have hQq_eq : Qq = Sq.comp (X ^ 2 + X) := by
    rw [show Qq = Q.map (Int.castRingHom ℚ) from rfl, hQeq, Polynomial.map_comp]
    simp [Sq]
  have hQq_mon : Qq.Monic := hQmon.map _
  have hQq_deg : Qq.natDegree = 6 * m := by
    rw [hQq_eq, natDegree_comp, hSq_deg]
    have h2 : (X ^ 2 + X : Polynomial ℚ).natDegree = 2 := by compute_degree!
    rw [h2]; ring
  suffices hQq_irr : Irreducible Qq by
    exact (IsPrimitive.irreducible_iff_irreducible_map_fraction_map (K := ℚ) hQmon.isPrimitive).mpr hQq_irr
  by_contra hQred
  have hQq_notu : ¬ IsUnit Qq := fun hu => by have := natDegree_eq_zero_of_isUnit_poly hu; omega
  have hfacQ : ∃ a b : Polynomial ℚ, Qq = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
    by_contra hno
    exact hQred ⟨hQq_notu, fun {a b} hab => by
      by_cases ha : IsUnit a
      · exact Or.inl ha
      · by_cases hb : IsUnit b
        · exact Or.inr hb
        · exact absurd ⟨a, b, hab, ha, hb⟩ hno⟩
  rcases hfacQ with ⟨a, b, hab, ha_notu, hb_notu⟩
  have ha0 : a ≠ 0 := fun h => hQq_mon.ne_zero (by simp [hab, h])
  have hb0 : b ≠ 0 := fun h => hQq_mon.ne_zero (by simp [hab, h])
  have ha_pos : 1 ≤ a.natDegree := by
    by_contra hlt; have h0 : a.natDegree = 0 := by omega
    have hC : a = C (a.coeff 0) := eq_C_of_natDegree_eq_zero h0
    have hc0 : a.coeff 0 ≠ 0 := fun hc => ha0 (by rw [hC, hc, map_zero])
    exact ha_notu (by rw [hC]; exact isUnit_C.mpr (IsUnit.mk0 _ hc0))
  have hb_pos : 1 ≤ b.natDegree := by
    by_contra hlt; have h0 : b.natDegree = 0 := by omega
    have hC : b = C (b.coeff 0) := eq_C_of_natDegree_eq_zero h0
    have hc0 : b.coeff 0 ≠ 0 := fun hc => hb0 (by rw [hC, hc, map_zero])
    exact hb_notu (by rw [hC]; exact isUnit_C.mpr (IsUnit.mk0 _ hc0))
  have hsum : a.natDegree + b.natDegree = 6 * m := by rw [← natDegree_mul ha0 hb0, ← hab, hQq_deg]
  rcases WfDvdMonoid.exists_irreducible_factor ha_notu ha0 with ⟨A, hA_irr, hA_dvd_a⟩
  have hA_dvd_Q : A ∣ Qq := dvd_trans hA_dvd_a ⟨b, hab⟩
  have hA_deg_lt : A.natDegree < 6 * m := by
    have := natDegree_le_of_dvd hA_dvd_a ha0; omega
  have : Fact (Irreducible A) := ⟨hA_irr⟩
  have : Fact (Irreducible Sq) := ⟨hSirr⟩
  let K := AdjoinRoot A
  let L := AdjoinRoot Sq
  let α : K := AdjoinRoot.root A
  have hQα : Qq.eval₂ (algebraMap ℚ K) α = 0 := by
    rcases hA_dvd_Q with ⟨c, hc⟩
    rw [hc, Polynomial.eval₂_mul, show algebraMap ℚ K = AdjoinRoot.of A from rfl,
      AdjoinRoot.eval₂_root, zero_mul]
  have hSτ : Sq.eval₂ (algebraMap ℚ K) (α ^ 2 + α) = 0 := by
    rw [hQq_eq] at hQα
    have hcomp := Polynomial.eval₂_comp (f := algebraMap ℚ K) (x := α) (p := Sq) (q := X ^ 2 + X)
    simpa [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X] using hcomp.symm.trans hQα
  let φ : L →ₐ[ℚ] K := AdjoinRoot.liftAlgHom Sq (Algebra.ofId ℚ K) (α ^ 2 + α) hSτ
  have hφ_inj : Function.Injective φ := φ.toRingHom.injective
  have hL_dim : Module.finrank ℚ L = 3 * m := by
    rw [(AdjoinRoot.powerBasis hSirr.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hSq_deg]
  have hK_dim : Module.finrank ℚ K = A.natDegree := by
    rw [(AdjoinRoot.powerBasis hA_irr.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
  let _ : Algebra L K := φ.toRingHom.toAlgebra
  have : IsScalarTower ℚ L K := IsScalarTower.of_algebraMap_eq (fun q => (φ.commutes q).symm)
  have hmul_dim : Module.finrank ℚ L * Module.finrank L K = Module.finrank ℚ K :=
    Module.finrank_mul_finrank ℚ L K
  have hA_pos : 1 ≤ A.natDegree := by
    by_contra hlt; have h0 : A.natDegree = 0 := by omega
    have hC : A = C (A.coeff 0) := eq_C_of_natDegree_eq_zero h0
    have hc0 : A.coeff 0 ≠ 0 := fun hc => hA_irr.ne_zero (by rw [hC, hc, map_zero])
    exact hA_irr.not_isUnit (by rw [hC]; exact isUnit_C.mpr (IsUnit.mk0 _ hc0))
  have hA_eq : A.natDegree = 3 * m := by
    rw [hL_dim, hK_dim] at hmul_dim
    have hLK : Module.finrank L K = 1 := by nlinarith
    nlinarith
  have hφ_surj : Function.Surjective φ := by
    have hlin_bij := LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := φ.toLinearMap) (by rw [hL_dim, hK_dim, hA_eq])
    exact hlin_bij.mp hφ_inj
  rcases hφ_surj α with ⟨u, hu⟩
  have hu_sq : (2 * u + 1) ^ 2 = 4 * AdjoinRoot.root Sq + 1 := by
    apply hφ_inj
    have hφr : φ (AdjoinRoot.root Sq) = α ^ 2 + α := AdjoinRoot.lift_root hSτ
    simp only [map_pow, map_add, map_mul, map_ofNat, map_one, hu, hφr]
    ring
  have hnorm_sq : (Algebra.norm ℚ (2 * u + 1)) ^ 2 = Algebra.norm ℚ (4 * AdjoinRoot.root Sq + 1) := by
    rw [← map_pow, hu_sq]
  rw [norm_four_root_add_one hSq_mon hSq_deg hSirr] at hnorm_sq
  have hS_eval_eq : (4 : ℚ) ^ (3 * m) * Sq.eval (-1 / 4 : ℚ) = (((toPolyZ (buildS cs)).eval (2 : ℤ) : ℤ) : ℚ) := by
    have h1 := buildS_eval_neg_quarter cs (by intro h; simp [h] at hlen)
    have hlen1 : cs.length - 1 = m := by omega
    rw [hlen1] at h1
    have h2 : (toPolyZ (buildS cs)).aeval (-1 / 4 : ℚ) = Sq.eval (-1 / 4 : ℚ) := by
      simp [Sq, aeval_def, Polynomial.eval_map]
    rwa [h2] at h1
  rw [hS_eval_eq] at hnorm_sq
  have hS2_pos : 0 < (toPolyZ (buildS cs)).eval (2 : ℤ) := buildS_eval_two_pos cs hlast
  by_cases hmod : m % 2 = 1
  · have hodd : Odd m := Nat.odd_iff.mpr hmod
    rw [hodd.neg_one_pow] at hnorm_sq
    have hsq0 : (0 : ℚ) ≤ (Algebra.norm ℚ (2 * u + 1)) ^ 2 := sq_nonneg _
    have hposQ : (0 : ℚ) < (((toPolyZ (buildS cs)).eval (2 : ℤ) : ℤ) : ℚ) := by exact_mod_cast hS2_pos
    linarith
  · have heven : m % 2 = 0 := by omega
    have hEv : Even m := Nat.even_iff.mpr heven
    rw [hEv.neg_one_pow, one_mul] at hnorm_sq
    have hQ1_eq : Q.eval 1 = (toPolyZ (buildS cs)).eval 2 := by
      rw [hQeq, eval_comp]; norm_num
    have hfac1 := congrArg (eval 1) hfac
    simp only [eval_sub, eval_pow, eval_add, eval_mul, eval_X, eval_one, eval_natCast] at hfac1
    have hfac1' : (2 : ℤ) ^ p - 2 = (p : ℤ) * 2 * 3 ^ e * (toPolyZ (buildS cs)).eval 2 := by
      rw [← hQ1_eq]
      have h1 : (1 + 1 : ℤ) ^ p - 1 ^ p - 1 = 2 ^ p - 2 := by rw [one_pow]; ring
      have h2 : (p : ℤ) * 1 * (1 + 1) * (1 ^ 2 + 1 + 1) ^ e = (p : ℤ) * 2 * 3 ^ e := by norm_num
      rw [← h1, ← h2]
      exact hfac1
    simp only [checkNonSq, show (m % 2 == 1) = false from by simp [heven], Bool.false_eq_true,
      ↓reduceIte, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hNonSq
    rcases hNonSq with ⟨⟨⟨hq1_eq, hv_odd⟩, hrv_mod⟩, hrv1_mod⟩
    set q1 : ℕ := (2 ^ (p - 1) - 1) / (p * 3 ^ e)
    have hS2_nat : (toPolyZ (buildS cs)).eval 2 = (q1 : ℤ) := by
      have h1 : 1 ≤ 2 ^ (p - 1) := Nat.one_le_two_pow
      have h2 : (2 : ℤ) ^ p = 2 * (2 : ℤ) ^ (p - 1) := by
        conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
      have hp2 : (2 : ℤ) ^ p - 2 = 2 * ((2 ^ (p - 1) - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub h1, Nat.cast_pow]; push_cast; linarith
      have hq1_z : (p : ℤ) * 3 ^ e * (q1 : ℤ) = ((2 ^ (p - 1) - 1 : ℕ) : ℤ) := by
        exact_mod_cast hq1_eq
      have hmul_z : ((p : ℤ) * 2 * 3 ^ e) * (toPolyZ (buildS cs)).eval 2 =
          ((p : ℤ) * 2 * 3 ^ e) * (q1 : ℤ) := by linarith
      have hne : (p : ℤ) * 2 * 3 ^ e ≠ 0 := by positivity
      exact mul_left_cancel₀ hne hmul_z
    rw [hS2_nat] at hnorm_sq
    have hq1_pos : q1 ≠ 0 := by
      have : (0 : ℤ) < (q1 : ℤ) := by linarith
      omega
    have hrv_dvd : r ^ v ∣ q1 := Nat.dvd_of_mod_eq_zero hrv_mod
    have hrv1_not : ¬ r ^ (v + 1) ∣ q1 := by
      intro hd
      rcases hd with ⟨k, hk⟩
      have hdiv : q1 / r ^ v = r * k := by
        have hpos : 0 < r ^ v := pow_pos (hrp heven).pos v
        rw [hk, pow_succ, mul_assoc, Nat.mul_div_cancel_left _ hpos]
      exact hrv1_mod (by rw [hdiv, Nat.mul_mod_right])
    exact not_rat_sq_of_odd_padicVal (hrp heven) (Nat.odd_iff.mpr hv_odd) hq1_pos
      hrv_dvd hrv1_not (Algebra.norm ℚ (2 * u + 1)) (by exact_mod_cast hnorm_sq)

/-! ### Part 5: Master Certificate Combinator & Prime Filter for `37 ≤ p ≤ 300` -/

def checkCertK (p e m q l b0 r v : ℕ) (cs mu : List ℕ) (checks : List (ℕ × List ℕ)) : Bool :=
  (cs.length == m + 1) && (cs.getLast? == some 1) &&
  checkCauchyFast p e cs &&
  computeRabinKronecker q m cs mu checks &&
  checkHensel l b0 cs &&
  checkNonSq p e m r v

private lemma irred_of_certK (p e m q l b0 r v : ℕ)
    [Fact q.Prime] [Fact l.Prime]
    (hp : p.Prime) (hp3 : 3 ≤ p)
    (he : e = 1 ∨ e = 2) (hm : 2 ≤ m) (hm50 : m ≤ 50) (hq600 : q < 600)
    (hrp : m % 2 = 0 → r.Prime)
    (cs mu : List ℕ) (checks : List (ℕ × List ℕ))
    (hprimes : ∀ d : ℕ, d.Prime → d ∣ m → ∃ w, (d, w) ∈ checks)
    (hcert : checkCertK p e m q l b0 r v cs mu checks = true)
    (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hfac : ((X + 1) ^ p - X ^ p - 1 : Polynomial ℤ) =
      (p : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ e * Q) :
    Irreducible Q := by
  simp only [checkCertK, Bool.and_eq_true, beq_iff_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨hlen, hlast⟩, hcauchy⟩, hrabin⟩, hhensel⟩, hnonsq⟩
  have hQeq := eq_comp_buildS_of_checkCauchyFast p e hp hp3 he cs hcauchy Q hfac
  have hRirrZ := irreducible_R_of_computeRabinK q m hm hm50 hq600 cs mu hlen hlast checks hprimes hrabin
  have hSirr := irred_S_of_hensel cs m l b0 (by omega) hlen hlast hRirrZ hhensel
  exact irred_Q_of_irred_S p e m r v hp hp3 he (by omega) cs hlen hlast hSirr hrp hnonsq Q hQmon hQeq hfac


private def primes37_300 : List ℕ := [37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293]

private def checkComposites37_300 : Bool :=
  (List.range 301).all fun n =>
    decide (n < 37) || primes37_300.contains n ||
    ([2, 3, 5, 7, 11, 13, 17].any fun d => decide (d < n) && (n % d == 0))

set_option maxRecDepth 2048 in
private lemma checkComposites37_300_true : checkComposites37_300 = true := by decide +kernel

private lemma prime_mem_37_300 {p : ℕ} (hp : p.Prime) (h37 : 37 ≤ p) (h300 : p ≤ 300) :
    p ∈ primes37_300 := by
  have h := checkComposites37_300_true
  simp only [checkComposites37_300, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq, List.contains_eq_mem, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h p (by omega) with (hlt | hmem) | ⟨d, hd_mem, hd_lt, hd_mod⟩
  · omega
  · exact hmem
  · have hd2 : 2 ≤ d := by simp at hd_mem; omega
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hd_mod
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega

/-! ### Part 6: Verified Certificates for Primes `37 ≤ p ≤ 300` -/

set_option maxRecDepth 4096 in
private lemma irred_Q37 (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hfac : ((X + 1) ^ 37 - X ^ 37 - 1 : Polynomial ℤ) =
      (37 : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ 2 * Q) :
    Irreducible Q := by
  have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  refine irred_of_certK 37 2 5 23 2 1 0 0
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by omega)
    [6, 143, 429, 273, 40, 1] [14, 18, 7, 16, 6, 1] [(5, [18, 3, 15, 6, 7])] ?_ (by decide +kernel) Q hQmon hfac
  intro d hd hdvd
  have hle : d ≤ 5 := Nat.le_of_dvd (by decide) hdvd
  have hmem : d ∈ ([5] : List ℕ) := by
    have hchk : ((List.range (5 + 1)).all fun x =>
        !(decide (2 ≤ x) && (5 % x == 0) && (([5] : List ℕ).all fun y => x % y != 0))) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    by_contra hnot
    have h2 : 2 ≤ d := hd.two_le
    have hmod : 5 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := hchk d (by omega)
    rcases this with (hA | hB) | hC
    · exact hA h2
    · exact hB hmod
    · simp only [List.all_eq_false] at hC
      rcases hC with ⟨y, hy, hydiv⟩
      have hdy : y ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hydiv)
      have hy2 : 2 ≤ y := by simp at hy; omega
      rcases hd.eq_one_or_self_of_dvd y hdy with h1 | hself
      · omega
      · subst hself; exact hnot hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  subst hmem
  exact ⟨[18, 3, 15, 6, 7], by simp⟩

set_option maxRecDepth 4096 in
private lemma irred_Q41 (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hfac : ((X + 1) ^ 41 - X ^ 41 - 1 : Polynomial ℤ) =
      (41 : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ 1 * Q) :
    Irreducible Q := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  refine irred_of_certK 41 1 6 2 11 5 11 1
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => by norm_num)
    [1, 91, 715, 1144, 476, 51, 1] [1, 0, 0, 1, 1, 1, 1] [(2, [1, 0, 1, 1]), (3, [1, 0, 0, 1, 0, 1])] ?_ (by decide +kernel) Q hQmon hfac
  intro d hd hdvd
  have hle : d ≤ 6 := Nat.le_of_dvd (by decide) hdvd
  have hmem : d ∈ ([2, 3] : List ℕ) := by
    have hchk : ((List.range (6 + 1)).all fun x =>
        !(decide (2 ≤ x) && (6 % x == 0) && (([2, 3] : List ℕ).all fun y => x % y != 0))) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    by_contra hnot
    have h2 : 2 ≤ d := hd.two_le
    have hmod : 6 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := hchk d (by omega)
    rcases this with (hA | hB) | hC
    · exact hA h2
    · exact hB hmod
    · simp only [List.all_eq_false] at hC
      rcases hC with ⟨y, hy, hydiv⟩
      have hdy : y ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hydiv)
      have hy2 : 2 ≤ y := by simp at hy; omega
      rcases hd.eq_one_or_self_of_dvd y hdy with h1 | hself
      · omega
      · subst hself; exact hnot hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact ⟨[1, 0, 1, 1], by simp⟩
  · exact ⟨[1, 0, 0, 1, 0, 1], by simp⟩

set_option maxRecDepth 4096 in
private lemma irred_Q43 (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hfac : ((X + 1) ^ 43 - X ^ 43 - 1 : Polynomial ℤ) =
      (43 : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ 2 * Q) :
    Irreducible Q := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  refine irred_of_certK 43 2 6 5 11 5 127 1
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => by norm_num)
    [7, 273, 1430, 1768, 612, 57, 1] [0, 1, 3, 2, 2, 3, 1] [(2, [1, 2, 2, 4, 4, 3]), (3, [0, 2, 1, 4, 4, 3])] ?_ (by decide +kernel) Q hQmon hfac
  intro d hd hdvd
  have hle : d ≤ 6 := Nat.le_of_dvd (by decide) hdvd
  have hmem : d ∈ ([2, 3] : List ℕ) := by
    have hchk : ((List.range (6 + 1)).all fun x =>
        !(decide (2 ≤ x) && (6 % x == 0) && (([2, 3] : List ℕ).all fun y => x % y != 0))) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    by_contra hnot
    have h2 : 2 ≤ d := hd.two_le
    have hmod : 6 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := hchk d (by omega)
    rcases this with (hA | hB) | hC
    · exact hA h2
    · exact hB hmod
    · simp only [List.all_eq_false] at hC
      rcases hC with ⟨y, hy, hydiv⟩
      have hdy : y ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hydiv)
      have hy2 : 2 ≤ y := by simp at hy; omega
      rcases hd.eq_one_or_self_of_dvd y hdy with h1 | hself
      · omega
      · subst hself; exact hnot hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact ⟨[1, 2, 2, 4, 4, 3], by simp⟩
  · exact ⟨[0, 2, 1, 4, 4, 3], by simp⟩

set_option maxRecDepth 4096 in
private lemma irred_Q47 (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hfac : ((X + 1) ^ 47 - X ^ 47 - 1 : Polynomial ℤ) =
      (47 : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ 1 * Q) :
    Irreducible Q := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  refine irred_of_certK 47 1 7 3 13 1 0 0
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by omega)
    [1, 140, 1768, 4862, 3876, 969, 70, 1] [1, 1, 2, 2, 2, 1, 2, 1] [(7, [1, 1, 0, 1, 1, 2, 1])] ?_ (by decide +kernel) Q hQmon hfac
  intro d hd hdvd
  have hle : d ≤ 7 := Nat.le_of_dvd (by decide) hdvd
  have hmem : d ∈ ([7] : List ℕ) := by
    have hchk : ((List.range (7 + 1)).all fun x =>
        !(decide (2 ≤ x) && (7 % x == 0) && (([7] : List ℕ).all fun y => x % y != 0))) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    by_contra hnot
    have h2 : 2 ≤ d := hd.two_le
    have hmod : 7 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := hchk d (by omega)
    rcases this with (hA | hB) | hC
    · exact hA h2
    · exact hB hmod
    · simp only [List.all_eq_false] at hC
      rcases hC with ⟨y, hy, hydiv⟩
      have hdy : y ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hydiv)
      have hy2 : 2 ≤ y := by simp at hy; omega
      rcases hd.eq_one_or_self_of_dvd y hdy with h1 | hself
      · omega
      · subst hself; exact hnot hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  subst hmem
  exact ⟨[1, 1, 0, 1, 1, 2, 1], by simp⟩

set_option maxRecDepth 4096 in
private lemma irred_Q53 (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hfac : ((X + 1) ^ 53 - X ^ 53 - 1 : Polynomial ℤ) =
      (53 : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ 1 * Q) :
    Irreducible Q := by
  have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  refine irred_of_certK 53 1 8 23 2 1 5 1
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => by norm_num)
    [1, 204, 3876, 16796, 22610, 10659, 1771, 92, 1] [5, 0, 19, 17, 22, 13, 0, 0, 1] [(2, [0, 20, 12, 3, 10, 10, 16, 21])] ?_ (by decide +kernel) Q hQmon hfac
  intro d hd hdvd
  have hle : d ≤ 8 := Nat.le_of_dvd (by decide) hdvd
  have hmem : d ∈ ([2] : List ℕ) := by
    have hchk : ((List.range (8 + 1)).all fun x =>
        !(decide (2 ≤ x) && (8 % x == 0) && (([2] : List ℕ).all fun y => x % y != 0))) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    by_contra hnot
    have h2 : 2 ≤ d := hd.two_le
    have hmod : 8 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := hchk d (by omega)
    rcases this with (hA | hB) | hC
    · exact hA h2
    · exact hB hmod
    · simp only [List.all_eq_false] at hC
      rcases hC with ⟨y, hy, hydiv⟩
      have hdy : y ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hydiv)
      have hy2 : 2 ≤ y := by simp at hy; omega
      rcases hd.eq_one_or_self_of_dvd y hdy with h1 | hself
      · omega
      · subst hself; exact hnot hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  subst hmem
  exact ⟨[0, 20, 12, 3, 10, 10, 16, 21], by simp⟩

set_option maxRecDepth 4096 in
private lemma irred_Q59 (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hfac : ((X + 1) ^ 59 - X ^ 59 - 1 : Polynomial ℤ) =
      (59 : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ 1 * Q) :
    Irreducible Q := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  refine irred_of_certK 59 1 9 2 19 7 0 0
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by omega)
    [1, 285, 7752, 49742, 104006, 81719, 25300, 2990, 117, 1] [1, 0, 1, 0, 1, 0, 1, 1, 1, 1] [(3, [0, 0, 1, 0, 0, 1, 0, 1])] ?_ (by decide +kernel) Q hQmon hfac
  intro d hd hdvd
  have hle : d ≤ 9 := Nat.le_of_dvd (by decide) hdvd
  have hmem : d ∈ ([3] : List ℕ) := by
    have hchk : ((List.range (9 + 1)).all fun x =>
        !(decide (2 ≤ x) && (9 % x == 0) && (([3] : List ℕ).all fun y => x % y != 0))) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    by_contra hnot
    have h2 : 2 ≤ d := hd.two_le
    have hmod : 9 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := hchk d (by omega)
    rcases this with (hA | hB) | hC
    · exact hA h2
    · exact hB hmod
    · simp only [List.all_eq_false] at hC
      rcases hC with ⟨y, hy, hydiv⟩
      have hdy : y ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hydiv)
      have hy2 : 2 ≤ y := by simp at hy; omega
      rcases hd.eq_one_or_self_of_dvd y hdy with h1 | hself
      · omega
      · subst hself; exact hnot hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  subst hmem
  exact ⟨[0, 0, 1, 0, 0, 1, 0, 1], by simp⟩

set_option maxRecDepth 4096 in
private lemma irred_Q61 (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hfac : ((X + 1) ^ 61 - X ^ 61 - 1 : Polynomial ℤ) =
      (61 : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ 2 * Q) :
    Irreducible Q := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  refine irred_of_certK 61 2 9 17 3 1 0 0
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by omega)
    [10, 1197, 21318, 104006, 178296, 120175, 32890, 3510, 126, 1] [5, 2, 6, 3, 2, 10, 12, 7, 10, 1] [(3, [6, 7, 15, 4, 7, 15, 0, 10, 7])] ?_ (by decide +kernel) Q hQmon hfac
  intro d hd hdvd
  have hle : d ≤ 9 := Nat.le_of_dvd (by decide) hdvd
  have hmem : d ∈ ([3] : List ℕ) := by
    have hchk : ((List.range (9 + 1)).all fun x =>
        !(decide (2 ≤ x) && (9 % x == 0) && (([3] : List ℕ).all fun y => x % y != 0))) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    by_contra hnot
    have h2 : 2 ≤ d := hd.two_le
    have hmod : 9 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := hchk d (by omega)
    rcases this with (hA | hB) | hC
    · exact hA h2
    · exact hB hmod
    · simp only [List.all_eq_false] at hC
      rcases hC with ⟨y, hy, hydiv⟩
      have hdy : y ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hydiv)
      have hy2 : 2 ≤ y := by simp at hy; omega
      rcases hd.eq_one_or_self_of_dvd y hdy with h1 | hself
      · omega
      · subst hself; exact hnot hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  subst hmem
  exact ⟨[6, 7, 15, 4, 7, 15, 0, 10, 7], by simp⟩

set_option maxRecDepth 4096 in
private lemma irred_Q67 (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hfac : ((X + 1) ^ 67 - X ^ 67 - 1 : Polynomial ℤ) =
      (67 : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ 2 * Q) :
    Irreducible Q := by
  have : Fact (Nat.Prime 67) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  refine irred_of_certK 67 2 10 67 2 1 7 1
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => by norm_num)
    [11, 1771, 43263, 297160, 742900, 766935, 345345, 67860, 5481, 155, 1] [40, 66, 42, 7, 37, 22, 42, 53, 52, 46, 1] [(2, [47, 0, 12, 33, 20, 18, 2, 28, 51, 54]), (5, [48, 11, 59, 55, 65, 14, 56, 5, 54, 41])] ?_ (by decide +kernel) Q hQmon hfac
  intro d hd hdvd
  have hle : d ≤ 10 := Nat.le_of_dvd (by decide) hdvd
  have hmem : d ∈ ([2, 5] : List ℕ) := by
    have hchk : ((List.range (10 + 1)).all fun x =>
        !(decide (2 ≤ x) && (10 % x == 0) && (([2, 5] : List ℕ).all fun y => x % y != 0))) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    by_contra hnot
    have h2 : 2 ≤ d := hd.two_le
    have hmod : 10 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := hchk d (by omega)
    rcases this with (hA | hB) | hC
    · exact hA h2
    · exact hB hmod
    · simp only [List.all_eq_false] at hC
      rcases hC with ⟨y, hy, hydiv⟩
      have hdy : y ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hydiv)
      have hy2 : 2 ≤ y := by simp at hy; omega
      rcases hd.eq_one_or_self_of_dvd y hdy with h1 | hself
      · omega
      · subst hself; exact hnot hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact ⟨[47, 0, 12, 33, 20, 18, 2, 28, 51, 54], by simp⟩
  · exact ⟨[48, 11, 59, 55, 65, 14, 56, 5, 54, 41], by simp⟩

set_option maxRecDepth 4096 in
private lemma irred_Q71 (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hfac : ((X + 1) ^ 71 - X ^ 71 - 1 : Polynomial ℤ) =
      (71 : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ 1 * Q) :
    Irreducible Q := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  refine irred_of_certK 71 1 11 3 13 9 0 0
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by omega)
    [1, 506, 25300, 312455, 1337220, 2340135, 1820910, 650325, 105183, 7192, 176, 1] [1, 2, 0, 1, 1, 1, 0, 2, 2, 0, 1, 1] [(11, [2, 1, 1, 1, 1, 1, 1, 1, 2])] ?_ (by decide +kernel) Q hQmon hfac
  intro d hd hdvd
  have hle : d ≤ 11 := Nat.le_of_dvd (by decide) hdvd
  have hmem : d ∈ ([11] : List ℕ) := by
    have hchk : ((List.range (11 + 1)).all fun x =>
        !(decide (2 ≤ x) && (11 % x == 0) && (([11] : List ℕ).all fun y => x % y != 0))) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    by_contra hnot
    have h2 : 2 ≤ d := hd.two_le
    have hmod : 11 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := hchk d (by omega)
    rcases this with (hA | hB) | hC
    · exact hA h2
    · exact hB hmod
    · simp only [List.all_eq_false] at hC
      rcases hC with ⟨y, hy, hydiv⟩
      have hdy : y ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hydiv)
      have hy2 : 2 ≤ y := by simp at hy; omega
      rcases hd.eq_one_or_self_of_dvd y hdy with h1 | hself
      · omega
      · subst hself; exact hnot hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  subst hmem
  exact ⟨[2, 1, 1, 1, 1, 1, 1, 1, 2], by simp⟩

set_option maxRecDepth 4096 in
private lemma irred_Q73 (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hfac : ((X + 1) ^ 73 - X ^ 73 - 1 : Polynomial ℤ) =
      (73 : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ 2 * Q) :
    Irreducible Q := by
  have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine irred_of_certK 73 2 11 23 5 4 0 0
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by omega)
    [12, 2530, 82225, 766935, 2674440, 3991995, 2731365, 876525, 129456, 8184, 187, 1] [8, 3, 17, 8, 16, 6, 19, 6, 6, 13, 20, 1] [(11, [16, 8, 16, 20, 10, 4, 6, 5, 1, 21, 1])] ?_ (by decide +kernel) Q hQmon hfac
  intro d hd hdvd
  have hle : d ≤ 11 := Nat.le_of_dvd (by decide) hdvd
  have hmem : d ∈ ([11] : List ℕ) := by
    have hchk : ((List.range (11 + 1)).all fun x =>
        !(decide (2 ≤ x) && (11 % x == 0) && (([11] : List ℕ).all fun y => x % y != 0))) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    by_contra hnot
    have h2 : 2 ≤ d := hd.two_le
    have hmod : 11 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := hchk d (by omega)
    rcases this with (hA | hB) | hC
    · exact hA h2
    · exact hB hmod
    · simp only [List.all_eq_false] at hC
      rcases hC with ⟨y, hy, hydiv⟩
      have hdy : y ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hydiv)
      have hy2 : 2 ≤ y := by simp at hy; omega
      rcases hd.eq_one_or_self_of_dvd y hdy with h1 | hself
      · omega
      · subst hself; exact hnot hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  subst hmem
  exact ⟨[16, 8, 16, 20, 10, 4, 6, 5, 1, 21, 1], by simp⟩

set_option maxRecDepth 4096 in
private lemma irred_Q79 (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hfac : ((X + 1) ^ 79 - X ^ 79 - 1 : Polynomial ℤ) =
      (79 : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ 2 * Q) :
    Irreducible Q := by
  have : Fact (Nat.Prime 61) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  refine irred_of_certK 79 2 12 61 2 1 7 1
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => by norm_num)
    [13, 3510, 148005, 1820910, 8554275, 17678835, 17368680, 8414640, 2017356, 231880, 11781, 222, 1] [18, 57, 58, 30, 30, 28, 60, 58, 47, 29, 49, 22, 1] [(2, [45, 53, 6, 47, 14, 57, 19, 47, 44, 36, 39, 52]), (3, [46, 45, 56, 42, 3, 37, 13, 3, 25, 17, 53, 8])] ?_ (by decide +kernel) Q hQmon hfac
  intro d hd hdvd
  have hle : d ≤ 12 := Nat.le_of_dvd (by decide) hdvd
  have hmem : d ∈ ([2, 3] : List ℕ) := by
    have hchk : ((List.range (12 + 1)).all fun x =>
        !(decide (2 ≤ x) && (12 % x == 0) && (([2, 3] : List ℕ).all fun y => x % y != 0))) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    by_contra hnot
    have h2 : 2 ≤ d := hd.two_le
    have hmod : 12 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := hchk d (by omega)
    rcases this with (hA | hB) | hC
    · exact hA h2
    · exact hB hmod
    · simp only [List.all_eq_false] at hC
      rcases hC with ⟨y, hy, hydiv⟩
      have hdy : y ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hydiv)
      have hy2 : 2 ≤ y := by simp at hy; omega
      rcases hd.eq_one_or_self_of_dvd y hdy with h1 | hself
      · omega
      · subst hself; exact hnot hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact ⟨[45, 53, 6, 47, 14, 57, 19, 47, 44, 36, 39, 52], by simp⟩
  · exact ⟨[46, 45, 56, 42, 3, 37, 13, 3, 25, 17, 53, 8], by simp⟩

set_option maxRecDepth 4096 in
private lemma irred_Q83 (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hfac : ((X + 1) ^ 83 - X ^ 83 - 1 : Polynomial ℤ) =
      (83 : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ 1 * Q) :
    Irreducible Q := by
  have : Fact (Nat.Prime 29) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  refine irred_of_certK 83 1 13 29 7 6 0 0
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by omega)
    [1, 819, 67860, 1430715, 10855425, 35357670, 54587280, 42181080, 16689036, 3362260, 332112, 14763, 247, 1] [19, 3, 6, 7, 15, 1, 14, 0, 27, 12, 16, 20, 14, 1] [(13, [9, 28, 10, 16, 4, 26, 19, 18, 0, 15, 21, 15, 2])] ?_ (by decide +kernel) Q hQmon hfac
  intro d hd hdvd
  have hle : d ≤ 13 := Nat.le_of_dvd (by decide) hdvd
  have hmem : d ∈ ([13] : List ℕ) := by
    have hchk : ((List.range (13 + 1)).all fun x =>
        !(decide (2 ≤ x) && (13 % x == 0) && (([13] : List ℕ).all fun y => x % y != 0))) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    by_contra hnot
    have h2 : 2 ≤ d := hd.two_le
    have hmod : 13 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := hchk d (by omega)
    rcases this with (hA | hB) | hC
    · exact hA h2
    · exact hB hmod
    · simp only [List.all_eq_false] at hC
      rcases hC with ⟨y, hy, hydiv⟩
      have hdy : y ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hydiv)
      have hy2 : 2 ≤ y := by simp at hy; omega
      rcases hd.eq_one_or_self_of_dvd y hdy with h1 | hself
      · omega
      · subst hself; exact hnot hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  subst hmem
  exact ⟨[9, 28, 10, 16, 4, 26, 19, 18, 0, 15, 21, 15, 2], by simp⟩

set_option maxRecDepth 4096 in
private lemma irred_Q89 (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hfac : ((X + 1) ^ 89 - X ^ 89 - 1 : Polynomial ℤ) =
      (89 : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ 1 * Q) :
    Irreducible Q := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine irred_of_certK 89 1 14 7 5 4 5 1
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => by norm_num)
    [1, 1015, 105183, 2804880, 27293640, 115997970, 238819350, 253086480, 142498692, 42975796, 6835972, 548340, 20254, 287, 1] [6, 3, 2, 1, 6, 2, 6, 1, 2, 2, 6, 5, 4, 0, 1] [(2, [3, 1, 4, 6, 6, 6, 4, 6, 4, 3, 4, 1, 0, 3]), (7, [1, 4, 2, 6, 5, 3, 1, 0, 3, 6, 0, 6, 6, 1])] ?_ (by decide +kernel) Q hQmon hfac
  intro d hd hdvd
  have hle : d ≤ 14 := Nat.le_of_dvd (by decide) hdvd
  have hmem : d ∈ ([2, 7] : List ℕ) := by
    have hchk : ((List.range (14 + 1)).all fun x =>
        !(decide (2 ≤ x) && (14 % x == 0) && (([2, 7] : List ℕ).all fun y => x % y != 0))) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    by_contra hnot
    have h2 : 2 ≤ d := hd.two_le
    have hmod : 14 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := hchk d (by omega)
    rcases this with (hA | hB) | hC
    · exact hA h2
    · exact hB hmod
    · simp only [List.all_eq_false] at hC
      rcases hC with ⟨y, hy, hydiv⟩
      have hdy : y ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hydiv)
      have hy2 : 2 ≤ y := by simp at hy; omega
      rcases hd.eq_one_or_self_of_dvd y hdy with h1 | hself
      · omega
      · subst hself; exact hnot hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact ⟨[3, 1, 4, 6, 6, 6, 4, 6, 4, 3, 4, 1, 0, 3], by simp⟩
  · exact ⟨[1, 4, 2, 6, 5, 3, 1, 0, 3, 6, 0, 6, 6, 1], by simp⟩

set_option maxRecDepth 4096 in
private lemma irred_Q97 (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hfac : ((X + 1) ^ 97 - X ^ 97 - 1 : Polynomial ℤ) =
      (97 : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ 2 * Q) :
    Irreducible Q := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 31) := ⟨by norm_num⟩
  refine irred_of_certK 97 2 15 11 31 7 0 0
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by omega)
    [16, 8184, 672452, 16689036, 165056400, 757398510, 1767263190, 2218309470, 1547128656, 607588840, 133767543, 16112057, 1008436, 29799, 345, 1] [8, 8, 6, 4, 8, 9, 5, 10, 1, 3, 9, 9, 2, 5, 7, 1] [(3, [1, 4, 5, 1, 9, 0, 1, 9, 4, 4, 9, 7, 2, 9, 10]), (5, [8, 6, 4, 3, 5, 5, 8, 2, 2, 0, 5, 0, 8, 2, 4])] ?_ (by decide +kernel) Q hQmon hfac
  intro d hd hdvd
  have hle : d ≤ 15 := Nat.le_of_dvd (by decide) hdvd
  have hmem : d ∈ ([3, 5] : List ℕ) := by
    have hchk : ((List.range (15 + 1)).all fun x =>
        !(decide (2 ≤ x) && (15 % x == 0) && (([3, 5] : List ℕ).all fun y => x % y != 0))) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    by_contra hnot
    have h2 : 2 ≤ d := hd.two_le
    have hmod : 15 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := hchk d (by omega)
    rcases this with (hA | hB) | hC
    · exact hA h2
    · exact hB hmod
    · simp only [List.all_eq_false] at hC
      rcases hC with ⟨y, hy, hydiv⟩
      have hdy : y ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hydiv)
      have hy2 : 2 ≤ y := by simp at hy; omega
      rcases hd.eq_one_or_self_of_dvd y hdy with h1 | hself
      · omega
      · subst hself; exact hnot hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact ⟨[1, 4, 5, 1, 9, 0, 1, 9, 4, 4, 9, 7, 2, 9, 10], by simp⟩
  · exact ⟨[8, 6, 4, 3, 5, 5, 8, 2, 2, 0, 5, 0, 8, 2, 4], by simp⟩

set_option maxRecDepth 4096 in
private lemma irred_Q101 (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hfac : ((X + 1) ^ 101 - X ^ 101 - 1 : Polynomial ℤ) =
      (101 : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ 1 * Q) :
    Irreducible Q := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  refine irred_of_certK 101 1 16 3 19 18 5 3
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => by norm_num)
    [1, 1496, 231880, 9414328, 142498692, 966955410, 3282060210, 5967382200, 6063379218, 3524015272, 1179898328, 225568798, 23950355, 1338117, 35673, 376, 1] [0, 0, 2, 0, 1, 1, 2, 0, 1, 1, 1, 2, 2, 2, 1, 2, 1] [(2, [0, 1, 1, 0, 0, 0, 1, 1, 2, 1, 0, 1, 2, 2, 2, 2])] ?_ (by decide +kernel) Q hQmon hfac
  intro d hd hdvd
  have hle : d ≤ 16 := Nat.le_of_dvd (by decide) hdvd
  have hmem : d ∈ ([2] : List ℕ) := by
    have hchk : ((List.range (16 + 1)).all fun x =>
        !(decide (2 ≤ x) && (16 % x == 0) && (([2] : List ℕ).all fun y => x % y != 0))) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    by_contra hnot
    have h2 : 2 ≤ d := hd.two_le
    have hmod : 16 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := hchk d (by omega)
    rcases this with (hA | hB) | hC
    · exact hA h2
    · exact hB hmod
    · simp only [List.all_eq_false] at hC
      rcases hC with ⟨y, hy, hydiv⟩
      have hdy : y ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hydiv)
      have hy2 : 2 ≤ y := by simp at hy; omega
      rcases hd.eq_one_or_self_of_dvd y hdy with h1 | hself
      · omega
      · subst hself; exact hnot hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  subst hmem
  exact ⟨[0, 1, 1, 0, 0, 0, 1, 1, 2, 1, 0, 1, 2, 2, 2, 2], by simp⟩

set_option maxRecDepth 4096 in
private lemma irred_Q103 (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hfac : ((X + 1) ^ 103 - X ^ 103 - 1 : Polynomial ℤ) =
      (103 : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ 2 * Q) :
    Irreducible Q := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  refine irred_of_certK 103 2 16 3 11 7 7 1
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => by norm_num)
    [17, 10472, 1043460, 31666376, 386782164, 2218309470, 6564120420, 10637507400, 9794689506, 5225264024, 1622360201, 290017026, 28992535, 1533939, 38916, 392, 1] [0, 2, 2, 0, 2, 0, 1, 2, 2, 0, 2, 2, 0, 1, 1, 1, 1] [(2, [2, 2, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 1, 0, 2, 1])] ?_ (by decide +kernel) Q hQmon hfac
  intro d hd hdvd
  have hle : d ≤ 16 := Nat.le_of_dvd (by decide) hdvd
  have hmem : d ∈ ([2] : List ℕ) := by
    have hchk : ((List.range (16 + 1)).all fun x =>
        !(decide (2 ≤ x) && (16 % x == 0) && (([2] : List ℕ).all fun y => x % y != 0))) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    by_contra hnot
    have h2 : 2 ≤ d := hd.two_le
    have hmod : 16 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := hchk d (by omega)
    rcases this with (hA | hB) | hC
    · exact hA h2
    · exact hB hmod
    · simp only [List.all_eq_false] at hC
      rcases hC with ⟨y, hy, hydiv⟩
      have hdy : y ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hydiv)
      have hy2 : 2 ≤ y := by simp at hy; omega
      rcases hd.eq_one_or_self_of_dvd y hdy with h1 | hself
      · omega
      · subst hself; exact hnot hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  subst hmem
  exact ⟨[2, 2, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 1, 0, 2, 1], by simp⟩

set_option maxRecDepth 4096 in
private lemma irred_Q107 (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hfac : ((X + 1) ^ 107 - X ^ 107 - 1 : Polynomial ℤ) =
      (107 : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ 1 * Q) :
    Irreducible Q := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  refine irred_of_certK 107 1 17 17 2 1 0 0
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by omega)
    [1, 1785, 332112, 16301164, 300830572, 2514084066, 10637507400, 24466267020, 32018897274, 24512635642, 11124755664, 2993124435, 470733341, 41927666, 1997688, 46060, 425, 1] [11, 3, 16, 2, 14, 2, 4, 2, 12, 16, 6, 13, 5, 10, 16, 10, 0, 1] [(17, [7, 12, 12, 16, 10, 8, 12, 5, 4, 13, 4, 4, 12, 10, 15, 5, 15])] ?_ (by decide +kernel) Q hQmon hfac
  intro d hd hdvd
  have hle : d ≤ 17 := Nat.le_of_dvd (by decide) hdvd
  have hmem : d ∈ ([17] : List ℕ) := by
    have hchk : ((List.range (17 + 1)).all fun x =>
        !(decide (2 ≤ x) && (17 % x == 0) && (([17] : List ℕ).all fun y => x % y != 0))) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    by_contra hnot
    have h2 : 2 ≤ d := hd.two_le
    have hmod : 17 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := hchk d (by omega)
    rcases this with (hA | hB) | hC
    · exact hA h2
    · exact hB hmod
    · simp only [List.all_eq_false] at hC
      rcases hC with ⟨y, hy, hydiv⟩
      have hdy : y ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hydiv)
      have hy2 : 2 ≤ y := by simp at hy; omega
      rcases hd.eq_one_or_self_of_dvd y hdy with h1 | hself
      · omega
      · subst hself; exact hnot hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  subst hmem
  exact ⟨[7, 12, 12, 16, 10, 8, 12, 5, 4, 13, 4, 4, 12, 10, 15, 5, 15], by simp⟩

set_option maxRecDepth 4096 in
private lemma irred_Q109 (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hfac : ((X + 1) ^ 109 - X ^ 109 - 1 : Polynomial ℤ) =
      (109 : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ 2 * Q) :
    Irreducible Q := by
  have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  refine irred_of_certK 109 2 17 23 2 1 0 0
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by omega)
    [18, 13209, 1577532, 57795036, 859515920, 6063379218, 22338765540, 45741281820, 54185826156, 38036848410, 15991836267, 4019338527, 594610536, 50108674, 2270100, 49980, 442, 1] [8, 16, 10, 9, 10, 10, 5, 16, 0, 5, 0, 22, 5, 22, 0, 1, 18, 1] [(17, [7, 4, 20, 5, 12, 7, 15, 21, 20, 12, 13, 9, 10, 15, 20, 8, 16])] ?_ (by decide +kernel) Q hQmon hfac
  intro d hd hdvd
  have hle : d ≤ 17 := Nat.le_of_dvd (by decide) hdvd
  have hmem : d ∈ ([17] : List ℕ) := by
    have hchk : ((List.range (17 + 1)).all fun x =>
        !(decide (2 ≤ x) && (17 % x == 0) && (([17] : List ℕ).all fun y => x % y != 0))) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    by_contra hnot
    have h2 : 2 ≤ d := hd.two_le
    have hmod : 17 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := hchk d (by omega)
    rcases this with (hA | hB) | hC
    · exact hA h2
    · exact hB hmod
    · simp only [List.all_eq_false] at hC
      rcases hC with ⟨y, hy, hydiv⟩
      have hdy : y ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hydiv)
      have hy2 : 2 ≤ y := by simp at hy; omega
      rcases hd.eq_one_or_self_of_dvd y hdy with h1 | hself
      · omega
      · subst hself; exact hnot hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  subst hmem
  exact ⟨[7, 4, 20, 5, 12, 7, 15, 21, 20, 12, 13, 9, 10, 15, 20, 8, 16], by simp⟩

set_option maxRecDepth 4096 in
private lemma irred_Q113 (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hfac : ((X + 1) ^ 113 - X ^ 113 - 1 : Polynomial ℤ) =
      (113 : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ 1 * Q) :
    Irreducible Q := by
  have : Fact (Nat.Prime 97) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  refine irred_of_certK 113 1 18 97 3 1 5 1
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => by norm_num)
    [1, 2109, 466089, 27343888, 607588840, 6167026726, 32018897274, 91482563640, 150946230006, 148365952570, 88425447594, 32154708216, 7097210372, 933843470, 70751450, 2908360, 58565, 477, 1] [60, 62, 16, 82, 4, 26, 52, 43, 19, 9, 69, 86, 81, 67, 32, 95, 87, 8, 1] [(2, [59, 89, 36, 60, 52, 66, 19, 20, 45, 70, 89, 88, 24, 65, 70, 96, 70, 75]), (3, [21, 52, 58, 83, 9, 33, 7, 9, 75, 1, 3, 73, 12, 88, 49, 5, 41, 93])] ?_ (by decide +kernel) Q hQmon hfac
  intro d hd hdvd
  have hle : d ≤ 18 := Nat.le_of_dvd (by decide) hdvd
  have hmem : d ∈ ([2, 3] : List ℕ) := by
    have hchk : ((List.range (18 + 1)).all fun x =>
        !(decide (2 ≤ x) && (18 % x == 0) && (([2, 3] : List ℕ).all fun y => x % y != 0))) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    by_contra hnot
    have h2 : 2 ≤ d := hd.two_le
    have hmod : 18 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := hchk d (by omega)
    rcases this with (hA | hB) | hC
    · exact hA h2
    · exact hB hmod
    · simp only [List.all_eq_false] at hC
      rcases hC with ⟨y, hy, hydiv⟩
      have hdy : y ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hydiv)
      have hy2 : 2 ≤ y := by simp at hy; omega
      rcases hd.eq_one_or_self_of_dvd y hdy with h1 | hself
      · omega
      · subst hself; exact hnot hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact ⟨[59, 89, 36, 60, 52, 66, 19, 20, 45, 70, 89, 88, 24, 65, 70, 96, 70, 75], by simp⟩
  · exact ⟨[21, 52, 58, 83, 9, 33, 7, 9, 75, 1, 3, 73, 12, 88, 49, 5, 41, 93], by simp⟩

set_option maxRecDepth 4096 in
private lemma irred_Q127 (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hfac : ((X + 1) ^ 127 - X ^ 127 - 1 : Polynomial ℤ) =
      (127 : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ 2 * Q) :
    Irreducible Q := by
  have : Fact (Nat.Prime 47) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  refine irred_of_certK 127 2 20 47 19 3 3 1
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => by norm_num)
    [21, 24682, 4790071, 290017026, 7269016485, 88425447594, 577092394824, 2160865067312, 4861946401452, 6785967883800, 5999744185435, 3400924511530, 1240877862315, 290236598190, 42952562100, 3925729080, 212977479, 6436782, 97527, 610, 1] [15, 20, 45, 41, 22, 32, 22, 36, 41, 13, 34, 43, 25, 8, 37, 39, 30, 6, 46, 1, 1] [(2, [29, 29, 11, 30, 37, 12, 20, 46, 13, 33, 34, 32, 12, 10, 37, 26, 31, 20, 32, 21]), (5, [22, 9, 24, 3, 32, 0, 28, 39, 34, 3, 34, 40, 42, 17, 4, 7, 36, 17, 7, 8])] ?_ (by decide +kernel) Q hQmon hfac
  intro d hd hdvd
  have hle : d ≤ 20 := Nat.le_of_dvd (by decide) hdvd
  have hmem : d ∈ ([2, 5] : List ℕ) := by
    have hchk : ((List.range (20 + 1)).all fun x =>
        !(decide (2 ≤ x) && (20 % x == 0) && (([2, 5] : List ℕ).all fun y => x % y != 0))) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    by_contra hnot
    have h2 : 2 ≤ d := hd.two_le
    have hmod : 20 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := hchk d (by omega)
    rcases this with (hA | hB) | hC
    · exact hA h2
    · exact hB hmod
    · simp only [List.all_eq_false] at hC
      rcases hC with ⟨y, hy, hydiv⟩
      have hdy : y ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hydiv)
      have hy2 : 2 ≤ y := by simp at hy; omega
      rcases hd.eq_one_or_self_of_dvd y hdy with h1 | hself
      · omega
      · subst hself; exact hnot hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact ⟨[29, 29, 11, 30, 37, 12, 20, 46, 13, 33, 34, 32, 12, 10, 37, 26, 31, 20, 32, 21], by simp⟩
  · exact ⟨[22, 9, 24, 3, 32, 0, 28, 39, 34, 3, 34, 40, 42, 17, 4, 7, 36, 17, 7, 8], by simp⟩

set_option maxRecDepth 4096 in
private lemma irred_Q131 (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hfac : ((X + 1) ^ 131 - X ^ 131 - 1 : Polynomial ℤ) =
      (131 : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ 1 * Q) :
    Irreducible Q := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 29) := ⟨by norm_num⟩
  refine irred_of_certK 131 1 21 5 29 13 0 0
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by omega)
    [1, 3311, 1163580, 110171633, 4019338527, 68328754959, 608118867664, 3060338457400, 9183676536076, 17055399281284, 20109814502960, 15304160301885, 7583142491925, 2449938343545, 512976313080, 68599599180, 5711668755, 284291205, 7932196, 111569, 651, 1] [1, 1, 1, 3, 1, 1, 1, 3, 2, 3, 1, 4, 1, 1, 1, 4, 2, 2, 1, 2, 4, 1] [(3, [2, 0, 3, 2, 3, 2, 1, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 4]), (7, [2, 0, 0, 3, 0, 2, 1, 0, 1, 2, 3, 2, 3, 2, 3, 2, 3, 3, 3, 1, 2])] ?_ (by decide +kernel) Q hQmon hfac
  intro d hd hdvd
  have hle : d ≤ 21 := Nat.le_of_dvd (by decide) hdvd
  have hmem : d ∈ ([3, 7] : List ℕ) := by
    have hchk : ((List.range (21 + 1)).all fun x =>
        !(decide (2 ≤ x) && (21 % x == 0) && (([3, 7] : List ℕ).all fun y => x % y != 0))) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    by_contra hnot
    have h2 : 2 ≤ d := hd.two_le
    have hmod : 21 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := hchk d (by omega)
    rcases this with (hA | hB) | hC
    · exact hA h2
    · exact hB hmod
    · simp only [List.all_eq_false] at hC
      rcases hC with ⟨y, hy, hydiv⟩
      have hdy : y ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hydiv)
      have hy2 : 2 ≤ y := by simp at hy; omega
      rcases hd.eq_one_or_self_of_dvd y hdy with h1 | hself
      · omega
      · subst hself; exact hnot hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact ⟨[2, 0, 3, 2, 3, 2, 1, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 4], by simp⟩
  · exact ⟨[2, 0, 0, 3, 0, 2, 1, 0, 1, 2, 3, 2, 3, 2, 3, 2, 3, 3, 3, 1, 2], by simp⟩

set_option maxRecDepth 4096 in
private lemma irred_Q137 (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hfac : ((X + 1) ^ 137 - X ^ 137 - 1 : Polynomial ℤ) =
      (137 : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ 1 * Q) :
    Irreducible Q := by
  have : Fact (Nat.Prime 277) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  refine irred_of_certK 137 1 22 277 2 1 5 1
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => by norm_num)
    [1, 3795, 1533939, 167710664, 7097210372, 140676848445, 1468468856575, 8726900633360, 31170212479588, 69533550916004, 99543581789652, 93155758359300, 57631882938630, 23682737320935, 6453694644705, 1156393243320, 134004536175, 9774448521, 430321633, 10710624, 135408, 715, 1] [52, 0, 125, 6, 72, 95, 73, 83, 245, 118, 238, 22, 236, 12, 139, 147, 213, 227, 21, 50, 205, 116, 1] [(2, [158, 239, 21, 10, 249, 95, 211, 8, 269, 160, 25, 113, 90, 61, 129, 134, 160, 264, 60, 257, 113, 258]), (11, [147, 145, 38, 55, 237, 227, 166, 131, 7, 179, 48, 37, 102, 37, 69, 150, 168, 174, 4, 78, 274, 128])] ?_ (by decide +kernel) Q hQmon hfac
  intro d hd hdvd
  have hle : d ≤ 22 := Nat.le_of_dvd (by decide) hdvd
  have hmem : d ∈ ([2, 11] : List ℕ) := by
    have hchk : ((List.range (22 + 1)).all fun x =>
        !(decide (2 ≤ x) && (22 % x == 0) && (([2, 11] : List ℕ).all fun y => x % y != 0))) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    by_contra hnot
    have h2 : 2 ≤ d := hd.two_le
    have hmod : 22 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := hchk d (by omega)
    rcases this with (hA | hB) | hC
    · exact hA h2
    · exact hB hmod
    · simp only [List.all_eq_false] at hC
      rcases hC with ⟨y, hy, hydiv⟩
      have hdy : y ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hydiv)
      have hy2 : 2 ≤ y := by simp at hy; omega
      rcases hd.eq_one_or_self_of_dvd y hdy with h1 | hself
      · omega
      · subst hself; exact hnot hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact ⟨[158, 239, 21, 10, 249, 95, 211, 8, 269, 160, 25, 113, 90, 61, 129, 134, 160, 264, 60, 257, 113, 258], by simp⟩
  · exact ⟨[147, 145, 38, 55, 237, 227, 166, 131, 7, 179, 48, 37, 102, 37, 69, 150, 168, 174, 4, 78, 274, 128], by simp⟩

set_option maxRecDepth 4096 in
private lemma irred_Q139 (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hfac : ((X + 1) ^ 139 - X ^ 139 - 1 : Polynomial ℤ) =
      (139 : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ 2 * Q) :
    Irreducible Q := by
  have : Fact (Nat.Prime 29) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  refine irred_of_certK 139 2 22 29 3 1 7 1
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => by norm_num)
    [23, 35673, 9203634, 747074776, 25347179900, 422030545335, 3818019027095, 20109814502960, 64738133611452, 131873975875180, 174201268131891, 151710806470860, 87964452906330, 34080036632565, 8800492697325, 1500850805160, 166165624857, 11618684091, 491796152, 11799840, 144144, 737, 1] [21, 15, 21, 7, 18, 3, 10, 8, 14, 4, 2, 11, 2, 9, 18, 15, 0, 5, 2, 28, 14, 17, 1] [(2, [8, 6, 11, 28, 2, 14, 21, 15, 9, 6, 9, 3, 15, 26, 2, 16, 11, 4, 26, 26, 4, 24]), (11, [1, 27, 25, 7, 10, 2, 19, 13, 7, 28, 5, 0, 8, 20, 9, 22, 18, 2, 5, 5, 1, 19])] ?_ (by decide +kernel) Q hQmon hfac
  intro d hd hdvd
  have hle : d ≤ 22 := Nat.le_of_dvd (by decide) hdvd
  have hmem : d ∈ ([2, 11] : List ℕ) := by
    have hchk : ((List.range (22 + 1)).all fun x =>
        !(decide (2 ≤ x) && (22 % x == 0) && (([2, 11] : List ℕ).all fun y => x % y != 0))) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    by_contra hnot
    have h2 : 2 ≤ d := hd.two_le
    have hmod : 22 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := hchk d (by omega)
    rcases this with (hA | hB) | hC
    · exact hA h2
    · exact hB hmod
    · simp only [List.all_eq_false] at hC
      rcases hC with ⟨y, hy, hydiv⟩
      have hdy : y ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hydiv)
      have hy2 : 2 ≤ y := by simp at hy; omega
      rcases hd.eq_one_or_self_of_dvd y hdy with h1 | hself
      · omega
      · subst hself; exact hnot hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact ⟨[8, 6, 11, 28, 2, 14, 21, 15, 9, 6, 9, 3, 15, 26, 2, 16, 11, 4, 26, 26, 4, 24], by simp⟩
  · exact ⟨[1, 27, 25, 7, 10, 2, 19, 13, 7, 28, 5, 0, 8, 20, 9, 22, 18, 2, 5, 5, 1, 19], by simp⟩

set_option maxRecDepth 4096 in
private lemma irred_Q149 (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hfac : ((X + 1) ^ 149 - X ^ 149 - 1 : Polynomial ℤ) =
      (149 : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ 1 * Q) :
    Irreducible Q := by
  have : Fact (Nat.Prime 137) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  refine irred_of_certK 149 1 24 137 2 1 5 1
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => by norm_num)
    [1, 4900, 2572780, 367907540, 20521779670, 540895478445, 7583142491925, 61216641207540, 300893099500539, 937581428480312, 1907493251046152, 2588376537181610, 2377508796121641, 1491958961128965, 642312451217745, 189562567948320, 38120349231900, 5160908819088, 461304790576, 26432034928, 929050408, 18730855, 194327, 852, 1] [97, 45, 100, 89, 19, 24, 36, 6, 13, 123, 107, 4, 15, 68, 18, 124, 110, 18, 47, 131, 96, 9, 17, 107, 1] [(2, [46, 1, 40, 95, 97, 8, 15, 40, 97, 41, 108, 79, 86, 82, 84, 121, 67, 27, 134, 34, 88, 91, 68, 99]), (3, [132, 0, 124, 78, 85, 112, 112, 125, 40, 24, 79, 77, 11, 95, 23, 13, 53, 70, 48, 39, 34, 58, 11, 41])] ?_ (by decide +kernel) Q hQmon hfac
  intro d hd hdvd
  have hle : d ≤ 24 := Nat.le_of_dvd (by decide) hdvd
  have hmem : d ∈ ([2, 3] : List ℕ) := by
    have hchk : ((List.range (24 + 1)).all fun x =>
        !(decide (2 ≤ x) && (24 % x == 0) && (([2, 3] : List ℕ).all fun y => x % y != 0))) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    by_contra hnot
    have h2 : 2 ≤ d := hd.two_le
    have hmod : 24 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := hchk d (by omega)
    rcases this with (hA | hB) | hC
    · exact hA h2
    · exact hB hmod
    · simp only [List.all_eq_false] at hC
      rcases hC with ⟨y, hy, hydiv⟩
      have hdy : y ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hydiv)
      have hy2 : 2 ≤ y := by simp at hy; omega
      rcases hd.eq_one_or_self_of_dvd y hdy with h1 | hself
      · omega
      · subst hself; exact hnot hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact ⟨[46, 1, 40, 95, 97, 8, 15, 40, 97, 41, 108, 79, 86, 82, 84, 121, 67, 27, 134, 34, 88, 91, 68, 99], by simp⟩
  · exact ⟨[132, 0, 124, 78, 85, 112, 112, 125, 40, 24, 79, 77, 11, 95, 23, 13, 53, 70, 48, 39, 34, 58, 11, 41], by simp⟩

set_option maxRecDepth 4096 in
private lemma irred_Q151 (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hfac : ((X + 1) ^ 151 - X ^ 151 - 1 : Polynomial ℤ) =
      (151 : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ 2 * Q) :
    Irreducible Q := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  refine irred_of_certK 151 2 24 17 2 1 7 1
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => by norm_num)
    [25, 49980, 16723070, 1772645420, 79155435870, 1749955959675, 21232798977390, 151710806470860, 671223068116587, 1907493251046152, 3576549845711535, 4511170536230806, 3879093298935309, 2292522306124995, 934272656316720, 262160998226400, 50318860986108, 6524167752432, 560155817128, 30912040848, 1048927880, 20459857, 205758, 876, 1] [12, 16, 14, 5, 3, 5, 9, 2, 0, 8, 13, 5, 16, 4, 3, 0, 4, 3, 16, 7, 13, 9, 6, 8, 1] [(2, [1, 15, 14, 15, 13, 16, 14, 11, 12, 13, 8, 0, 12, 3, 10, 1, 1, 10, 13, 8, 15, 14, 15, 16]), (3, [14, 1, 3, 4, 16, 13, 2, 6, 2, 2, 12, 4, 4, 2, 1, 5, 0, 1, 15, 7, 9, 16, 15, 14])] ?_ (by decide +kernel) Q hQmon hfac
  intro d hd hdvd
  have hle : d ≤ 24 := Nat.le_of_dvd (by decide) hdvd
  have hmem : d ∈ ([2, 3] : List ℕ) := by
    have hchk : ((List.range (24 + 1)).all fun x =>
        !(decide (2 ≤ x) && (24 % x == 0) && (([2, 3] : List ℕ).all fun y => x % y != 0))) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    by_contra hnot
    have h2 : 2 ≤ d := hd.two_le
    have hmod : 24 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := hchk d (by omega)
    rcases this with (hA | hB) | hC
    · exact hA h2
    · exact hB hmod
    · simp only [List.all_eq_false] at hC
      rcases hC with ⟨y, hy, hydiv⟩
      have hdy : y ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hydiv)
      have hy2 : 2 ≤ y := by simp at hy; omega
      rcases hd.eq_one_or_self_of_dvd y hdy with h1 | hself
      · omega
      · subst hself; exact hnot hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact ⟨[1, 15, 14, 15, 13, 16, 14, 11, 12, 13, 8, 0, 12, 3, 10, 1, 1, 10, 13, 8, 15, 14, 15, 16], by simp⟩
  · exact ⟨[14, 1, 3, 4, 16, 13, 2, 6, 2, 2, 12, 4, 4, 2, 1, 5, 0, 1, 15, 7, 9, 16, 15, 14], by simp⟩

set_option maxRecDepth 4096 in
private lemma irred_Q157 (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hfac : ((X + 1) ^ 157 - X ^ 157 - 1 : Polynomial ℤ) =
      (157 : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ 2 * Q) :
    Irreducible Q := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 31) := ⟨by norm_num⟩
  refine irred_of_certK 157 2 25 11 31 9 0 0
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by omega)
    [26, 58565, 22137570, 2658968130, 134993766600, 3406011843465, 47365474641870, 389755540347810, 1996747614397242, 6611198199648595, 14544636039226909, 21700285855317153, 22279920486192544, 15894821322466632, 7921007303554800, 2760180795612240, 670329621791544, 112541893729452, 12883583793944, 984825916760, 48746539296, 1493569561, 26464398, 243090, 950, 1] [2, 8, 1, 9, 1, 10, 2, 5, 8, 4, 2, 2, 2, 10, 3, 2, 1, 3, 9, 0, 0, 10, 6, 4, 7, 1] [(5, [1, 0, 6, 6, 4, 2, 7, 10, 6, 0, 1, 2, 7, 9, 4, 5, 8, 6, 3, 8, 6, 0, 8, 7, 10])] ?_ (by decide +kernel) Q hQmon hfac
  intro d hd hdvd
  have hle : d ≤ 25 := Nat.le_of_dvd (by decide) hdvd
  have hmem : d ∈ ([5] : List ℕ) := by
    have hchk : ((List.range (25 + 1)).all fun x =>
        !(decide (2 ≤ x) && (25 % x == 0) && (([5] : List ℕ).all fun y => x % y != 0))) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    by_contra hnot
    have h2 : 2 ≤ d := hd.two_le
    have hmod : 25 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := hchk d (by omega)
    rcases this with (hA | hB) | hC
    · exact hA h2
    · exact hB hmod
    · simp only [List.all_eq_false] at hC
      rcases hC with ⟨y, hy, hydiv⟩
      have hdy : y ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hydiv)
      have hy2 : 2 ≤ y := by simp at hy; omega
      rcases hd.eq_one_or_self_of_dvd y hdy with h1 | hself
      · omega
      · subst hself; exact hnot hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  subst hmem
  exact ⟨[1, 0, 6, 6, 4, 2, 7, 10, 6, 0, 1, 2, 7, 9, 4, 5, 8, 6, 3, 8, 6, 0, 8, 7, 10], by simp⟩

set_option maxRecDepth 4096 in
private lemma irred_Q163 (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hfac : ((X + 1) ^ 163 - X ^ 163 - 1 : Polynomial ℤ) =
      (163 : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ 2 * Q) :
    Irreducible Q := by
  have : Fact (Nat.Prime 107) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  refine irred_of_certK 163 2 26 107 2 1 3 3
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => by norm_num)
    [27, 68211, 28989675, 3925729080, 225398683020, 6453694644705, 102240109897695, 962554168470300, 5669444052290067, 21700285855317153, 55534064877048198, 97067945331311136, 117710417347002480, 100123789014170152, 60146848791659448, 25594403741131680, 7708790650602756, 1635477227588820, 242135589539124, 24648785802336, 1688005162032, 75357373305, 2095098175, 33870540, 285285, 1027, 1] [34, 52, 74, 55, 73, 27, 43, 5, 89, 98, 62, 98, 19, 7, 63, 60, 61, 2, 80, 64, 21, 20, 42, 50, 7, 43, 1] [(2, [18, 9, 20, 4, 49, 18, 52, 66, 9, 104, 80, 14, 42, 57, 52, 21, 57, 75, 59, 91, 73, 64, 21, 47, 73, 105]), (13, [28, 66, 68, 21, 27, 90, 43, 97, 78, 48, 105, 79, 79, 75, 102, 20, 38, 90, 42, 101, 81, 13, 8, 2, 43, 36])] ?_ (by decide +kernel) Q hQmon hfac
  intro d hd hdvd
  have hle : d ≤ 26 := Nat.le_of_dvd (by decide) hdvd
  have hmem : d ∈ ([2, 13] : List ℕ) := by
    have hchk : ((List.range (26 + 1)).all fun x =>
        !(decide (2 ≤ x) && (26 % x == 0) && (([2, 13] : List ℕ).all fun y => x % y != 0))) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    by_contra hnot
    have h2 : 2 ≤ d := hd.two_le
    have hmod : 26 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := hchk d (by omega)
    rcases this with (hA | hB) | hC
    · exact hA h2
    · exact hB hmod
    · simp only [List.all_eq_false] at hC
      rcases hC with ⟨y, hy, hydiv⟩
      have hdy : y ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hydiv)
      have hy2 : 2 ≤ y := by simp at hy; omega
      rcases hd.eq_one_or_self_of_dvd y hdy with h1 | hself
      · omega
      · subst hself; exact hnot hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact ⟨[18, 9, 20, 4, 49, 18, 52, 66, 9, 104, 80, 14, 42, 57, 52, 21, 57, 75, 59, 91, 73, 64, 21, 47, 73, 105], by simp⟩
  · exact ⟨[28, 66, 68, 21, 27, 90, 43, 97, 78, 48, 105, 79, 79, 75, 102, 20, 38, 90, 42, 101, 81, 13, 8, 2, 43, 36], by simp⟩

set_option maxRecDepth 4096 in
private lemma irred_Q167 (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hfac : ((X + 1) ^ 167 - X ^ 167 - 1 : Polynomial ℤ) =
      (167 : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ 1 * Q) :
    Irreducible Q := by
  have : Fact (Nat.Prime 61) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 29) := ⟨by norm_num⟩
  refine irred_of_certK 167 1 27 61 29 5 0 0
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by omega)
    [1, 6930, 5184036, 1064887395, 86114390460, 3324630574545, 69065854969650, 836952587950395, 6266227636741653, 30237034945547024, 97067945331311136, 212336130412243110, 322248088780073456, 343774782969835448, 260122269133159664, 140342647180538712, 54083412667272300, 14859478810664136, 2894299093672336, 395649260341908, 37377257159280, 2386316821325, 99726673130, 2605209035, 39708955, 316316, 1080, 1] [20, 24, 32, 36, 25, 6, 19, 37, 8, 27, 33, 36, 53, 60, 26, 51, 14, 58, 58, 58, 13, 49, 23, 46, 51, 49, 18, 1] [(3, [47, 53, 58, 0, 19, 48, 16, 27, 49, 35, 58, 30, 11, 46, 21, 29, 21, 1, 53, 19, 14, 1, 47, 44, 59, 19, 14])] ?_ (by decide +kernel) Q hQmon hfac
  intro d hd hdvd
  have hle : d ≤ 27 := Nat.le_of_dvd (by decide) hdvd
  have hmem : d ∈ ([3] : List ℕ) := by
    have hchk : ((List.range (27 + 1)).all fun x =>
        !(decide (2 ≤ x) && (27 % x == 0) && (([3] : List ℕ).all fun y => x % y != 0))) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    by_contra hnot
    have h2 : 2 ≤ d := hd.two_le
    have hmod : 27 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := hchk d (by omega)
    rcases this with (hA | hB) | hC
    · exact hA h2
    · exact hB hmod
    · simp only [List.all_eq_false] at hC
      rcases hC with ⟨y, hy, hydiv⟩
      have hdy : y ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hydiv)
      have hy2 : 2 ≤ y := by simp at hy; omega
      rcases hd.eq_one_or_self_of_dvd y hdy with h1 | hself
      · omega
      · subst hself; exact hnot hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  subst hmem
  exact ⟨[47, 53, 58, 0, 19, 48, 16, 27, 49, 35, 58, 30, 11, 46, 21, 29, 21, 1, 53, 19, 14, 1, 47, 44, 59, 19, 14], by simp⟩

set_option maxRecDepth 4096 in
private lemma irred_Q173 (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hfac : ((X + 1) ^ 173 - X ^ 173 - 1 : Polynomial ℤ) =
      (173 : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ 1 * Q) :
    Irreducible Q := by
  have : Fact (Nat.Prime 43) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  refine irred_of_certK 173 1 28 43 11 5 5 1
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => by norm_num)
    [1, 7714, 6436782, 1478314266, 134004536175, 5815796869995, 136248095712855, 1868545312633440, 15894821322466632, 87528259052899280, 322248088780073456, 812944042149730764, 1431806849011462742, 1785410969617532488, 1592127681763304840, 1021982353827512672, 473770694965305348, 158638151255351112, 38246095166384440, 6594154339031800, 804160694470980, 68248661089895, 3939203588635, 149681100920, 3573805950, 50023116, 367524, 1162, 1] [32, 26, 3, 12, 8, 7, 29, 39, 0, 0, 0, 0, 0, 0, 29, 40, 42, 9, 19, 10, 10, 37, 3, 29, 13, 36, 41, 42, 1] [(2, [21, 18, 13, 15, 27, 36, 39, 22, 14, 28, 6, 40, 21, 0, 22, 26, 8, 3, 29, 31, 38, 28, 14, 34, 30, 20, 0, 22]), (7, [36, 21, 15, 31, 34, 27, 13, 4, 9, 20, 7, 14, 31, 23, 30, 14, 38, 40, 39, 3, 13, 29, 13, 11, 16, 25, 20, 2])] ?_ (by decide +kernel) Q hQmon hfac
  intro d hd hdvd
  have hle : d ≤ 28 := Nat.le_of_dvd (by decide) hdvd
  have hmem : d ∈ ([2, 7] : List ℕ) := by
    have hchk : ((List.range (28 + 1)).all fun x =>
        !(decide (2 ≤ x) && (28 % x == 0) && (([2, 7] : List ℕ).all fun y => x % y != 0))) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    by_contra hnot
    have h2 : 2 ≤ d := hd.two_le
    have hmod : 28 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := hchk d (by omega)
    rcases this with (hA | hB) | hC
    · exact hA h2
    · exact hB hmod
    · simp only [List.all_eq_false] at hC
      rcases hC with ⟨y, hy, hydiv⟩
      have hdy : y ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hydiv)
      have hy2 : 2 ≤ y := by simp at hy; omega
      rcases hd.eq_one_or_self_of_dvd y hdy with h1 | hself
      · omega
      · subst hself; exact hnot hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact ⟨[21, 18, 13, 15, 27, 36, 39, 22, 14, 28, 6, 40, 21, 0, 22, 26, 8, 3, 29, 31, 38, 28, 14, 34, 30, 20, 0, 22], by simp⟩
  · exact ⟨[36, 21, 15, 31, 34, 27, 13, 4, 9, 20, 7, 14, 31, 23, 30, 14, 38, 40, 39, 3, 13, 29, 13, 11, 16, 25, 20, 2], by simp⟩

set_option maxRecDepth 4096 in
private lemma irred_Q179 (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hfac : ((X + 1) ^ 179 - X ^ 179 - 1 : Polynomial ℤ) =
      (179 : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ 1 * Q) :
    Irreducible Q := by
  have : Fact (Nat.Prime 89) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  refine irred_of_certK 179 1 29 89 2 1 0 0
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by omega)
    [1, 8555, 7932196, 2028659127, 205263418941, 9969937491420, 262160998226400, 4048514844039120, 38918549218132584, 243157773320127512, 1020234839781447136, 2947837630317717410, 5979899192930226746, 8643012193830327726, 8998089349836484128, 6798951570660373712, 3745623015751345700, 1507062436925835564, 442324404967750480, 94296407048154740, 14489000582836780, 1585777713559325, 121552567877880, 6372960719940, 221121120870, 4843905066, 62479080, 424711, 1247, 1] [23, 40, 75, 40, 33, 67, 23, 25, 75, 29, 11, 3, 71, 78, 24, 67, 9, 18, 41, 39, 64, 42, 40, 73, 35, 59, 82, 87, 88, 1] [(29, [22, 8, 60, 81, 60, 17, 1, 86, 31, 7, 28, 85, 10, 17, 54, 10, 47, 22, 52, 9, 38, 34, 62, 75, 59, 83, 21, 88, 3])] ?_ (by decide +kernel) Q hQmon hfac
  intro d hd hdvd
  have hle : d ≤ 29 := Nat.le_of_dvd (by decide) hdvd
  have hmem : d ∈ ([29] : List ℕ) := by
    have hchk : ((List.range (29 + 1)).all fun x =>
        !(decide (2 ≤ x) && (29 % x == 0) && (([29] : List ℕ).all fun y => x % y != 0))) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    by_contra hnot
    have h2 : 2 ≤ d := hd.two_le
    have hmod : 29 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := hchk d (by omega)
    rcases this with (hA | hB) | hC
    · exact hA h2
    · exact hB hmod
    · simp only [List.all_eq_false] at hC
      rcases hC with ⟨y, hy, hydiv⟩
      have hdy : y ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hydiv)
      have hy2 : 2 ≤ y := by simp at hy; omega
      rcases hd.eq_one_or_self_of_dvd y hdy with h1 | hself
      · omega
      · subst hself; exact hnot hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  subst hmem
  exact ⟨[22, 8, 60, 81, 60, 17, 1, 86, 31, 7, 28, 85, 10, 17, 54, 10, 47, 22, 52, 9, 38, 34, 62, 75, 59, 83, 21, 88, 3], by simp⟩

set_option maxRecDepth 4096 in
private lemma irred_Q181 (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hfac : ((X + 1) ^ 181 - X ^ 181 - 1 : Polynomial ℤ) =
      (181 : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ 2 * Q) :
    Irreducible Q := by
  have : Fact (Nat.Prime 79) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 29) := ⟨by norm_num⟩
  refine irred_of_certK 181 2 29 79 29 13 0 0
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by omega)
    [30, 104371, 61474519, 11618684091, 938347058016, 38120349231900, 865131294147120, 11793499763070480, 101786974878192912, 578547805485820632, 2231763712021915610, 5979899192930226746, 11330335312920429624, 15388777808527168878, 15133150270179541488, 10849390804245277200, 5693346983942045464, 2189505804590364876, 616094706919366740, 126261290793291940, 18695484623015200, 1976122996897005, 146578096558620, 7450080841620, 251002353420, 5347167930, 67165011, 445179, 1276, 1] [72, 8, 43, 16, 76, 76, 35, 25, 74, 75, 57, 29, 70, 26, 38, 17, 2, 63, 51, 66, 8, 17, 74, 16, 56, 56, 29, 51, 67, 1] [(29, [2, 4, 55, 39, 16, 44, 67, 17, 7, 43, 20, 10, 23, 54, 43, 30, 75, 30, 57, 35, 17, 17, 58, 78, 47, 64, 77, 76, 33])] ?_ (by decide +kernel) Q hQmon hfac
  intro d hd hdvd
  have hle : d ≤ 29 := Nat.le_of_dvd (by decide) hdvd
  have hmem : d ∈ ([29] : List ℕ) := by
    have hchk : ((List.range (29 + 1)).all fun x =>
        !(decide (2 ≤ x) && (29 % x == 0) && (([29] : List ℕ).all fun y => x % y != 0))) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    by_contra hnot
    have h2 : 2 ≤ d := hd.two_le
    have hmod : 29 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := hchk d (by omega)
    rcases this with (hA | hB) | hC
    · exact hA h2
    · exact hB hmod
    · simp only [List.all_eq_false] at hC
      rcases hC with ⟨y, hy, hydiv⟩
      have hdy : y ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hydiv)
      have hy2 : 2 ≤ y := by simp at hy; omega
      rcases hd.eq_one_or_self_of_dvd y hdy with h1 | hself
      · omega
      · subst hself; exact hnot hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  subst hmem
  exact ⟨[2, 4, 55, 39, 16, 44, 67, 17, 7, 43, 20, 10, 23, 54, 43, 30, 75, 30, 57, 35, 17, 17, 58, 78, 47, 64, 77, 76, 33], by simp⟩

set_option maxRecDepth 4096 in
private lemma irred_Q191 (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hfac : ((X + 1) ^ 191 - X ^ 191 - 1 : Polynomial ℤ) =
      (191 : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ 1 * Q) :
    Irreducible Q := by
  have : Fact (Nat.Prime 37) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  refine irred_of_certK 191 1 31 37 2 1 0 0
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by omega)
    [1, 10416, 11799840, 3701413144, 461304790576, 27727712947836, 906916547129736, 17519978751369900, 212006977655707416, 1678971009859485104, 8998089349836484128, 33493222289147367558, 88366931393503350700, 167897169647656366330, 232560912240259130220, 237003775517576333630, 178859123686299464980, 100355345416747211120, 41932353590942745504, 13037950491039172296, 3006807142973746320, 511238042454541545, 63497888583749550, 5686274202366465, 360580510871010, 15797837460636, 462274382376, 8612835715, 95223414, 558831, 1426, 1] [16, 29, 1, 32, 33, 22, 7, 13, 12, 29, 35, 21, 3, 28, 23, 26, 31, 11, 9, 3, 21, 14, 11, 8, 14, 10, 20, 7, 23, 10, 17, 1] [(31, [25, 4, 1, 6, 1, 29, 26, 35, 4, 19, 9, 27, 8, 1, 6, 34, 34, 14, 9, 19, 1, 14, 3, 30, 31, 33, 3, 9, 30, 22, 32])] ?_ (by decide +kernel) Q hQmon hfac
  intro d hd hdvd
  have hle : d ≤ 31 := Nat.le_of_dvd (by decide) hdvd
  have hmem : d ∈ ([31] : List ℕ) := by
    have hchk : ((List.range (31 + 1)).all fun x =>
        !(decide (2 ≤ x) && (31 % x == 0) && (([31] : List ℕ).all fun y => x % y != 0))) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    by_contra hnot
    have h2 : 2 ≤ d := hd.two_le
    have hmod : 31 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := hchk d (by omega)
    rcases this with (hA | hB) | hC
    · exact hA h2
    · exact hB hmod
    · simp only [List.all_eq_false] at hC
      rcases hC with ⟨y, hy, hydiv⟩
      have hdy : y ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hydiv)
      have hy2 : 2 ≤ y := by simp at hy; omega
      rcases hd.eq_one_or_self_of_dvd y hdy with h1 | hself
      · omega
      · subst hself; exact hnot hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  subst hmem
  exact ⟨[25, 4, 1, 6, 1, 29, 26, 35, 4, 19, 9, 27, 8, 1, 6, 34, 34, 14, 9, 19, 1, 14, 3, 30, 31, 33, 3, 9, 30, 22, 32], by simp⟩

set_option maxRecDepth 4096 in
private lemma irred_Q193 (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hfac : ((X + 1) ^ 193 - X ^ 193 - 1 : Polynomial ℤ) =
      (193 : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ 2 * Q) :
    Irreducible Q := by
  have : Fact (Nat.Prime 547) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  refine irred_of_certK 193 2 31 547 2 1 0 0
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by omega)
    [32, 135408, 97348680, 22544970968, 2240623268512, 112541893729452, 3174207914954076, 54083412667272300, 587096245815805152, 4226375300680772848, 20808081621496869546, 71771190619601501910, 176733862787006701400, 315319074704135127010, 412267071698641185390, 398368048210394262910, 286174597898079143968, 153373263750123096240, 61400946329594734488, 18341523572139852552, 4073738709835398240, 668542055517477405, 80306153208859725, 6967688107125105, 428798445360120, 18259838103852, 520058680173, 9442988555, 101866908, 583947, 1457, 1] [242, 3, 333, 502, 490, 331, 186, 398, 366, 407, 451, 320, 103, 458, 453, 82, 185, 333, 407, 308, 57, 274, 356, 269, 242, 348, 272, 509, 359, 191, 184, 1] [(31, [20, 60, 303, 376, 179, 137, 528, 198, 154, 92, 27, 493, 311, 230, 0, 266, 48, 367, 390, 152, 258, 278, 507, 121, 270, 393, 184, 71, 222, 328, 31])] ?_ (by decide +kernel) Q hQmon hfac
  intro d hd hdvd
  have hle : d ≤ 31 := Nat.le_of_dvd (by decide) hdvd
  have hmem : d ∈ ([31] : List ℕ) := by
    have hchk : ((List.range (31 + 1)).all fun x =>
        !(decide (2 ≤ x) && (31 % x == 0) && (([31] : List ℕ).all fun y => x % y != 0))) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    by_contra hnot
    have h2 : 2 ≤ d := hd.two_le
    have hmod : 31 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := hchk d (by omega)
    rcases this with (hA | hB) | hC
    · exact hA h2
    · exact hB hmod
    · simp only [List.all_eq_false] at hC
      rcases hC with ⟨y, hy, hydiv⟩
      have hdy : y ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hydiv)
      have hy2 : 2 ≤ y := by simp at hy; omega
      rcases hd.eq_one_or_self_of_dvd y hdy with h1 | hself
      · omega
      · subst hself; exact hnot hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  subst hmem
  exact ⟨[20, 60, 303, 376, 179, 137, 528, 198, 154, 92, 27, 493, 311, 230, 0, 266, 48, 367, 390, 152, 258, 278, 507, 121, 270, 393, 184, 71, 222, 328, 31], by simp⟩

set_option maxRecDepth 4096 in
private lemma irred_Q197 (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hfac : ((X + 1) ^ 197 - X ^ 197 - 1 : Polynomial ℤ) =
      (197 : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ 1 * Q) :
    Irreducible Q := by
  have : Fact (Nat.Prime 367) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine irred_of_certK 197 1 32 367 5 4 5 1
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => by norm_num)
    [1, 11440, 14256528, 4928006512, 678083357576, 45092543278804, 1635477227588820, 35122404461569776, 473770694965305348, 4195097777641507184, 25221917116965902480, 105709505563754150100, 315319074704135127010, 680425371729975800390, 1075856112030387958270, 1258709127118556662640, 1097544622620473989650, 716731402427994598128, 351467485886645721552, 129488021116132634256, 35781005001387581208, 7385672115301776075, 1131169529484795555, 127292734775782620, 10382597651256435, 602574657427116, 24269405074740, 655515096418, 11315715697, 116316681, 636709, 1520, 1] [279, 57, 232, 29, 289, 145, 162, 163, 301, 87, 235, 62, 309, 267, 176, 296, 92, 363, 323, 337, 22, 20, 249, 122, 136, 203, 135, 52, 143, 178, 171, 315, 1] [(2, [330, 233, 138, 24, 164, 335, 344, 365, 245, 337, 331, 182, 42, 91, 301, 342, 257, 41, 172, 165, 283, 9, 113, 3, 332, 311, 89, 77, 291, 98, 64, 99])] ?_ (by decide +kernel) Q hQmon hfac
  intro d hd hdvd
  have hle : d ≤ 32 := Nat.le_of_dvd (by decide) hdvd
  have hmem : d ∈ ([2] : List ℕ) := by
    have hchk : ((List.range (32 + 1)).all fun x =>
        !(decide (2 ≤ x) && (32 % x == 0) && (([2] : List ℕ).all fun y => x % y != 0))) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    by_contra hnot
    have h2 : 2 ≤ d := hd.two_le
    have hmod : 32 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := hchk d (by omega)
    rcases this with (hA | hB) | hC
    · exact hA h2
    · exact hB hmod
    · simp only [List.all_eq_false] at hC
      rcases hC with ⟨y, hy, hydiv⟩
      have hdy : y ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hydiv)
      have hy2 : 2 ≤ y := by simp at hy; omega
      rcases hd.eq_one_or_self_of_dvd y hdy with h1 | hself
      · omega
      · subst hself; exact hnot hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  subst hmem
  exact ⟨[330, 233, 138, 24, 164, 335, 344, 365, 245, 337, 331, 182, 42, 91, 301, 342, 257, 41, 172, 165, 283, 9, 113, 3, 332, 311, 89, 77, 291, 98, 64, 99], by simp⟩

set_option maxRecDepth 4096 in
private lemma irred_Q199 (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hfac : ((X + 1) ^ 199 - X ^ 199 - 1 : Polynomial ℤ) =
      (199 : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ 2 * Q) :
    Irreducible Q := by
  have : Fact (Nat.Prime 103) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  refine irred_of_certK 199 2 32 103 17 7 3 1
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => by norm_num)
    [33, 153296, 121180488, 30912040848, 3390416787880, 188327680752652, 5887718019319752, 111475457638895376, 1348424285670484452, 10849390804245277200, 59902053152794018390, 232560912240259130220, 647233890182172102810, 1311063521138246054410, 1956102021873432651400, 2169264665885172120720, 1799973181097577343026, 1122428422670255691408, 527201228829968582328, 186550538896123286640, 49631716614827935224, 9885438062019300285, 1463866449921500130, 159564132324572580, 12627483629906475, 712133686050228, 27909815835951, 734492818878, 12368340413, 124158255, 664392, 1552, 1] [100, 56, 13, 10, 89, 17, 96, 83, 19, 60, 31, 72, 36, 17, 56, 61, 63, 35, 38, 51, 101, 20, 76, 35, 26, 94, 97, 54, 96, 44, 7, 96, 1] [(2, [93, 72, 49, 79, 83, 97, 12, 88, 53, 26, 45, 82, 20, 61, 42, 11, 56, 18, 39, 39, 99, 75, 83, 10, 86, 30, 84, 81, 98, 85, 18, 42])] ?_ (by decide +kernel) Q hQmon hfac
  intro d hd hdvd
  have hle : d ≤ 32 := Nat.le_of_dvd (by decide) hdvd
  have hmem : d ∈ ([2] : List ℕ) := by
    have hchk : ((List.range (32 + 1)).all fun x =>
        !(decide (2 ≤ x) && (32 % x == 0) && (([2] : List ℕ).all fun y => x % y != 0))) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    by_contra hnot
    have h2 : 2 ≤ d := hd.two_le
    have hmod : 32 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := hchk d (by omega)
    rcases this with (hA | hB) | hC
    · exact hA h2
    · exact hB hmod
    · simp only [List.all_eq_false] at hC
      rcases hC with ⟨y, hy, hydiv⟩
      have hdy : y ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hydiv)
      have hy2 : 2 ≤ y := by simp at hy; omega
      rcases hd.eq_one_or_self_of_dvd y hdy with h1 | hself
      · omega
      · subst hself; exact hnot hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  subst hmem
  exact ⟨[93, 72, 49, 79, 83, 97, 12, 88, 53, 26, 45, 82, 20, 61, 42, 11, 56, 18, 39, 39, 99, 75, 83, 10, 86, 30, 84, 81, 98, 85, 18, 42], by simp⟩

set_option maxRecDepth 4096 in
private lemma irred_Q211 (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hfac : ((X + 1) ^ 211 - X ^ 211 - 1 : Polynomial ℤ) =
      (211 : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ 2 * Q) :
    Irreducible Q := by
  have : Fact (Nat.Prime 167) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  refine irred_of_certK 211 2 34 167 3 1 11 1
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => by norm_num)
    [35, 194327, 184138713, 56484085216, 7475451431856, 502943975010900, 19123047583192220, 442324404967750480, 6568517413771094628, 65230974520885687228, 447147809215748662450, 2169264665885172120720, 7597912063908385772280, 19522214955952221979620, 37269683097726969233820, 53401108272413809345200, 57874813363398680515854, 47715962831925301608606, 30043384005286301012826, 14475977946378068198496, 5339500062188631712560, 1505442378644850330069, 323341483034024442351, 52612646176474977060, 6434005673664732735, 584909606696793885, 38956004964031842, 1864395676601648, 62486585604296, 1416298046436, 20676432700, 181048560, 849915, 1751, 1] [49, 164, 140, 132, 110, 97, 105, 105, 165, 5, 98, 34, 152, 47, 32, 50, 3, 134, 41, 149, 82, 10, 139, 53, 155, 17, 148, 54, 97, 49, 55, 8, 163, 86, 1] [(2, [112, 15, 117, 16, 137, 102, 32, 121, 89, 10, 69, 146, 108, 76, 103, 26, 143, 104, 125, 153, 41, 165, 14, 98, 72, 131, 26, 57, 8, 140, 24, 109, 159, 154]), (17, [2, 4, 158, 96, 32, 81, 46, 109, 117, 28, 29, 128, 152, 86, 147, 165, 142, 116, 24, 155, 166, 89, 28, 99, 79, 141, 165, 12, 85, 144, 165, 82, 29, 121])] ?_ (by decide +kernel) Q hQmon hfac
  intro d hd hdvd
  have hle : d ≤ 34 := Nat.le_of_dvd (by decide) hdvd
  have hmem : d ∈ ([2, 17] : List ℕ) := by
    have hchk : ((List.range (34 + 1)).all fun x =>
        !(decide (2 ≤ x) && (34 % x == 0) && (([2, 17] : List ℕ).all fun y => x % y != 0))) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    by_contra hnot
    have h2 : 2 ≤ d := hd.two_le
    have hmod : 34 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := hchk d (by omega)
    rcases this with (hA | hB) | hC
    · exact hA h2
    · exact hB hmod
    · simp only [List.all_eq_false] at hC
      rcases hC with ⟨y, hy, hydiv⟩
      have hdy : y ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hydiv)
      have hy2 : 2 ≤ y := by simp at hy; omega
      rcases hd.eq_one_or_self_of_dvd y hdy with h1 | hself
      · omega
      · subst hself; exact hnot hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact ⟨[112, 15, 117, 16, 137, 102, 32, 121, 89, 10, 69, 146, 108, 76, 103, 26, 143, 104, 125, 153, 41, 165, 14, 98, 72, 131, 26, 57, 8, 140, 24, 109, 159, 154], by simp⟩
  · exact ⟨[2, 4, 158, 96, 32, 81, 46, 109, 117, 28, 29, 128, 152, 86, 147, 165, 142, 116, 24, 155, 166, 89, 28, 99, 79, 141, 165, 12, 85, 144, 165, 82, 29, 121], by simp⟩

set_option maxRecDepth 4096 in
private lemma irred_Q223 (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hfac : ((X + 1) ^ 223 - X ^ 223 - 1 : Polynomial ℤ) =
      (223 : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ 2 * Q) :
    Irreducible Q := by
  have : Fact (Nat.Prime 523) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  refine irred_of_certK 223 2 36 523 23 5 7 1
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => by norm_num)
    [37, 243090, 273273675, 99726673130, 15749691020745, 1268622170847460, 57956002331347120, 1616943012530695200, 29084658787702768968, 351467485886645721552, 2946374609509421189946, 17576208709541049349548, 76151070214998263836650, 243626275667195196049260, 583300119592996693088040, 1056523250844669310884720, 1460266064560310797544238, 1550485980498739174603020, 1271040527447812013119734, 807219623171660980739796, 397918151982998401663818, 152316655246239314922597, 45224515724799285777960, 10387145354877353818608, 1837267194851038795572, 248652703062546603912, 25523017638276651570, 1963928719785547900, 111572030260242090, 4587430875645660, 132969010888280, 2622587145360, 33508843225, 258177946, 1071819, 1962, 1] [15, 329, 388, 185, 329, 374, 293, 259, 418, 483, 182, 487, 413, 363, 175, 248, 184, 414, 365, 63, 343, 79, 229, 221, 307, 3, 305, 191, 277, 159, 465, 49, 249, 123, 495, 130, 1] [(2, [175, 203, 267, 159, 226, 89, 255, 296, 481, 472, 376, 353, 485, 339, 111, 489, 417, 189, 253, 311, 477, 158, 99, 59, 196, 138, 160, 194, 283, 414, 99, 247, 196, 482, 521, 86]), (3, [211, 495, 345, 304, 281, 204, 3, 127, 464, 27, 60, 165, 57, 127, 367, 260, 207, 184, 358, 153, 181, 174, 514, 130, 5, 172, 190, 446, 377, 126, 181, 241, 314, 160, 166, 282])] ?_ (by decide +kernel) Q hQmon hfac
  intro d hd hdvd
  have hle : d ≤ 36 := Nat.le_of_dvd (by decide) hdvd
  have hmem : d ∈ ([2, 3] : List ℕ) := by
    have hchk : ((List.range (36 + 1)).all fun x =>
        !(decide (2 ≤ x) && (36 % x == 0) && (([2, 3] : List ℕ).all fun y => x % y != 0))) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    by_contra hnot
    have h2 : 2 ≤ d := hd.two_le
    have hmod : 36 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := hchk d (by omega)
    rcases this with (hA | hB) | hC
    · exact hA h2
    · exact hB hmod
    · simp only [List.all_eq_false] at hC
      rcases hC with ⟨y, hy, hydiv⟩
      have hdy : y ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hydiv)
      have hy2 : 2 ≤ y := by simp at hy; omega
      rcases hd.eq_one_or_self_of_dvd y hdy with h1 | hself
      · omega
      · subst hself; exact hnot hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact ⟨[175, 203, 267, 159, 226, 89, 255, 296, 481, 472, 376, 353, 485, 339, 111, 489, 417, 189, 253, 311, 477, 158, 99, 59, 196, 138, 160, 194, 283, 414, 99, 247, 196, 482, 521, 86], by simp⟩
  · exact ⟨[211, 495, 345, 304, 281, 204, 3, 127, 464, 27, 60, 165, 57, 127, 367, 260, 207, 184, 358, 153, 181, 174, 514, 130, 5, 172, 190, 446, 377, 126, 181, 241, 314, 160, 166, 282], by simp⟩

set_option maxRecDepth 4096 in
private lemma irred_Q227 (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hfac : ((X + 1) ^ 227 - X ^ 227 - 1 : Polynomial ℤ) =
      (227 : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ 1 * Q) :
    Irreducible Q := by
  have : Fact (Nat.Prime 73) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  refine irred_of_certK 227 1 37 73 11 7 0 0
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by omega)
    [1, 17575, 33870540, 18236463245, 3939203588635, 414741863546285, 24037051658162400, 833211617932483920, 18341523572139852552, 268225186597703313816, 2698363278742634894496, 19196077001349259267830, 98727622796385984409398, 373726021516683787136790, 1056523250844669310884720, 2257117854077248073253720, 3678964891334116350402150, 4609859537141373302051418, 4466652541800408208048296, 3360991013596119969356538, 1969527659815008895630158, 900052962818686860906255, 320753662065350633324112, 89007090368518014618072, 19173532007804430507636, 3191043022636014750204, 407561230271295147600, 39587191765962972670, 2889780830541591910, 156107574209471430, 6116574500860880, 169291362524200, 3194306636885, 39113958819, 289289052, 1154637, 2035, 1] [45, 28, 46, 62, 42, 26, 37, 14, 44, 18, 19, 13, 52, 5, 63, 11, 13, 43, 8, 69, 6, 0, 38, 53, 22, 60, 43, 39, 7, 27, 54, 53, 41, 21, 18, 12, 9, 1] [(37, [9, 63, 57, 33, 52, 59, 26, 28, 0, 41, 21, 46, 50, 47, 71, 20, 48, 16, 62, 65, 6, 62, 71, 31, 31, 68, 56, 59, 46, 51, 70, 17, 8, 64, 39, 1, 67])] ?_ (by decide +kernel) Q hQmon hfac
  intro d hd hdvd
  have hle : d ≤ 37 := Nat.le_of_dvd (by decide) hdvd
  have hmem : d ∈ ([37] : List ℕ) := by
    have hchk : ((List.range (37 + 1)).all fun x =>
        !(decide (2 ≤ x) && (37 % x == 0) && (([37] : List ℕ).all fun y => x % y != 0))) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    by_contra hnot
    have h2 : 2 ≤ d := hd.two_le
    have hmod : 37 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := hchk d (by omega)
    rcases this with (hA | hB) | hC
    · exact hA h2
    · exact hB hmod
    · simp only [List.all_eq_false] at hC
      rcases hC with ⟨y, hy, hydiv⟩
      have hdy : y ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hydiv)
      have hy2 : 2 ≤ y := by simp at hy; omega
      rcases hd.eq_one_or_self_of_dvd y hdy with h1 | hself
      · omega
      · subst hself; exact hnot hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  subst hmem
  exact ⟨[9, 63, 57, 33, 52, 59, 26, 28, 0, 41, 21, 46, 50, 47, 71, 20, 48, 16, 62, 65, 6, 62, 71, 31, 31, 68, 56, 59, 46, 51, 70, 17, 8, 64, 39, 1, 67], by simp⟩

set_option maxRecDepth 4096 in
private lemma irred_Q229 (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hfac : ((X + 1) ^ 229 - X ^ 229 - 1 : Polynomial ℤ) =
      (229 : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ 2 * Q) :
    Irreducible Q := by
  have : Fact (Nat.Prime 277) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  refine irred_of_certK 229 2 37 277 11 2 0 0
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by omega)
    [38, 270655, 330237765, 130970963305, 22509734792200, 1976122996897005, 98551911798465840, 3006807142973746320, 59257230002297985168, 786177271062233850840, 7251851311620831278958, 47715962831925301608606, 228632389633735963895448, 811258924755728220857910, 2161070285818641772264200, 4370164355766586695023160, 6769295400054774084739956, 8088998810455617303599658, 7497595338022113777795354, 5411765191383583001506290, 3049591215197433128717664, 1343155959898655777044719, 462262630623593559790632, 124108478119482865453368, 25910178388924906091400, 4185653834886201165852, 519640568595901313190, 49126274119207062470, 3494618678794483240, 184171857213421350, 7047357577078840, 190675534632520, 3520256293710, 42212094171, 305978805, 1197801, 2072, 1] [12, 79, 193, 148, 246, 195, 214, 246, 215, 259, 265, 208, 79, 169, 23, 103, 208, 209, 25, 210, 19, 254, 193, 214, 148, 46, 258, 230, 216, 161, 263, 8, 47, 134, 276, 185, 144, 1] [(37, [256, 101, 49, 108, 102, 115, 165, 43, 115, 90, 230, 228, 141, 168, 71, 2, 124, 17, 112, 116, 92, 225, 61, 223, 181, 251, 117, 93, 178, 98, 30, 11, 84, 68, 83, 196, 66])] ?_ (by decide +kernel) Q hQmon hfac
  intro d hd hdvd
  have hle : d ≤ 37 := Nat.le_of_dvd (by decide) hdvd
  have hmem : d ∈ ([37] : List ℕ) := by
    have hchk : ((List.range (37 + 1)).all fun x =>
        !(decide (2 ≤ x) && (37 % x == 0) && (([37] : List ℕ).all fun y => x % y != 0))) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    by_contra hnot
    have h2 : 2 ≤ d := hd.two_le
    have hmod : 37 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := hchk d (by omega)
    rcases this with (hA | hB) | hC
    · exact hA h2
    · exact hB hmod
    · simp only [List.all_eq_false] at hC
      rcases hC with ⟨y, hy, hydiv⟩
      have hdy : y ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hydiv)
      have hy2 : 2 ≤ y := by simp at hy; omega
      rcases hd.eq_one_or_self_of_dvd y hdy with h1 | hself
      · omega
      · subst hself; exact hnot hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  subst hmem
  exact ⟨[256, 101, 49, 108, 102, 115, 165, 43, 115, 90, 230, 228, 141, 168, 71, 2, 124, 17, 112, 116, 92, 225, 61, 223, 181, 251, 117, 93, 178, 98, 30, 11, 84, 68, 83, 196, 66], by simp⟩

set_option maxRecDepth 4096 in
private lemma irred_Q233 (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hfac : ((X + 1) ^ 233 - X ^ 233 - 1 : Polynomial ℤ) =
      (233 : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ 1 * Q) :
    Irreducible Q := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  refine irred_of_certK 233 1 38 7 2 1 5 1
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => by norm_num)
    [1, 19019, 39708955, 23190029720, 5440332321900, 622956910374135, 39326003265733965, 1487237941685939040, 35781005001387581208, 572976655180950094680, 6324922948481326529016, 49483220714589201668184, 280564129804533755404356, 1173939385234759660770858, 3678964891334116350402150, 8740328711533173390046320, 15897587681946817926283230, 22314170583438474754448226, 24321467803827832498702002, 20683021622129969042194080, 13768950126274296423504528, 7189834844163392688886437, 2946924270225408943665279, 947494832955191768514960, 238488513890178261240300, 46829238203983225009404, 7136397142050378034476, 838059284974299136840, 75134301594081389660, 5080342985238061450, 255052161723397430, 9315861834903120, 241047293137245, 4263421511271, 49058601735, 341772552, 1287748, 2147, 1] [6, 5, 3, 6, 5, 3, 6, 5, 4, 6, 4, 6, 0, 5, 2, 5, 1, 2, 2, 5, 1, 1, 4, 3, 1, 5, 3, 3, 2, 3, 5, 4, 0, 4, 5, 6, 4, 2, 1] [(2, [4, 6, 6, 5, 3, 3, 1, 2, 2, 4, 0, 6, 1, 2, 3, 2, 2, 2, 0, 2, 1, 2, 6, 4, 4, 4, 6, 1, 1, 4, 4, 6, 1, 4, 2, 4, 3, 3]), (19, [0, 5, 0, 6, 3, 0, 4, 3, 5, 4, 1, 3, 3, 2, 5, 0, 6, 6, 0, 0, 0, 0, 1, 4, 6, 4, 3, 1, 0, 0, 3, 6, 3, 5, 1, 6, 3])] ?_ (by decide +kernel) Q hQmon hfac
  intro d hd hdvd
  have hle : d ≤ 38 := Nat.le_of_dvd (by decide) hdvd
  have hmem : d ∈ ([2, 19] : List ℕ) := by
    have hchk : ((List.range (38 + 1)).all fun x =>
        !(decide (2 ≤ x) && (38 % x == 0) && (([2, 19] : List ℕ).all fun y => x % y != 0))) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    by_contra hnot
    have h2 : 2 ≤ d := hd.two_le
    have hmod : 38 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := hchk d (by omega)
    rcases this with (hA | hB) | hC
    · exact hA h2
    · exact hB hmod
    · simp only [List.all_eq_false] at hC
      rcases hC with ⟨y, hy, hydiv⟩
      have hdy : y ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hydiv)
      have hy2 : 2 ≤ y := by simp at hy; omega
      rcases hd.eq_one_or_self_of_dvd y hdy with h1 | hself
      · omega
      · subst hself; exact hnot hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact ⟨[4, 6, 6, 5, 3, 3, 1, 2, 2, 4, 0, 6, 1, 2, 3, 2, 2, 2, 0, 2, 1, 2, 6, 4, 4, 4, 6, 1, 1, 4, 4, 6, 1, 4, 2, 4, 3, 3], by simp⟩
  · exact ⟨[0, 5, 0, 6, 3, 0, 4, 3, 5, 4, 1, 3, 3, 2, 5, 0, 6, 6, 0, 0, 0, 0, 1, 4, 6, 4, 3, 1, 0, 0, 3, 6, 3, 5, 1, 6, 3], by simp⟩

set_option maxRecDepth 4096 in
private lemma irred_Q239 (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hfac : ((X + 1) ^ 239 - X ^ 239 - 1 : Polynomial ℤ) =
      (239 : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ 1 * Q) :
    Irreducible Q := by
  have : Fact (Nat.Prime 397) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine irred_of_certK 239 1 39 397 5 2 0 0
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by omega)
    [1, 20540, 46362888, 29305208790, 7450080841620, 925672544571285, 63497888583749550, 2613391671568320765, 68539037230000481976, 1198554445919495607888, 14475977946378068198496, 124173119650331925238770, 773676842794320355812012, 3566117755147100101586946, 12344009258923411566290508, 32486374828326106197187470, 65663949121084682738995950, 102780422081292368565943344, 125405043294155468564735904, 119885855817053344948229832, 90139240300346304926343408, 53437961679592783498480275, 25011710192669437252957410, 9243458114682183332614695, 2694150889172271841495260, 617776846848606288547704, 111010622209672547202960, 15545999736273248988382, 1684136855098954785620, 139782008422407233610, 8779163882479048380, 410651409560619150, 14015178329551245, 339761898898212, 5644415123256, 61148805762, 401961340, 1432049, 2262, 1] [147, 156, 376, 167, 227, 269, 227, 310, 313, 72, 103, 174, 346, 181, 154, 64, 227, 225, 31, 188, 180, 367, 237, 383, 113, 13, 172, 292, 174, 324, 226, 187, 144, 251, 321, 123, 99, 38, 120, 1] [(3, [168, 265, 362, 363, 264, 23, 331, 103, 97, 306, 44, 244, 379, 375, 3, 243, 305, 390, 119, 372, 60, 123, 67, 174, 67, 27, 186, 287, 218, 172, 303, 276, 173, 88, 2, 316, 343, 70, 49]), (13, [370, 194, 41, 115, 113, 305, 111, 39, 269, 305, 303, 39, 105, 340, 182, 151, 100, 22, 157, 161, 100, 153, 322, 16, 115, 43, 332, 185, 164, 32, 284, 369, 91, 177, 272, 4, 135, 43, 27])] ?_ (by decide +kernel) Q hQmon hfac
  intro d hd hdvd
  have hle : d ≤ 39 := Nat.le_of_dvd (by decide) hdvd
  have hmem : d ∈ ([3, 13] : List ℕ) := by
    have hchk : ((List.range (39 + 1)).all fun x =>
        !(decide (2 ≤ x) && (39 % x == 0) && (([3, 13] : List ℕ).all fun y => x % y != 0))) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    by_contra hnot
    have h2 : 2 ≤ d := hd.two_le
    have hmod : 39 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := hchk d (by omega)
    rcases this with (hA | hB) | hC
    · exact hA h2
    · exact hB hmod
    · simp only [List.all_eq_false] at hC
      rcases hC with ⟨y, hy, hydiv⟩
      have hdy : y ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hydiv)
      have hy2 : 2 ≤ y := by simp at hy; omega
      rcases hd.eq_one_or_self_of_dvd y hdy with h1 | hself
      · omega
      · subst hself; exact hnot hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact ⟨[168, 265, 362, 363, 264, 23, 331, 103, 97, 306, 44, 244, 379, 375, 3, 243, 305, 390, 119, 372, 60, 123, 67, 174, 67, 27, 186, 287, 218, 172, 303, 276, 173, 88, 2, 316, 343, 70, 49], by simp⟩
  · exact ⟨[370, 194, 41, 115, 113, 305, 111, 39, 269, 305, 303, 39, 105, 340, 182, 151, 100, 22, 157, 161, 100, 153, 322, 16, 115, 43, 332, 185, 164, 32, 284, 369, 91, 177, 272, 4, 135, 43, 27], by simp⟩

set_option maxRecDepth 4096 in
private lemma irred_Q241 (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hfac : ((X + 1) ^ 241 - X ^ 241 - 1 : Polynomial ℤ) =
      (241 : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ 2 * Q) :
    Irreducible Q := by
  have : Fact (Nat.Prime 239) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine irred_of_certK 241 2 39 239 5 4 0 0
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by omega)
    [40, 332748, 475219602, 221121120870, 44700485049720, 4628362722856425, 273040920910123065, 9885438062019300285, 231978279855386246688, 3678322265063279624208, 40713687974188316808270, 322850111090863005620802, 1873112356238880861439608, 8088998810455617303599658, 26371292507700015618893358, 65663949121084682738995950, 126074782312482590858872224, 188107564941233202847103856, 219458825764772069988287832, 201164402133699680506351752, 145385871452171459558618400, 83034371225213402051484735, 37517565289004155879436115, 13409523743834716665624135, 3786374222620490155614960, 842422972975372211655960, 147089074427816125043922, 20041228575677561948878, 2114962562217292056360, 171193695708341443410, 10496826381224949150, 479813752223460270, 16017346662344280, 380129649262356, 6187147346646, 65720679090, 423886504, 1482741, 2301, 1] [180, 92, 16, 237, 44, 43, 36, 177, 206, 95, 170, 133, 19, 136, 158, 212, 124, 109, 62, 63, 24, 164, 49, 100, 127, 27, 109, 226, 164, 167, 224, 26, 151, 164, 0, 221, 32, 49, 89, 1] [(3, [226, 218, 218, 115, 47, 92, 147, 112, 159, 141, 103, 109, 3, 41, 232, 205, 51, 93, 65, 57, 127, 214, 51, 44, 179, 189, 193, 181, 216, 67, 84, 187, 200, 162, 136, 112, 167, 84, 206]), (13, [26, 149, 238, 103, 32, 197, 202, 102, 115, 213, 88, 16, 24, 39, 90, 83, 25, 223, 85, 81, 83, 10, 48, 120, 175, 157, 228, 202, 198, 57, 20, 82, 219, 47, 38, 196, 236, 121, 182])] ?_ (by decide +kernel) Q hQmon hfac
  intro d hd hdvd
  have hle : d ≤ 39 := Nat.le_of_dvd (by decide) hdvd
  have hmem : d ∈ ([3, 13] : List ℕ) := by
    have hchk : ((List.range (39 + 1)).all fun x =>
        !(decide (2 ≤ x) && (39 % x == 0) && (([3, 13] : List ℕ).all fun y => x % y != 0))) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    by_contra hnot
    have h2 : 2 ≤ d := hd.two_le
    have hmod : 39 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := hchk d (by omega)
    rcases this with (hA | hB) | hC
    · exact hA h2
    · exact hB hmod
    · simp only [List.all_eq_false] at hC
      rcases hC with ⟨y, hy, hydiv⟩
      have hdy : y ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hydiv)
      have hy2 : 2 ≤ y := by simp at hy; omega
      rcases hd.eq_one_or_self_of_dvd y hdy with h1 | hself
      · omega
      · subst hself; exact hnot hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact ⟨[226, 218, 218, 115, 47, 92, 147, 112, 159, 141, 103, 109, 3, 41, 232, 205, 51, 93, 65, 57, 127, 214, 51, 44, 179, 189, 193, 181, 216, 67, 84, 187, 200, 162, 136, 112, 167, 84, 206], by simp⟩
  · exact ⟨[26, 149, 238, 103, 32, 197, 202, 102, 115, 213, 88, 16, 24, 39, 90, 83, 25, 223, 85, 81, 83, 10, 48, 120, 175, 157, 228, 202, 198, 57, 20, 82, 219, 47, 38, 196, 236, 121, 182], by simp⟩

set_option maxRecDepth 4096 in
private lemma irred_Q251 (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hfac : ((X + 1) ^ 251 - X ^ 251 - 1 : Polynomial ℤ) =
      (251 : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ 1 * Q) :
    Irreducible Q := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  refine irred_of_certK 251 1 41 5 19 6 0 0
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by omega)
    [1, 23821, 62479080, 45985644198, 13643586897822, 1983192809790555, 159564132324572580, 7724354587530445350, 238991530938191979129, 4946453529833079655941, 70956023048640039202464, 725615453616055908916374, 5411765191383583001506290, 29990381352088455111181416, 125405043294155468564735904, 400750899222627258239482128, 989130828878080326811887228, 1902174670919385243869013900, 2870627008615982488098418080, 3419335788004661017875591720, 3229319906481756821272335720, 2426330413606588794477467295, 1453620350078469854952579300, 695262842633439856455396990, 265535943853539300762774135, 80907253447266171014774139, 19627521214637947176208944, 3778785419033163949349170, 574718179251961008880462, 68629319648225714992068, 6383597250894765439440, 457848944899452977640, 24997856798973117675, 1022175814191776463, 30656431224438552, 656287896314178, 9672348219898, 93362434555, 549046212, 1756678, 2501, 1] [4, 4, 0, 2, 0, 0, 0, 0, 1, 2, 1, 1, 0, 4, 4, 2, 2, 0, 0, 0, 0, 0, 0, 0, 2, 1, 1, 0, 3, 0, 0, 0, 0, 2, 4, 2, 2, 0, 3, 3, 4, 1] [(41, [0, 3, 3, 3, 3, 4, 4, 3, 0, 3, 2, 3, 4, 2, 2, 0, 0, 4, 4, 4, 0, 4, 4, 4, 4, 4, 1, 1, 1, 1, 0, 0, 3, 0, 3, 1, 3, 3, 1, 1, 2])] ?_ (by decide +kernel) Q hQmon hfac
  intro d hd hdvd
  have hle : d ≤ 41 := Nat.le_of_dvd (by decide) hdvd
  have hmem : d ∈ ([41] : List ℕ) := by
    have hchk : ((List.range (41 + 1)).all fun x =>
        !(decide (2 ≤ x) && (41 % x == 0) && (([41] : List ℕ).all fun y => x % y != 0))) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    by_contra hnot
    have h2 : 2 ≤ d := hd.two_le
    have hmod : 41 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := hchk d (by omega)
    rcases this with (hA | hB) | hC
    · exact hA h2
    · exact hB hmod
    · simp only [List.all_eq_false] at hC
      rcases hC with ⟨y, hy, hydiv⟩
      have hdy : y ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hydiv)
      have hy2 : 2 ≤ y := by simp at hy; omega
      rcases hd.eq_one_or_self_of_dvd y hdy with h1 | hself
      · omega
      · subst hself; exact hnot hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  subst hmem
  exact ⟨[0, 3, 3, 3, 3, 4, 4, 3, 0, 3, 2, 3, 4, 2, 2, 0, 0, 4, 4, 4, 0, 4, 4, 4, 4, 4, 1, 1, 1, 1, 0, 0, 3, 0, 3, 1, 3, 3, 1, 1, 2], by simp⟩

set_option maxRecDepth 4096 in
private lemma irred_Q257 (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hfac : ((X + 1) ^ 257 - X ^ 257 - 1 : Polynomial ℤ) =
      (257 : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ 1 * Q) :
    Irreducible Q := by
  have : Fact (Nat.Prime 41) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  refine irred_of_certK 257 1 42 41 13 1 5 1
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => by norm_num)
    [1, 25585, 72140197, 57135036024, 18259838103852, 2862229622778801, 248635891122193575, 13011729699558327660, 435808085828467726647, 9778809759792126266901, 152316655246239314922597, 1694217341776351738176480, 13768950126274296423504528, 83310509974562493947074968, 381165328959867279453342024, 1335836330742090860798273760, 3624898901185998294920196300, 7684785670514316385230816156, 12822622173690268715970229740, 16941685920955563748142154720, 17810188575141810347623184880, 14952966502459210012477414725, 10053025616213417740775703915, 5421361274947389326044917420, 2346763611894793279714247085, 815191570447665034006001619, 226943214044251264224915915, 50513828311204617439041808, 8957676449030564690136856, 1259377344314022308444188, 139481599932050624851764, 12070563092803760319600, 807787886846817031155, 41263623657110134059, 1582638261961640247, 44627576949364104, 900272411236660, 12529238717281, 114430381351, 637925068, 1938275, 2625, 1] [14, 13, 28, 4, 40, 13, 40, 36, 4, 28, 2, 7, 22, 9, 25, 25, 16, 13, 19, 11, 4, 31, 19, 37, 21, 39, 28, 10, 25, 32, 26, 6, 11, 2, 17, 30, 30, 25, 1, 40, 1, 40, 1] [(2, [22, 16, 23, 24, 15, 34, 15, 28, 4, 30, 35, 5, 16, 20, 36, 6, 28, 3, 16, 14, 14, 35, 12, 27, 4, 0, 32, 37, 21, 7, 28, 33, 32, 13, 3, 3, 31, 30, 34, 31, 17, 34]), (3, [27, 26, 14, 23, 0, 17, 29, 8, 5, 26, 27, 26, 9, 30, 36, 24, 26, 11, 29, 1, 23, 19, 13, 29, 12, 13, 21, 23, 23, 16, 17, 14, 18, 29, 3, 13, 39, 22, 24, 32, 28, 3]), (7, [29, 26, 4, 39, 37, 32, 15, 34, 38, 8, 29, 40, 10, 40, 29, 0, 39, 29, 8, 34, 4, 40, 19, 16, 2, 28, 14, 13, 29, 36, 15, 21, 38, 33, 7, 32, 15, 38, 5, 28, 7, 1])] ?_ (by decide +kernel) Q hQmon hfac
  intro d hd hdvd
  have hle : d ≤ 42 := Nat.le_of_dvd (by decide) hdvd
  have hmem : d ∈ ([2, 3, 7] : List ℕ) := by
    have hchk : ((List.range (42 + 1)).all fun x =>
        !(decide (2 ≤ x) && (42 % x == 0) && (([2, 3, 7] : List ℕ).all fun y => x % y != 0))) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    by_contra hnot
    have h2 : 2 ≤ d := hd.two_le
    have hmod : 42 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := hchk d (by omega)
    rcases this with (hA | hB) | hC
    · exact hA h2
    · exact hB hmod
    · simp only [List.all_eq_false] at hC
      rcases hC with ⟨y, hy, hydiv⟩
      have hdy : y ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hydiv)
      have hy2 : 2 ≤ y := by simp at hy; omega
      rcases hd.eq_one_or_self_of_dvd y hdy with h1 | hself
      · omega
      · subst hself; exact hnot hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact ⟨[22, 16, 23, 24, 15, 34, 15, 28, 4, 30, 35, 5, 16, 20, 36, 6, 28, 3, 16, 14, 14, 35, 12, 27, 4, 0, 32, 37, 21, 7, 28, 33, 32, 13, 3, 3, 31, 30, 34, 31, 17, 34], by simp⟩
  · exact ⟨[27, 26, 14, 23, 0, 17, 29, 8, 5, 26, 27, 26, 9, 30, 36, 24, 26, 11, 29, 1, 23, 19, 13, 29, 12, 13, 21, 23, 23, 16, 17, 14, 18, 29, 3, 13, 39, 22, 24, 32, 28, 3], by simp⟩
  · exact ⟨[29, 26, 4, 39, 37, 32, 15, 34, 38, 8, 29, 40, 10, 40, 29, 0, 39, 29, 8, 34, 4, 40, 19, 16, 2, 28, 14, 13, 29, 36, 15, 21, 38, 33, 7, 32, 15, 38, 5, 28, 7, 1], by simp⟩

set_option maxRecDepth 4096 in
private lemma irred_Q263 (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hfac : ((X + 1) ^ 263 - X ^ 263 - 1 : Polynomial ℤ) =
      (263 : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ 1 * Q) :
    Irreducible Q := by
  have : Fact (Nat.Prime 59) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  refine irred_of_certK 263 1 43 59 2 1 0 0
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by omega)
    [1, 27434, 83015284, 70625252863, 24269405074740, 4094768694788811, 383302465665133014, 21641655447781373745, 783051550593202575243, 19007405159698250544360, 320753662065350633324112, 3871449531472596063246543, 34200295474939381439027376, 225348100750865762315858520, 1125005792663547493418689200, 4311336428353703022538789560, 12822622173690268715970229740, 29869166945772625950142417512, 54910993779097150736625454416, 80170478018807578451029839300, 93433468464041819131703128080, 87270949950716480254640911395, 65528359664487460489707412230, 39635440052816584158096682845, 19334671863181798883475679425, 7608454657511540317389348444, 2413607829364742857168517496, 616211303319069963872856601, 126274342200850218373864712, 20689770656587509353011660, 2696644265352978747134104, 277743656765414524953996, 22416912069373527176835, 1402963204341744558006, 67192712174511743820, 2422030481347473909, 64330894300082476, 1224974031512627, 16124281008550, 139546108625, 738482775, 2133600, 2752, 1] [12, 14, 13, 41, 45, 41, 52, 42, 21, 49, 6, 33, 43, 32, 12, 8, 43, 29, 9, 35, 21, 27, 11, 30, 35, 13, 7, 51, 7, 56, 55, 31, 18, 48, 23, 18, 42, 9, 35, 4, 51, 45, 21, 1] [(43, [42, 30, 31, 48, 1, 51, 2, 17, 1, 38, 15, 0, 3, 33, 6, 8, 52, 21, 3, 32, 35, 1, 20, 28, 23, 43, 39, 14, 25, 16, 8, 38, 16, 21, 27, 17, 37, 25, 31, 6, 29, 43, 22])] ?_ (by decide +kernel) Q hQmon hfac
  intro d hd hdvd
  have hle : d ≤ 43 := Nat.le_of_dvd (by decide) hdvd
  have hmem : d ∈ ([43] : List ℕ) := by
    have hchk : ((List.range (43 + 1)).all fun x =>
        !(decide (2 ≤ x) && (43 % x == 0) && (([43] : List ℕ).all fun y => x % y != 0))) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    by_contra hnot
    have h2 : 2 ≤ d := hd.two_le
    have hmod : 43 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := hchk d (by omega)
    rcases this with (hA | hB) | hC
    · exact hA h2
    · exact hB hmod
    · simp only [List.all_eq_false] at hC
      rcases hC with ⟨y, hy, hydiv⟩
      have hdy : y ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hydiv)
      have hy2 : 2 ≤ y := by simp at hy; omega
      rcases hd.eq_one_or_self_of_dvd y hdy with h1 | hself
      · omega
      · subst hself; exact hnot hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  subst hmem
  exact ⟨[42, 30, 31, 48, 1, 51, 2, 17, 1, 38, 15, 0, 3, 33, 6, 8, 52, 21, 3, 32, 35, 1, 20, 28, 23, 43, 39, 14, 25, 16, 8, 38, 16, 21, 27, 17, 37, 25, 31, 6, 29, 43, 22], by simp⟩

set_option maxRecDepth 4096 in
private lemma irred_Q269 (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hfac : ((X + 1) ^ 269 - X ^ 269 - 1 : Polynomial ℤ) =
      (269 : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ 1 * Q) :
    Irreducible Q := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  refine irred_of_certK 269 1 44 7 3 1 5 1
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => by norm_num)
    [1, 29370, 95223414, 86875494706, 32044603367203, 5809228810425801, 584909606696793885, 35562504087165068208, 1387324208356906845636, 36355008742070738365128, 663246383068634237960472, 8667424324192379246074350, 83034371225213402051484735, 594351288769948562052732840, 3229319906481756821272335720, 13495919292964601629875953760, 43866865331045656133582364900, 111933948857390345732351887848, 225979859013976735723804754712, 363313742739349167286314048216, 467644043689923594735718207380, 483986443066184365519493306025, 404091551264339339686529042085, 272839308270551370018526002840, 149207077500261491871504999270, 66135028946061850451153567244, 23755554536765599742852300580, 6907780492669238082406644586, 1622912284422290874782283969, 307142982456824896911482772, 46633348243948925575439764, 5649828231638346746927440, 542489272078839357679407, 40929926526665678192262, 2400699616406483875626, 108014061115531204854, 3665914932541464625, 91873052363447025, 1653979132684725, 20622377652800, 169358716400, 851916000, 2343328, 2882, 1] [3, 1, 6, 3, 4, 3, 0, 6, 5, 2, 6, 2, 5, 1, 0, 5, 3, 0, 5, 1, 4, 0, 0, 4, 3, 1, 3, 6, 2, 4, 2, 3, 0, 2, 4, 6, 2, 1, 5, 2, 0, 6, 3, 2, 1] [(2, [2, 3, 6, 0, 4, 3, 3, 3, 2, 5, 2, 0, 0, 2, 4, 1, 1, 0, 6, 2, 5, 5, 3, 3, 0, 0, 0, 0, 6, 4, 3, 5, 3, 0, 1, 5, 1, 6, 2, 1, 2, 6, 1, 6]), (11, [1, 1, 0, 6, 0, 1, 1, 2, 6, 6, 5, 4, 2, 6, 4, 3, 1, 6, 2, 4, 6, 1, 1, 1, 1, 4, 5, 2, 4, 0, 6, 2, 0, 1, 0, 4, 3, 2, 1, 5, 2, 4, 5])] ?_ (by decide +kernel) Q hQmon hfac
  intro d hd hdvd
  have hle : d ≤ 44 := Nat.le_of_dvd (by decide) hdvd
  have hmem : d ∈ ([2, 11] : List ℕ) := by
    have hchk : ((List.range (44 + 1)).all fun x =>
        !(decide (2 ≤ x) && (44 % x == 0) && (([2, 11] : List ℕ).all fun y => x % y != 0))) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    by_contra hnot
    have h2 : 2 ≤ d := hd.two_le
    have hmod : 44 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := hchk d (by omega)
    rcases this with (hA | hB) | hC
    · exact hA h2
    · exact hB hmod
    · simp only [List.all_eq_false] at hC
      rcases hC with ⟨y, hy, hydiv⟩
      have hdy : y ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hydiv)
      have hy2 : 2 ≤ y := by simp at hy; omega
      rcases hd.eq_one_or_self_of_dvd y hdy with h1 | hself
      · omega
      · subst hself; exact hnot hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact ⟨[2, 3, 6, 0, 4, 3, 3, 3, 2, 5, 2, 0, 0, 2, 4, 1, 1, 0, 6, 2, 5, 5, 3, 3, 0, 0, 0, 0, 6, 4, 3, 5, 3, 0, 1, 5, 1, 6, 2, 1, 2, 6, 1, 6], by simp⟩
  · exact ⟨[1, 1, 0, 6, 0, 1, 1, 2, 6, 6, 5, 4, 2, 6, 4, 3, 1, 6, 2, 4, 6, 1, 1, 1, 1, 4, 5, 2, 4, 0, 6, 2, 0, 1, 0, 4, 3, 2, 1, 5, 2, 4, 5], by simp⟩

set_option maxRecDepth 4096 in
private lemma irred_Q271 (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hfac : ((X + 1) ^ 271 - X ^ 271 - 1 : Polynomial ℤ) =
      (271 : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ 2 * Q) :
    Irreducible Q := by
  have : Fact (Nat.Prime 383) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine irred_of_certK 271 2 44 383 5 2 7 1
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => by norm_num)
    [45, 534534, 1095069261, 734492818878, 215156622608363, 32463337470026535, 2807566112144610648, 149980995498043983312, 5229145093037571956628, 124108478119482865453368, 2072644947089481993626475, 25011710192669437252957410, 222881733288730710769774815, 1493126408373285411986133720, 7632937960775061577552793520, 30150457994920918534829258400, 92997754501816791003194613588, 225979859013976735723804754712, 435818299526955133181623455516, 671206745060831512444207309416, 829691045256316055176274238900, 826499925851484070348673184135, 665562555023617735954283128140, 434237208937638095944978004520, 229859551824727163153399593470, 98773095179183283141333249780, 34445554078310119627135835841, 9737473706533745248693703814, 2226786622811980502608250097, 410674324858001828454679212, 60826106405150772489704040, 7196097010823578488191792, 675343787689983690172323, 49845356067127509085626, 2862372619561576928631, 126184650835900940250, 4199138922729314025, 103255554426174975, 1825080422272800, 22355350564800, 180464206000, 892807968, 2416557, 2926, 1] [137, 109, 111, 178, 154, 79, 10, 125, 134, 104, 346, 161, 144, 342, 196, 260, 148, 47, 308, 240, 23, 356, 222, 247, 146, 124, 180, 190, 113, 317, 278, 359, 208, 277, 174, 340, 23, 314, 39, 376, 199, 67, 67, 138, 1] [(2, [242, 326, 87, 376, 203, 153, 342, 0, 206, 373, 87, 239, 275, 142, 362, 19, 84, 363, 130, 72, 193, 258, 74, 273, 170, 348, 304, 130, 53, 337, 210, 142, 258, 332, 149, 97, 144, 197, 58, 130, 138, 143, 13, 112]), (11, [376, 303, 258, 185, 25, 239, 350, 324, 327, 285, 94, 210, 382, 114, 235, 329, 184, 112, 174, 176, 203, 90, 124, 261, 238, 343, 298, 202, 99, 6, 78, 235, 365, 140, 64, 47, 188, 337, 182, 293, 140, 34, 23, 247])] ?_ (by decide +kernel) Q hQmon hfac
  intro d hd hdvd
  have hle : d ≤ 44 := Nat.le_of_dvd (by decide) hdvd
  have hmem : d ∈ ([2, 11] : List ℕ) := by
    have hchk : ((List.range (44 + 1)).all fun x =>
        !(decide (2 ≤ x) && (44 % x == 0) && (([2, 11] : List ℕ).all fun y => x % y != 0))) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    by_contra hnot
    have h2 : 2 ≤ d := hd.two_le
    have hmod : 44 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := hchk d (by omega)
    rcases this with (hA | hB) | hC
    · exact hA h2
    · exact hB hmod
    · simp only [List.all_eq_false] at hC
      rcases hC with ⟨y, hy, hydiv⟩
      have hdy : y ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hydiv)
      have hy2 : 2 ≤ y := by simp at hy; omega
      rcases hd.eq_one_or_self_of_dvd y hdy with h1 | hself
      · omega
      · subst hself; exact hnot hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact ⟨[242, 326, 87, 376, 203, 153, 342, 0, 206, 373, 87, 239, 275, 142, 362, 19, 84, 363, 130, 72, 193, 258, 74, 273, 170, 348, 304, 130, 53, 337, 210, 142, 258, 332, 149, 97, 144, 197, 58, 130, 138, 143, 13, 112], by simp⟩
  · exact ⟨[376, 303, 258, 185, 25, 239, 350, 324, 327, 285, 94, 210, 382, 114, 235, 329, 184, 112, 174, 176, 203, 90, 124, 261, 238, 343, 298, 202, 99, 6, 78, 235, 365, 140, 64, 47, 188, 337, 182, 293, 140, 34, 23, 247], by simp⟩

set_option maxRecDepth 4096 in
private lemma irred_Q277 (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hfac : ((X + 1) ^ 277 - X ^ 277 - 1 : Polynomial ℤ) =
      (277 : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ 2 * Q) :
    Irreducible Q := by
  have : Fact (Nat.Prime 43) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  refine irred_of_certK 277 2 45 43 2 1 0 0
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by omega)
    [46, 583947, 1279483491, 918630374311, 288308609783760, 46651018290260354, 4331178750737856024, 248652703062546603912, 9327664220012966192904, 238488513890178261240300, 4296255180063549999665985, 56004481518368522544665505, 539916130029145946125243740, 3919456821979874206463601015, 21749769458122487290876239600, 93433468464041819131703128080, 314050862367911992061051126424, 833406923656808938891174678092, 1759414616608818870992479875972, 2973669940926252818194401759060, 4044987872402557332529976995296, 4447356743867509521400003324155, 3965669210829899941981070886540, 2875176671299209817090233151140, 1697855161318859555075498658300, 817407590104802145606204186594, 320887530097941640737002260203, 102652857197557695782400141859, 26721439473743766031299001164, 5646771966797525141251839165, 965499981454662046766678536, 132985999685244604425869496, 14672853917161867866820898, 1287671698400793984712005, 89095590431017463687625, 4807635196847825823525, 199594158853472891200, 6268219539283092600, 145745708007213600, 2440459103324000, 28368973183200, 217696342864, 1025425687, 2646567, 3060, 1] [1, 32, 0, 6, 13, 22, 42, 21, 34, 41, 30, 33, 30, 11, 10, 23, 33, 25, 1, 30, 30, 29, 0, 2, 0, 3, 23, 28, 2, 6, 35, 13, 39, 7, 24, 30, 1, 38, 0, 16, 20, 34, 0, 3, 36, 1] [(3, [7, 16, 6, 40, 32, 8, 8, 9, 2, 21, 33, 15, 5, 0, 1, 17, 32, 42, 16, 28, 13, 6, 13, 2, 11, 42, 10, 8, 42, 0, 38, 22, 42, 13, 29, 16, 2, 37, 26, 33, 12, 28, 39, 28, 34]), (5, [4, 39, 11, 23, 5, 31, 8, 1, 36, 34, 21, 5, 41, 42, 28, 17, 30, 25, 27, 39, 16, 25, 21, 17, 38, 18, 25, 35, 14, 20, 35, 33, 40, 0, 39, 20, 15, 41, 14, 11, 32, 7, 31, 15, 32])] ?_ (by decide +kernel) Q hQmon hfac
  intro d hd hdvd
  have hle : d ≤ 45 := Nat.le_of_dvd (by decide) hdvd
  have hmem : d ∈ ([3, 5] : List ℕ) := by
    have hchk : ((List.range (45 + 1)).all fun x =>
        !(decide (2 ≤ x) && (45 % x == 0) && (([3, 5] : List ℕ).all fun y => x % y != 0))) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    by_contra hnot
    have h2 : 2 ≤ d := hd.two_le
    have hmod : 45 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := hchk d (by omega)
    rcases this with (hA | hB) | hC
    · exact hA h2
    · exact hB hmod
    · simp only [List.all_eq_false] at hC
      rcases hC with ⟨y, hy, hydiv⟩
      have hdy : y ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hydiv)
      have hy2 : 2 ≤ y := by simp at hy; omega
      rcases hd.eq_one_or_self_of_dvd y hdy with h1 | hself
      · omega
      · subst hself; exact hnot hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact ⟨[7, 16, 6, 40, 32, 8, 8, 9, 2, 21, 33, 15, 5, 0, 1, 17, 32, 42, 16, 28, 13, 6, 13, 2, 11, 42, 10, 8, 42, 0, 38, 22, 42, 13, 29, 16, 2, 37, 26, 33, 12, 28, 39, 28, 34], by simp⟩
  · exact ⟨[4, 39, 11, 23, 5, 31, 8, 1, 36, 34, 21, 5, 41, 42, 28, 17, 30, 25, 27, 39, 16, 25, 21, 17, 38, 18, 25, 35, 14, 20, 35, 33, 40, 0, 39, 20, 15, 41, 14, 11, 32, 7, 31, 15, 32], by simp⟩

set_option maxRecDepth 4096 in
private lemma irred_Q281 (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hfac : ((X + 1) ^ 281 - X ^ 281 - 1 : Polynomial ℤ) =
      (281 : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ 1 * Q) :
    Irreducible Q := by
  have : Fact (Nat.Prime 499) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 29) := ⟨by norm_num⟩
  refine irred_of_certK 281 1 46 499 29 27 11 1
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => by norm_num)
    [1, 33511, 124158255, 129654327088, 54835166958872, 11419423519185094, 1323415729392122674, 92810973230096914800, 4185653834886201165852, 127107932267954467882668, 2694150889172271841495260, 41017366745847368624262060, 459135839474913112753564050, 3852093927707945115624335145, 24614883319432853405155128855, 121420452105344668180369963680, 467644043689923594735718207380, 1419860422244066660939669308380, 3426228463922436748774829232156, 6616165309643326135565187482784, 10282723161847720127614302913296, 12923495479238527668068244953721, 13185175692470160521382642148275, 10952800677530199839757243400920, 7424257569039740418102862314930, 4112383922310206143398655171314, 1862712979592929524278208242154, 689893696145529453436373423020, 208756230603436658649922977562, 51523235307132376456901235003, 10346210028542571705692930221, 1684489329346431656061013616, 221357709957183351439108375, 23343176686393880697215065, 1961290930688131100643585, 130129192996102415966400, 6743431224120905538400, 269240190152247457000, 8142469775285359800, 182546340928635200, 2950736915837200, 33149215845200, 246102164880, 1122648516, 2808774, 3151, 1] [446, 201, 212, 267, 117, 47, 251, 4, 206, 441, 350, 472, 113, 198, 121, 361, 7, 125, 259, 15, 302, 465, 11, 156, 274, 60, 403, 172, 307, 139, 269, 97, 463, 49, 60, 53, 350, 427, 414, 387, 21, 381, 17, 20, 295, 342, 1] [(2, [269, 202, 204, 272, 157, 138, 430, 317, 272, 298, 193, 222, 487, 278, 340, 454, 469, 124, 387, 358, 202, 13, 247, 195, 249, 18, 176, 127, 480, 408, 402, 422, 8, 232, 392, 34, 358, 16, 398, 91, 62, 387, 13, 478, 314, 175]), (23, [6, 79, 447, 151, 238, 95, 172, 493, 46, 97, 65, 432, 237, 276, 132, 365, 350, 42, 436, 377, 216, 317, 28, 114, 134, 144, 91, 233, 195, 312, 151, 58, 149, 400, 220, 367, 5, 90, 372, 24, 247, 156, 110, 88, 386, 255])] ?_ (by decide +kernel) Q hQmon hfac
  intro d hd hdvd
  have hle : d ≤ 46 := Nat.le_of_dvd (by decide) hdvd
  have hmem : d ∈ ([2, 23] : List ℕ) := by
    have hchk : ((List.range (46 + 1)).all fun x =>
        !(decide (2 ≤ x) && (46 % x == 0) && (([2, 23] : List ℕ).all fun y => x % y != 0))) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    by_contra hnot
    have h2 : 2 ≤ d := hd.two_le
    have hmod : 46 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := hchk d (by omega)
    rcases this with (hA | hB) | hC
    · exact hA h2
    · exact hB hmod
    · simp only [List.all_eq_false] at hC
      rcases hC with ⟨y, hy, hydiv⟩
      have hdy : y ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hydiv)
      have hy2 : 2 ≤ y := by simp at hy; omega
      rcases hd.eq_one_or_self_of_dvd y hdy with h1 | hself
      · omega
      · subst hself; exact hnot hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact ⟨[269, 202, 204, 272, 157, 138, 430, 317, 272, 298, 193, 222, 487, 278, 340, 454, 469, 124, 387, 358, 202, 13, 247, 195, 249, 18, 176, 127, 480, 408, 402, 422, 8, 232, 392, 34, 358, 16, 398, 91, 62, 387, 13, 478, 314, 175], by simp⟩
  · exact ⟨[6, 79, 447, 151, 238, 95, 172, 493, 46, 97, 65, 432, 237, 276, 132, 365, 350, 42, 436, 377, 216, 317, 28, 114, 134, 144, 91, 233, 195, 312, 151, 58, 149, 400, 220, 367, 5, 90, 372, 24, 247, 156, 110, 88, 386, 255], by simp⟩

set_option maxRecDepth 4096 in
private lemma irred_Q283 (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hfac : ((X + 1) ^ 283 - X ^ 283 - 1 : Polynomial ℤ) =
      (283 : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ 2 * Q) :
    Irreducible Q := by
  have : Fact (Nat.Prime 109) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 29) := ⟨by norm_num⟩
  refine irred_of_certK 283 2 46 109 29 27 7 1
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => by norm_num)
    [47, 636709, 1489899060, 1143315429776, 383846168712104, 66501348729372018, 6617078646960613370, 407561230271295147600, 16420641967630481496804, 451452311158596903169476, 8755990389809883484859595, 123052100237542105872786180, 1280747341693178682944152350, 10053025616213417740775703915, 60418349965880640176289861735, 281592112329416358120432468960, 1028816896117831908418580056236, 2973669940926252818194401759060, 6852456927844873497549658464312, 12671638643893150056251969246688, 18906942587913549912065008582512, 22864645847883548951197664148891, 22492358534213803242358624841175, 18048981398183568750022499688840, 11838680988468775261299158826510, 6355502425388500403434285264758, 2794069469389394286417312363231, 1005748641368783901997604628740, 296142559693247352968495386774, 71206269019969464092121931521, 13944891777600857516368732037, 2216433328087410073764491600, 284602769944950023278853625, 29352311278930919292537755, 2413896530077699816176720, 156884728004646837940800, 7969509628506524727200, 312128008052605459000, 9265569054635064600, 204022381037886400, 3240973333788400, 35801153112816, 261483550185, 1174067532, 2892618, 3197, 1] [43, 19, 52, 56, 59, 3, 79, 61, 81, 56, 74, 103, 59, 76, 31, 88, 21, 77, 58, 15, 49, 53, 53, 67, 36, 72, 32, 64, 54, 71, 29, 17, 8, 27, 33, 86, 10, 62, 34, 106, 62, 23, 47, 38, 12, 73, 1] [(2, [33, 73, 74, 99, 3, 101, 104, 107, 8, 82, 6, 62, 44, 82, 1, 16, 85, 42, 10, 9, 5, 40, 90, 44, 84, 106, 89, 41, 26, 69, 5, 33, 9, 67, 34, 15, 68, 17, 20, 49, 13, 71, 20, 87, 26, 4]), (23, [86, 99, 19, 48, 20, 26, 59, 84, 76, 43, 106, 42, 27, 58, 73, 80, 59, 49, 23, 91, 86, 0, 70, 13, 99, 43, 47, 6, 75, 74, 22, 51, 4, 90, 5, 27, 10, 49, 104, 102, 5, 11, 48, 103, 83, 49])] ?_ (by decide +kernel) Q hQmon hfac
  intro d hd hdvd
  have hle : d ≤ 46 := Nat.le_of_dvd (by decide) hdvd
  have hmem : d ∈ ([2, 23] : List ℕ) := by
    have hchk : ((List.range (46 + 1)).all fun x =>
        !(decide (2 ≤ x) && (46 % x == 0) && (([2, 23] : List ℕ).all fun y => x % y != 0))) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    by_contra hnot
    have h2 : 2 ≤ d := hd.two_le
    have hmod : 46 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := hchk d (by omega)
    rcases this with (hA | hB) | hC
    · exact hA h2
    · exact hB hmod
    · simp only [List.all_eq_false] at hC
      rcases hC with ⟨y, hy, hydiv⟩
      have hdy : y ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hydiv)
      have hy2 : 2 ≤ y := by simp at hy; omega
      rcases hd.eq_one_or_self_of_dvd y hdy with h1 | hself
      · omega
      · subst hself; exact hnot hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact ⟨[33, 73, 74, 99, 3, 101, 104, 107, 8, 82, 6, 62, 44, 82, 1, 16, 85, 42, 10, 9, 5, 40, 90, 44, 84, 106, 89, 41, 26, 69, 5, 33, 9, 67, 34, 15, 68, 17, 20, 49, 13, 71, 20, 87, 26, 4], by simp⟩
  · exact ⟨[86, 99, 19, 48, 20, 26, 59, 84, 76, 43, 106, 42, 27, 58, 73, 80, 59, 49, 23, 91, 86, 0, 70, 13, 99, 43, 47, 6, 75, 74, 22, 51, 4, 90, 5, 27, 10, 49, 104, 102, 5, 11, 48, 103, 83, 49], by simp⟩

set_option maxRecDepth 4096 in
private lemma irred_Q293 (Q : Polynomial ℤ) (hQmon : Q.Monic)
    (hfac : ((X + 1) ^ 293 - X ^ 293 - 1 : Polynomial ℤ) =
      (293 : Polynomial ℤ) * X * (X + 1) * (X ^ 2 + X + 1) ^ 1 * Q) :
    Irreducible Q := by
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  refine irred_of_certK 293 1 48 19 11 9 5 1
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => by norm_num)
    [1, 38024, 160075608, 190223180840, 91696219673100, 21801431200277190, 2889780830541591910, 232233295836251568040, 12026150739381192613654, 420254498365188928696920, 10273936945684593144733224, 180851507705653794033024546, 2346763611894793279714247085, 22888071016415210570168506995, 170524567669094606261578751775, 983875081339261000975896798120, 4447356743867509521400003324155, 15905840589832034053007070712272, 45389394158863168644115660334448, 104088460289122304033498318812080, 192990243585241517806371473076168, 290782342821311480458255942632237, 357552111551807802033056388701637, 360034205128528426161163100935956, 297684079341671077164734266924425, 202509863590840364072919652651404, 113499660645805280492619683166996, 52443610135798916867186059566322, 19977633201978680238208722194825, 6269863011920844093131774371125, 1618959812494916725171425527825, 343203440898925380192110260800, 59555480435424619182142844700, 8426897911951238632575314080, 967527252332019046736754400, 89591057617972155561400480, 6640784473183308624095920, 390428711568341240623400, 18003000673155930517800, 642106754216474316000, 17411666239587637800, 351238162782823200, 5125680275780832, 52150816759398, 351702977055, 1461569293, 3340337, 3432, 1] [18, 8, 0, 14, 13, 6, 17, 8, 15, 3, 0, 15, 11, 12, 6, 18, 13, 4, 17, 13, 9, 7, 9, 6, 8, 2, 0, 1, 10, 0, 0, 18, 18, 17, 10, 5, 4, 16, 11, 10, 1, 0, 13, 2, 10, 9, 7, 7, 1] [(2, [15, 9, 14, 7, 12, 15, 0, 10, 4, 7, 2, 16, 17, 1, 11, 6, 14, 15, 3, 9, 0, 9, 1, 3, 17, 4, 8, 18, 18, 13, 7, 15, 10, 18, 8, 2, 9, 2, 14, 5, 6, 6, 0, 18, 15, 17, 13, 2]), (3, [17, 7, 14, 9, 5, 14, 6, 16, 0, 10, 3, 15, 16, 8, 7, 2, 11, 3, 14, 13, 11, 12, 5, 14, 4, 1, 4, 12, 9, 15, 13, 10, 13, 16, 14, 18, 6, 14, 16, 2, 13, 10, 17, 0, 6, 1, 7])] ?_ (by decide +kernel) Q hQmon hfac
  intro d hd hdvd
  have hle : d ≤ 48 := Nat.le_of_dvd (by decide) hdvd
  have hmem : d ∈ ([2, 3] : List ℕ) := by
    have hchk : ((List.range (48 + 1)).all fun x =>
        !(decide (2 ≤ x) && (48 % x == 0) && (([2, 3] : List ℕ).all fun y => x % y != 0))) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    by_contra hnot
    have h2 : 2 ≤ d := hd.two_le
    have hmod : 48 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have := hchk d (by omega)
    rcases this with (hA | hB) | hC
    · exact hA h2
    · exact hB hmod
    · simp only [List.all_eq_false] at hC
      rcases hC with ⟨y, hy, hydiv⟩
      have hdy : y ∣ d := Nat.dvd_of_mod_eq_zero (by simpa using hydiv)
      have hy2 : 2 ≤ y := by simp at hy; omega
      rcases hd.eq_one_or_self_of_dvd y hdy with h1 | hself
      · omega
      · subst hself; exact hnot hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact ⟨[15, 9, 14, 7, 12, 15, 0, 10, 4, 7, 2, 16, 17, 1, 11, 6, 14, 15, 3, 9, 0, 9, 1, 3, 17, 4, 8, 18, 18, 13, 7, 15, 10, 18, 8, 2, 9, 2, 14, 5, 6, 6, 0, 18, 15, 17, 13, 2], by simp⟩
  · exact ⟨[17, 7, 14, 9, 5, 14, 6, 16, 0, 10, 3, 15, 16, 8, 7, 2, 11, 3, 14, 13, 11, 12, 5, 14, 4, 1, 4, 12, 9, 15, 13, 10, 13, 16, 14, 18, 6, 14, 16, 2, 13, 10, 17, 0, 6, 1, 7], by simp⟩

theorem proof_H1 : OMA.R_arxiv_2510_00020_R1_H2_R1.H1 := by
  intro p h300 hp h37 Q hQmon hfac
  have hmem := prime_mem_37_300 hp h37 h300
  simp only [primes37_300, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [OMA.S_arxiv_2510_00020.cyclotomicMultiplicity] using irred_Q37 Q hQmon hfac
  · simpa [OMA.S_arxiv_2510_00020.cyclotomicMultiplicity] using irred_Q41 Q hQmon hfac
  · simpa [OMA.S_arxiv_2510_00020.cyclotomicMultiplicity] using irred_Q43 Q hQmon hfac
  · simpa [OMA.S_arxiv_2510_00020.cyclotomicMultiplicity] using irred_Q47 Q hQmon hfac
  · simpa [OMA.S_arxiv_2510_00020.cyclotomicMultiplicity] using irred_Q53 Q hQmon hfac
  · simpa [OMA.S_arxiv_2510_00020.cyclotomicMultiplicity] using irred_Q59 Q hQmon hfac
  · simpa [OMA.S_arxiv_2510_00020.cyclotomicMultiplicity] using irred_Q61 Q hQmon hfac
  · simpa [OMA.S_arxiv_2510_00020.cyclotomicMultiplicity] using irred_Q67 Q hQmon hfac
  · simpa [OMA.S_arxiv_2510_00020.cyclotomicMultiplicity] using irred_Q71 Q hQmon hfac
  · simpa [OMA.S_arxiv_2510_00020.cyclotomicMultiplicity] using irred_Q73 Q hQmon hfac
  · simpa [OMA.S_arxiv_2510_00020.cyclotomicMultiplicity] using irred_Q79 Q hQmon hfac
  · simpa [OMA.S_arxiv_2510_00020.cyclotomicMultiplicity] using irred_Q83 Q hQmon hfac
  · simpa [OMA.S_arxiv_2510_00020.cyclotomicMultiplicity] using irred_Q89 Q hQmon hfac
  · simpa [OMA.S_arxiv_2510_00020.cyclotomicMultiplicity] using irred_Q97 Q hQmon hfac
  · simpa [OMA.S_arxiv_2510_00020.cyclotomicMultiplicity] using irred_Q101 Q hQmon hfac
  · simpa [OMA.S_arxiv_2510_00020.cyclotomicMultiplicity] using irred_Q103 Q hQmon hfac
  · simpa [OMA.S_arxiv_2510_00020.cyclotomicMultiplicity] using irred_Q107 Q hQmon hfac
  · simpa [OMA.S_arxiv_2510_00020.cyclotomicMultiplicity] using irred_Q109 Q hQmon hfac
  · simpa [OMA.S_arxiv_2510_00020.cyclotomicMultiplicity] using irred_Q113 Q hQmon hfac
  · simpa [OMA.S_arxiv_2510_00020.cyclotomicMultiplicity] using irred_Q127 Q hQmon hfac
  · simpa [OMA.S_arxiv_2510_00020.cyclotomicMultiplicity] using irred_Q131 Q hQmon hfac
  · simpa [OMA.S_arxiv_2510_00020.cyclotomicMultiplicity] using irred_Q137 Q hQmon hfac
  · simpa [OMA.S_arxiv_2510_00020.cyclotomicMultiplicity] using irred_Q139 Q hQmon hfac
  · simpa [OMA.S_arxiv_2510_00020.cyclotomicMultiplicity] using irred_Q149 Q hQmon hfac
  · simpa [OMA.S_arxiv_2510_00020.cyclotomicMultiplicity] using irred_Q151 Q hQmon hfac
  · simpa [OMA.S_arxiv_2510_00020.cyclotomicMultiplicity] using irred_Q157 Q hQmon hfac
  · simpa [OMA.S_arxiv_2510_00020.cyclotomicMultiplicity] using irred_Q163 Q hQmon hfac
  · simpa [OMA.S_arxiv_2510_00020.cyclotomicMultiplicity] using irred_Q167 Q hQmon hfac
  · simpa [OMA.S_arxiv_2510_00020.cyclotomicMultiplicity] using irred_Q173 Q hQmon hfac
  · simpa [OMA.S_arxiv_2510_00020.cyclotomicMultiplicity] using irred_Q179 Q hQmon hfac
  · simpa [OMA.S_arxiv_2510_00020.cyclotomicMultiplicity] using irred_Q181 Q hQmon hfac
  · simpa [OMA.S_arxiv_2510_00020.cyclotomicMultiplicity] using irred_Q191 Q hQmon hfac
  · simpa [OMA.S_arxiv_2510_00020.cyclotomicMultiplicity] using irred_Q193 Q hQmon hfac
  · simpa [OMA.S_arxiv_2510_00020.cyclotomicMultiplicity] using irred_Q197 Q hQmon hfac
  · simpa [OMA.S_arxiv_2510_00020.cyclotomicMultiplicity] using irred_Q199 Q hQmon hfac
  · simpa [OMA.S_arxiv_2510_00020.cyclotomicMultiplicity] using irred_Q211 Q hQmon hfac
  · simpa [OMA.S_arxiv_2510_00020.cyclotomicMultiplicity] using irred_Q223 Q hQmon hfac
  · simpa [OMA.S_arxiv_2510_00020.cyclotomicMultiplicity] using irred_Q227 Q hQmon hfac
  · simpa [OMA.S_arxiv_2510_00020.cyclotomicMultiplicity] using irred_Q229 Q hQmon hfac
  · simpa [OMA.S_arxiv_2510_00020.cyclotomicMultiplicity] using irred_Q233 Q hQmon hfac
  · simpa [OMA.S_arxiv_2510_00020.cyclotomicMultiplicity] using irred_Q239 Q hQmon hfac
  · simpa [OMA.S_arxiv_2510_00020.cyclotomicMultiplicity] using irred_Q241 Q hQmon hfac
  · simpa [OMA.S_arxiv_2510_00020.cyclotomicMultiplicity] using irred_Q251 Q hQmon hfac
  · simpa [OMA.S_arxiv_2510_00020.cyclotomicMultiplicity] using irred_Q257 Q hQmon hfac
  · simpa [OMA.S_arxiv_2510_00020.cyclotomicMultiplicity] using irred_Q263 Q hQmon hfac
  · simpa [OMA.S_arxiv_2510_00020.cyclotomicMultiplicity] using irred_Q269 Q hQmon hfac
  · simpa [OMA.S_arxiv_2510_00020.cyclotomicMultiplicity] using irred_Q271 Q hQmon hfac
  · simpa [OMA.S_arxiv_2510_00020.cyclotomicMultiplicity] using irred_Q277 Q hQmon hfac
  · simpa [OMA.S_arxiv_2510_00020.cyclotomicMultiplicity] using irred_Q281 Q hQmon hfac
  · simpa [OMA.S_arxiv_2510_00020.cyclotomicMultiplicity] using irred_Q283 Q hQmon hfac
  · simpa [OMA.S_arxiv_2510_00020.cyclotomicMultiplicity] using irred_Q293 Q hQmon hfac

end OMA.P_arxiv_2510_00020_R1_H2_R1_H1

theorem OMA.solution : OMA.R_arxiv_2510_00020_R1_H2_R1.H1 :=
  OMA.P_arxiv_2510_00020_R1_H2_R1_H1.proof_H1
