import OMAReductions.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1

-- Credit: @Pampasgras
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a246133.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H3.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.lean

/-!
# Three-digit top-right corner exclusion (`#375570.H2`)

For every prime `q ≥ 5` and odd three-digit cofactor `q^2 < c < q^3` with `¬ q ∣ c`,
`2 * d_i < q`, and `S = (q/2 - d2) + (q/2 - d1) + (q/2 - d0) ≤ 12`, we prove
`¬ Nat.centralBinom c ≡ 2 [MOD q ^ 3]`.

Proof outline:
1. Granville's mod-`q^2` congruence (`granville_step_mod_q2`), proved elementarily from the
   factorial block decomposition `factorial_split` and `∑_{k=1}^{q-1} k⁻¹ = 0` in `ZMod q`,
   immediately implies Lucas's congruence modulo `q` as well as the mod-`q^2` carry factors.
2. Combining reflection modulo `q` with `Odd c` forces `h % 2 ≠ S % 2` and `q ∣ Dn3 a b e`
   for the sorted triple `0 ≤ a ≤ b ≤ e` (`a + b + e = S ≤ 12`, 102 unordered triples).
3. Morley's congruence `C(2h, h) = (-16)^h` in `ZMod (q^2)`, the exact `ℕ` ratio identity
   `C(2(h-j), h-j) * P4 q j = C(2h, h) * P1 q j`, and Lehmer's congruence
   `q * H_h = -2 * (2^(q-1) - 1)` in `ZMod (q^2)` give a closed-form mod-`q^2` congruence
   depending only on `2^(q-1) mod q^2` and `DnegNat ((2*m)!) j_i` (with `m = max j2 (max j1 j0)`,
   `2*m < q`). This refutes 478 of the 485 ordered `(q, j2, j1, j0)` candidates.
4. The remaining 7 small candidates (`q ∈ {7, 17, 19, 31, 41}`) are refuted modulo `q^3` via
   a binary-tree `q`-stripped factorial check (`facStripRange`).
5. All 102 factorizations, 127 Lucas primality certificates (for primes `> 20000`), and all
   485 ordered candidate checks are verified by `decide +kernel`.
-/

namespace ThreeDigitTopRight

open Nat Finset

/-- Exact central binomial coefficient by its recurrence. -/
def cb : ℕ → ℕ :=
  Nat.rec 1 (fun k c => Nat.div (Nat.mul c (Nat.add (Nat.mul 4 k) 2)) (Nat.succ k))

/-- Modular exponentiation `acc * b ^ e % m` by repeated squaring, with fuel. -/
def powMod (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc % m
  | fuel + 1, b, e, acc =>
    if e = 0 then acc % m
    else powMod m fuel (b * b % m) (e / 2) (if e % 2 = 1 then acc * b % m else acc)

/-- Lucas primality certificate check (`fs` is the factorization of `p - 1`). -/
def lucasOK (p a : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  decide (2 ≤ p) && decide (p < 2 ^ 64) && ((fs.map fun x => x.1 ^ x.2).prod == p - 1) &&
    (powMod p 64 a (p - 1) 1 == 1) && fs.all (fun x => powMod p 64 a ((p - 1) / x.1) 1 != 1)

/-- Trial-division check for odd `p ≤ 20000` (75 steps reaches `d = 153`, `153^2 = 23409 > 20000`). -/
def noDivFrom (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    if d * d > p then true
    else if p % d == 0 then false
    else noDivFrom p fuel (d + 2)

/-- Fast structural primality check for `p ≤ 20000`. -/
def isPrimeSmall (p : ℕ) : Bool :=
  decide (p ≤ 20000) && (p == 2 || (decide (3 ≤ p) && p % 2 == 1 && noDivFrom p 75 3))

/-- Fast primality check using `isPrimeSmall` or lookup in certified prime list. -/
def isKnownPrime (known : List ℕ) (p : ℕ) : Bool :=
  isPrimeSmall p || known.elem p

/-- Verify a chain of Lucas primality certificates in increasing order of `p`. -/
def certsOK : List ℕ → List (ℕ × ℕ × List (ℕ × ℕ)) → Bool
  | _, [] => true
  | known, (p, a, fs) :: rest =>
    if lucasOK p a fs && fs.all (fun x => isKnownPrime known x.1) then
      certsOK (p :: known) rest
    else false

/-- The number that `q` must divide when `C(2c, c) ≡ 2 [MOD q]` for odd 3-digit `c` with deficits `(a, b, e)`. -/
def Dn3 (a b e : ℕ) : ℕ :=
  let S := a + b + e
  let P := cb a * cb b * cb e
  if S % 2 = 0 then 2 * 16 ^ S + P else 2 * 16 ^ S - P

/-- Exact sum `∑_{k = a}^{a + n - 1} Lm / k`. -/
def sumDiv (Lm a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumDiv Lm a n + Lm / (a + n)

def DnegNat (Lm j : ℕ) : ℕ := sumDiv Lm (j + 1) j

/-- Strip up to two factors of `q` from a single integer `a` modulo `M`. -/
def facStripOne (q M a : ℕ) : ℕ × ℕ :=
  if a % (q * q) = 0 then (2, (a / (q * q)) % M)
  else if a % q = 0 then (1, (a / q) % M)
  else (0, a % M)

/-- Binary-tree `q`-stripped factorial product over `[a, a + n)` modulo `M`. -/
def facStripRange (q M : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, a, 1 => facStripOne q M a
  | 0, _, _ => (0, 1)
  | _ + 1, _, 0 => (0, 1)
  | _ + 1, a, 1 => facStripOne q M a
  | fuel + 1, a, n =>
    let half := n / 2
    let p1 := facStripRange q M fuel a half
    let p2 := facStripRange q M fuel (a + half) (n - half)
    (p1.1 + p2.1, (p1.2 * p2.2) % M)

/-- Mod-`q^2` refutation test for an ordered `(q, j2, j1, j0)` candidate (`true` means refuted). -/
def mod2Refuted (q j2 j1 j0 : ℕ) : Bool :=
  let S := j2 + j1 + j0
  let h := q / 2
  let P := cb j2 * cb j1 * cb j0
  let m := max j2 (max j1 j0)
  let Lm := (2 * m).factorial
  let dn2 := DnegNat Lm j2
  let dn1 := DnegNat Lm j1
  let dn0 := DnegNat Lm j0
  let M := q * q
  let r2 := powMod M 64 2 (q - 1) 1
  let posPart := Lm + 2 * Lm * r2 + 4 * (j1 + j2) * Lm + q * (2 * j2 * dn1 + 2 * j1 * dn0)
  let negPart := 2 * Lm + 4 * (j1 + j2) * Lm * r2 + q * dn2
  let pow16 := powMod M 64 16 S 1
  if h % 2 = 0 then
    (2 * Lm * pow16 + P * negPart) % M != (P * posPart) % M
  else
    (2 * Lm * pow16 + P * posPart) % M != (P * negPart) % M

/-- Mod-`q^3` refutation test via `facStripRange` for small survivors (`true` means refuted). -/
def mod3Refuted (q j2 j1 j0 : ℕ) : Bool :=
  let h := q / 2
  let c := (h - j2) * q * q + (h - j1) * q + (h - j0)
  let M := q * q * q
  decide (2 * c < 2 ^ 18) &&
    let p1 := facStripRange q M 18 1 c
    let p2 := facStripRange q M 18 1 (2 * c)
    (2 * p1.1 == p2.1) && ((2 * p1.2 * p1.2) % M != p2.2 % M)

/-- Combined refutation check for one ordered `(q, j2, j1, j0)` triple (`true` means impossible). -/
def checkOrdered (q j2 j1 j0 : ℕ) : Bool :=
  let h := q / 2
  decide (h ≤ j2 ∨ h < j1 ∨ h ≤ j0) ||
    (decide (q < 2 ^ 64) && (mod2Refuted q j2 j1 j0 || mod3Refuted q j2 j1 j0))

def tripleEntryOK (certPrimes : List ℕ) (a b e : ℕ) (fs : List ℕ) : Bool :=
  (fs.prod == Dn3 a b e) &&
    fs.all fun q =>
      isKnownPrime certPrimes q &&
        (decide (q < 5) || decide ((q / 2) % 2 == (a + b + e) % 2) ||
          [(a, b, e), (a, e, b), (b, a, e), (b, e, a), (e, a, b), (e, b, a)].all
            fun t => checkOrdered q t.1 t.2.1 t.2.2)

def certList : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (20107, 2, [(2, 1), (3, 2), (1117, 1)]),
  (21001, 11, [(2, 3), (3, 1), (5, 3), (7, 1)]),
  (21179, 2, [(2, 1), (10589, 1)]),
  (22369, 11, [(2, 5), (3, 1), (233, 1)]),
  (23813, 2, [(2, 2), (5953, 1)]),
  (24001, 14, [(2, 6), (3, 1), (5, 3)]),
  (24239, 13, [(2, 1), (12119, 1)]),
  (25873, 10, [(2, 4), (3, 1), (7, 2), (11, 1)]),
  (26317, 6, [(2, 2), (3, 2), (17, 1), (43, 1)]),
  (26669, 2, [(2, 2), (59, 1), (113, 1)]),
  (26801, 3, [(2, 4), (5, 2), (67, 1)]),
  (29483, 2, [(2, 1), (14741, 1)]),
  (30313, 5, [(2, 3), (3, 2), (421, 1)]),
  (34693, 6, [(2, 2), (3, 1), (7, 2), (59, 1)]),
  (37447, 3, [(2, 1), (3, 1), (79, 2)]),
  (38371, 10, [(2, 1), (3, 1), (5, 1), (1279, 1)]),
  (38699, 2, [(2, 1), (11, 1), (1759, 1)]),
  (39383, 5, [(2, 1), (7, 1), (29, 1), (97, 1)]),
  (39569, 3, [(2, 4), (2473, 1)]),
  (40289, 3, [(2, 5), (1259, 1)]),
  (42359, 7, [(2, 1), (21179, 1)]),
  (43691, 6, [(2, 1), (5, 1), (17, 1), (257, 1)]),
  (49757, 2, [(2, 2), (7, 1), (1777, 1)]),
  (52511, 7, [(2, 1), (5, 1), (59, 1), (89, 1)]),
  (53149, 6, [(2, 2), (3, 1), (43, 1), (103, 1)]),
  (56237, 2, [(2, 2), (17, 1), (827, 1)]),
  (59659, 3, [(2, 1), (3, 1), (61, 1), (163, 1)]),
  (63913, 13, [(2, 3), (3, 1), (2663, 1)]),
  (78809, 3, [(2, 3), (9851, 1)]),
  (79139, 2, [(2, 1), (39569, 1)]),
  (79337, 3, [(2, 3), (47, 1), (211, 1)]),
  (79801, 23, [(2, 3), (3, 1), (5, 2), (7, 1), (19, 1)]),
  (84719, 13, [(2, 1), (42359, 1)]),
  (87211, 13, [(2, 1), (3, 3), (5, 1), (17, 1), (19, 1)]),
  (88729, 17, [(2, 3), (3, 1), (3697, 1)]),
  (92557, 2, [(2, 2), (3, 3), (857, 1)]),
  (120431, 11, [(2, 1), (5, 1), (12043, 1)]),
  (128291, 2, [(2, 1), (5, 1), (12829, 1)]),
  (133337, 3, [(2, 3), (7, 1), (2381, 1)]),
  (135301, 10, [(2, 2), (3, 1), (5, 2), (11, 1), (41, 1)]),
  (136193, 3, [(2, 10), (7, 1), (19, 1)]),
  (179737, 5, [(2, 3), (3, 1), (7489, 1)]),
  (253273, 7, [(2, 3), (3, 1), (61, 1), (173, 1)]),
  (253343, 5, [(2, 1), (197, 1), (643, 1)]),
  (290869, 2, [(2, 2), (3, 1), (24239, 1)]),
  (300229, 7, [(2, 2), (3, 1), (127, 1), (197, 1)]),
  (349529, 3, [(2, 3), (43691, 1)]),
  (431521, 7, [(2, 5), (3, 1), (5, 1), (29, 1), (31, 1)]),
  (472597, 2, [(2, 2), (3, 1), (39383, 1)]),
  (481067, 2, [(2, 1), (17, 1), (14149, 1)]),
  (577009, 14, [(2, 4), (3, 2), (4007, 1)]),
  (594023, 5, [(2, 1), (11, 1), (13, 1), (31, 1), (67, 1)]),
  (699059, 2, [(2, 1), (349529, 1)]),
  (723319, 15, [(2, 1), (3, 1), (29, 1), (4157, 1)]),
  (789511, 7, [(2, 1), (3, 1), (5, 1), (26317, 1)]),
  (876433, 7, [(2, 4), (3, 1), (19, 1), (31, 2)]),
  (967721, 3, [(2, 3), (5, 1), (13, 1), (1861, 1)]),
  (1029251, 2, [(2, 1), (5, 3), (23, 1), (179, 1)]),
  (1082399, 13, [(2, 1), (37, 1), (14627, 1)]),
  (1085003, 2, [(2, 1), (23, 1), (103, 1), (229, 1)]),
  (1318157, 2, [(2, 2), (7, 1), (179, 1), (263, 1)]),
  (1398113, 3, [(2, 5), (43691, 1)]),
  (1447217, 3, [(2, 4), (29, 1), (3119, 1)]),
  (1503787, 5, [(2, 1), (3, 1), (17, 1), (23, 1), (641, 1)]),
  (1620961, 7, [(2, 5), (3, 1), (5, 1), (11, 1), (307, 1)]),
  (1671227, 2, [(2, 1), (23, 1), (47, 1), (773, 1)]),
  (1935443, 2, [(2, 1), (967721, 1)]),
  (2042923, 5, [(2, 1), (3, 1), (7, 1), (127, 1), (383, 1)]),
  (2251057, 11, [(2, 4), (3, 1), (23, 1), (2039, 1)]),
  (2485507, 2, [(2, 1), (3, 1), (61, 1), (6791, 1)]),
  (2485727, 5, [(2, 1), (281, 1), (4423, 1)]),
  (2684347, 2, [(2, 1), (3, 1), (7, 1), (63913, 1)]),
  (2949841, 13, [(2, 4), (3, 2), (5, 1), (17, 1), (241, 1)]),
  (3139597, 2, [(2, 2), (3, 2), (87211, 1)]),
  (3466763, 2, [(2, 1), (13, 1), (133337, 1)]),
  (4709401, 13, [(2, 3), (3, 1), (5, 2), (47, 1), (167, 1)]),
  (6684773, 2, [(2, 2), (127, 1), (13159, 1)]),
  (7155961, 11, [(2, 3), (3, 1), (5, 1), (7, 2), (1217, 1)]),
  (8659207, 3, [(2, 1), (3, 2), (481067, 1)]),
  (17978839, 7, [(2, 1), (3, 1), (659, 1), (4547, 1)]),
  (38412229, 2, [(2, 2), (3, 1), (173, 1), (18503, 1)]),
  (44901851, 2, [(2, 1), (5, 2), (7, 1), (128291, 1)]),
  (67108633, 5, [(2, 3), (3, 1), (71, 1), (39383, 1)]),
  (90485359, 6, [(2, 1), (3, 1), (23, 1), (601, 1), (1091, 1)]),
  (95064121, 7, [(2, 3), (3, 2), (5, 1), (347, 1), (761, 1)]),
  (107964617, 3, [(2, 3), (389, 1), (34693, 1)]),
  (110936417, 3, [(2, 5), (3466763, 1)]),
  (138547313, 3, [(2, 4), (8659207, 1)]),
  (156653479, 3, [(2, 1), (3, 2), (31, 1), (53, 1), (5297, 1)]),
  (195225761, 3, [(2, 5), (5, 1), (19, 1), (149, 1), (431, 1)]),
  (226051249, 11, [(2, 4), (3, 1), (4709401, 1)]),
  (241925899, 10, [(2, 1), (3, 1), (19, 1), (503, 1), (4219, 1)]),
  (277094627, 2, [(2, 1), (138547313, 1)]),
  (288495811, 3, [(2, 1), (3, 3), (5, 1), (19, 1), (56237, 1)]),
  (348029317, 5, [(2, 2), (3, 2), (2017, 1), (4793, 1)]),
  (359214809, 3, [(2, 3), (44901851, 1)]),
  (480976213, 5, [(2, 2), (3, 1), (223, 1), (179737, 1)]),
  (875407361, 3, [(2, 11), (5, 1), (53, 1), (1613, 1)]),
  (885275137, 5, [(2, 9), (3, 3), (17, 1), (3767, 1)]),
  (931937599, 3, [(2, 1), (3, 2), (23, 1), (2251057, 1)]),
  (1073742517, 6, [(2, 2), (3, 2), (7, 1), (11, 1), (19, 2), (29, 1), (37, 1)]),
  (1402438327, 6, [(2, 1), (3, 1), (31, 1), (89, 1), (84719, 1)]),
  (1416953491, 2, [(2, 1), (3, 1), (5, 1), (103, 1), (139, 1), (3299, 1)]),
  (1561806089, 3, [(2, 3), (195225761, 1)]),
  (1618118653, 2, [(2, 2), (3, 1), (227, 1), (594023, 1)]),
  (1628736463, 3, [(2, 1), (3, 2), (90485359, 1)]),
  (1773919969, 14, [(2, 5), (3, 1), (919, 1), (20107, 1)]),
  (2768025499, 2, [(2, 1), (3, 1), (7, 1), (43, 1), (293, 1), (5231, 1)]),
  (4294966981, 6, [(2, 2), (3, 1), (5, 1), (269, 1), (281, 1), (947, 1)]),
  (7688892451, 7, [(2, 1), (3, 1), (5, 2), (19, 1), (89, 1), (30313, 1)]),
  (7825705507, 2, [(2, 1), (3, 2), (17, 1), (29, 1), (41, 1), (137, 1), (157, 1)]),
  (15820311083, 2, [(2, 1), (61, 1), (67, 1), (1935443, 1)]),
  (30972158561, 6, [(2, 5), (5, 1), (7, 1), (17, 1), (59, 1), (79, 1), (349, 1)]),
  (34359731933, 2, [(2, 2), (14887, 1), (577009, 1)]),
  (34630287337, 5, [(2, 3), (3, 2), (480976213, 1)]),
  (35325674849, 3, [(2, 5), (11927, 1), (92557, 1)]),
  (81445305311, 13, [(2, 1), (5, 1), (89, 1), (4091, 1), (22369, 1)]),
  (82884268811, 6, [(2, 1), (5, 1), (7, 2), (193, 1), (876433, 1)]),
  (107927521837, 2, [(2, 2), (3, 1), (29, 1), (1033, 1), (300229, 1)]),
  (137438955551, 7, [(2, 1), (5, 2), (13, 1), (2683, 1), (78809, 1)]),
  (169155633923, 2, [(2, 1), (11, 1), (7688892451, 1)]),
  (219902324783, 5, [(2, 1), (7, 1), (71, 1), (89, 1), (2485727, 1)]),
  (445371799709, 2, [(2, 2), (11, 1), (563, 1), (17978839, 1)]),
  (11728124049869, 2, [(2, 2), (83, 1), (35325674849, 1)]),
  (35184372113087, 7, [(2, 1), (7, 1), (1503787, 1), (1671227, 1)]),
  (35184372125297, 3, [(2, 4), (71, 1), (30972158561, 1)]),
  (70368744235579, 2, [(2, 1), (3, 1), (19, 1), (223, 1), (2768025499, 1)]),
]
def tripleFacs : List (ℕ × ℕ × ℕ × List ℕ) := [
  (0, 0, 0, [3]),
  (0, 0, 1, [2, 3, 5]),
  (0, 0, 2, [2, 7, 37]),
  (0, 1, 1, [2, 2, 3, 43]),
  (0, 0, 3, [2, 2, 3, 3, 227]),
  (0, 1, 2, [2, 2, 5, 409]),
  (1, 1, 1, [2, 2, 2, 3, 11, 31]),
  (0, 0, 4, [2, 3, 11, 1987]),
  (0, 1, 3, [2, 2, 2, 3, 3, 3, 607]),
  (0, 2, 2, [2, 2, 73, 449]),
  (1, 1, 2, [2, 2, 2, 7, 2341]),
  (0, 0, 5, [2, 2, 5, 5, 13, 1613]),
  (0, 1, 4, [2, 2, 3, 37, 4723]),
  (0, 2, 3, [2, 2, 2, 7, 37447]),
  (1, 1, 3, [2, 2, 2, 2, 3, 3, 14563]),
  (1, 2, 2, [2, 2, 2, 5, 103, 509]),
  (0, 0, 6, [2, 2, 823, 10193]),
  (0, 1, 5, [2, 2, 2, 53, 79139]),
  (0, 2, 4, [2, 2, 313, 26801]),
  (0, 3, 3, [2, 2, 2, 2, 3, 699059]),
  (1, 1, 4, [2, 2, 2, 3, 1398113]),
  (1, 2, 3, [2, 2, 2, 2, 67, 113, 277]),
  (2, 2, 2, [2, 2, 2, 31, 135301]),
  (0, 0, 7, [2, 2, 2, 5, 17, 789511]),
  (0, 1, 6, [2, 2, 2, 67108633]),
  (0, 2, 5, [2, 2, 2, 5, 5, 2684347]),
  (0, 3, 4, [2, 2, 2, 3, 3, 3, 2485507]),
  (1, 1, 5, [2, 2, 2, 2, 31, 1082399]),
  (1, 2, 4, [2, 2, 2, 41, 53, 89, 347]),
  (1, 3, 3, [2, 2, 2, 2, 2, 3, 1367, 4091]),
  (2, 2, 3, [2, 2, 2, 2, 71, 472597]),
  (0, 0, 8, [2, 19, 226051249]),
  (0, 1, 7, [2, 2, 2, 2, 8999, 59659]),
  (0, 2, 6, [2, 2, 2, 1073742517]),
  (0, 3, 5, [2, 2, 2, 2, 13873, 38699]),
  (0, 4, 4, [2, 2, 3, 73, 379, 25873]),
  (1, 1, 6, [2, 2, 2, 2, 131, 211, 19423]),
  (1, 2, 5, [2, 2, 2, 2, 13, 17, 1297, 1873]),
  (1, 3, 4, [2, 2, 2, 2, 3, 3, 19, 3139597]),
  (2, 2, 4, [2, 2, 2, 29, 919, 40289]),
  (2, 3, 3, [2, 2, 2, 2, 2, 7, 13, 2949841]),
  (0, 0, 9, [2, 2, 3, 3, 37, 53, 73, 26669]),
  (0, 1, 8, [2, 2, 34359731933]),
  (0, 2, 7, [2, 2, 2, 2, 5, 257, 6684773]),
  (0, 3, 6, [2, 2, 2, 2, 31, 277094627]),
  (0, 4, 5, [2, 2, 2, 11, 1561806089]),
  (1, 1, 7, [2, 2, 2, 2, 2, 1171, 1223, 2999]),
  (1, 2, 6, [2, 2, 2, 2, 463, 773, 24001]),
  (1, 3, 5, [2, 2, 2, 2, 2, 4294966981]),
  (1, 4, 4, [2, 2, 2, 3, 31, 43, 1409, 3049]),
  (2, 2, 5, [2, 2, 2, 2, 5, 5, 16361, 21001]),
  (2, 3, 4, [2, 2, 2, 2, 11, 13, 19, 29, 41, 2659]),
  (3, 3, 3, [2, 2, 2, 2, 2, 2, 3, 157, 283, 16111]),
  (0, 0, 10, [2, 2, 3, 3, 3, 23, 885275137]),
  (0, 1, 9, [2, 2, 2, 3, 3, 7, 7, 12527, 49757]),
  (0, 2, 8, [2, 2, 7, 421, 1549, 120431]),
  (0, 3, 7, [2, 2, 2, 2, 2, 37, 1409, 1318157]),
  (0, 4, 6, [2, 2, 2, 253343, 1085003]),
  (0, 5, 5, [2, 2, 2, 2, 19, 67, 107964617]),
  (1, 1, 8, [2, 2, 2, 179, 251, 1129, 5419]),
  (1, 2, 7, [2, 2, 2, 2, 2, 7, 7, 1402438327]),
  (1, 3, 6, [2, 2, 2, 2, 2, 103, 12553, 53149]),
  (1, 4, 5, [2, 2, 2, 2, 157, 875407361]),
  (2, 2, 6, [2, 2, 2, 2, 137438955551]),
  (2, 3, 5, [2, 2, 2, 2, 2, 1789, 38412229]),
  (2, 4, 4, [2, 2, 2, 13, 127, 4339, 38371]),
  (3, 3, 4, [2, 2, 2, 2, 2, 3, 29, 73, 367, 29483]),
  (0, 0, 11, [2, 2, 2, 5, 5, 1123, 156653479]),
  (0, 1, 10, [2, 2, 2, 3, 3, 5, 349, 5333, 52511]),
  (0, 2, 9, [2, 2, 2, 43, 14293, 7155961]),
  (0, 3, 8, [2, 2, 2, 12637, 348029317]),
  (0, 4, 7, [2, 2, 2, 2, 139, 15820311083]),
  (0, 5, 6, [2, 2, 2, 2, 13, 169155633923]),
  (1, 1, 9, [2, 2, 2, 2, 3, 3, 3, 81445305311]),
  (1, 2, 8, [2, 2, 2, 127, 34630287337]),
  (1, 3, 7, [2, 2, 2, 2, 2, 2, 5783, 95064121]),
  (1, 4, 6, [2, 2, 2, 2, 281, 7825705507]),
  (1, 5, 5, [2, 2, 2, 2, 2, 23, 31, 127, 149, 227, 359]),
  (2, 2, 7, [2, 2, 2, 2, 2, 5, 219902324783]),
  (2, 3, 6, [2, 2, 2, 2, 2, 107, 23813, 431521]),
  (2, 4, 5, [2, 2, 2, 2, 17, 79801, 1620961]),
  (3, 3, 5, [2, 2, 2, 2, 2, 2, 43, 103, 6263, 19819]),
  (3, 4, 4, [2, 2, 2, 2, 3, 3, 151, 1618118653]),
  (0, 0, 12, [2, 2, 3, 3, 9601, 1628736463]),
  (0, 1, 11, [2, 2, 2, 2, 79, 445371799709]),
  (0, 2, 10, [2, 2, 2, 290869, 241925899]),
  (0, 3, 9, [2, 2, 2, 2, 3, 11728124049869]),
  (0, 4, 8, [2, 2, 79337, 1773919969]),
  (0, 5, 7, [2, 2, 2, 2, 2, 347, 457, 110936417]),
  (0, 6, 6, [2, 2, 2, 2, 251, 136193, 1029251]),
  (1, 1, 10, [2, 2, 2, 2, 3, 3, 31, 89, 1416953491]),
  (1, 2, 9, [2, 2, 2, 2, 35184372125297]),
  (1, 3, 8, [2, 2, 2, 2, 23, 239, 8849, 723319]),
  (1, 4, 7, [2, 2, 2, 2, 2, 163, 107927521837]),
  (1, 5, 6, [2, 2, 2, 2, 2, 17, 17, 211, 288495811]),
  (2, 2, 8, [2, 2, 2, 70368744235579]),
  (2, 3, 7, [2, 2, 2, 2, 2, 2, 17, 253273, 2042923]),
  (2, 4, 6, [2, 2, 2, 2, 35184372113087]),
  (2, 5, 5, [2, 2, 2, 2, 2, 43, 439, 931937599]),
  (3, 3, 6, [2, 2, 2, 2, 2, 2, 47, 521, 359214809]),
  (3, 4, 5, [2, 2, 2, 2, 2, 137, 88729, 1447217]),
  (4, 4, 4, [2, 2, 2, 3, 283, 82884268811]),
]

def certPrimes : List ℕ := certList.map Prod.fst

def covOK : Bool :=
  (List.range 13).all (fun a =>
    (List.range 13).all (fun b =>
      (List.range 13).all (fun e =>
        decide (¬ (a ≤ b ∧ b ≤ e ∧ a + b + e ≤ 12)) ||
          tripleFacs.any (fun t => t.1 == a && t.2.1 == b && t.2.2.1 == e))))

def triplesOK : Bool :=
  tripleFacs.all (fun t => tripleEntryOK certPrimes t.1 t.2.1 t.2.2.1 t.2.2.2)

set_option maxHeartbeats 0 in
def certsProof : PLift (certsOK [] certList = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def covProof : PLift (covOK = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def triplesProof : PLift (triplesOK = true) := ⟨by decide +kernel⟩

/-! ### Correctness of computational helpers -/

lemma cb_eq : ∀ d, cb d = Nat.centralBinom d := by
  intro d
  induction d with
  | zero => rfl
  | succ k ih =>
    have h : cb (k + 1) = cb k * (4 * k + 2) / (k + 1) := rfl
    rw [h, ih]
    apply Nat.div_eq_of_eq_mul_left (Nat.succ_pos k)
    have := Nat.succ_mul_centralBinom_succ k
    rw [mul_comm (Nat.centralBinom (k + 1)), this]
    ring

lemma powMod_eq (m : ℕ) : ∀ fuel b e acc, e < 2 ^ fuel →
    powMod m fuel b e acc = acc * b ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e acc he
    have : e = 0 := by simpa using he
    subst this; simp [powMod]
  | succ f ih =>
    intro b e acc he
    by_cases h0 : e = 0
    · subst h0; simp [powMod]
    · simp only [powMod, h0, if_false]
      rw [ih _ _ _ (by rw [pow_succ] at he; omega)]
      have he' : b ^ e = (b * b) ^ (e / 2) * b ^ (e % 2) := by
        rw [← pow_two, ← pow_mul, ← pow_add]; congr 1; omega
      have hsq : (b * b % m) ^ (e / 2) ≡ (b * b) ^ (e / 2) [MOD m] := (Nat.mod_modEq _ _).pow _
      rw [he']
      split_ifs with h1
      · rw [h1, pow_one]
        have := (Nat.mod_modEq (acc * b) m).mul hsq
        calc acc * b % m * (b * b % m) ^ (e / 2) % m = acc * b * (b * b) ^ (e / 2) % m := this
          _ = acc * ((b * b) ^ (e / 2) * b) % m := by ring_nf
      · have h1' : e % 2 = 0 := by omega
        rw [h1', pow_zero, mul_one]
        exact (Nat.ModEq.refl acc).mul hsq

lemma prime_of_lucasOK (p a : ℕ) (fs : List (ℕ × ℕ)) (h : lucasOK p a fs = true)
    (hfs : ∀ x ∈ fs, x.1.Prime) : p.Prime := by
  simp only [lucasOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨h2, hbig⟩, hprod⟩, hpow⟩, hall⟩ := h
  have : Fact (1 < p) := ⟨h2⟩
  have hpm : ∀ k, k ≤ p - 1 → powMod p 64 a k 1 = a ^ k % p := fun k hk => by
    rw [powMod_eq p 64 a k 1 (by omega), one_mul]
  apply lucas_primality p (a : ZMod p)
  · have h1 : a ^ (p - 1) % p = 1 := by rw [← hpm _ le_rfl]; exact hpow
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, h1, Nat.cast_one]
  · intro q hq hqd heq
    rw [← hprod] at hqd
    obtain ⟨y, hy, hqy⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have hqx : q = x.1 := (Nat.prime_dvd_prime_iff_eq hq (hfs x hx)).mp (hq.dvd_of_dvd_pow hqy)
    subst hqx
    apply hall x hx
    rw [hpm _ (Nat.div_le_self _ _)]
    have := congrArg ZMod.val heq
    rwa [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_one] at this

lemma noDivFrom_sound (p : ℕ) : ∀ fuel d, d % 2 = 1 → p < (d + 2 * fuel) * (d + 2 * fuel) →
    noDivFrom p fuel d = true → ∀ k, d ≤ k → k * k ≤ p → k % 2 = 1 → ¬ k ∣ p := by
  intro fuel
  induction fuel with
  | zero =>
    intro d _ hlt _ k hdk hkk _ _
    have h1 : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
    simp only [mul_zero, add_zero] at hlt
    omega
  | succ f ih =>
    intro d hdodd hlt hnd k hdk hkk hkodd hdvd
    rw [noDivFrom] at hnd
    by_cases hgt : d * d > p
    · have h1 : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · simp only [hgt, if_false] at hnd
      by_cases hzero : p % d = 0
      · simp [hzero] at hnd
      · have hne : (p % d == 0) = false := by simp [hzero]
        simp only [hne] at hnd
        by_cases hkd : k = d
        · subst hkd; exact hzero (Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih (d + 2) (by omega) (by convert hlt using 2 <;> omega) hnd k (by omega) hkk hkodd hdvd

lemma prime_of_isPrimeSmall {p : ℕ} (h : isPrimeSmall p = true) : p.Prime := by
  simp only [isPrimeSmall, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨hle, rfl | ⟨⟨h3, hodd⟩, hnd⟩⟩ := h
  · exact Nat.prime_two
  · rw [Nat.prime_def_lt]
    refine ⟨by omega, fun a ha hdvd => ?_⟩
    by_contra ha1
    have ha2 : 2 ≤ a := by
      have ha0 : a ≠ 0 := by rintro rfl; simp at hdvd; omega
      omega
    set b := p / a
    have hab : a * b = p := Nat.mul_div_cancel' hdvd
    have hb2 : 2 ≤ b := by
      by_contra hb
      have hb0 : b ≠ 0 := by intro h0; rw [h0, mul_zero] at hab; omega
      have hb1 : b ≠ 1 := by intro h1; rw [h1, mul_one] at hab; omega
      exact hb (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero hb0) (Ne.symm hb1)))
    set k := min a b
    have hk2 : 2 ≤ k := le_min ha2 hb2
    have hkdvd : k ∣ p := by
      rcases le_total a b with h | h
      · rw [show k = a from min_eq_left h]; exact hdvd
      · rw [show k = b from min_eq_right h]; exact ⟨a, by rw [mul_comm, hab]⟩
    have hkk : k * k ≤ p := by
      rw [← hab]; exact Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)
    have hkodd : k % 2 = 1 := by
      by_contra hev
      have h2k : 2 ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
      have h2p : 2 ∣ p := h2k.trans hkdvd
      have := Nat.mod_eq_zero_of_dvd h2p; omega
    exact noDivFrom_sound p 75 3 (by decide) (by omega) hnd k (by omega) hkk hkodd hkdvd

lemma prime_of_isKnownPrime {known : List ℕ} (hknown : ∀ p ∈ known, p.Prime) {p : ℕ}
    (hp : isKnownPrime known p = true) : p.Prime := by
  simp only [isKnownPrime, Bool.or_eq_true, List.elem_eq_mem, decide_eq_true_eq] at hp
  rcases hp with hsm | hmem
  · exact prime_of_isPrimeSmall hsm
  · exact hknown p hmem

lemma primes_of_certsOK : ∀ (cs : List (ℕ × ℕ × List (ℕ × ℕ))) (known : List ℕ),
    certsOK known cs = true → (∀ p ∈ known, p.Prime) →
    ∀ p ∈ cs.map Prod.fst, p.Prime := by
  intro cs
  induction cs with
  | nil => intro _ _ _ p hp; simp at hp
  | cons head rest ih =>
    rcases head with ⟨p, a, fs⟩
    intro known hok hknown q hq
    unfold certsOK at hok
    split_ifs at hok with hcond
    simp only [Bool.and_eq_true, List.all_eq_true] at hcond
    obtain ⟨hluc, hfs⟩ := hcond
    have hp : p.Prime := prime_of_lucasOK p a fs hluc fun x hx =>
      prime_of_isKnownPrime hknown (hfs x hx)
    simp only [List.map_cons, List.mem_cons] at hq
    rcases hq with rfl | hqrest
    · exact hp
    · refine ih (p :: known) hok ?_ q hqrest
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact hp
      · exact hknown r hr'

lemma sumDiv_eq (Lm a : ℕ) : ∀ n, sumDiv Lm a n = ∑ k ∈ Finset.Ico a (a + n), Lm / k := by
  intro n
  induction n with
  | zero => simp [sumDiv]
  | succ n ih =>
    rw [sumDiv, ih, show a + (n + 1) = (a + n) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]

lemma facStripOne_spec (q M a : ℕ) :
    ∃ U : ℕ, ∏ k ∈ Finset.Ico a (a + 1), k = q ^ (facStripOne q M a).1 * U ∧
      U ≡ (facStripOne q M a).2 [MOD M] := by
  rw [Finset.prod_Ico_succ_top le_rfl, Finset.Ico_self, Finset.prod_empty, one_mul]
  unfold facStripOne
  split_ifs with h2 h1
  · refine ⟨a / (q * q), ?_, (Nat.mod_modEq _ M).symm⟩
    rw [sq, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h2)]
  · refine ⟨a / q, ?_, (Nat.mod_modEq _ M).symm⟩
    rw [pow_one, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h1)]
  · exact ⟨a, by simp, (Nat.mod_modEq _ M).symm⟩

lemma facStripRange_spec (q M : ℕ) :
    ∀ fuel a n, n ≤ 2 ^ fuel →
      ∃ U : ℕ, ∏ k ∈ Finset.Ico a (a + n), k = q ^ (facStripRange q M fuel a n).1 * U ∧
        U ≡ (facStripRange q M fuel a n).2 [MOD M] := by
  intro fuel
  induction fuel with
  | zero =>
    intro a n hn
    have hle : n ≤ 1 := by simpa using hn
    cases n with
    | zero => exact ⟨1, by simp [facStripRange], rfl⟩
    | succ n' =>
      have : n' = 0 := by omega
      subst this
      exact facStripOne_spec q M a
  | succ f ih =>
    intro a n hn
    cases n with
    | zero => exact ⟨1, by simp [facStripRange], rfl⟩
    | succ n' =>
      cases n' with
      | zero => exact facStripOne_spec q M a
      | succ n'' =>
        set m := n'' + 2
        have hlt1 : m / 2 ≤ 2 ^ f := by rw [pow_succ] at hn; omega
        have hlt2 : m - m / 2 ≤ 2 ^ f := by rw [pow_succ] at hn; omega
        obtain ⟨U1, hU1, hM1⟩ := ih a (m / 2) hlt1
        obtain ⟨U2, hU2, hM2⟩ := ih (a + m / 2) (m - m / 2) hlt2
        refine ⟨U1 * U2, ?_, ?_⟩
        · have hsplit : ∏ k ∈ Finset.Ico a (a + m), k =
              (∏ k ∈ Finset.Ico a (a + m / 2), k) * ∏ k ∈ Finset.Ico (a + m / 2) (a + m), k :=
            (Finset.prod_Ico_consecutive _ (by omega) (by omega)).symm
          have heq : a + m / 2 + (m - m / 2) = a + m := by omega
          rw [heq] at hU2
          show ∏ k ∈ Finset.Ico a (a + m), k =
            q ^ ((facStripRange q M f a (m / 2)).1 + (facStripRange q M f (a + m / 2) (m - m / 2)).1) *
              (U1 * U2)
          rw [hsplit, hU1, hU2, pow_add]; ring
        · show U1 * U2 ≡ ((facStripRange q M f a (m / 2)).2 *
            (facStripRange q M f (a + m / 2) (m - m / 2)).2) % M [MOD M]
          exact (hM1.mul hM2).trans (Nat.mod_modEq _ M).symm

lemma prod_Ico_one_eq_factorial : ∀ n, ∏ k ∈ Finset.Ico 1 (1 + n), k = n.factorial := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 1 + (n + 1) = (1 + n) + 1 by omega, Finset.prod_Ico_succ_top (by omega), ih,
      Nat.factorial_succ]; ring

lemma central_factorial (n : ℕ) : Nat.centralBinom n * n.factorial ^ 2 = (2 * n).factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  simpa only [Nat.centralBinom, show 2 * n - n = n by omega, pow_two, mul_assoc] using h

lemma not_cb_mod_q3_of_mod3Refuted (q j2 j1 j0 : ℕ) (hq : 0 < q)
    (href : mod3Refuted q j2 j1 j0 = true) :
    ¬ Nat.centralBinom ((q / 2 - j2) * q * q + (q / 2 - j1) * q + (q / 2 - j0)) ≡ 2 [MOD q ^ 3] := by
  intro hcb
  set c := (q / 2 - j2) * q * q + (q / 2 - j1) * q + (q / 2 - j0)
  have hM : q * q * q = q ^ 3 := by ring
  simp only [mod3Refuted, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at href
  obtain ⟨h2c, he, hne⟩ := href
  obtain ⟨U1, hU1, hM1⟩ := facStripRange_spec q (q * q * q) 18 1 c (by omega)
  obtain ⟨U2, hU2, hM2⟩ := facStripRange_spec q (q * q * q) 18 1 (2 * c) (by omega)
  rw [prod_Ico_one_eq_factorial] at hU1 hU2
  have hcf := central_factorial c
  rw [hU1, hU2] at hcf
  have hpow : q ^ (2 * (facStripRange q (q * q * q) 18 1 c).1) * (Nat.centralBinom c * U1 ^ 2) =
      q ^ (2 * (facStripRange q (q * q * q) 18 1 c).1) * U2 := by
    rw [he]
    calc q ^ (facStripRange q (q * q * q) 18 1 (2 * c)).1 * (Nat.centralBinom c * U1 ^ 2)
        = Nat.centralBinom c * (q ^ (facStripRange q (q * q * q) 18 1 c).1 * U1) ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm _ 2, ← he]; ring
      _ = q ^ (facStripRange q (q * q * q) 18 1 (2 * c)).1 * U2 := hcf
  have heqU : Nat.centralBinom c * U1 ^ 2 = U2 :=
    Nat.eq_of_mul_eq_mul_left (pow_pos hq _) hpow
  have hcb' : Nat.centralBinom c ≡ 2 [MOD q * q * q] := by rwa [hM]
  have hmod : 2 * (facStripRange q (q * q * q) 18 1 c).2 * (facStripRange q (q * q * q) 18 1 c).2 ≡
      (facStripRange q (q * q * q) 18 1 (2 * c)).2 [MOD q * q * q] := by
    have h1 : Nat.centralBinom c * U1 ^ 2 ≡ 2 * (facStripRange q (q * q * q) 18 1 c).2 ^ 2 [MOD q * q * q] :=
      hcb'.mul (hM1.pow 2)
    rw [heqU] at h1
    have h2 := h1.symm.trans hM2
    simpa only [sq, mul_assoc] using h2
  exact hne hmod

/-! ### Elementary `ZMod` and factorial block lemmas for Granville's mod-`q^2` theorem -/

lemma unit_of_not_dvd (q e x : ℕ) (hq : q.Prime) (hx : ¬ q ∣ x) :
    IsUnit ((x : ℕ) : ZMod (q ^ e)) :=
  (ZMod.isUnit_iff_coprime x (q ^ e)).mpr (((hq.coprime_iff_not_dvd.mpr hx).symm).pow_right e)

lemma mul_q_eq_zero_of_castHom (q : ℕ) (hq : 0 < q) (x : ZMod (q ^ 2))
    (hx : ZMod.castHom (dvd_pow_self q (by decide : 2 ≠ 0)) (ZMod q) x = 0) :
    (q : ZMod (q ^ 2)) * x = 0 := by
  have : NeZero (q ^ 2) := ⟨(pow_pos hq 2).ne'⟩
  rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff] at hx
  rw [← ZMod.natCast_zmod_val x, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  exact (dvd_of_eq (show q ^ 2 = q * q by ring)).trans (Nat.mul_dvd_mul_left q hx)

lemma cast_inv_q (q x : ℕ) (hq : q.Prime) (hx : ¬ q ∣ x) :
    ZMod.castHom (dvd_pow_self q (by decide : 2 ≠ 0)) (ZMod q) (((x : ℕ) : ZMod (q ^ 2))⁻¹) =
      ((x : ℕ) : ZMod q)⁻¹ := by
  symm
  apply ZMod.inv_eq_of_mul_eq_one
  simpa only [map_mul, map_natCast, map_one] using
    congrArg (ZMod.castHom (dvd_pow_self q (by decide : 2 ≠ 0)) (ZMod q))
      (ZMod.mul_inv_of_unit _ (unit_of_not_dvd q 2 x hq hx))

lemma sum_inv_Ico_eq_zero (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) :
    ∑ k ∈ Finset.Ico 1 q, ((k : ℕ) : ZMod q)⁻¹ = 0 := by
  have : Fact q.Prime := ⟨hq⟩
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0))
    have := hq.two_le; omega
  have href : ∑ k ∈ Finset.Ico 1 q, ((q - k : ℕ) : ZMod q)⁻¹ =
      ∑ k ∈ Finset.Ico 1 q, ((k : ℕ) : ZMod q)⁻¹ := by
    refine Finset.sum_bij (fun k _ => q - k) ?_ ?_ ?_ ?_
    · intro k hk; obtain ⟨h1, h2'⟩ := Finset.mem_Ico.mp hk; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro k1 hk1 k2 hk2 heq
      obtain ⟨_, _⟩ := Finset.mem_Ico.mp hk1; obtain ⟨_, _⟩ := Finset.mem_Ico.mp hk2; omega
    · intro k hk; obtain ⟨h1, h2'⟩ := Finset.mem_Ico.mp hk
      exact ⟨q - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl
  have hdouble : (2 : ZMod q) * ∑ k ∈ Finset.Ico 1 q, ((k : ℕ) : ZMod q)⁻¹ = 0 := by
    calc (2 : ZMod q) * ∑ k ∈ Finset.Ico 1 q, ((k : ℕ) : ZMod q)⁻¹
        = (∑ k ∈ Finset.Ico 1 q, ((k : ℕ) : ZMod q)⁻¹) +
            ∑ k ∈ Finset.Ico 1 q, ((q - k : ℕ) : ZMod q)⁻¹ := by rw [two_mul, href]
      _ = ∑ k ∈ Finset.Ico 1 q, (((k : ℕ) : ZMod q)⁻¹ + ((q - k : ℕ) : ZMod q)⁻¹) :=
            Finset.sum_add_distrib.symm
      _ = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          obtain ⟨_, h2'⟩ := Finset.mem_Ico.mp hk
          have hsub : ((q - k : ℕ) : ZMod q) = -((k : ℕ) : ZMod q) := by
            rw [Nat.cast_sub h2'.le, ZMod.natCast_self, zero_sub]
          rw [hsub, inv_neg, add_neg_cancel]
  exact (mul_eq_zero.mp hdouble).resolve_left h2

lemma factorial_add (a : ℕ) : ∀ b, (a + b).factorial = a.factorial * ∏ j ∈ Finset.Ico 1 (b + 1), (a + j) := by
  intro b
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.prod_Ico_succ_top (by omega), ← mul_assoc, ← ih, show a + (b + 1) = (a + b) + 1 by omega,
      Nat.factorial_succ]; ring

lemma factorial_mul (q : ℕ) (hq : 0 < q) :
    ∀ m, (m * q).factorial = q ^ m * m.factorial * ∏ t ∈ Finset.range m, ∏ j ∈ Finset.Ico 1 q, (t * q + j) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, factorial_add (m * q) q, ih, Finset.prod_range_succ, pow_succ, Nat.factorial_succ]
    have hq1 : ∏ j ∈ Finset.Ico 1 (q + 1), (m * q + j) =
        (∏ j ∈ Finset.Ico 1 q, (m * q + j)) * (m * q + q) := by
      rw [show q + 1 = q + 1 from rfl, Finset.prod_Ico_succ_top (by omega)]
    rw [hq1, show m * q + q = q * (m + 1) by ring]; ring

lemma factorial_split (q : ℕ) (hq : 0 < q) (m r : ℕ) :
    (m * q + r).factorial =
      q ^ m * m.factorial *
        (∏ t ∈ Finset.range m, ∏ j ∈ Finset.Ico 1 q, (t * q + j)) *
        ∏ j ∈ Finset.Ico 1 (r + 1), (m * q + j) := by
  rw [factorial_add, factorial_mul q hq m]

lemma prod_add_q_mul (q : ℕ) (S : Finset ℕ) (t : ZMod (q ^ 2))
    (hu : ∀ j ∈ S, IsUnit ((j : ℕ) : ZMod (q ^ 2))) :
    ∏ j ∈ S, (t * (q : ZMod (q ^ 2)) + (j : ZMod (q ^ 2))) =
      (∏ j ∈ S, (j : ZMod (q ^ 2))) *
        (1 + t * (q : ZMod (q ^ 2)) * ∑ j ∈ S, ((j : ℕ) : ZMod (q ^ 2))⁻¹) := by
  classical
  have hnil : (q : ZMod (q ^ 2)) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hua : IsUnit ((a : ℕ) : ZMod (q ^ 2)) := hu a (Finset.mem_insert_self a s)
    have hus : ∀ j ∈ s, IsUnit ((j : ℕ) : ZMod (q ^ 2)) := fun j hj => hu j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, ih hus]
    have hinv : ((a : ℕ) : ZMod (q ^ 2)) * ((a : ℕ) : ZMod (q ^ 2))⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ hua
    linear_combination
      t ^ 2 * (∏ j ∈ s, (j : ZMod (q ^ 2))) * (∑ j ∈ s, ((j : ℕ) : ZMod (q ^ 2))⁻¹) * hnil -
        t * (q : ZMod (q ^ 2)) * (∏ j ∈ s, (j : ZMod (q ^ 2))) * hinv

/-- Granville's mod-`q^2` central binomial congruence for `n = m * q + d` with `2 * d < q`. -/
lemma granville_step_mod_q2 (q m d : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (h2d : 2 * d < q) :
    (Nat.centralBinom (m * q + d) : ZMod (q ^ 2)) =
      (Nat.centralBinom m : ZMod (q ^ 2)) * (Nat.centralBinom d : ZMod (q ^ 2)) *
        (1 + 2 * (m : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) *
          ∑ r ∈ Finset.Ico (d + 1) (2 * d + 1), ((r : ℕ) : ZMod (q ^ 2))⁻¹) := by
  have hnil : (q : ZMod (q ^ 2)) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hcf1 := central_factorial (m * q + d)
  have hcf_m := central_factorial m
  have hcf_d := central_factorial d
  have hs1 := factorial_split q hq.pos m d
  have hs2 := factorial_split q hq.pos (2 * m) (2 * d)
  rw [show 2 * (m * q + d) = 2 * m * q + 2 * d by ring] at hcf1
  rw [hs1, hs2] at hcf1
  set Bm := ∏ t ∈ Finset.range m, ∏ j ∈ Finset.Ico 1 q, (t * q + j)
  set B2m := ∏ t ∈ Finset.range (2 * m), ∏ j ∈ Finset.Ico 1 q, (t * q + j)
  set Pd := ∏ j ∈ Finset.Ico 1 (d + 1), (m * q + j)
  set P2d := ∏ j ∈ Finset.Ico 1 (2 * d + 1), (2 * m * q + j)
  have hnat_cancel : Nat.centralBinom (m * q + d) * Bm ^ 2 * Pd ^ 2 =
      Nat.centralBinom m * B2m * P2d := by
    apply Nat.eq_of_mul_eq_mul_left (mul_pos (pow_pos hq.pos (2 * m)) (pow_pos (Nat.factorial_pos m) 2))
    calc q ^ (2 * m) * m.factorial ^ 2 * (Nat.centralBinom (m * q + d) * Bm ^ 2 * Pd ^ 2)
        = Nat.centralBinom (m * q + d) * (q ^ m * m.factorial * Bm * Pd) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm m 2]; ring
      _ = q ^ (2 * m) * (2 * m).factorial * B2m * P2d := hcf1
      _ = q ^ (2 * m) * (Nat.centralBinom m * m.factorial ^ 2) * B2m * P2d := by rw [hcf_m]
      _ = q ^ (2 * m) * m.factorial ^ 2 * (Nat.centralBinom m * B2m * P2d) := by ring
  have hcast := congrArg (Nat.cast : ℕ → ZMod (q ^ 2)) hnat_cancel
  push_cast at hcast
  have hqsum0 : (q : ZMod (q ^ 2)) * ∑ j ∈ Finset.Ico 1 q, ((j : ℕ) : ZMod (q ^ 2))⁻¹ = 0 := by
    apply mul_q_eq_zero_of_castHom q hq.pos
    rw [map_sum, ← sum_inv_Ico_eq_zero q hq hq2]
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hj
    exact cast_inv_q q j hq (Nat.not_dvd_of_pos_of_lt h1 h2)
  set W : ℕ := ∏ j ∈ Finset.Ico 1 q, j
  have hW_eq : ∀ t : ℕ, ((∏ j ∈ Finset.Ico 1 q, (t * q + j) : ℕ) : ZMod (q ^ 2)) = (W : ZMod (q ^ 2)) := by
    intro t
    push_cast
    rw [prod_add_q_mul q (Finset.Ico 1 q) (t : ZMod (q ^ 2)) (fun j hj => by
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hj
      exact unit_of_not_dvd q 2 j hq (Nat.not_dvd_of_pos_of_lt h1 h2))]
    rw [mul_assoc, hqsum0, mul_zero, add_zero, mul_one, ← Nat.cast_prod]
  have hBm : (Bm : ZMod (q ^ 2)) = (W : ZMod (q ^ 2)) ^ m := by
    dsimp only [Bm]; push_cast
    rw [Finset.prod_congr rfl fun t _ => by simpa [Nat.cast_prod] using hW_eq t,
      Finset.prod_const, Finset.card_range]
  have hB2m : (B2m : ZMod (q ^ 2)) = (W : ZMod (q ^ 2)) ^ (2 * m) := by
    dsimp only [B2m]; push_cast
    rw [Finset.prod_congr rfl fun t _ => by simpa [Nat.cast_prod] using hW_eq t,
      Finset.prod_const, Finset.card_range]
  have hW_unit : IsUnit (W : ZMod (q ^ 2)) := by
    apply unit_of_not_dvd q 2 W hq
    have hWfac : W = (q - 1).factorial := by
      dsimp only [W]
      have := prod_Ico_one_eq_factorial (q - 1)
      rwa [show 1 + (q - 1) = q by have := hq.two_le; omega] at this
    rw [hWfac, hq.dvd_factorial]; have := hq.two_le; omega
  have hPd : (Pd : ZMod (q ^ 2)) = (d.factorial : ZMod (q ^ 2)) *
      (1 + (m : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) * ∑ j ∈ Finset.Ico 1 (d + 1), ((j : ℕ) : ZMod (q ^ 2))⁻¹) := by
    dsimp only [Pd]; push_cast
    rw [prod_add_q_mul q (Finset.Ico 1 (d + 1)) (m : ZMod (q ^ 2)) (fun j hj => by
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hj
      exact unit_of_not_dvd q 2 j hq (Nat.not_dvd_of_pos_of_lt h1 (by omega)))]
    congr 1
    rw [← Nat.cast_prod, show d + 1 = 1 + d by omega, prod_Ico_one_eq_factorial]
  have hP2d : (P2d : ZMod (q ^ 2)) = ((2 * d).factorial : ZMod (q ^ 2)) *
      (1 + 2 * (m : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) * ∑ j ∈ Finset.Ico 1 (2 * d + 1), ((j : ℕ) : ZMod (q ^ 2))⁻¹) := by
    dsimp only [P2d]; push_cast
    have hstep : ∏ j ∈ Finset.Ico 1 (2 * d + 1), (2 * (m : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) + (j : ZMod (q ^ 2))) =
        (∏ j ∈ Finset.Ico 1 (2 * d + 1), (j : ZMod (q ^ 2))) *
          (1 + 2 * (m : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) * ∑ j ∈ Finset.Ico 1 (2 * d + 1), ((j : ℕ) : ZMod (q ^ 2))⁻¹) :=
      prod_add_q_mul q (Finset.Ico 1 (2 * d + 1)) (2 * (m : ZMod (q ^ 2))) (fun j hj => by
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hj
        exact unit_of_not_dvd q 2 j hq (Nat.not_dvd_of_pos_of_lt h1 (by omega)))
    rw [hstep]
    congr 1
    rw [← Nat.cast_prod, show 2 * d + 1 = 1 + 2 * d by omega, prod_Ico_one_eq_factorial]
  have hdf_unit : IsUnit (d.factorial : ZMod (q ^ 2)) := by
    apply unit_of_not_dvd q 2 d.factorial hq
    rw [hq.dvd_factorial]; omega
  rw [hBm, hB2m, hPd, hP2d, ← hcf_d] at hcast
  push_cast at hcast
  have hcancel_W : (Nat.centralBinom (m * q + d) : ZMod (q ^ 2)) *
      (1 + (m : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) * ∑ j ∈ Finset.Ico 1 (d + 1), ((j : ℕ) : ZMod (q ^ 2))⁻¹) ^ 2 =
      (Nat.centralBinom m : ZMod (q ^ 2)) * (Nat.centralBinom d : ZMod (q ^ 2)) *
        (1 + 2 * (m : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) * ∑ j ∈ Finset.Ico 1 (2 * d + 1), ((j : ℕ) : ZMod (q ^ 2))⁻¹) := by
    apply ((hW_unit.pow (2 * m)).mul (hdf_unit.pow 2)).mul_left_cancel
    have hW2 : ((W : ZMod (q ^ 2)) ^ m) ^ 2 = (W : ZMod (q ^ 2)) ^ (2 * m) := by
      rw [← pow_mul, mul_comm]
    linear_combination hcast + (Nat.centralBinom (m * q + d) : ZMod (q ^ 2)) *
      (d.factorial : ZMod (q ^ 2)) ^ 2 *
      (1 + (m : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) * ∑ j ∈ Finset.Ico 1 (d + 1), ((j : ℕ) : ZMod (q ^ 2))⁻¹) ^ 2 * hW2.symm
  have hsum_split : ∑ j ∈ Finset.Ico 1 (2 * d + 1), ((j : ℕ) : ZMod (q ^ 2))⁻¹ =
      (∑ j ∈ Finset.Ico 1 (d + 1), ((j : ℕ) : ZMod (q ^ 2))⁻¹) +
        ∑ r ∈ Finset.Ico (d + 1) (2 * d + 1), ((r : ℕ) : ZMod (q ^ 2))⁻¹ :=
    (Finset.sum_Ico_consecutive _ (by omega) (by omega)).symm
  rw [hsum_split] at hcancel_W
  set Hd := ∑ j ∈ Finset.Ico 1 (d + 1), ((j : ℕ) : ZMod (q ^ 2))⁻¹
  set Ad := ∑ r ∈ Finset.Ico (d + 1) (2 * d + 1), ((r : ℕ) : ZMod (q ^ 2))⁻¹
  linear_combination
    (1 - 2 * (m : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) * Hd) * hcancel_W +
      (Nat.centralBinom (m * q + d) : ZMod (q ^ 2)) * (m : ZMod (q ^ 2)) ^ 2 * Hd ^ 2 *
        (3 + 2 * (m : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) * Hd) * hnil -
      4 * (Nat.centralBinom m : ZMod (q ^ 2)) * (Nat.centralBinom d : ZMod (q ^ 2)) *
        (m : ZMod (q ^ 2)) ^ 2 * Hd * (Hd + Ad) * hnil

lemma cb_mod_q_step (q m d : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (h2d : 2 * d < q) :
    (Nat.centralBinom (m * q + d) : ZMod q) =
      (Nat.centralBinom m : ZMod q) * (Nat.centralBinom d : ZMod q) := by
  have h := congrArg (ZMod.castHom (dvd_pow_self q (by decide : 2 ≠ 0)) (ZMod q))
    (granville_step_mod_q2 q m d hq hq2 h2d)
  simp only [map_mul, map_add, map_one, map_ofNat, map_natCast, ZMod.natCast_self,
    mul_zero, zero_mul, add_zero, mul_one] at h
  exact h

/-! ### Reflection modulo `q` and first-order divisibility -/

lemma cb_eq_neg_four_pow (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) (m : ℕ) (hm : m ≤ (q - 1) / 2) :
    (Nat.centralBinom m : ZMod q) = (-4) ^ m * (Nat.choose ((q - 1) / 2) m : ZMod q) := by
  have hp : q.Prime := Fact.out
  have hodd : q % 2 = 1 := hp.eq_two_or_odd.resolve_left hq2
  induction m with
  | zero => simp
  | succ k ih =>
    have ih' := ih (by omega)
    have h1 : ((k : ZMod q) + 1) * (Nat.centralBinom (k + 1) : ZMod q) =
        2 * (2 * (k : ZMod q) + 1) * (Nat.centralBinom k : ZMod q) := by
      have h := congrArg (Nat.cast : ℕ → ZMod q) (Nat.succ_mul_centralBinom_succ k)
      push_cast at h; exact h
    have h2 : (Nat.choose ((q - 1) / 2) (k + 1) : ZMod q) * ((k : ZMod q) + 1) =
        (Nat.choose ((q - 1) / 2) k : ZMod q) * (((q - 1) / 2 - k : ℕ) : ZMod q) := by
      have h := congrArg (Nat.cast : ℕ → ZMod q) (Nat.choose_succ_right_eq ((q - 1) / 2) k)
      push_cast at h; exact h
    have h3 : 2 * (((q - 1) / 2 - k : ℕ) : ZMod q) = -(2 * (k : ZMod q) + 1) := by
      have e : 2 * ((q - 1) / 2 - k) + (2 * k + 1) = q := by omega
      have h := congrArg (Nat.cast : ℕ → ZMod q) e
      push_cast at h; rw [ZMod.natCast_self] at h; linear_combination h
    have hu : ((k : ZMod q) + 1) ≠ 0 := by
      have h : ((k + 1 : ℕ) : ZMod q) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro hdvd; have := Nat.le_of_dvd (by omega) hdvd; omega
      push_cast at h; exact h
    apply mul_left_cancel₀ hu
    rw [h1, ih']
    have h4 : ((k : ZMod q) + 1) * ((-4) ^ (k + 1) * (Nat.choose ((q - 1) / 2) (k + 1) : ZMod q)) =
        (-4) ^ k * (-2) * (2 * ((Nat.choose ((q - 1) / 2) (k + 1) : ZMod q) * ((k : ZMod q) + 1))) := by ring
    rw [h4, h2]
    linear_combination 2 * (-4) ^ k * (Nat.choose ((q - 1) / 2) k : ZMod q) * h3

lemma cb_reflect (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) (j : ℕ) (hj : j ≤ (q - 1) / 2) :
    (16 : ZMod q) ^ j * (Nat.centralBinom ((q - 1) / 2 - j) : ZMod q) =
      (-1) ^ ((q - 1) / 2) * (Nat.centralBinom j : ZMod q) := by
  have hp : q.Prime := Fact.out
  have hodd : q % 2 = 1 := hp.eq_two_or_odd.resolve_left hq2
  have hA := cb_eq_neg_four_pow q hq2 ((q - 1) / 2 - j) (Nat.sub_le _ _)
  have hB := cb_eq_neg_four_pow q hq2 j hj
  rw [hA, hB, Nat.choose_symm hj]
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'; have := hp.two_le; omega
  have hf : (2 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  have hF : (-4 : ZMod q) ^ ((q - 1) / 2) = (-1) ^ ((q - 1) / 2) := by
    calc (-4 : ZMod q) ^ ((q - 1) / 2) = (-1) ^ ((q - 1) / 2) * (2 ^ 2) ^ ((q - 1) / 2) := by
          rw [← mul_pow]; norm_num
      _ = (-1) ^ ((q - 1) / 2) * 2 ^ (q - 1) := by rw [← pow_mul, show 2 * ((q - 1) / 2) = q - 1 by omega]
      _ = (-1) ^ ((q - 1) / 2) := by rw [hf, mul_one]
  have hsplit : (-4 : ZMod q) ^ ((q - 1) / 2) = (-4) ^ ((q - 1) / 2 - j) * (-4) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hj]
  have h16 : (16 : ZMod q) ^ j = (-4) ^ j * (-4) ^ j := by rw [← mul_pow]; norm_num
  rw [h16, ← hF, hsplit]; ring

lemma first_order_3digit (q c : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hodd : Odd c)
    (_ : c < q ^ 3)
    (hd2 : 2 * (c / q ^ 2) < q) (hd1 : 2 * (c / q % q) < q) (hd0 : 2 * (c % q) < q)
    (hm : Nat.centralBinom c ≡ 2 [MOD q]) :
    (q / 2) % 2 ≠ ((q / 2 - c / q ^ 2) + (q / 2 - c / q % q) + (q / 2 - c % q)) % 2 ∧
      q ∣ Dn3 (q / 2 - c / q ^ 2) (q / 2 - c / q % q) (q / 2 - c % q) := by
  have : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by omega
  have hqodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq2
  set d2 := c / q ^ 2
  set d1 := c / q % q
  set d0 := c % q
  set h := q / 2
  set j2 := h - d2
  set j1 := h - d1
  set j0 := h - d0
  have hqeq : q = 2 * h + 1 := by omega
  have hc_div : c / q = d2 * q + d1 := by
    have h1 := (Nat.div_add_mod (c / q) q).symm
    rw [Nat.div_div_eq_div_mul, ← sq, mul_comm q] at h1
    exact h1
  have hc_eq : c = (d2 * q + d1) * q + d0 := by
    have h1 := (Nat.div_add_mod c q).symm
    rw [hc_div, mul_comm q] at h1
    exact h1
  have hpar : h % 2 ≠ (j2 + j1 + j0) % 2 := by
    have hmod2 : c % 2 = (d2 + d1 + d0) % 2 := by
      rw [hc_eq]
      simp [Nat.add_mod, Nat.mul_mod, hqodd]
    obtain ⟨t, ht⟩ := hodd
    omega
  refine ⟨hpar, ?_⟩
  have hcb_q : (Nat.centralBinom c : ZMod q) = 2 := by
    have := (ZMod.natCast_eq_natCast_iff _ 2 q).mpr hm
    exact_mod_cast this
  have hluc : (Nat.centralBinom d2 : ZMod q) * (Nat.centralBinom d1 : ZMod q) *
      (Nat.centralBinom d0 : ZMod q) = 2 := by
    rw [← hcb_q, hc_eq, cb_mod_q_step q (d2 * q + d1) d0 hq hq2 hd0,
      cb_mod_q_step q d2 d1 hq hq2 hd1]
  have hh : (q - 1) / 2 = h := by omega
  have hr2 := cb_reflect q hq2 j2 (by omega)
  have hr1 := cb_reflect q hq2 j1 (by omega)
  have hr0 := cb_reflect q hq2 j0 (by omega)
  rw [hh, show h - j2 = d2 by omega] at hr2
  rw [hh, show h - j1 = d1 by omega] at hr1
  rw [hh, show h - j0 = d0 by omega] at hr0
  have hmul : (2 : ZMod q) * (16 : ZMod q) ^ (j2 + j1 + j0) =
      (-1 : ZMod q) ^ h * ((Nat.centralBinom j2 * Nat.centralBinom j1 * Nat.centralBinom j0 : ℕ) : ZMod q) := by
    have hcube : (-1 : ZMod q) ^ h * (-1 : ZMod q) ^ h * (-1 : ZMod q) ^ h = (-1 : ZMod q) ^ h := by
      have hsq : (-1 : ZMod q) ^ h * (-1 : ZMod q) ^ h = 1 := by
        rw [← mul_pow]; norm_num
      calc (-1 : ZMod q) ^ h * (-1 : ZMod q) ^ h * (-1 : ZMod q) ^ h
          = 1 * (-1 : ZMod q) ^ h := by rw [hsq]
        _ = (-1 : ZMod q) ^ h := one_mul _
    push_cast
    calc (2 : ZMod q) * (16 : ZMod q) ^ (j2 + j1 + j0)
        = ((16 : ZMod q) ^ j2 * (Nat.centralBinom d2 : ZMod q)) *
            ((16 : ZMod q) ^ j1 * (Nat.centralBinom d1 : ZMod q)) *
            ((16 : ZMod q) ^ j0 * (Nat.centralBinom d0 : ZMod q)) := by
          rw [← hluc, pow_add, pow_add]; ring
      _ = ((-1 : ZMod q) ^ h * (Nat.centralBinom j2 : ZMod q)) *
            ((-1 : ZMod q) ^ h * (Nat.centralBinom j1 : ZMod q)) *
            ((-1 : ZMod q) ^ h * (Nat.centralBinom j0 : ZMod q)) := by rw [hr2, hr1, hr0]
      _ = ((-1 : ZMod q) ^ h * (-1 : ZMod q) ^ h * (-1 : ZMod q) ^ h) *
            ((Nat.centralBinom j2 : ZMod q) * (Nat.centralBinom j1 : ZMod q) * (Nat.centralBinom j0 : ZMod q)) := by ring
      _ = (-1 : ZMod q) ^ h * ((Nat.centralBinom j2 : ZMod q) * (Nat.centralBinom j1 : ZMod q) *
            (Nat.centralBinom j0 : ZMod q)) := by rw [hcube]
  have hcb_le : ∀ k, Nat.centralBinom k ≤ 4 ^ k := fun k => by
    rw [Nat.centralBinom_eq_two_mul_choose]
    calc (2 * k).choose k ≤ 2 ^ (2 * k) := Nat.choose_le_two_pow _ _
      _ = 4 ^ k := by rw [pow_mul]; norm_num
  have hPle : Nat.centralBinom j2 * Nat.centralBinom j1 * Nat.centralBinom j0 ≤ 16 ^ (j2 + j1 + j0) := by
    calc Nat.centralBinom j2 * Nat.centralBinom j1 * Nat.centralBinom j0
        ≤ 4 ^ j2 * 4 ^ j1 * 4 ^ j0 := Nat.mul_le_mul (Nat.mul_le_mul (hcb_le j2) (hcb_le j1)) (hcb_le j0)
      _ = 4 ^ (j2 + j1 + j0) := by rw [pow_add, pow_add]
      _ ≤ 16 ^ (j2 + j1 + j0) := Nat.pow_le_pow_left (by decide) _
  unfold Dn3
  dsimp only
  rw [cb_eq, cb_eq, cb_eq]
  split_ifs with hS
  · have hho : Odd h := Nat.odd_iff.mpr (by omega)
    rw [hho.neg_one_pow, neg_one_mul] at hmul
    have hz : ((2 * 16 ^ (j2 + j1 + j0) + Nat.centralBinom j2 * Nat.centralBinom j1 * Nat.centralBinom j0 : ℕ) : ZMod q) = 0 := by
      push_cast at hmul ⊢; linear_combination hmul
    exact (ZMod.natCast_eq_zero_iff _ q).mp hz
  · have hhe : Even h := Nat.even_iff.mpr (by omega)
    rw [hhe.neg_one_pow, one_mul] at hmul
    have hpos : 0 < 16 ^ (j2 + j1 + j0) := by positivity
    have hz : ((2 * 16 ^ (j2 + j1 + j0) - Nat.centralBinom j2 * Nat.centralBinom j1 * Nat.centralBinom j0 : ℕ) : ZMod q) = 0 := by
      rw [Nat.cast_sub (by omega)]
      push_cast at hmul ⊢; linear_combination hmul
    exact (ZMod.natCast_eq_zero_iff _ q).mp hz

/-! ### Morley's congruence, ratio expansion, and Lehmer's congruence modulo `q^2` -/

def P1 (q : ℕ) : ℕ → ℕ := Nat.rec 1 (fun i a => a * (q - 1 - 2 * i))
def P4 (q : ℕ) : ℕ → ℕ := Nat.rec 1 (fun i a => a * (4 * (q - 2 - 2 * i)))

lemma fact_cb_odd (h : ℕ) :
    h.factorial * Nat.centralBinom h = 2 ^ h * ∏ k ∈ Finset.range h, (2 * k + 1) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have e := Nat.succ_mul_centralBinom_succ h
    rw [Nat.factorial_succ, Finset.prod_range_succ, pow_succ]
    calc (h + 1) * h.factorial * Nat.centralBinom (h + 1)
        = h.factorial * ((h + 1) * Nat.centralBinom (h + 1)) := by ring
      _ = h.factorial * (2 * (2 * h + 1) * Nat.centralBinom h) := by rw [e]
      _ = (h.factorial * Nat.centralBinom h) * (2 * (2 * h + 1)) := by ring
      _ = (2 ^ h * ∏ k ∈ Finset.range h, (2 * k + 1)) * (2 * (2 * h + 1)) := by rw [ih]
      _ = 2 ^ h * 2 * ((∏ k ∈ Finset.range h, (2 * k + 1)) * (2 * h + 1)) := by ring

lemma pair_prod (h : ℕ) : ∀ t, t ≤ h →
    (h - t).factorial * ∏ k ∈ Finset.range t, ((h - k) * (h + k + 1)) = (h + t).factorial := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    obtain ⟨m, hm⟩ : ∃ m, h - t = m + 1 := ⟨h - t - 1, by omega⟩
    have hm' : h - (t + 1) = m := by omega
    have ih' := ih (by omega)
    rw [hm, Nat.factorial_succ] at ih'
    have e : (h + (t + 1)).factorial = (h + t + 1) * (h + t).factorial := Nat.factorial_succ (h + t)
    rw [Finset.prod_range_succ, hm', hm, e, ← ih']; ring

lemma odd_sq (h : ℕ) :
    ((∏ k ∈ Finset.range h, (2 * k + 1) : ℕ) : ZMod ((2 * h + 1) ^ 2)) ^ 2 =
      (-4) ^ h * (((2 * h).factorial : ℕ) : ZMod ((2 * h + 1) ^ 2)) := by
  have hp0 : (2 * (h : ZMod ((2 * h + 1) ^ 2)) + 1) ^ 2 = 0 := by
    have h0 := ZMod.natCast_self ((2 * h + 1) ^ 2); push_cast at h0; exact h0
  have term : ∀ k ∈ Finset.range h, ((2 * k + 1 : ℕ) : ZMod ((2 * h + 1) ^ 2)) ^ 2 =
      (-4) * (((h - k) * (h + k + 1) : ℕ) : ZMod ((2 * h + 1) ^ 2)) := by
    intro k hk
    have hk' : k ≤ h := (Finset.mem_range.mp hk).le
    push_cast [Nat.cast_sub hk']; linear_combination hp0
  have hpair := pair_prod h h le_rfl
  rw [Nat.sub_self, Nat.factorial_zero, one_mul, ← two_mul] at hpair
  calc ((∏ k ∈ Finset.range h, (2 * k + 1) : ℕ) : ZMod ((2 * h + 1) ^ 2)) ^ 2
      = (∏ k ∈ Finset.range h, ((2 * k + 1 : ℕ) : ZMod ((2 * h + 1) ^ 2))) ^ 2 := by rw [Nat.cast_prod]
    _ = ∏ k ∈ Finset.range h, ((2 * k + 1 : ℕ) : ZMod ((2 * h + 1) ^ 2)) ^ 2 := (Finset.prod_pow _ _ _).symm
    _ = ∏ k ∈ Finset.range h, ((-4) * (((h - k) * (h + k + 1) : ℕ) : ZMod ((2 * h + 1) ^ 2))) :=
        Finset.prod_congr rfl term
    _ = (-4) ^ h * ∏ k ∈ Finset.range h, (((h - k) * (h + k + 1) : ℕ) : ZMod ((2 * h + 1) ^ 2)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    _ = (-4) ^ h * (((2 * h).factorial : ℕ) : ZMod ((2 * h + 1) ^ 2)) := by rw [← Nat.cast_prod, hpair]

lemma morley (h : ℕ) (hp : (2 * h + 1).Prime) :
    ((Nat.centralBinom h : ℕ) : ZMod ((2 * h + 1) ^ 2)) = (-16) ^ h := by
  have hfac : ¬ (2 * h + 1) ∣ (2 * h).factorial := by rw [hp.dvd_factorial]; omega
  have hmain := fact_cb_odd h
  have hcf := central_factorial h
  have hO2 := odd_sq h
  generalize hO : ∏ k ∈ Finset.range h, (2 * k + 1) = O at hmain hO2
  have h2h : (2 * h).factorial = 2 ^ h * O * h.factorial := by rw [← hcf, ← hmain]; ring
  have hOu : IsUnit ((O : ℕ) : ZMod ((2 * h + 1) ^ 2)) :=
    unit_of_not_dvd (2 * h + 1) 2 O hp fun hd => hfac (h2h ▸ (hd.mul_left _).mul_right _)
  have hfu : IsUnit ((h.factorial : ℕ) : ZMod ((2 * h + 1) ^ 2)) :=
    unit_of_not_dvd (2 * h + 1) 2 h.factorial hp fun hd => hfac (h2h ▸ hd.mul_left _)
  rw [h2h] at hO2; push_cast at hO2
  have e8 : (-8 : ZMod ((2 * h + 1) ^ 2)) ^ h = (-4) ^ h * 2 ^ h := by rw [← mul_pow]; norm_num
  have e16 : (-16 : ZMod ((2 * h + 1) ^ 2)) ^ h = 2 ^ h * (-8) ^ h := by rw [← mul_pow]; norm_num
  have h1 : (O : ZMod ((2 * h + 1) ^ 2)) * (O : ZMod ((2 * h + 1) ^ 2)) =
      (O : ZMod ((2 * h + 1) ^ 2)) * ((-8) ^ h * (h.factorial : ZMod ((2 * h + 1) ^ 2))) := by
    rw [e8]; linear_combination hO2
  have h2 := hOu.mul_left_cancel h1
  have h3 : (h.factorial : ZMod ((2 * h + 1) ^ 2)) * (Nat.centralBinom h : ZMod ((2 * h + 1) ^ 2)) =
      (h.factorial : ZMod ((2 * h + 1) ^ 2)) * (-16) ^ h := by
    have hc := congrArg (Nat.cast : ℕ → ZMod ((2 * h + 1) ^ 2)) hmain
    push_cast at hc; rw [hc, h2, e16]; ring
  exact hfu.mul_left_cancel h3

lemma morley_q (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) :
    ((Nat.centralBinom (q / 2) : ℕ) : ZMod (q ^ 2)) = (-16 : ZMod (q ^ 2)) ^ (q / 2) := by
  have hodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq2
  have hqeq : 2 * (q / 2) + 1 = q := by omega
  generalize q / 2 = m at hqeq ⊢
  subst hqeq
  exact morley m hq

lemma ratio (h : ℕ) : ∀ j, j ≤ h →
    Nat.centralBinom (h - j) * P4 (2 * h + 1) j = Nat.centralBinom h * P1 (2 * h + 1) j := by
  intro j
  induction j with
  | zero => intro _; show Nat.centralBinom (h - 0) * 1 = Nat.centralBinom h * 1; rw [Nat.sub_zero]
  | succ j ih =>
    intro hj
    obtain ⟨m, hm⟩ : ∃ m, h - j = m + 1 := ⟨h - j - 1, by omega⟩
    have hm' : h - (j + 1) = m := by omega
    have ih' := ih (by omega)
    rw [hm] at ih'
    have e := Nat.succ_mul_centralBinom_succ m
    have e1 : 2 * h + 1 - 2 - 2 * j = 2 * m + 1 := by omega
    have e2 : 2 * h + 1 - 1 - 2 * j = 2 * m + 2 := by omega
    have s4 : P4 (2 * h + 1) (j + 1) = P4 (2 * h + 1) j * (4 * (2 * h + 1 - 2 - 2 * j)) := rfl
    have s1 : P1 (2 * h + 1) (j + 1) = P1 (2 * h + 1) j * (2 * h + 1 - 1 - 2 * j) := rfl
    rw [hm', s4, s1, e1, e2]
    calc Nat.centralBinom m * (P4 (2 * h + 1) j * (4 * (2 * m + 1)))
        = 2 * P4 (2 * h + 1) j * (2 * (2 * m + 1) * Nat.centralBinom m) := by ring
      _ = 2 * P4 (2 * h + 1) j * ((m + 1) * Nat.centralBinom (m + 1)) := by rw [e]
      _ = (2 * m + 2) * (Nat.centralBinom (m + 1) * P4 (2 * h + 1) j) := by ring
      _ = (2 * m + 2) * (Nat.centralBinom h * P1 (2 * h + 1) j) := by rw [ih']
      _ = Nat.centralBinom h * (P1 (2 * h + 1) j * (2 * m + 2)) := by ring

lemma choose_sub_one_mod_q (q : ℕ) (hq : q.Prime) :
    ∀ k, k < q → ((q - 1).choose k : ZMod q) = (-1 : ZMod q) ^ k := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hq1 : q - 1 + 1 = q := by have := hq.two_le; omega
    have hadd : (q - 1).choose k + (q - 1).choose (k + 1) = q.choose (k + 1) := by
      have := Nat.choose_succ_succ (q - 1) k
      simpa [hq1] using this.symm
    have hdvd : q ∣ q.choose (k + 1) := hq.dvd_choose_self (by omega) hk
    have h0 : ((q - 1).choose k : ZMod q) + ((q - 1).choose (k + 1) : ZMod q) = 0 := by
      rw [← Nat.cast_add, hadd, ZMod.natCast_eq_zero_iff]; exact hdvd
    rw [ih (by omega)] at h0
    rw [pow_succ]; linear_combination h0

/-- Lehmer's congruence: `q * H_{q/2} = -2 * (2^(q-1) - 1)` in `ZMod (q^2)`. -/
lemma lehmer_half_harmonic (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) :
    (q : ZMod (q ^ 2)) * ∑ k ∈ Finset.Ico 1 (q / 2 + 1), ((k : ℕ) : ZMod (q ^ 2))⁻¹ =
      -(2 * ((2 : ZMod (q ^ 2)) ^ (q - 1) - 1)) := by
  have : Fact q.Prime := ⟨hq⟩
  have hqodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq2
  have h2pow : (2 : ZMod (q ^ 2)) ^ q = 2 + ∑ k ∈ Finset.Ico 1 q, (q.choose k : ZMod (q ^ 2)) := by
    have hb := add_pow (1 : ℕ) (1 : ℕ) q
    simp only [one_pow, mul_one, one_mul] at hb
    rw [show (1 : ℕ) + 1 = 2 by rfl, Finset.sum_range_succ, Nat.choose_self,
      Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hq.pos, Nat.choose_zero_right] at hb
    have hc := congrArg (Nat.cast : ℕ → ZMod (q ^ 2)) hb
    push_cast at hc; linear_combination hc
  have hterm : ∀ k ∈ Finset.Ico 1 q,
      (q.choose k : ZMod (q ^ 2)) =
        (q : ZMod (q ^ 2)) * (-1 : ZMod (q ^ 2)) ^ (k - 1) * ((k : ℕ) : ZMod (q ^ 2))⁻¹ := by
    intro k hk
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk
    have hu : IsUnit ((k : ℕ) : ZMod (q ^ 2)) :=
      unit_of_not_dvd q 2 k hq (Nat.not_dvd_of_pos_of_lt h1 h2)
    have hnat : k * q.choose k = q * (q - 1).choose (k - 1) := by
      have := Nat.add_one_mul_choose_eq (q - 1) (k - 1)
      rw [show k - 1 + 1 = k by omega, show q - 1 + 1 = q by omega] at this
      linarith
    have hcz := congrArg (Nat.cast : ℕ → ZMod (q ^ 2)) hnat
    push_cast at hcz
    have hsign : (q : ZMod (q ^ 2)) * (((q - 1).choose (k - 1) : ℕ) : ZMod (q ^ 2)) =
        (q : ZMod (q ^ 2)) * (-1 : ZMod (q ^ 2)) ^ (k - 1) := by
      have hsub : (q : ZMod (q ^ 2)) * ((((q - 1).choose (k - 1) : ℕ) : ZMod (q ^ 2)) - (-1) ^ (k - 1)) = 0 := by
        apply mul_q_eq_zero_of_castHom q hq.pos
        simp only [map_sub, map_natCast, map_pow, map_neg, map_one]
        rw [choose_sub_one_mod_q q hq (k - 1) (by omega), sub_self]
      linear_combination hsub
    apply hu.mul_left_cancel
    rw [hcz, hsign]
    have hki : ((k : ℕ) : ZMod (q ^ 2)) * ((k : ℕ) : ZMod (q ^ 2))⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu
    linear_combination -(q : ZMod (q ^ 2)) * (-1 : ZMod (q ^ 2)) ^ (k - 1) * hki
  have h2sum : 2 * ((2 : ZMod (q ^ 2)) ^ (q - 1) - 1) =
      (q : ZMod (q ^ 2)) * ∑ k ∈ Finset.Ico 1 q, (-1 : ZMod (q ^ 2)) ^ (k - 1) * ((k : ℕ) : ZMod (q ^ 2))⁻¹ := by
    have h2q : (2 : ZMod (q ^ 2)) ^ q = 2 * (2 : ZMod (q ^ 2)) ^ (q - 1) := by
      have h1 : (2 : ZMod (q ^ 2)) ^ q = (2 : ZMod (q ^ 2)) ^ (q - 1 + 1) :=
        congrArg ((2 : ZMod (q ^ 2)) ^ ·) (by omega)
      rw [h1, pow_succ]
      ring
    rw [h2q, Finset.sum_congr rfl hterm] at h2pow
    rw [Finset.mul_sum]
    have hpull : ∑ k ∈ Finset.Ico 1 q,
        (q : ZMod (q ^ 2)) * (-1 : ZMod (q ^ 2)) ^ (k - 1) * ((k : ℕ) : ZMod (q ^ 2))⁻¹ =
        ∑ k ∈ Finset.Ico 1 q,
        (q : ZMod (q ^ 2)) * ((-1 : ZMod (q ^ 2)) ^ (k - 1) * ((k : ℕ) : ZMod (q ^ 2))⁻¹) :=
      Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
    rw [hpull] at h2pow
    linear_combination h2pow
  have hmodq : (q : ZMod (q ^ 2)) *
      ((∑ k ∈ Finset.Ico 1 q, (-1 : ZMod (q ^ 2)) ^ (k - 1) * ((k : ℕ) : ZMod (q ^ 2))⁻¹) +
        ∑ k ∈ Finset.Ico 1 (q / 2 + 1), ((k : ℕ) : ZMod (q ^ 2))⁻¹) = 0 := by
    apply mul_q_eq_zero_of_castHom q hq.pos
    rw [map_add, map_sum, map_sum]
    have hA : ∑ k ∈ Finset.Ico 1 q,
        ZMod.castHom (dvd_pow_self q (by decide : 2 ≠ 0)) (ZMod q)
          ((-1 : ZMod (q ^ 2)) ^ (k - 1) * ((k : ℕ) : ZMod (q ^ 2))⁻¹) =
        ∑ k ∈ Finset.Ico 1 q, (-1 : ZMod q) ^ (k - 1) * ((k : ℕ) : ZMod q)⁻¹ := by
      refine Finset.sum_congr rfl fun k hk => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk
      rw [map_mul, map_pow, map_neg, map_one, cast_inv_q q k hq (Nat.not_dvd_of_pos_of_lt h1 h2)]
    have hB : ∑ k ∈ Finset.Ico 1 (q / 2 + 1),
        ZMod.castHom (dvd_pow_self q (by decide : 2 ≠ 0)) (ZMod q) (((k : ℕ) : ZMod (q ^ 2))⁻¹) =
        ∑ k ∈ Finset.Ico 1 (q / 2 + 1), ((k : ℕ) : ZMod q)⁻¹ := by
      refine Finset.sum_congr rfl fun k hk => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk
      exact cast_inv_q q k hq (Nat.not_dvd_of_pos_of_lt h1 (by omega))
    rw [hA, hB]
    have hsplit : ∑ k ∈ Finset.Ico 1 q, (-1 : ZMod q) ^ (k - 1) * ((k : ℕ) : ZMod q)⁻¹ =
        (∑ k ∈ Finset.Ico 1 q, ((k : ℕ) : ZMod q)⁻¹) -
          2 * ∑ k ∈ (Finset.Ico 1 q).filter Even, ((k : ℕ) : ZMod q)⁻¹ := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 q) Even,
        ← Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 q) Even (fun k => ((k : ℕ) : ZMod q)⁻¹)]
      have hev : ∑ k ∈ (Finset.Ico 1 q).filter Even, (-1 : ZMod q) ^ (k - 1) * ((k : ℕ) : ZMod q)⁻¹ =
          -∑ k ∈ (Finset.Ico 1 q).filter Even, ((k : ℕ) : ZMod q)⁻¹ := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        obtain ⟨hkI, ⟨t, ht⟩⟩ := Finset.mem_filter.mp hk
        obtain ⟨h1, _⟩ := Finset.mem_Ico.mp hkI
        have ho : Odd (k - 1) := ⟨t - 1, by omega⟩
        rw [ho.neg_one_pow]; ring
      have hod : ∑ k ∈ (Finset.Ico 1 q).filter (fun x => ¬ Even x), (-1 : ZMod q) ^ (k - 1) * ((k : ℕ) : ZMod q)⁻¹ =
          ∑ k ∈ (Finset.Ico 1 q).filter (fun x => ¬ Even x), ((k : ℕ) : ZMod q)⁻¹ := by
        refine Finset.sum_congr rfl fun k hk => ?_
        obtain ⟨hkI, hne⟩ := Finset.mem_filter.mp hk
        obtain ⟨h1, _⟩ := Finset.mem_Ico.mp hkI
        obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.mp hne
        have he : Even (k - 1) := ⟨t, by omega⟩
        rw [he.neg_one_pow, one_mul]
      rw [hev, hod]; ring
    have hev_bij : 2 * ∑ k ∈ (Finset.Ico 1 q).filter Even, ((k : ℕ) : ZMod q)⁻¹ =
        ∑ j ∈ Finset.Ico 1 (q / 2 + 1), ((j : ℕ) : ZMod q)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => k / 2) ?_ ?_ ?_ ?_
      · intro k hk
        obtain ⟨hkI, ⟨t, ht⟩⟩ := Finset.mem_filter.mp hk
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hkI
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro k1 hk1 k2 hk2 heq
        obtain ⟨_, ⟨t1, ht1⟩⟩ := Finset.mem_filter.mp hk1
        obtain ⟨_, ⟨t2, ht2⟩⟩ := Finset.mem_filter.mp hk2
        omega
      · intro j hj
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hj
        exact ⟨2 * j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ⟨j, by omega⟩⟩, by omega⟩
      · intro k hk
        obtain ⟨_, ⟨t, ht⟩⟩ := Finset.mem_filter.mp hk
        have hk2 : k = 2 * (k / 2) := by omega
        have h2ne : (2 : ZMod q) ≠ 0 := by
          intro h0; have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0))
          have := hq.two_le; omega
        conv_lhs => rw [hk2, Nat.cast_mul, Nat.cast_ofNat, mul_inv]
        rw [← mul_assoc, mul_inv_cancel₀ h2ne, one_mul]
    rw [hsplit, sum_inv_Ico_eq_zero q hq hq2, hev_bij]; ring
  linear_combination hmodq + h2sum

lemma sum_odd_add_even (q : ℕ) : ∀ j,
    (∑ i ∈ Finset.range j, ((2 * i + 1 : ℕ) : ZMod q)⁻¹) +
      (∑ i ∈ Finset.range j, ((2 * i + 2 : ℕ) : ZMod q)⁻¹) =
    ∑ k ∈ Finset.Ico 1 (2 * j + 1), ((k : ℕ) : ZMod q)⁻¹ := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ,
      show 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 by omega,
      Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega), ← ih]
    ring

lemma two_mul_sum_even (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) : ∀ j,
    (2 : ZMod q) * ∑ i ∈ Finset.range j, ((2 * i + 2 : ℕ) : ZMod q)⁻¹ =
      ∑ k ∈ Finset.Ico 1 (j + 1), ((k : ℕ) : ZMod q)⁻¹ := by
  have : Fact q.Prime := ⟨hq⟩
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h0; have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0))
    have := hq.two_le; omega
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, mul_add, Finset.sum_Ico_succ_top (show 1 ≤ j + 1 by omega), ih]
    congr 1
    rw [show 2 * j + 2 = 2 * (j + 1) by ring, Nat.cast_mul, Nat.cast_ofNat, mul_inv,
      ← mul_assoc, mul_inv_cancel₀ h2ne, one_mul]

lemma sum_odd_sub_even (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (j : ℕ) :
    (∑ i ∈ Finset.range j, ((2 * i + 1 : ℕ) : ZMod q)⁻¹) -
      (∑ i ∈ Finset.range j, ((2 * i + 2 : ℕ) : ZMod q)⁻¹) =
    ∑ k ∈ Finset.Ico (j + 1) (2 * j + 1), ((k : ℕ) : ZMod q)⁻¹ := by
  have h1 := sum_odd_add_even q j
  have h2 := two_mul_sum_even q hq hq2 j
  have h3 : ∑ k ∈ Finset.Ico 1 (2 * j + 1), ((k : ℕ) : ZMod q)⁻¹ =
      (∑ k ∈ Finset.Ico 1 (j + 1), ((k : ℕ) : ZMod q)⁻¹) +
        ∑ k ∈ Finset.Ico (j + 1) (2 * j + 1), ((k : ℕ) : ZMod q)⁻¹ :=
    (Finset.sum_Ico_consecutive _ (by omega) (by omega)).symm
  linear_combination h1 - h2 + h3

lemma P1_mod_q2 (q : ℕ) (hq : q.Prime) : ∀ j, 2 * j < q →
    (P1 q j : ZMod (q ^ 2)) =
      (-1 : ZMod (q ^ 2)) ^ j * ((∏ i ∈ Finset.range j, (2 * i + 1) : ℕ) : ZMod (q ^ 2)) *
        (1 - (q : ZMod (q ^ 2)) * ∑ i ∈ Finset.range j, ((2 * i + 1 : ℕ) : ZMod (q ^ 2))⁻¹) := by
  have hnil : (q : ZMod (q ^ 2)) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  intro j
  induction j with
  | zero => intro _; simp [P1]
  | succ j ih =>
    intro hj
    have ih' := ih (by omega)
    have hstep : P1 q (j + 1) = P1 q j * (q - (2 * j + 1)) := by
      show P1 q j * (q - 1 - 2 * j) = P1 q j * (q - (2 * j + 1)); congr 1; omega
    have hu : IsUnit ((2 * j + 1 : ℕ) : ZMod (q ^ 2)) :=
      unit_of_not_dvd q 2 (2 * j + 1) hq (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    have hinv : ((2 * j + 1 : ℕ) : ZMod (q ^ 2)) * ((2 * j + 1 : ℕ) : ZMod (q ^ 2))⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ hu
    rw [hstep, Nat.cast_mul, ih', Nat.cast_sub (by omega), Finset.prod_range_succ, Finset.sum_range_succ,
      Nat.cast_mul, pow_succ (-1 : ZMod (q ^ 2)) j]
    set a : ZMod (q ^ 2) := ((2 * j + 1 : ℕ) : ZMod (q ^ 2))
    set P : ZMod (q ^ 2) := ((∏ i ∈ Finset.range j, (2 * i + 1) : ℕ) : ZMod (q ^ 2))
    set S : ZMod (q ^ 2) := ∑ i ∈ Finset.range j, ((2 * i + 1 : ℕ) : ZMod (q ^ 2))⁻¹
    have hq_eq : (q : ZMod (q ^ 2)) * a * a⁻¹ = (q : ZMod (q ^ 2)) := by
      rw [mul_assoc, hinv, mul_one]
    calc (-1 : ZMod (q ^ 2)) ^ j * P * (1 - (q : ZMod (q ^ 2)) * S) * ((q : ZMod (q ^ 2)) - a)
        = (-1 : ZMod (q ^ 2)) ^ j * P *
            (-a + (q : ZMod (q ^ 2)) + (q : ZMod (q ^ 2)) * a * S - (q : ZMod (q ^ 2)) ^ 2 * S) := by ring
      _ = (-1 : ZMod (q ^ 2)) ^ j * P *
            (-a + (q : ZMod (q ^ 2)) * a * a⁻¹ + (q : ZMod (q ^ 2)) * a * S) := by
              rw [hnil, zero_mul, sub_zero, hq_eq]
      _ = (-1 : ZMod (q ^ 2)) ^ j * (-1) * (P * a) * (1 - (q : ZMod (q ^ 2)) * (S + a⁻¹)) := by ring

lemma P4_mod_q2 (q : ℕ) (hq : q.Prime) : ∀ j, 2 * j < q →
    (P4 q j : ZMod (q ^ 2)) =
      (-4 : ZMod (q ^ 2)) ^ j * ((2 ^ j * j.factorial : ℕ) : ZMod (q ^ 2)) *
        (1 - (q : ZMod (q ^ 2)) * ∑ i ∈ Finset.range j, ((2 * i + 2 : ℕ) : ZMod (q ^ 2))⁻¹) := by
  have hnil : (q : ZMod (q ^ 2)) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  intro j
  induction j with
  | zero => intro _; simp [P4]
  | succ j ih =>
    intro hj
    have ih' := ih (by omega)
    have hstep : P4 q (j + 1) = P4 q j * (4 * (q - (2 * j + 2))) := by
      show P4 q j * (4 * (q - 2 - 2 * j)) = P4 q j * (4 * (q - (2 * j + 2))); congr 2; omega
    have hu : IsUnit ((2 * j + 2 : ℕ) : ZMod (q ^ 2)) :=
      unit_of_not_dvd q 2 (2 * j + 2) hq (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    have hinv : ((2 * j + 2 : ℕ) : ZMod (q ^ 2)) * ((2 * j + 2 : ℕ) : ZMod (q ^ 2))⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ hu
    have hfac_cast : ((2 ^ (j + 1) * (j + 1).factorial : ℕ) : ZMod (q ^ 2)) =
        ((2 ^ j * j.factorial : ℕ) : ZMod (q ^ 2)) * ((2 * j + 2 : ℕ) : ZMod (q ^ 2)) := by
      rw [← Nat.cast_mul]; congr 1; rw [pow_succ, Nat.factorial_succ]; ring
    have hstep_cast : ((4 * (q - (2 * j + 2)) : ℕ) : ZMod (q ^ 2)) =
        4 * ((q : ZMod (q ^ 2)) - ((2 * j + 2 : ℕ) : ZMod (q ^ 2))) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega)]
    rw [hstep, Nat.cast_mul, ih', hstep_cast,
      Finset.sum_range_succ, pow_succ (-4 : ZMod (q ^ 2)) j, hfac_cast]
    set a : ZMod (q ^ 2) := ((2 * j + 2 : ℕ) : ZMod (q ^ 2))
    set P : ZMod (q ^ 2) := ((2 ^ j * j.factorial : ℕ) : ZMod (q ^ 2))
    set S : ZMod (q ^ 2) := ∑ i ∈ Finset.range j, ((2 * i + 2 : ℕ) : ZMod (q ^ 2))⁻¹
    have hq_eq : (q : ZMod (q ^ 2)) * a * a⁻¹ = (q : ZMod (q ^ 2)) := by
      rw [mul_assoc, hinv, mul_one]
    calc (-4 : ZMod (q ^ 2)) ^ j * P * (1 - (q : ZMod (q ^ 2)) * S) * (4 * ((q : ZMod (q ^ 2)) - a))
        = (-4 : ZMod (q ^ 2)) ^ j * 4 * P *
            (-a + (q : ZMod (q ^ 2)) + (q : ZMod (q ^ 2)) * a * S - (q : ZMod (q ^ 2)) ^ 2 * S) := by ring
      _ = (-4 : ZMod (q ^ 2)) ^ j * 4 * P *
            (-a + (q : ZMod (q ^ 2)) * a * a⁻¹ + (q : ZMod (q ^ 2)) * a * S) := by
              rw [hnil, zero_mul, sub_zero, hq_eq]
      _ = (-4 : ZMod (q ^ 2)) ^ j * (-4) * (P * a) * (1 - (q : ZMod (q ^ 2)) * (S + a⁻¹)) := by ring

lemma two_pow_sub_one_sq_zero (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) :
    ((2 : ZMod (q ^ 2)) ^ (q - 1) - 1) ^ 2 = 0 := by
  have : Fact q.Prime := ⟨hq⟩
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h0; have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0))
    have := hq.two_le; omega
  have h0 : ZMod.castHom (dvd_pow_self q (by decide : 2 ≠ 0)) (ZMod q) ((2 : ZMod (q ^ 2)) ^ (q - 1) - 1) = 0 := by
    rw [map_sub, map_pow, map_ofNat, map_one, ZMod.pow_card_sub_one_eq_one h2ne, sub_self]
  have : NeZero (q ^ 2) := ⟨pow_ne_zero 2 hq.ne_zero⟩
  set w : ZMod (q ^ 2) := (2 : ZMod (q ^ 2)) ^ (q - 1) - 1
  rw [← ZMod.natCast_zmod_val w, map_natCast, ZMod.natCast_eq_zero_iff] at h0
  rw [← ZMod.natCast_zmod_val w, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  exact pow_dvd_pow_of_dvd h0 2

lemma q_mul_two_pow_sub_one (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) :
    (q : ZMod (q ^ 2)) * ((2 : ZMod (q ^ 2)) ^ (q - 1) - 1) = 0 := by
  have : Fact q.Prime := ⟨hq⟩
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h0; have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0))
    have := hq.two_le; omega
  apply mul_q_eq_zero_of_castHom q hq.pos
  rw [map_sub, map_pow, map_ofNat, map_one, ZMod.pow_card_sub_one_eq_one h2ne, sub_self]

/-- Closed-form mod-`q^2` value of `16^j * C(2(h - j), h - j)` for `2 * j < q`. -/
lemma cb_near_half_mod_q2 (q j : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hj : 2 * j < q) :
    (16 : ZMod (q ^ 2)) ^ j * (Nat.centralBinom (q / 2 - j) : ZMod (q ^ 2)) =
      (-1 : ZMod (q ^ 2)) ^ (q / 2) * (Nat.centralBinom j : ZMod (q ^ 2)) *
        (1 + 2 * ((2 : ZMod (q ^ 2)) ^ (q - 1) - 1) -
          (q : ZMod (q ^ 2)) * ∑ k ∈ Finset.Ico (j + 1) (2 * j + 1), ((k : ℕ) : ZMod (q ^ 2))⁻¹) := by
  have hqodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq2
  set h := q / 2
  have hqeq : 2 * h + 1 = q := by omega
  have hnil : (q : ZMod (q ^ 2)) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hw2 := two_pow_sub_one_sq_zero q hq hq2
  have hqw := q_mul_two_pow_sub_one q hq hq2
  have hmor : (Nat.centralBinom h : ZMod (q ^ 2)) = (-16 : ZMod (q ^ 2)) ^ h :=
    morley_q q hq hq2
  have h16h : (-16 : ZMod (q ^ 2)) ^ h = (-1 : ZMod (q ^ 2)) ^ h * (1 + 2 * ((2 : ZMod (q ^ 2)) ^ (q - 1) - 1)) := by
    have h4 : (16 : ZMod (q ^ 2)) ^ h = ((2 : ZMod (q ^ 2)) ^ (q - 1)) ^ 2 := by
      calc (16 : ZMod (q ^ 2)) ^ h = ((2 : ZMod (q ^ 2)) ^ 4) ^ h := by norm_num
        _ = (2 : ZMod (q ^ 2)) ^ (4 * h) := by rw [← pow_mul]
        _ = (2 : ZMod (q ^ 2)) ^ ((q - 1) * 2) := by congr 1; omega
        _ = ((2 : ZMod (q ^ 2)) ^ (q - 1)) ^ 2 := by rw [pow_mul]
    calc (-16 : ZMod (q ^ 2)) ^ h = ((-1 : ZMod (q ^ 2)) * 16) ^ h := by ring
      _ = (-1 : ZMod (q ^ 2)) ^ h * (16 : ZMod (q ^ 2)) ^ h := mul_pow _ _ _
      _ = (-1 : ZMod (q ^ 2)) ^ h * ((2 : ZMod (q ^ 2)) ^ (q - 1)) ^ 2 := by rw [h4]
      _ = (-1 : ZMod (q ^ 2)) ^ h * (1 + 2 * ((2 : ZMod (q ^ 2)) ^ (q - 1) - 1)) := by
          linear_combination (-1 : ZMod (q ^ 2)) ^ h * hw2
  have hrat := congrArg (Nat.cast : ℕ → ZMod (q ^ 2)) (ratio h j (by omega))
  rw [hqeq] at hrat
  push_cast at hrat
  rw [hmor, h16h, P1_mod_q2 q hq j hj, P4_mod_q2 q hq j hj] at hrat
  have h2jf_cast : ((2 ^ j * j.factorial : ℕ) : ZMod (q ^ 2)) = (2 : ZMod (q ^ 2)) ^ j * (j.factorial : ZMod (q ^ 2)) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [h2jf_cast] at hrat
  have hfco := congrArg (Nat.cast : ℕ → ZMod (q ^ 2)) (fact_cb_odd j)
  push_cast at hfco
  have hdiff_q : (q : ZMod (q ^ 2)) *
      ((∑ i ∈ Finset.range j, ((2 * i + 1 : ℕ) : ZMod (q ^ 2))⁻¹) -
        (∑ i ∈ Finset.range j, ((2 * i + 2 : ℕ) : ZMod (q ^ 2))⁻¹)) =
      (q : ZMod (q ^ 2)) * ∑ k ∈ Finset.Ico (j + 1) (2 * j + 1), ((k : ℕ) : ZMod (q ^ 2))⁻¹ := by
    have h0 : (q : ZMod (q ^ 2)) *
        (((∑ i ∈ Finset.range j, ((2 * i + 1 : ℕ) : ZMod (q ^ 2))⁻¹) -
          (∑ i ∈ Finset.range j, ((2 * i + 2 : ℕ) : ZMod (q ^ 2))⁻¹)) -
          ∑ k ∈ Finset.Ico (j + 1) (2 * j + 1), ((k : ℕ) : ZMod (q ^ 2))⁻¹) = 0 := by
      apply mul_q_eq_zero_of_castHom q hq.pos
      simp only [map_sub, map_sum]
      have h1 : ∑ i ∈ Finset.range j,
          ZMod.castHom (dvd_pow_self q (by decide : 2 ≠ 0)) (ZMod q) (((2 * i + 1 : ℕ) : ZMod (q ^ 2))⁻¹) =
          ∑ i ∈ Finset.range j, ((2 * i + 1 : ℕ) : ZMod q)⁻¹ :=
        Finset.sum_congr rfl fun i hi =>
          cast_inv_q q (2 * i + 1) hq (Nat.not_dvd_of_pos_of_lt (by omega) (by have := Finset.mem_range.mp hi; omega))
      have h2 : ∑ i ∈ Finset.range j,
          ZMod.castHom (dvd_pow_self q (by decide : 2 ≠ 0)) (ZMod q) (((2 * i + 2 : ℕ) : ZMod (q ^ 2))⁻¹) =
          ∑ i ∈ Finset.range j, ((2 * i + 2 : ℕ) : ZMod q)⁻¹ :=
        Finset.sum_congr rfl fun i hi =>
          cast_inv_q q (2 * i + 2) hq (Nat.not_dvd_of_pos_of_lt (by omega) (by have := Finset.mem_range.mp hi; omega))
      have h3 : ∑ k ∈ Finset.Ico (j + 1) (2 * j + 1),
          ZMod.castHom (dvd_pow_self q (by decide : 2 ≠ 0)) (ZMod q) (((k : ℕ) : ZMod (q ^ 2))⁻¹) =
          ∑ k ∈ Finset.Ico (j + 1) (2 * j + 1), ((k : ℕ) : ZMod q)⁻¹ :=
        Finset.sum_congr rfl fun k hk => by
          obtain ⟨a, b⟩ := Finset.mem_Ico.mp hk
          exact cast_inv_q q k hq (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
      rw [h1, h2, h3, sum_odd_sub_even q hq hq2 j, sub_self]
    linear_combination h0
  set Sodd := ∑ i ∈ Finset.range j, ((2 * i + 1 : ℕ) : ZMod (q ^ 2))⁻¹
  set Seven := ∑ i ∈ Finset.range j, ((2 * i + 2 : ℕ) : ZMod (q ^ 2))⁻¹
  set Dj := ∑ k ∈ Finset.Ico (j + 1) (2 * j + 1), ((k : ℕ) : ZMod (q ^ 2))⁻¹
  have hunit_fac : IsUnit ((j.factorial : ℕ) : ZMod (q ^ 2)) :=
    unit_of_not_dvd q 2 j.factorial hq (by rw [hq.dvd_factorial]; omega)
  have hunit_neg1 : IsUnit ((-1 : ZMod (q ^ 2)) ^ j) := (isUnit_one.neg).pow j
  have hunit_2 : IsUnit ((2 : ZMod (q ^ 2)) ^ j) :=
    (unit_of_not_dvd q 2 2 hq (Nat.not_dvd_of_pos_of_lt (by decide) (by have := hq.two_le; omega))).pow j
  have hunit_lin : IsUnit (1 - (q : ZMod (q ^ 2)) * Seven) :=
    isUnit_iff_exists_inv.mpr ⟨1 + (q : ZMod (q ^ 2)) * Seven, by linear_combination -Seven ^ 2 * hnil⟩
  have h16_split : (16 : ZMod (q ^ 2)) ^ j * (-1 : ZMod (q ^ 2)) ^ j =
      (-4 : ZMod (q ^ 2)) ^ j * (2 : ZMod (q ^ 2)) ^ j * (2 : ZMod (q ^ 2)) ^ j := by
    rw [← mul_pow, ← mul_pow, ← mul_pow]; norm_num
  apply ((hunit_neg1.mul (hunit_2.mul hunit_fac)).mul hunit_lin).mul_left_cancel
  set w := (2 : ZMod (q ^ 2)) ^ (q - 1) - 1
  have hLHS : ((-1 : ZMod (q ^ 2)) ^ j * ((2 : ZMod (q ^ 2)) ^ j * (j.factorial : ZMod (q ^ 2))) *
        (1 - (q : ZMod (q ^ 2)) * Seven)) *
      ((16 : ZMod (q ^ 2)) ^ j * (Nat.centralBinom (h - j) : ZMod (q ^ 2))) =
      (2 : ZMod (q ^ 2)) ^ j * (2 : ZMod (q ^ 2)) ^ j *
        ((Nat.centralBinom (h - j) : ZMod (q ^ 2)) *
          ((-4 : ZMod (q ^ 2)) ^ j * ((2 : ZMod (q ^ 2)) ^ j * (j.factorial : ZMod (q ^ 2))) *
            (1 - (q : ZMod (q ^ 2)) * Seven))) := by
    linear_combination (2 : ZMod (q ^ 2)) ^ j * (j.factorial : ZMod (q ^ 2)) *
      (1 - (q : ZMod (q ^ 2)) * Seven) * (Nat.centralBinom (h - j) : ZMod (q ^ 2)) * h16_split
  rw [hLHS, hrat]
  have hprod_cast : ((∏ i ∈ Finset.range j, (2 * i + 1) : ℕ) : ZMod (q ^ 2)) =
      ∏ x ∈ Finset.range j, (2 * (x : ZMod (q ^ 2)) + 1) := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [hprod_cast]
  linear_combination
    -((-1 : ZMod (q ^ 2)) ^ j * (-1 : ZMod (q ^ 2)) ^ h * (2 : ZMod (q ^ 2)) ^ j *
      (1 + 2 * w) * (1 - (q : ZMod (q ^ 2)) * Sodd) * hfco) +
    (-1 : ZMod (q ^ 2)) ^ j * (-1 : ZMod (q ^ 2)) ^ h * (2 : ZMod (q ^ 2)) ^ j *
      (j.factorial : ZMod (q ^ 2)) * (Nat.centralBinom j : ZMod (q ^ 2)) *
      (-hdiff_q - 2 * (Sodd - Seven) * hqw - Seven * Dj * hnil)

/-- Closed-form mod-`q^2` value of `q * A(h - j)` for `2 * j < q`. -/
lemma q_mul_A_near_half (q j : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hj : 2 * j < q) :
    (q : ZMod (q ^ 2)) *
        ∑ r ∈ Finset.Ico (q / 2 - j + 1) (2 * (q / 2 - j) + 1), ((r : ℕ) : ZMod (q ^ 2))⁻¹ =
      2 * ((2 : ZMod (q ^ 2)) ^ (q - 1) - 1) -
        (q : ZMod (q ^ 2)) * ∑ k ∈ Finset.Ico (j + 1) (2 * j + 1), ((k : ℕ) : ZMod (q ^ 2))⁻¹ := by
  have : Fact q.Prime := ⟨hq⟩
  have hqodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq2
  set h := q / 2
  have hqeq : q = 2 * h + 1 := by omega
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h0; have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0))
    have := hq.two_le; omega
  have hmodq : (q : ZMod (q ^ 2)) *
      ((∑ r ∈ Finset.Ico (h - j + 1) (2 * (h - j) + 1), ((r : ℕ) : ZMod (q ^ 2))⁻¹) +
        (∑ k ∈ Finset.Ico 1 (h + 1), ((k : ℕ) : ZMod (q ^ 2))⁻¹) +
        (∑ k ∈ Finset.Ico (j + 1) (2 * j + 1), ((k : ℕ) : ZMod (q ^ 2))⁻¹)) = 0 := by
    apply mul_q_eq_zero_of_castHom q hq.pos
    simp only [map_add, map_sum]
    have hA : ∑ r ∈ Finset.Ico (h - j + 1) (2 * (h - j) + 1),
        ZMod.castHom (dvd_pow_self q (by decide : 2 ≠ 0)) (ZMod q) (((r : ℕ) : ZMod (q ^ 2))⁻¹) =
        ∑ r ∈ Finset.Ico (h - j + 1) (2 * (h - j) + 1), ((r : ℕ) : ZMod q)⁻¹ :=
      Finset.sum_congr rfl fun r hr => by
        obtain ⟨a, b⟩ := Finset.mem_Ico.mp hr
        exact cast_inv_q q r hq (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    have hB : ∑ k ∈ Finset.Ico 1 (h + 1),
        ZMod.castHom (dvd_pow_self q (by decide : 2 ≠ 0)) (ZMod q) (((k : ℕ) : ZMod (q ^ 2))⁻¹) =
        ∑ k ∈ Finset.Ico 1 (h + 1), ((k : ℕ) : ZMod q)⁻¹ :=
      Finset.sum_congr rfl fun k hk => by
        obtain ⟨a, b⟩ := Finset.mem_Ico.mp hk
        exact cast_inv_q q k hq (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    have hC : ∑ k ∈ Finset.Ico (j + 1) (2 * j + 1),
        ZMod.castHom (dvd_pow_self q (by decide : 2 ≠ 0)) (ZMod q) (((k : ℕ) : ZMod (q ^ 2))⁻¹) =
        ∑ k ∈ Finset.Ico (j + 1) (2 * j + 1), ((k : ℕ) : ZMod q)⁻¹ :=
      Finset.sum_congr rfl fun k hk => by
        obtain ⟨a, b⟩ := Finset.mem_Ico.mp hk
        exact cast_inv_q q k hq (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    rw [hA, hB, hC]
    have hfull := sum_inv_Ico_eq_zero q hq hq2
    have hsplit1 : (∑ r ∈ Finset.Ico 1 (2 * (h - j) + 1), ((r : ℕ) : ZMod q)⁻¹) +
        (∑ r ∈ Finset.Ico (2 * (h - j) + 1) q, ((r : ℕ) : ZMod q)⁻¹) = 0 := by
      rw [Finset.sum_Ico_consecutive _ (by omega) (by omega), hfull]
    have htail1 : ∑ r ∈ Finset.Ico (2 * (h - j) + 1) q, ((r : ℕ) : ZMod q)⁻¹ =
        -∑ k ∈ Finset.Ico 1 (2 * j + 1), ((k : ℕ) : ZMod q)⁻¹ := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun r _ => q - r) ?_ ?_ ?_ ?_
      · intro r hr; obtain ⟨a, b⟩ := Finset.mem_Ico.mp hr; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro r1 hr1 r2 hr2 heq
        obtain ⟨_, _⟩ := Finset.mem_Ico.mp hr1; obtain ⟨_, _⟩ := Finset.mem_Ico.mp hr2; omega
      · intro k hk; obtain ⟨a, b⟩ := Finset.mem_Ico.mp hk
        exact ⟨q - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro r hr
        obtain ⟨a, b⟩ := Finset.mem_Ico.mp hr
        have hsub : ((q - r : ℕ) : ZMod q) = -((r : ℕ) : ZMod q) := by
          rw [Nat.cast_sub b.le, ZMod.natCast_self, zero_sub]
        rw [hsub, inv_neg, neg_neg]
    have hsplit2 : (∑ r ∈ Finset.Ico 1 (h - j + 1), ((r : ℕ) : ZMod q)⁻¹) +
        (∑ r ∈ Finset.Ico (h - j + 1) (2 * (h - j) + 1), ((r : ℕ) : ZMod q)⁻¹) =
        ∑ r ∈ Finset.Ico 1 (2 * (h - j) + 1), ((r : ℕ) : ZMod q)⁻¹ :=
      Finset.sum_Ico_consecutive _ (by omega) (by omega)
    have hsplit3 : (∑ k ∈ Finset.Ico 1 (h - j + 1), ((k : ℕ) : ZMod q)⁻¹) +
        (∑ k ∈ Finset.Ico (h - j + 1) (h + 1), ((k : ℕ) : ZMod q)⁻¹) =
        ∑ k ∈ Finset.Ico 1 (h + 1), ((k : ℕ) : ZMod q)⁻¹ :=
      Finset.sum_Ico_consecutive _ (by omega) (by omega)
    have htail2 : ∑ k ∈ Finset.Ico (h - j + 1) (h + 1), ((k : ℕ) : ZMod q)⁻¹ =
        -2 * ∑ i ∈ Finset.range j, ((2 * i + 1 : ℕ) : ZMod q)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => h - k) ?_ ?_ ?_ ?_
      · intro k hk; obtain ⟨a, b⟩ := Finset.mem_Ico.mp hk; exact Finset.mem_range.mpr (by omega)
      · intro k1 hk1 k2 hk2 heq
        obtain ⟨_, _⟩ := Finset.mem_Ico.mp hk1; obtain ⟨_, _⟩ := Finset.mem_Ico.mp hk2; omega
      · intro i hi; have := Finset.mem_range.mp hi
        exact ⟨h - i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        obtain ⟨a, b⟩ := Finset.mem_Ico.mp hk
        have heq : 2 * k + (2 * (h - k) + 1) = q := by omega
        have hcz := congrArg (Nat.cast : ℕ → ZMod q) heq
        push_cast at hcz
        rw [ZMod.natCast_self] at hcz
        have hk_ne : ((k : ℕ) : ZMod q) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
        have ho_ne : ((2 * (h - k) + 1 : ℕ) : ZMod q) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
        have hrel : (2 : ZMod q) * ((k : ℕ) : ZMod q) = -((2 * (h - k) + 1 : ℕ) : ZMod q) := by
          push_cast; linear_combination hcz
        apply mul_left_cancel₀ ho_ne
        calc ((2 * (h - k) + 1 : ℕ) : ZMod q) * ((k : ℕ) : ZMod q)⁻¹
            = -(2 * ((k : ℕ) : ZMod q)) * ((k : ℕ) : ZMod q)⁻¹ := by rw [← neg_eq_iff_eq_neg.mpr hrel]
          _ = -2 * (((k : ℕ) : ZMod q) * ((k : ℕ) : ZMod q)⁻¹) := by ring
          _ = -2 := by rw [mul_inv_cancel₀ hk_ne, mul_one]
          _ = -2 * (((2 * (h - k) + 1 : ℕ) : ZMod q) * ((2 * (h - k) + 1 : ℕ) : ZMod q)⁻¹) := by
              rw [mul_inv_cancel₀ ho_ne, mul_one]
          _ = ((2 * (h - k) + 1 : ℕ) : ZMod q) * (-2 * ((2 * (h - k) + 1 : ℕ) : ZMod q)⁻¹) := by ring
    have hso := sum_odd_add_even q j
    have h2e := two_mul_sum_even q hq hq2 j
    have hsplit4 : (∑ k ∈ Finset.Ico 1 (j + 1), ((k : ℕ) : ZMod q)⁻¹) +
        (∑ k ∈ Finset.Ico (j + 1) (2 * j + 1), ((k : ℕ) : ZMod q)⁻¹) =
        ∑ k ∈ Finset.Ico 1 (2 * j + 1), ((k : ℕ) : ZMod q)⁻¹ :=
      Finset.sum_Ico_consecutive _ (by omega) (by omega)
    linear_combination hsplit2 - hsplit3 + htail2 + hsplit1 - htail1 - 2 * hso + h2e + hsplit4
  have hleh := lehmer_half_harmonic q hq hq2
  linear_combination hmodq - hleh

lemma q_mul_Lm_Dneg (q m j : ℕ) (hq : q.Prime) (hjm : j ≤ m) (h2m : 2 * m < q) :
    (q : ZMod (q ^ 2)) * (((2 * m).factorial : ℕ) : ZMod (q ^ 2)) *
        (∑ k ∈ Finset.Ico (j + 1) (2 * j + 1), ((k : ℕ) : ZMod (q ^ 2))⁻¹) =
      (q : ZMod (q ^ 2)) * (DnegNat (2 * m).factorial j : ZMod (q ^ 2)) := by
  have h0 : (q : ZMod (q ^ 2)) *
      ((((2 * m).factorial : ℕ) : ZMod (q ^ 2)) *
          (∑ k ∈ Finset.Ico (j + 1) (2 * j + 1), ((k : ℕ) : ZMod (q ^ 2))⁻¹) -
        (DnegNat (2 * m).factorial j : ZMod (q ^ 2))) = 0 := by
    apply mul_q_eq_zero_of_castHom q hq.pos
    rw [map_sub, map_mul, map_natCast, map_natCast, map_sum, DnegNat, sumDiv_eq,
      show j + 1 + j = 2 * j + 1 by omega, Nat.cast_sum, Finset.mul_sum]
    rw [sub_eq_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
    rw [cast_inv_q q k hq (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))]
    have hdvd : k ∣ (2 * m).factorial := Nat.dvd_factorial (by omega) (by omega)
    have hmul : k * ((2 * m).factorial / k) = (2 * m).factorial := Nat.mul_div_cancel' hdvd
    have hkz : ((k : ℕ) : ZMod q) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have : Fact q.Prime := ⟨hq⟩
    apply mul_left_cancel₀ hkz
    calc ((k : ℕ) : ZMod q) * ((((2 * m).factorial : ℕ) : ZMod q) * ((k : ℕ) : ZMod q)⁻¹)
        = (((2 * m).factorial : ℕ) : ZMod q) * (((k : ℕ) : ZMod q) * ((k : ℕ) : ZMod q)⁻¹) := by ring
      _ = (((2 * m).factorial : ℕ) : ZMod q) := by rw [mul_inv_cancel₀ hkz, mul_one]
      _ = ((k : ℕ) : ZMod q) * (((2 * m).factorial / k : ℕ) : ZMod q) := by rw [← Nat.cast_mul, hmul]
  linear_combination h0

/-- Second-order refutation: `mod2Refuted q j2 j1 j0 = true` rules out `C(2c, c) ≡ 2 [MOD q^2]`. -/
lemma not_cb_mod_q2_of_mod2Refuted (q j2 j1 j0 : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q)
    (hqbig : q < 2 ^ 64)
    (hj2 : j2 < q / 2) (hj1 : j1 ≤ q / 2) (hj0 : j0 < q / 2) (hS : j2 + j1 + j0 ≤ 12)
    (href : mod2Refuted q j2 j1 j0 = true) :
    ¬ Nat.centralBinom ((q / 2 - j2) * q * q + (q / 2 - j1) * q + (q / 2 - j0)) ≡ 2 [MOD q ^ 2] := by
  intro hcb
  have hq2 : q ≠ 2 := by omega
  have hqodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq2
  set h := q / 2
  set d2 := h - j2
  set d1 := h - j1
  set d0 := h - j0
  set c := (d2 * q + d1) * q + d0
  have hc_eq : (q / 2 - j2) * q * q + (q / 2 - j1) * q + (q / 2 - j0) = c := by dsimp only [c, d2, d1, d0]; ring
  rw [hc_eq] at hcb
  have hnil : (q : ZMod (q ^ 2)) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hw2 := two_pow_sub_one_sq_zero q hq hq2
  have hqw := q_mul_two_pow_sub_one q hq hq2
  have hg0 := granville_step_mod_q2 q (d2 * q + d1) d0 hq hq2 (by omega)
  have hg1 := granville_step_mod_q2 q d2 d1 hq hq2 (by omega)
  have hcb_z : (Nat.centralBinom c : ZMod (q ^ 2)) = 2 := by
    have := (ZMod.natCast_eq_natCast_iff _ 2 (q ^ 2)).mpr hcb
    exact_mod_cast this
  rw [hg1] at hg0
  rw [hcb_z] at hg0
  have h2m0 : (2 * ((d2 * q + d1 : ℕ) : ZMod (q ^ 2))) * (q : ZMod (q ^ 2)) =
      -((2 * j1 + 1 : ℕ) : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) := by
    have hsub : 2 * d1 + (2 * j1 + 1) = q := by omega
    have hcz := congrArg (Nat.cast : ℕ → ZMod (q ^ 2)) hsub
    push_cast at hcz
    push_cast
    linear_combination (q : ZMod (q ^ 2)) * hcz + (2 * (d2 : ZMod (q ^ 2)) + 1) * hnil
  have h2m1 : (2 * (d2 : ZMod (q ^ 2))) * (q : ZMod (q ^ 2)) =
      -((2 * j2 + 1 : ℕ) : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) := by
    have hsub : 2 * d2 + (2 * j2 + 1) = q := by omega
    have hcz := congrArg (Nat.cast : ℕ → ZMod (q ^ 2)) hsub
    push_cast at hcz
    push_cast
    linear_combination (q : ZMod (q ^ 2)) * hcz + hnil
  set A0 := ∑ r ∈ Finset.Ico (d0 + 1) (2 * d0 + 1), ((r : ℕ) : ZMod (q ^ 2))⁻¹
  set A1 := ∑ r ∈ Finset.Ico (d1 + 1) (2 * d1 + 1), ((r : ℕ) : ZMod (q ^ 2))⁻¹
  set D2 := ∑ k ∈ Finset.Ico (j2 + 1) (2 * j2 + 1), ((k : ℕ) : ZMod (q ^ 2))⁻¹
  set D1 := ∑ k ∈ Finset.Ico (j1 + 1) (2 * j1 + 1), ((k : ℕ) : ZMod (q ^ 2))⁻¹
  set D0 := ∑ k ∈ Finset.Ico (j0 + 1) (2 * j0 + 1), ((k : ℕ) : ZMod (q ^ 2))⁻¹
  set w := (2 : ZMod (q ^ 2)) ^ (q - 1) - 1
  have hqA0 : (q : ZMod (q ^ 2)) * A0 = 2 * w - (q : ZMod (q ^ 2)) * D0 :=
    q_mul_A_near_half q j0 hq hq2 (by omega)
  have hqA1 : (q : ZMod (q ^ 2)) * A1 = 2 * w - (q : ZMod (q ^ 2)) * D1 :=
    q_mul_A_near_half q j1 hq hq2 (by omega)
  have hcb2 := cb_near_half_mod_q2 q j2 hq hq2 (by omega)
  have hcb1 := cb_near_half_mod_q2 q j1 hq hq2 (by omega)
  have hcb0 := cb_near_half_mod_q2 q j0 hq hq2 (by omega)
  have hcube : (-1 : ZMod (q ^ 2)) ^ h * (-1 : ZMod (q ^ 2)) ^ h * (-1 : ZMod (q ^ 2)) ^ h =
      (-1 : ZMod (q ^ 2)) ^ h := by
    have hsq : (-1 : ZMod (q ^ 2)) ^ h * (-1 : ZMod (q ^ 2)) ^ h = 1 := by rw [← mul_pow]; norm_num
    rw [hsq, one_mul]
  set S := j2 + j1 + j0
  set P := Nat.centralBinom j2 * Nat.centralBinom j1 * Nat.centralBinom j0
  have hmain : (2 : ZMod (q ^ 2)) * (16 : ZMod (q ^ 2)) ^ S =
      (-1 : ZMod (q ^ 2)) ^ h * (P : ZMod (q ^ 2)) *
        (1 + (2 - 4 * ((j1 : ZMod (q ^ 2)) + (j2 : ZMod (q ^ 2)))) * w +
          (q : ZMod (q ^ 2)) * (2 * (j2 : ZMod (q ^ 2)) * D1 + 2 * (j1 : ZMod (q ^ 2)) * D0 - D2)) := by
    have h16S : (16 : ZMod (q ^ 2)) ^ S =
        (16 : ZMod (q ^ 2)) ^ j2 * (16 : ZMod (q ^ 2)) ^ j1 * (16 : ZMod (q ^ 2)) ^ j0 := by
      dsimp only [S]; rw [pow_add, pow_add]
    have hstep1 : (2 : ZMod (q ^ 2)) * (16 : ZMod (q ^ 2)) ^ S =
        ((16 : ZMod (q ^ 2)) ^ j2 * (Nat.centralBinom d2 : ZMod (q ^ 2))) *
          ((16 : ZMod (q ^ 2)) ^ j1 * (Nat.centralBinom d1 : ZMod (q ^ 2))) *
          ((16 : ZMod (q ^ 2)) ^ j0 * (Nat.centralBinom d0 : ZMod (q ^ 2))) *
          (1 + 2 * (d2 : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) * A1) *
          (1 + 2 * ((d2 * q + d1 : ℕ) : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) * A0) := by
      rw [h16S]; linear_combination (16 : ZMod (q ^ 2)) ^ j2 * (16 : ZMod (q ^ 2)) ^ j1 *
        (16 : ZMod (q ^ 2)) ^ j0 * hg0
    rw [hcb2, hcb1, hcb0] at hstep1
    have hcar1 : 2 * (d2 : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) * A1 =
        -((2 * j2 + 1 : ℕ) : ZMod (q ^ 2)) * (2 * w - (q : ZMod (q ^ 2)) * D1) := by
      rw [h2m1]; linear_combination -((2 * j2 + 1 : ℕ) : ZMod (q ^ 2)) * hqA1
    have hcar0 : 2 * ((d2 * q + d1 : ℕ) : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) * A0 =
        -((2 * j1 + 1 : ℕ) : ZMod (q ^ 2)) * (2 * w - (q : ZMod (q ^ 2)) * D0) := by
      rw [h2m0]; linear_combination -((2 * j1 + 1 : ℕ) : ZMod (q ^ 2)) * hqA0
    rw [hcar1, hcar0] at hstep1
    have hPcast : (P : ZMod (q ^ 2)) =
        (Nat.centralBinom j2 : ZMod (q ^ 2)) * (Nat.centralBinom j1 : ZMod (q ^ 2)) *
          (Nat.centralBinom j0 : ZMod (q ^ 2)) := by dsimp only [P]; push_cast; ring
    have hlin : (1 + 2 * w - (q : ZMod (q ^ 2)) * D2) * (1 + 2 * w - (q : ZMod (q ^ 2)) * D1) *
        (1 + 2 * w - (q : ZMod (q ^ 2)) * D0) *
        (1 + -((2 * j2 + 1 : ℕ) : ZMod (q ^ 2)) * (2 * w - (q : ZMod (q ^ 2)) * D1)) *
        (1 + -((2 * j1 + 1 : ℕ) : ZMod (q ^ 2)) * (2 * w - (q : ZMod (q ^ 2)) * D0)) =
        1 + (2 - 4 * ((j1 : ZMod (q ^ 2)) + (j2 : ZMod (q ^ 2)))) * w +
          (q : ZMod (q ^ 2)) * (2 * (j2 : ZMod (q ^ 2)) * D1 + 2 * (j1 : ZMod (q ^ 2)) * D0 - D2) := by
      push_cast
      have h1 : (1 + 2 * w - (q : ZMod (q ^ 2)) * D2) * (1 + 2 * w - (q : ZMod (q ^ 2)) * D1) =
          1 + 4 * w - (q : ZMod (q ^ 2)) * (D2 + D1) := by
        linear_combination 4 * hw2 - 2 * (D2 + D1) * hqw + D2 * D1 * hnil
      have h2 : (1 + 4 * w - (q : ZMod (q ^ 2)) * (D2 + D1)) * (1 + 2 * w - (q : ZMod (q ^ 2)) * D0) =
          1 + 6 * w - (q : ZMod (q ^ 2)) * (D2 + D1 + D0) := by
        linear_combination 8 * hw2 - (2 * (D2 + D1) + 4 * D0) * hqw + (D2 + D1) * D0 * hnil
      have h3 : (1 + 6 * w - (q : ZMod (q ^ 2)) * (D2 + D1 + D0)) *
          (1 + -(2 * (j2 : ZMod (q ^ 2)) + 1) * (2 * w - (q : ZMod (q ^ 2)) * D1)) =
          1 + (6 - 2 * (2 * (j2 : ZMod (q ^ 2)) + 1)) * w +
            (q : ZMod (q ^ 2)) * ((2 * (j2 : ZMod (q ^ 2)) + 1) * D1 - (D2 + D1 + D0)) := by
        linear_combination -12 * (2 * (j2 : ZMod (q ^ 2)) + 1) * hw2 +
          (6 * (2 * (j2 : ZMod (q ^ 2)) + 1) * D1 + 2 * (2 * (j2 : ZMod (q ^ 2)) + 1) * (D2 + D1 + D0)) * hqw -
          (2 * (j2 : ZMod (q ^ 2)) + 1) * (D2 + D1 + D0) * D1 * hnil
      rw [h1, h2, h3]
      linear_combination
        -2 * (6 - 2 * (2 * (j2 : ZMod (q ^ 2)) + 1)) * (2 * (j1 : ZMod (q ^ 2)) + 1) * hw2 +
        ((6 - 2 * (2 * (j2 : ZMod (q ^ 2)) + 1)) * (2 * (j1 : ZMod (q ^ 2)) + 1) * D0 -
          2 * (2 * (j1 : ZMod (q ^ 2)) + 1) * ((2 * (j2 : ZMod (q ^ 2)) + 1) * D1 - (D2 + D1 + D0))) * hqw +
        (2 * (j1 : ZMod (q ^ 2)) + 1) * ((2 * (j2 : ZMod (q ^ 2)) + 1) * D1 - (D2 + D1 + D0)) * D0 * hnil
    rw [hstep1]
    have hrearr :
        ((-1 : ZMod (q ^ 2)) ^ h * (Nat.centralBinom j2 : ZMod (q ^ 2)) * (1 + 2 * w - (q : ZMod (q ^ 2)) * D2)) *
          ((-1 : ZMod (q ^ 2)) ^ h * (Nat.centralBinom j1 : ZMod (q ^ 2)) * (1 + 2 * w - (q : ZMod (q ^ 2)) * D1)) *
          ((-1 : ZMod (q ^ 2)) ^ h * (Nat.centralBinom j0 : ZMod (q ^ 2)) * (1 + 2 * w - (q : ZMod (q ^ 2)) * D0)) *
          (1 + -((2 * j2 + 1 : ℕ) : ZMod (q ^ 2)) * (2 * w - (q : ZMod (q ^ 2)) * D1)) *
          (1 + -((2 * j1 + 1 : ℕ) : ZMod (q ^ 2)) * (2 * w - (q : ZMod (q ^ 2)) * D0)) =
        ((-1 : ZMod (q ^ 2)) ^ h * (-1 : ZMod (q ^ 2)) ^ h * (-1 : ZMod (q ^ 2)) ^ h) *
          ((Nat.centralBinom j2 : ZMod (q ^ 2)) * (Nat.centralBinom j1 : ZMod (q ^ 2)) *
            (Nat.centralBinom j0 : ZMod (q ^ 2))) *
          ((1 + 2 * w - (q : ZMod (q ^ 2)) * D2) * (1 + 2 * w - (q : ZMod (q ^ 2)) * D1) *
            (1 + 2 * w - (q : ZMod (q ^ 2)) * D0) *
            (1 + -((2 * j2 + 1 : ℕ) : ZMod (q ^ 2)) * (2 * w - (q : ZMod (q ^ 2)) * D1)) *
            (1 + -((2 * j1 + 1 : ℕ) : ZMod (q ^ 2)) * (2 * w - (q : ZMod (q ^ 2)) * D0))) := by
      ac_rfl
    rw [hrearr, hcube, ← hPcast, hlin]
  set m := max j2 (max j1 j0)
  set Lm := (2 * m).factorial
  have h2m : 2 * m < q := by omega
  have hL2 := q_mul_Lm_Dneg q m j2 hq (by omega) h2m
  have hL1 := q_mul_Lm_Dneg q m j1 hq (by omega) h2m
  have hL0 := q_mul_Lm_Dneg q m j0 hq (by omega) h2m
  set dn2 := DnegNat Lm j2
  set dn1 := DnegNat Lm j1
  set dn0 := DnegNat Lm j0
  have hmainL : (2 : ZMod (q ^ 2)) * (Lm : ZMod (q ^ 2)) * (16 : ZMod (q ^ 2)) ^ S =
      (-1 : ZMod (q ^ 2)) ^ h * (P : ZMod (q ^ 2)) *
        ((Lm : ZMod (q ^ 2)) + (2 - 4 * ((j1 : ZMod (q ^ 2)) + (j2 : ZMod (q ^ 2)))) * (Lm : ZMod (q ^ 2)) * w +
          (q : ZMod (q ^ 2)) * (2 * (j2 : ZMod (q ^ 2)) * (dn1 : ZMod (q ^ 2)) +
            2 * (j1 : ZMod (q ^ 2)) * (dn0 : ZMod (q ^ 2)) - (dn2 : ZMod (q ^ 2)))) := by
    linear_combination (Lm : ZMod (q ^ 2)) * hmain +
      (-1 : ZMod (q ^ 2)) ^ h * (P : ZMod (q ^ 2)) *
        (2 * (j2 : ZMod (q ^ 2)) * hL1 + 2 * (j1 : ZMod (q ^ 2)) * hL0 - hL2)
  set M := q * q
  have hM : M = q ^ 2 := by dsimp only [M]; ring
  have hr2 : powMod M 64 2 (q - 1) 1 = 2 ^ (q - 1) % q ^ 2 := by
    rw [hM, powMod_eq (q ^ 2) 64 2 (q - 1) 1 (by omega), one_mul]
  have h16m : powMod M 64 16 S 1 = 16 ^ S % q ^ 2 := by
    have hSlt : S < 2 ^ 64 := by dsimp only [S]; omega
    rw [hM, powMod_eq (q ^ 2) 64 16 S 1 hSlt, one_mul]
  have hr2z : ((powMod M 64 2 (q - 1) 1 : ℕ) : ZMod (q ^ 2)) = (2 : ZMod (q ^ 2)) ^ (q - 1) := by
    rw [hr2, ZMod.natCast_mod, Nat.cast_pow, Nat.cast_ofNat]
  have h16z : ((powMod M 64 16 S 1 : ℕ) : ZMod (q ^ 2)) = (16 : ZMod (q ^ 2)) ^ S := by
    rw [h16m, ZMod.natCast_mod, Nat.cast_pow, Nat.cast_ofNat]
  set r2 := powMod M 64 2 (q - 1) 1
  set pow16 := powMod M 64 16 S 1
  set posPart := Lm + 2 * Lm * r2 + 4 * (j1 + j2) * Lm + q * (2 * j2 * dn1 + 2 * j1 * dn0)
  set negPart := 2 * Lm + 4 * (j1 + j2) * Lm * r2 + q * dn2
  have hdiff_parts : (posPart : ZMod (q ^ 2)) - (negPart : ZMod (q ^ 2)) =
      (Lm : ZMod (q ^ 2)) + (2 - 4 * ((j1 : ZMod (q ^ 2)) + (j2 : ZMod (q ^ 2)))) * (Lm : ZMod (q ^ 2)) * w +
        (q : ZMod (q ^ 2)) * (2 * (j2 : ZMod (q ^ 2)) * (dn1 : ZMod (q ^ 2)) +
          2 * (j1 : ZMod (q ^ 2)) * (dn0 : ZMod (q ^ 2)) - (dn2 : ZMod (q ^ 2))) := by
    dsimp only [posPart, negPart, w]
    push_cast
    rw [hr2z]
    ring
  rw [← hdiff_parts] at hmainL
  unfold mod2Refuted at href
  dsimp only at href
  rw [cb_eq, cb_eq, cb_eq] at href
  split_ifs at href with hpar
  · simp only [bne_iff_ne, ne_eq] at href
    apply href
    have hhe : Even h := Nat.even_iff.mpr hpar
    rw [hhe.neg_one_pow, one_mul] at hmainL
    have hz : ((2 * Lm * pow16 + P * negPart : ℕ) : ZMod (q ^ 2)) =
        ((P * posPart : ℕ) : ZMod (q ^ 2)) := by
      push_cast; rw [h16z]; linear_combination hmainL
    rw [ZMod.natCast_eq_natCast_iff'] at hz
    simpa only [← hM] using hz
  · simp only [bne_iff_ne, ne_eq] at href
    apply href
    have hho : Odd h := Nat.odd_iff.mpr (by omega)
    rw [hho.neg_one_pow, neg_one_mul] at hmainL
    have hz : ((2 * Lm * pow16 + P * posPart : ℕ) : ZMod (q ^ 2)) =
        ((P * negPart : ℕ) : ZMod (q ^ 2)) := by
      push_cast; rw [h16z]; linear_combination hmainL
    rw [ZMod.natCast_eq_natCast_iff'] at hz
    simpa only [← hM] using hz

lemma Dn3_perm (a b e a' b' e' : ℕ)
    (hsum : a + b + e = a' + b' + e')
    (hprod : cb a * cb b * cb e = cb a' * cb b' * cb e') :
    Dn3 a b e = Dn3 a' b' e' := by
  unfold Dn3; dsimp only; rw [hsum, hprod]

lemma sort3_exists (x y z : ℕ) :
    ∃ a b e : ℕ, a ≤ b ∧ b ≤ e ∧
      (x, y, z) ∈ [(a, b, e), (a, e, b), (b, a, e), (b, e, a), (e, a, b), (e, b, a)] ∧
      a + b + e = x + y + z ∧
      cb a * cb b * cb e = cb x * cb y * cb z := by
  rcases le_total x y with hxy | hyx
  · rcases le_total y z with hyz | hzy
    · exact ⟨x, y, z, hxy, hyz, by simp, rfl, rfl⟩
    · rcases le_total x z with hxz | hzx
      · exact ⟨x, z, y, hxz, hzy, by simp, by omega, by ring⟩
      · exact ⟨z, x, y, hzx, hxy, by simp, by omega, by ring⟩
  · rcases le_total x z with hxz | hzx
    · exact ⟨y, x, z, hyx, hxz, by simp, by omega, by ring⟩
    · rcases le_total y z with hyz | hzy
      · exact ⟨y, z, x, hyz, hzx, by simp, by omega, by ring⟩
      · exact ⟨z, y, x, hzy, hyx, by simp, by omega, by ring⟩

end ThreeDigitTopRight

theorem OMA.solution :
    OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro q c hq hq5 hodd hqnc hq2 hq3 hd2 hd1 hd0 hS hcb
  open ThreeDigitTopRight in
  have hcerts := certsProof.down
  have hcov := covProof.down
  have hentries := triplesProof.down
  simp only [covOK, List.all_eq_true] at hcov
  simp only [triplesOK, List.all_eq_true] at hentries
  have hcertPrimes : ∀ p ∈ certPrimes, p.Prime :=
    primes_of_certsOK certList [] hcerts (by simp)
  set h := q / 2
  set d2 := c / q ^ 2
  set d1 := c / q % q
  set d0 := c % q
  set j2 := h - d2
  set j1 := h - d1
  set j0 := h - d0
  have hd2_pos : 1 ≤ d2 := Nat.div_pos (by omega) (by positivity)
  have hd0_pos : 1 ≤ d0 := by
    by_contra h0
    exact hqnc (Nat.dvd_of_mod_eq_zero (by omega))
  have hj2_lt : j2 < h := by omega
  have hj1_le : j1 ≤ h := by omega
  have hj0_lt : j0 < h := by omega
  have hc_eq : (h - j2) * q * q + (h - j1) * q + (h - j0) = c := by
    have hdiv : c / q = d2 * q + d1 := by
      have h1 := (Nat.div_add_mod (c / q) q).symm
      rw [Nat.div_div_eq_div_mul, ← sq, mul_comm q] at h1; exact h1
    have hfull : c = (d2 * q + d1) * q + d0 := by
      have h1 := (Nat.div_add_mod c q).symm
      rw [hdiv, mul_comm q] at h1; exact h1
    rw [show h - j2 = d2 by omega, show h - j1 = d1 by omega, show h - j0 = d0 by omega]
    linarith
  have hcb_q : Nat.centralBinom c ≡ 2 [MOD q] := hcb.of_dvd (dvd_pow_self q (by decide : 3 ≠ 0))
  have hcb_q2 : Nat.centralBinom c ≡ 2 [MOD q ^ 2] := hcb.of_dvd (pow_dvd_pow q (by decide : 2 ≤ 3))
  obtain ⟨hpar, hdvd_raw⟩ := first_order_3digit q c hq hq5 hodd hq3 hd2 hd1 hd0 hcb_q
  obtain ⟨a, b, e, hab, hbe, hmem_perm, hsum_abe, hprod_abe⟩ := sort3_exists j2 j1 j0
  have hdvd : q ∣ Dn3 a b e := by
    rwa [Dn3_perm j2 j1 j0 a b e hsum_abe.symm hprod_abe.symm] at hdvd_raw
  have hcov_abe := hcov a (List.mem_range.mpr (by omega)) b (List.mem_range.mpr (by omega))
    e (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hcov_abe
  have hex : ∃ t ∈ tripleFacs, (t.1 = a ∧ t.2.1 = b) ∧ t.2.2.1 = e :=
    hcov_abe.resolve_left (by omega)
  obtain ⟨⟨a', b', e', fs⟩, htmem, ⟨rfl, rfl⟩, rfl⟩ := hex
  have hent := hentries (a', b', e', fs) htmem
  simp only [tripleEntryOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hent
  obtain ⟨hfs_prod, hfs_all⟩ := hent
  rw [← hfs_prod] at hdvd
  obtain ⟨r, hr_mem, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hdvd
  have hr_info := hfs_all r hr_mem
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hr_info
  obtain ⟨hr_kp, hr_rest⟩ := hr_info
  have hr_prime : r.Prime := prime_of_isKnownPrime hcertPrimes hr_kp
  have hqr_eq : q = r := (Nat.prime_dvd_prime_iff_eq hq hr_prime).mp hqr
  subst hqr_eq
  have hperm_ok : checkOrdered q j2 j1 j0 = true := by
    rcases hr_rest with (hsmall | hbadpar) | hall_p
    · omega
    · rw [hsum_abe] at hbadpar; exact absurd hbadpar hpar
    · exact hall_p (j2, j1, j0) hmem_perm
  simp only [checkOrdered, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hperm_ok
  rcases hperm_ok with hbad_j | ⟨hqbig, hmod2 | hmod3⟩
  · omega
  · exact not_cb_mod_q2_of_mod2Refuted q j2 j1 j0 hq hq5 hqbig hj2_lt hj1_le hj0_lt hS hmod2
      (by rw [hc_eq]; exact hcb_q2)
  · exact not_cb_mod_q3_of_mod3Refuted q j2 j1 j0 hq.pos hmod3 (by rw [hc_eq]; exact hcb)
