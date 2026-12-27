-- Credit: @GusEllerm
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8af0723de6b7/proofs/oeis-a365339.R2.H2.R1.H1.lean
import OMAReductions.R_oeis_a365339_R2_H1_R1

/-!
Adaptation for the even branch of A365339. The lower witness, chain data, and
order checks come from the credited odd-branch proof. Repack the chains
into separately checked blocks, then use a bitwise union with a sentinel
at 0 to certify coverage. Neither the
lower witness nor the partition into strictly decreasing chains needs
a parity assumption. Expose the common interval theorem directly, so it
can be applied at either parity, including at the endpoints.
-/

namespace A365339Proof

open OMA.S_oeis_a365339

def smallPrimesSq : List (ℕ × ℕ) :=
  [(2, 4), (3, 9), (5, 25), (7, 49), (11, 121), (13, 169), (17, 289), (19, 361), (23, 529), (29, 841), (31, 961), (37, 1369), (41, 1681), (43, 1849), (47, 2209), (53, 2809), (59, 3481), (61, 3721), (67, 4489), (71, 5041), (73, 5329), (79, 6241), (83, 6889), (89, 7921), (97, 9409), (101, 10201), (103, 10609), (107, 11449), (109, 11881), (113, 12769), (127, 16129), (131, 17161), (137, 18769), (139, 19321), (149, 22201), (151, 22801), (157, 24649), (163, 26569), (167, 27889), (173, 29929), (179, 32041), (181, 32761), (191, 36481)]

def extraPrimes : List ℕ :=
  [31963, 31973, 31981, 31991, 32003, 32009, 32027, 32029, 32051, 32057, 32059, 32063, 32069, 32077, 32083, 32089, 32099, 32117, 32119, 32141, 32143, 32159, 32173, 32183, 32189, 32191, 32203, 32213, 32233, 32237, 32251, 32257, 32261, 32297, 32299, 32303, 32309, 32321, 32323, 32327, 32341, 32353, 32359, 32363, 32369, 32371, 32377, 32381, 32401, 32411, 32413, 32423, 32429, 32441, 32443, 32467, 32479, 32491, 32497, 32503, 32507, 32531, 32533, 32537, 32561, 32563, 32569, 32573, 32579, 32587, 32603, 32609, 32611, 32621, 32633, 32647, 32653, 32687, 32693, 32707, 32713, 32717, 32719, 32749, 32771, 32779, 32783, 32789, 32797, 32801, 32803, 32831, 32833, 32839, 32843, 32869, 32887, 32909, 32911, 32917, 32933, 32939, 32941, 32957]

def firstDiv : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (p, p2) :: ps, k =>
    if Nat.blt k p2 then 0
    else if Nat.beq (k % p) 0 then p
    else firstDiv ps k

def firstDivU (k : ℕ) : ℕ :=
  if Nat.blt k 4 then 0 else if Nat.beq (k % 2) 0 then 2
  else if Nat.blt k 9 then 0 else if Nat.beq (k % 3) 0 then 3
  else if Nat.blt k 25 then 0 else if Nat.beq (k % 5) 0 then 5
  else if Nat.blt k 49 then 0 else if Nat.beq (k % 7) 0 then 7
  else if Nat.blt k 121 then 0 else if Nat.beq (k % 11) 0 then 11
  else if Nat.blt k 169 then 0 else if Nat.beq (k % 13) 0 then 13
  else if Nat.blt k 289 then 0 else if Nat.beq (k % 17) 0 then 17
  else if Nat.blt k 361 then 0 else if Nat.beq (k % 19) 0 then 19
  else if Nat.blt k 529 then 0 else if Nat.beq (k % 23) 0 then 23
  else if Nat.blt k 841 then 0 else if Nat.beq (k % 29) 0 then 29
  else if Nat.blt k 961 then 0 else if Nat.beq (k % 31) 0 then 31
  else if Nat.blt k 1369 then 0 else if Nat.beq (k % 37) 0 then 37
  else if Nat.blt k 1681 then 0 else if Nat.beq (k % 41) 0 then 41
  else if Nat.blt k 1849 then 0 else if Nat.beq (k % 43) 0 then 43
  else if Nat.blt k 2209 then 0 else if Nat.beq (k % 47) 0 then 47
  else if Nat.blt k 2809 then 0 else if Nat.beq (k % 53) 0 then 53
  else if Nat.blt k 3481 then 0 else if Nat.beq (k % 59) 0 then 59
  else if Nat.blt k 3721 then 0 else if Nat.beq (k % 61) 0 then 61
  else if Nat.blt k 4489 then 0 else if Nat.beq (k % 67) 0 then 67
  else if Nat.blt k 5041 then 0 else if Nat.beq (k % 71) 0 then 71
  else if Nat.blt k 5329 then 0 else if Nat.beq (k % 73) 0 then 73
  else if Nat.blt k 6241 then 0 else if Nat.beq (k % 79) 0 then 79
  else if Nat.blt k 6889 then 0 else if Nat.beq (k % 83) 0 then 83
  else if Nat.blt k 7921 then 0 else if Nat.beq (k % 89) 0 then 89
  else if Nat.blt k 9409 then 0 else if Nat.beq (k % 97) 0 then 97
  else if Nat.blt k 10201 then 0 else if Nat.beq (k % 101) 0 then 101
  else if Nat.blt k 10609 then 0 else if Nat.beq (k % 103) 0 then 103
  else if Nat.blt k 11449 then 0 else if Nat.beq (k % 107) 0 then 107
  else if Nat.blt k 11881 then 0 else if Nat.beq (k % 109) 0 then 109
  else if Nat.blt k 12769 then 0 else if Nat.beq (k % 113) 0 then 113
  else if Nat.blt k 16129 then 0 else if Nat.beq (k % 127) 0 then 127
  else if Nat.blt k 17161 then 0 else if Nat.beq (k % 131) 0 then 131
  else if Nat.blt k 18769 then 0 else if Nat.beq (k % 137) 0 then 137
  else if Nat.blt k 19321 then 0 else if Nat.beq (k % 139) 0 then 139
  else if Nat.blt k 22201 then 0 else if Nat.beq (k % 149) 0 then 149
  else if Nat.blt k 22801 then 0 else if Nat.beq (k % 151) 0 then 151
  else if Nat.blt k 24649 then 0 else if Nat.beq (k % 157) 0 then 157
  else if Nat.blt k 26569 then 0 else if Nat.beq (k % 163) 0 then 163
  else if Nat.blt k 27889 then 0 else if Nat.beq (k % 167) 0 then 167
  else if Nat.blt k 29929 then 0 else if Nat.beq (k % 173) 0 then 173
  else if Nat.blt k 32041 then 0 else if Nat.beq (k % 179) 0 then 179
  else if Nat.blt k 32761 then 0 else if Nat.beq (k % 181) 0 then 181
  else if Nat.blt k 36481 then 0 else if Nat.beq (k % 191) 0 then 191
  else 0

lemma firstDivU_eq (k : ℕ) : firstDivU k = firstDiv smallPrimesSq k := rfl

def isPrimeFast (k : ℕ) : Bool :=
  Nat.ble 2 k && Nat.beq (firstDivU k) 0

def phiFastAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, k =>
    if Nat.ble k 1 then k
    else
      let p := firstDivU k
      if Nat.beq p 0 then k - 1
      else
        let m := k / p
        if Nat.beq (m % p) 0 then p * phiFastAux fuel m
        else (p - 1) * phiFastAux fuel m

def phiFast (k : ℕ) : ℕ :=
  phiFastAux 16 k

def piOddAux : ℕ → ℕ → ℕ
  | 0, acc => acc
  | m + 1, acc => piOddAux m (if isPrimeFast (2 * m + 3) then acc + 1 else acc)

lemma smallPrimesSq_spec : ∀ x ∈ smallPrimesSq, Nat.Prime x.1 ∧ x.2 = x.1 * x.1 := by
  decide +kernel

lemma smallPrimesSq_sorted : smallPrimesSq.Pairwise (fun a b => a.1 ≤ b.1) := by
  decide +kernel

lemma mem_smallPrimesSq_of_prime {p : ℕ} (hp : p.Prime) (hle : p ≤ 191) :
    (p, p * p) ∈ smallPrimesSq := by
  have h : ∀ n ≤ 191, Nat.Prime n → (n, n * n) ∈ smallPrimesSq := by decide +kernel
  exact h p hle hp

lemma firstDiv_ne_zero_spec : ∀ (ps : List (ℕ × ℕ)) (k : ℕ),
    (∀ x ∈ ps, x.2 = x.1 * x.1) →
    firstDiv ps k ≠ 0 →
    ∃ x ∈ ps, x.1 = firstDiv ps k ∧ x.1 * x.1 ≤ k ∧ x.1 ∣ k
  | [], _, _, h => absurd rfl h
  | (p, p2) :: ps, k, hsq, h => by
    unfold firstDiv at h ⊢
    have hp2 : p2 = p * p := hsq (p, p2) List.mem_cons_self
    by_cases h1 : Nat.blt k p2 = true
    · rw [if_pos h1] at h
      exact absurd rfl h
    · rw [if_neg h1] at h ⊢
      by_cases h2 : Nat.beq (k % p) 0 = true
      · rw [if_pos h2] at h ⊢
        have hlt : ¬ k < p * p := by
          rw [← hp2]
          intro hc; exact h1 (Nat.blt_eq.mpr hc)
        exact ⟨(p, p2), List.mem_cons_self, rfl, Nat.not_lt.mp hlt,
          Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h2)⟩
      · rw [if_neg h2] at h ⊢
        obtain ⟨x, hx, heq, hle, hd⟩ :=
          firstDiv_ne_zero_spec ps k (fun y hy => hsq y (List.mem_cons_of_mem _ hy)) h
        exact ⟨x, List.mem_cons_of_mem _ hx, heq, hle, hd⟩

lemma firstDiv_ne_zero_of_dvd : ∀ (ps : List (ℕ × ℕ)),
    ps.Pairwise (fun a b => a.1 ≤ b.1) →
    (∀ x ∈ ps, 0 < x.1 ∧ x.2 = x.1 * x.1) →
    ∀ (p k : ℕ), (p, p * p) ∈ ps → p * p ≤ k → p ∣ k → firstDiv ps k ≠ 0
  | [], _, _, _, _, hp, _, _ => absurd hp List.not_mem_nil
  | (q, q2) :: ps, hsort, hspec, p, k, hp, hsq, hdvd => by
    unfold firstDiv
    rw [List.pairwise_cons] at hsort
    have hqspec : 0 < q ∧ q2 = q * q := hspec (q, q2) List.mem_cons_self
    rcases List.mem_cons.mp hp with hpair | hmem
    · injection hpair with hpq hpq2
      subst hpq; subst hpq2
      have h1 : ¬ Nat.blt k (p * p) = true := by
        intro hc; have := Nat.blt_eq.mp hc; omega
      have h2 : Nat.beq (k % p) 0 = true := Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd hdvd)
      rw [if_neg h1, if_pos h2]
      exact Nat.ne_of_gt hqspec.1
    · have hqp : q ≤ p := hsort.1 (p, p * p) hmem
      have hqsq : q2 ≤ k := by
        rw [hqspec.2]
        exact le_trans (Nat.mul_le_mul hqp hqp) hsq
      have h1 : ¬ Nat.blt k q2 = true := by
        intro hc; have := Nat.blt_eq.mp hc; omega
      rw [if_neg h1]
      by_cases h2 : Nat.beq (k % q) 0 = true
      · rw [if_pos h2]
        exact Nat.ne_of_gt hqspec.1
      · rw [if_neg h2]
        exact firstDiv_ne_zero_of_dvd ps hsort.2
          (fun y hy => hspec y (List.mem_cons_of_mem _ hy)) p k hmem hsq hdvd

lemma isPrimeFast_iff {k : ℕ} (hk : k ≤ 32957) : isPrimeFast k = true ↔ k.Prime := by
  unfold isPrimeFast
  rw [firstDivU_eq, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
  constructor
  · rintro ⟨hk2, hfd⟩
    by_contra hnp
    have hp := Nat.minFac_prime (by omega : k ≠ 1)
    have hd := Nat.minFac_dvd k
    have hsq : k.minFac * k.minFac ≤ k := by
      have h := Nat.minFac_sq_le_self (by omega : 0 < k) hnp
      rwa [sq] at h
    have hple : k.minFac ≤ 191 := by
      by_contra hgt
      have : 192 * 192 ≤ k.minFac * k.minFac := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hmem := mem_smallPrimesSq_of_prime hp hple
    exact firstDiv_ne_zero_of_dvd smallPrimesSq smallPrimesSq_sorted
      (fun x hx => ⟨(smallPrimesSq_spec x hx).1.pos, (smallPrimesSq_spec x hx).2⟩)
      k.minFac k hmem hsq hd hfd
  · intro hkp
    refine ⟨hkp.two_le, ?_⟩
    by_contra hne
    obtain ⟨x, hx, heq, hsq, hdvd⟩ :=
      firstDiv_ne_zero_spec smallPrimesSq k (fun y hy => (smallPrimesSq_spec y hy).2) hne
    have hqp := (smallPrimesSq_spec x hx).1
    have hq2 := hqp.two_le
    rcases hkp.eq_one_or_self_of_dvd x.1 hdvd with h1 | hself
    · omega
    · rw [hself] at hsq
      nlinarith

lemma phiFastAux_eq : ∀ fuel k, k ≤ 32957 → k < 2 ^ fuel → phiFastAux fuel k = Nat.totient k
  | 0, k, _, hlt => by
    have hk0 : k = 0 := by omega
    subst hk0
    rfl
  | fuel + 1, k, hle, hlt => by
    unfold phiFastAux
    by_cases hk1 : Nat.ble k 1 = true
    · rw [if_pos hk1]
      have hk1' : k ≤ 1 := Nat.ble_eq.mp hk1
      interval_cases k <;> rfl
    · rw [if_neg hk1]
      have hk2 : 2 ≤ k := by
        have : ¬ k ≤ 1 := fun h => hk1 (Nat.ble_eq.mpr h)
        omega
      dsimp only
      by_cases hp0 : Nat.beq (firstDivU k) 0 = true
      · rw [if_pos hp0]
        have hkp : k.Prime := (isPrimeFast_iff hle).mp (by
          unfold isPrimeFast
          rw [Bool.and_eq_true, Nat.ble_eq]
          exact ⟨hk2, hp0⟩)
        exact (Nat.totient_prime hkp).symm
      · rw [if_neg hp0]
        have hne : firstDiv smallPrimesSq k ≠ 0 := by
          rw [← firstDivU_eq]
          intro h0; exact hp0 (Nat.beq_eq.mpr h0)
        obtain ⟨x, hx, heq, _, hdvd⟩ :=
          firstDiv_ne_zero_spec smallPrimesSq k (fun y hy => (smallPrimesSq_spec y hy).2) hne
        have hp : (firstDivU k).Prime := by
          rw [firstDivU_eq, ← heq]
          exact (smallPrimesSq_spec x hx).1
        have hdvd' : firstDivU k ∣ k := by
          rw [firstDivU_eq, ← heq]; exact hdvd
        have hp2 : 2 ≤ firstDivU k := hp.two_le
        set p := firstDivU k
        set m := k / p
        have hkm : p * m = k := Nat.mul_div_cancel' hdvd'
        have hmle : m ≤ 32957 := by nlinarith
        have hmlt : m < 2 ^ fuel := by
          have : 2 * m ≤ k := by nlinarith
          have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
          omega
        by_cases hmp : Nat.beq (m % p) 0 = true
        · rw [if_pos hmp, phiFastAux_eq fuel m hmle hmlt, ← hkm]
          exact (Nat.totient_mul_of_prime_of_dvd hp
            (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hmp))).symm
        · rw [if_neg hmp, phiFastAux_eq fuel m hmle hmlt, ← hkm]
          have hnd : ¬ p ∣ m := fun hd => hmp (Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd hd))
          exact (Nat.totient_mul_of_prime_of_not_dvd hp hnd).symm

lemma phiFast_eq {k : ℕ} (hk : k ≤ 32957) : phiFast k = Nat.totient k :=
  phiFastAux_eq 16 k hk (by omega)

lemma piOddAux_eq : ∀ m acc, 2 * m + 1 ≤ 32957 →
    piOddAux m acc + 1 = acc + Nat.primeCounting (2 * m + 2)
  | 0, acc, _ => by
    unfold piOddAux
    have h2 : Nat.primeCounting 2 = 1 := by decide
    rw [h2]
  | m + 1, acc, hle => by
    unfold piOddAux
    have hstep : Nat.primeCounting (2 * (m + 1) + 2) =
        Nat.primeCounting (2 * m + 2) + (if (2 * m + 3).Prime then 1 else 0) := by
      have h2m4 : ¬ (2 * m + 4).Prime := by
        intro hp
        have hd : 2 ∣ 2 * m + 4 := ⟨m + 2, by omega⟩
        rcases hp.eq_one_or_self_of_dvd 2 hd with h | h <;> omega
      have h1 : Nat.primeCounting (2 * (m + 1) + 2) = Nat.primeCounting (2 * m + 3) := by
        rw [show 2 * (m + 1) + 2 = (2 * m + 3) + 1 by omega]
        simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
        rw [show 2 * m + 3 + 1 = 2 * m + 4 by omega, if_neg h2m4, add_zero]
      rw [h1]
      rw [show 2 * m + 3 = (2 * m + 2) + 1 by omega]
      simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
    have hrec := piOddAux_eq m (if isPrimeFast (2 * m + 3) then acc + 1 else acc) (by omega)
    rw [hrec, hstep]
    by_cases hp : (2 * m + 3).Prime
    · have ht : isPrimeFast (2 * m + 3) = true := (isPrimeFast_iff (by omega)).mpr hp
      rw [if_pos ht, if_pos hp]
      omega
    · have hf : isPrimeFast (2 * m + 3) = false := by
        cases h : isPrimeFast (2 * m + 3)
        · rfl
        · exact absurd ((isPrimeFast_iff (by omega)).mp h) hp
      rw [hf, if_neg (by decide), if_neg hp]
      omega

lemma piOddAux_31957 : piOddAux 15978 1 = 3428 := by
  decide +kernel

lemma primeCounting_succ_eq (m : ℕ) :
    Nat.primeCounting (m + 1) = Nat.primeCounting m + if (m + 1).Prime then 1 else 0 :=
  Nat.count_succ Nat.Prime (m + 1)

lemma primeCounting_succ_of_not_prime {m : ℕ} (h : ¬ (m + 1).Prime) :
    Nat.primeCounting (m + 1) = Nat.primeCounting m := by
  have hs := primeCounting_succ_eq m
  rw [if_neg h, add_zero] at hs
  exact hs

lemma primeCounting_31957 : Nat.primeCounting 31957 = 3428 := by
  have h := piOddAux_eq 15978 1 (by omega)
  have h1 : 2 * 15978 + 2 = 31958 := by omega
  rw [h1, piOddAux_31957] at h
  have h31958 : ¬ Nat.Prime (31957 + 1) := by
    intro hp
    have hd : 2 ∣ 31957 + 1 := ⟨15979, by omega⟩
    rcases hp.eq_one_or_self_of_dvd 2 hd with h' | h' <;> omega
  have hstep : Nat.primeCounting 31958 = Nat.primeCounting 31957 :=
    primeCounting_succ_of_not_prime h31958
  omega

-- 100% tail-recursive unpackers
def unpack15WordRev : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | fuel + 1, w, acc =>
    let v := w % 32768
    if Nat.beq v 0 then acc
    else unpack15WordRev fuel (w / 32768) (v :: acc)

def unpackList15Rev : List ℕ → List ℕ → List ℕ
  | [], acc => acc
  | w :: ws, acc => unpackList15Rev ws (unpack15WordRev 8 w acc)

def unpack16WordRev : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | fuel + 1, w, acc =>
    let v := w % 65536
    if Nat.beq v 0 then acc
    else unpack16WordRev fuel (w / 65536) (v :: acc)

def unpackList16Rev : List ℕ → List ℕ → List ℕ
  | [], acc => acc
  | w :: ws, acc => unpackList16Rev ws (unpack16WordRev 8 w acc)

def splitTokensAux : List ℕ → List ℕ → List (List ℕ) → List (List ℕ)
  | [], [], acc => acc.reverse
  | [], cur, acc => (cur.reverse :: acc).reverse
  | x :: xs, cur, acc =>
    if Nat.beq x 65535 then splitTokensAux xs [] (cur.reverse :: acc)
    else splitTokensAux xs (x :: cur) acc

def splitTokens (ts : List ℕ) : List (List ℕ) :=
  splitTokensAux ts [] []

-- Lower bound witness A0
def a0Chunk0 : List ℕ :=
[
  263760508769654711801223530888698280, 261083151471694492291376487003199832, 258649188040436020818725428666439970, 255403920797466783927058844986382560,
  251996362090169476795325801056770188, 248832217057370147963688244126947380, 245992583150664561092397247522740204, 243315215948503994996478269520287656,
  240637858650241523277873839432406892, 238203895219134181368154881784944422, 235526535444840499210577744097122024, 233011442375318529866012971009906348,
  230658608582852459005232539201508964, 227007663436040320036908765908571690, 224086904842755834571147376777958874, 220841632647724195248349818203739522,
  218164262969759103833287956654265662, 215527463062685912730744692837913854, 212322753211661553539423969496798384, 210375573800061997396585071359825004,
  208022746197673914587389720438510654, 205751049471111561169903616196940796, 200964274531365552207718007677981624, 199260477845309601235476577650348888,
  196826514414580039420663311044121384, 194149157116090898722848648570409710, 191634078902227201651184353840075434, 188713315357333688606974718323397226,
  185549160420787364983517833582678542, 183196329103974680655365037250646488, 180194443348457921592916975641039256, 177354806965721151953121236459458900,
  174596312601328275365338552190832908, 172162356597710025769699966701080766, 169322727642840167738854785377308802, 166807642001033987358611557580869704,
  164373666190224000386965766256857088, 161777441006256213921591754781429700, 158532176239167078659960259442053010, 156422723933851212667335353407704894,
  152690656576869172556722652877229816, 150743483355952074292523672813244078, 147822714858920607870915824156348024, 144171784567842271367976428776918572,
  142224598967146990931274750770286044, 139384979916175236502664296652410278, 136626490503693655842636489370176868, 134192524596328416066864581612145948,
  131352898117414187553469426567875804, 129324597734340366638147339861953700, 126484986111159970566940143947877488, 123969880662010934777183751191465000,
  121049117116815176443293878075526116, 119101951323916123962945067142810530, 116667982941048604158554966284503924, 114315156575996088501630911859198776,
  110907615200463808110579671891380980, 107418926854751919661846137740004012, 105552885747827254442823868937210452, 103767981707486378169104988422146594,
  100928362656590188522101340391082490, 99224583302828190089491692890950060, 96790624823707665077343166668867970, 93545330345906462015409360233171280,
  90624589083404734920851084727945470, 88515141729924600074937215653251252, 85351006601250066883456236970051710, 83079295019180552308694682005145650,
  80969864997389890951352360841709562, 78454764500076565555086592686622666, 75777402249978394972980661727397768, 73911363619311623007551257684543304,
  71477397712324177162235696787228440, 69530226967438287031799757430163164, 66771740030685678438874914176632496, 64581165515048809412271025048127082,
  61984940331005467388802989345211956, 59550984327840581116843198969677298, 57279287601429345732370446874510778, 54601915447357502155792515759474042,
  52167959444268164523623627128964408, 50220786223351077789061929221588226, 48354747592684315047426793826288850, 45920784161576959302579412152288418,
  43892476350711786947594214001738854, 41296253642472972548760214454142004, 39105692744252105054632168360707064, 37077378743384481759060000415548350,
  35130212950409873721391245064143756, 32777386585584040879087334913213278, 31073607231822035529370890490741538, 28883037667794214834576427660804860,
  26935866923059454267002209510949570, 24501910919894556465334770382733968, 22473598156740308088111241366078036, 20769823755116269951343660534530596,
  19147186419395963093034003857080828, 17200013198705559173409126752780754, 15252844929624178220581666274541980, 13305671708707098403760115125780842,
  11520761478817134513414506989551932, 10060389609815129799045509863244054, 8356615208077759478797300250575092, 6733972920823973681935862785474762,
  5516991205194727569035309662470309, 4218871185495046524807516088303744, 2596232611985813802902334395514974, 1379253372463331381366230636888126,
  567926038607322021656506095501344, 40567295200723319094449036132364
]

def a0Chunk1 : List ℕ :=
[
  595671993610391129108694371378018744, 592021063319388373528544266795825482, 587883303203434022608436645504366840, 585205943428913685306003604615018648,
  581392776144531314710119156202027094, 578390850774102145873053193600448500, 575713500903328789527874040809732014, 572549333587230948099157222878558036,
  569466318192997350900180070829668124, 566545567027428670540274623068780240, 563787087518542952803783623493891724, 560947446184121574662679922548028998,
  557296498562109391732116504167790078, 554051218938455234492219069161223588, 550968193640474635583330613853828438, 548534230209820631631680277256746248,
  544558766508896672636653949483889844, 541638002964154282237002940609803358, 539690827267205989674802701218362402, 536770076101939554605492312648594412,
  532956864250506832387229012932047774, 528819128893731093386633487394091856, 525817240661729744420069917210718948, 522166302943162297155532004744835736,
  518353098519672060550775845043319364, 516081381985464583374469968864096744, 513485159277301319921551389611864494, 510807799503083237134070609335234924,
  508130444680700837068627328365244702, 504479494582657448310495737245282530, 501234217436016774490946837720346770, 497664411831366223160798635951403066,
  494743640858530240643419932011474922, 492228552740088379996023205833289624, 489145537345930333743031829939105632, 485251190904851748135243333867613964,
  481762497606699649489020002044489384, 478922878555879008482088742545731160, 475758726095137212482562191485840914, 473324760188149759719717598652149186,
  470890796756891279023342651149462918, 467158754159541170345255512295222610, 463832310235226885048975742486457592, 461803997471997064972194169423539368,
  458964375944918565298892985939143794, 456205911291464434714276363427327018, 452554941385171461593712534422170576, 448741732011054433497692125649775498,
  446307766102858027244553817352842032, 443630408804822249869995688135502580, 440628528000612286931373707775584944, 438032305293053507141482838288640612,
  435354945518684299402544880255314476, 431460596600970045057521642935626196, 428702102236803848978375347648932228, 425294590572361453376653573788477762,
  422860594953906342646539875723127018, 420183227751670202544938368411904178, 417343603748862735416853540843235440, 413936062373103779128570416688801816,
  411907747133918338758484942599694298, 407526642669392746238643955852060556, 405092654478728998477478784044050234, 401441711807948030748515052381087478,
  399088882967544350789791289034352292, 396086999687454306975128718943725164, 393166241094245400126454389688378906, 389515288519717439910740253176964548,
  387649254841037503289906818508006782, 384890760476493524810293315123422536, 380834164661652706775280224189359354, 378319056736850252170249633444668582,
  374911502981993141401018683469079650, 372071888881950386859723861178983444, 368826594403242475597458051855950798, 365662454322656632642390056800494452,
  362985089596527258538418226974237488, 359902071726262457818067774448018152, 356737929169796557044896700589089428, 352843585203918024622790231581794894,
  349192625202656550730677080758100472, 346515265427305040033137505456759170, 344081304472682234992159662721540428, 341079426144654591302714665944293646,
  338158667551143434552251891820404946, 335319041072078115675889100679749764, 332560554135703287178010685956235336, 330451109258027643062257526018744320,
  327286954322463599337775863397228496, 324771861252034914875561166014652278, 321851115039359787283955723074936642, 318686947722506362606223359705751288,
  315522810117725047276070890814381726, 312602058952231927085593637692186200, 309437901539956638312985013996953110, 306517130567422896474304240292666824,
  303920905383303998892742182509682034, 301486944427925596767479634968911164, 298241654901808979147931104065363194, 295077517296423214743240484249345202,
  292237888341855574332311267237960798, 289317132224300058627809847955430418, 286558630432115835212331556383562702, 284449197934293979556284262680828818,
  280960519492102377720758311462509398, 278526556061372825128894843475532554, 275119007257671403979621278452161224, 272279383254561689255028026620123770,
  269602023480419138965944528152762928, 267086937838688537202647616300784110
]

def a0Chunk2 : List ℕ :=
[
  947460839043970763220574371325500268, 943809893897385300148708387377929018, 940889142731967723986687850556447456, 937157070422998846225917650709797522,
  932857063409540107708208425482345018, 930666491369556636743447194273798610, 927177812927138365928007286720584086, 923770271551757215099395566232033598,
  920687241301563116478809101401479408, 917685353069939568359949415710218400, 915007988343810201173928828138313812, 912168369292914011526362222637439000,
  907219317744120394524386559850797006, 905109875342475967765416597246007122, 901702326538925673873091394800342810, 897970244325983118505389105151760082,
  894643852396510550107546365954578028, 891398555441846979351589929154270732, 888315532619822003042340973886395856, 884583457835048618410086787941356924,
  882230616614413360672675721546257700, 879796655659186076580778384905098470, 876145740224521620964450350759498924, 873630617442776396568402132084741212,
  869979677248102176389127722661663752, 866815517359871253487805283903558574, 862921175870326160653661799684133718, 859757025885691096063767933446542094,
  856592865997233499571056666960810692, 851968362714094899979401151441425008, 848885320083895901782780038727815686, 846451356653544138510249855570104764,
  843043807849464918819045063704400250, 839149493594902917106203776122376468, 836958904223758896145907590094737612, 834687195117418358250005418543173778,
  830630599302653079631903797331054658, 827709835757684001806298469476093936, 825032478459043740768994109764685740, 822598512552585220722698862889946982,
  818866445194847560469019523843641130, 815053258103273457109024981370818262, 811889073455183910736481123103624820, 807183450437226565081245833833106988,
  804343804150667228949580110445759924, 801828693749077994491830456095231336, 799232473517172612763782253120539940, 796473969249712792134305904132574448,
  792579647566981647357540069163289766, 790145669279762653709848157979167822, 786332464856725764288151210314845200, 782438123367331768734293270715124658,
  779517374677189815150825371932248900, 776758872885156709768853020158806788, 773351316653966170940029687205612232, 770430560536183981644420897991379560,
  767347545141799245658787756087134744, 764345666813998277866785721811093968, 761181511877603076888520814624065942, 758260748332709556926711776279218498,
  755664525624546302697446700268472574, 752743764555155069681995997488105662, 749336215751604757341800804245981306, 745441881689926580729138314798975008,
  742439993458151942248085079262578620, 739032461986139980751762044029585272, 734164527696587271922570190008239902, 731324908645313265284780102861932204,
  728890920455178436405317353734358634, 725970166813200767816672824808523288, 721589069776315422538469292487755226, 718181498689164366147346692784473466,
  715666398191851033832918563257468194, 712502230876282118203785043663537382, 708851300584674846677960671099372694, 705768282714863400057002135911941174,
  703334311855662440664086104606524404, 699602232118599977702695007689786286, 695545628876118907813865862692160328, 693030523426818719402325066791666424,
  690921090929147974862184305764418230, 686458822162979990528872055582638722, 683862596978936630057885838443037204, 680455048175688567620253197795738062,
  675992816548552879901464218397917554, 673153175213980381420941167483437330, 670638064812617822860141909457977546, 667798438333703612793842669696729232,
  664553151283089277508825724883910716, 661713529755859636743307004422275060, 658062587085078657484494918730792880, 655628631081838217960495191656480600,
  652221074850421005540564478034460432, 649219189094753109997655273061891788, 645081471069969066718148106210852472, 642241824783409730586623126755098138,
  639077669846636714924822206426725830, 635913519862228351596714807145479554, 632505983438985144922692202158964020, 629341816122131711021728549087231202,
  626664456347762489446958463479004308, 623662573068125806649427931715746890, 620336153902990121744430419108510722, 616928602623333066466443049760865206,
  613439953892835791576411226495204180, 611492748484722079419726436298537742, 608409747946675652622131809435073244, 606624821622507347176318662202374800,
  603460681542148210095145364996373080, 599809724016237893586528819940440594
]

def a0Chunk3 : List ℕ :=
[
  1123928703658097877, 1294260061919433699628517066511678659, 1290568558143681131959337313777515680, 1288134589760662487204123332384226364,
  1283753467964447465007290967836621828, 1280913829105755012814530054044679058, 1278155339692895626694760482941533008, 1275964772604823430905026306161933066,
  1271827032296060835807810712640977624, 1269230802160106225526985372606954094, 1265011949544996316531867537347082802, 1261685522951691456279876644391320004,
  1258034570377163479922628107506317674, 1253653436201699159846294768262150418, 1249921368843810397700643864020482220, 1247568535051117620965968755837991000,
  1244404390018696097594213698070476828, 1240672307805980195064820597786769352, 1238806259271641990783194887735441266, 1234587409132034354898462545526093630,
  1231423241815860944076945487511189212, 1228259096783061608327567803150530186, 1225176086340890390501150779189720642, 1222985496969066341849651614154388980,
  1219740232201977199670772566150903234, 1215196823893874259784443819327059312, 1213006249377557344618555824095720700, 1210004363622040594779761276465411270,
  1206353425903095353585118869450028152, 1202945869671678113494790596057003046, 1199376054163356132153937230150595532, 1195968512787974974407796449808511862,
  1192804360327459838164671080741040932, 1189153412704767592955048404554773206, 1186719441845793314070135413468066426, 1182257200315212881461737825872015930,
  1179904351666332932020681606072332748, 1175766606406187982936125112473448850, 1172521331734747369219224317699060018, 1170168492990067766363958597842333922,
  1167410002339948391709004815888773292, 1163515667039952386492262128362352742, 1160351502199885720914591381225697272, 1156051502613764986654471280101453744,
  1152643971141828587633771270967029574, 1148668477730268146372073555047575292, 1145260956162154297701146162610400920, 1141691128274054097293105667659034180,
  1138202442404373396225407347359051240, 1135525075202061693648393892264439188, 1131143968262184946050406749229182292, 1128791119613229434133797876370599132,
  1125870356068109265945787901028560038, 1122381687529891339410858427714464872, 1119542066003190629055659024494980110, 1116134502343679796847990069096901580,
  1113213746226275401481852417079143278, 1110049601193778304105118551803652900, 1107372236467497811967992608720906978, 1102747710900834028494415668915038880,
  1099989216535761114991846808863271460, 1096338283768802704530043994788424168, 1092525059537969577927425853068962166, 1088874144102549518308721130080397614,
  1086196769472597586937236534650824916, 1082789213241482617502128237602760844, 1080355239906401563396846878790871094, 1076947691103757984622523425033644034,
  1073296763287804136523166672642664358, 1069889214484178264014176616343365464, 1066968443511342269966879170303190782, 1063317498365210151771877502507968182,
  1059423161828029699742493953210869342, 1056015630354959886647567275552630258, 1053013719839357851276714509270607272, 1049930704445577564365760257927439712,
  1046766551984986881788053636828062996, 1042872232778815866332736988324717766, 1039464671595336230728103045876049002, 1036543898146393493742872671210202130,
  1033136356770785646264230879526544312, 1030134471014966653441317619943760744, 1027457106288837267807497409245635362, 1025023140381849831185624248578040548,
  1022102384264294324704987462392242864, 1018451434166704266988099171451888218, 1016260867078329842048952496428048904, 1013096722045303828096851813928690122,
  1010175970879735175407625433128067464, 1007092955485577119931050916293468468, 1004172184513421153575871281590853874, 1000277845499529451885830336452518058,
  996383508960988930638419791691604044, 993949538102467987407280563469246442, 990704285714477018156515661821796272, 986891068911284113431684089939386198,
  984457098052385385492827269521891074, 981211798621917303253982296730066606, 977560868331670126311091376185958008, 973909908328595210654041169778531864,
  970258963182160844862390305870601656, 965958968548706999003116325696789858, 962794823515454306847448166439673086, 959630656199280902943741619632757936,
  956466508691130407504531739083037799, 952734451237366424857573375015607310, 949894809902793919459028723840736180
]

def a0List : List ℕ :=
  unpackList15Rev a0Chunk0 (unpackList15Rev a0Chunk1 (unpackList15Rev a0Chunk2 (unpackList15Rev a0Chunk3 ([]))))

def checkA0Aux (prevK prevPhi : ℕ) : List ℕ → Bool
  | [] => true
  | k :: ks =>
    let ph := phiFast k
    if Nat.blt prevK k && Nat.ble k 31957 && Nat.ble prevPhi ph && Nat.ble ph 31956 then
      checkA0Aux k ph ks
    else false

def checkA0 : Bool :=
  Nat.beq a0List.length 3492 && checkA0Aux 0 0 a0List

lemma checkA0_true : checkA0 = true := by
  decide +kernel

lemma checkA0Aux_spec : ∀ (xs : List ℕ) (pk pp : ℕ), checkA0Aux pk pp xs = true →
    (∀ x ∈ xs, pk < x ∧ x ≤ 31957 ∧ pp ≤ phiFast x ∧ phiFast x ≤ 31956) ∧
    xs.Pairwise (fun a b => a < b ∧ phiFast a ≤ phiFast b)
  | [], _, _, _ => ⟨fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil⟩
  | k :: ks, pk, pp, h => by
    unfold checkA0Aux at h
    dsimp only at h
    split_ifs at h with hc
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hc
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
    obtain ⟨ih_mem, ih_pw⟩ := checkA0Aux_spec ks k (phiFast k) h
    constructor
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hxm
      · exact ⟨h1, h2, h3, h4⟩
      · obtain ⟨ha, hb, hc', hd⟩ := ih_mem x hxm
        exact ⟨lt_trans h1 ha, hb, le_trans h3 hc', hd⟩
    · rw [List.pairwise_cons]
      exact ⟨fun b hb => ⟨(ih_mem b hb).1, (ih_mem b hb).2.2.1⟩, ih_pw⟩

lemma a0_spec :
    a0List.toFinset.card = 3492 ∧
    (∀ a ∈ a0List.toFinset, 1 ≤ a ∧ a ≤ 31957 ∧ Nat.totient a ≤ 31956) ∧
    MonotoneOn Nat.totient (a0List.toFinset : Set ℕ) := by
  have hc := checkA0_true
  unfold checkA0 at hc
  rw [Bool.and_eq_true, Nat.beq_eq] at hc
  obtain ⟨hlen, haux⟩ := hc
  obtain ⟨hmem, hpw⟩ := checkA0Aux_spec a0List 0 0 haux
  have hnodup : a0List.Nodup := hpw.imp (fun {a b} h => Nat.ne_of_lt h.1)
  have hcard : a0List.toFinset.card = 3492 := by
    rw [List.toFinset_card_of_nodup hnodup, hlen]
  have hbounds : ∀ a ∈ a0List.toFinset, 1 ≤ a ∧ a ≤ 31957 ∧ Nat.totient a ≤ 31956 := by
    intro a ha
    rw [List.mem_toFinset] at ha
    obtain ⟨h1, h2, _, h4⟩ := hmem a ha
    rw [phiFast_eq (by omega)] at h4
    exact ⟨by omega, h2, h4⟩
  have hmono : MonotoneOn Nat.totient (a0List.toFinset : Set ℕ) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, List.mem_toFinset] at ha hb
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hle_a : a ≤ 32957 := by have := (hmem a ha).2.1; omega
      have hle_b : b ≤ 32957 := by have := (hmem b hb).2.1; omega
      rw [← phiFast_eq hle_a, ← phiFast_eq hle_b]
      have aux : ∀ l : List ℕ, l.Pairwise (fun x y => x < y ∧ phiFast x ≤ phiFast y) →
          ∀ x ∈ l, ∀ y ∈ l, x < y → phiFast x ≤ phiFast y := by
        intro l hl
        induction hl with
        | nil => intro x hx; exact absurd hx List.not_mem_nil
        | @cons u us hu hus ih =>
          intro x hx y hy hxy
          rcases List.mem_cons.mp hx with rfl | hxu
          · rcases List.mem_cons.mp hy with rfl | hyu
            · omega
            · exact (hu y hyu).2
          · rcases List.mem_cons.mp hy with rfl | hyu
            · exfalso; have := (hu x hxu).1; omega
            · exact ih x hxu y hyu hxy
      exact aux a0List hpw a ha b hb hlt
  exact ⟨hcard, hbounds, hmono⟩

lemma primeCounting_eq_card_filter (n : ℕ) :
    Nat.primeCounting n = ((Finset.range (n + 1)).filter Nat.Prime).card := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

lemma primeCounting_split {n : ℕ} (hn : 31957 ≤ n) :
    Nat.primeCounting n = 3428 + ((Finset.Ioc 31957 n).filter Nat.Prime).card := by
  rw [← primeCounting_31957, primeCounting_eq_card_filter n, primeCounting_eq_card_filter 31957]
  have hunion : (Finset.range (n + 1)).filter Nat.Prime =
      (Finset.range 31958).filter Nat.Prime ∪ (Finset.Ioc 31957 n).filter Nat.Prime := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]
    constructor
    · rintro ⟨hx, hp⟩
      by_cases h : x < 31958
      · exact Or.inl ⟨h, hp⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, hp⟩
    · rintro (⟨hx, hp⟩ | ⟨⟨_, hx⟩, hp⟩)
      · exact ⟨by omega, hp⟩
      · exact ⟨by omega, hp⟩
  have hdisj : Disjoint ((Finset.range 31958).filter Nat.Prime) ((Finset.Ioc 31957 n).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hx1 hx2
    omega
  rw [hunion, Finset.card_union_of_disjoint hdisj]

lemma lower_bound_witness {n : ℕ} (hn : 31957 ≤ n) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 n ∧ MonotoneOn Nat.totient (A : Set ℕ) ∧
      A.card = Nat.primeCounting n + 64 := by
  obtain ⟨hcard, hbounds, hmono⟩ := a0_spec
  let A0 := a0List.toFinset
  let P := (Finset.Ioc 31957 n).filter Nat.Prime
  refine ⟨A0 ∪ P, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_union, Finset.mem_Icc] at hx ⊢
    rcases hx with hx0 | hxp
    · have := hbounds x hx0
      omega
    · simp only [P, Finset.mem_filter, Finset.mem_Ioc] at hxp
      omega
  · intro a ha b hb hab
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at ha hb
    rcases ha with ha0 | hap
    · rcases hb with hb0 | hbp
      · exact hmono ha0 hb0 hab
      · have hta := (hbounds a ha0).2.2
        simp only [P, Finset.mem_filter, Finset.mem_Ioc] at hbp
        rw [Nat.totient_prime hbp.2]
        omega
    · rcases hb with hb0 | hbp
      · exfalso
        have hba := (hbounds b hb0).2.1
        simp only [P, Finset.mem_filter, Finset.mem_Ioc] at hap
        omega
      · simp only [P, Finset.mem_filter, Finset.mem_Ioc] at hap hbp
        rw [Nat.totient_prime hap.2, Nat.totient_prime hbp.2]
        omega
  · have hdisj : Disjoint A0 P := by
      rw [Finset.disjoint_left]
      intro x hx0 hxp
      have := (hbounds x hx0).2.1
      simp only [P, Finset.mem_filter, Finset.mem_Ioc] at hxp
      omega
    rw [Finset.card_union_of_disjoint hdisj, hcard, primeCounting_split hn]
    dsimp only [P]
    omega

-- Each bit of a natural number records membership in the union.
-- Bit zero is a sentinel, so the final test is a single low-bit mask.
def chainMask : List ℕ → ℕ
  | [] => 0
  | k :: ks => (1 <<< k) ||| chainMask ks

def unionMask : List (List ℕ) → ℕ
  | [] => 1
  | ch :: cs => chainMask ch ||| unionMask cs

lemma mem_of_chainMask (ch : List ℕ) (k : ℕ) :
    (chainMask ch).testBit k = true → k ∈ ch := by
  induction ch with
  | nil => simp [chainMask]
  | cons a ch ih =>
    rw [chainMask, Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq,
      Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq]
    rintro (rfl | h)
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

lemma mem_of_unionMask (cs : List (List ℕ)) (k : ℕ) (hk : 1 ≤ k) :
    (unionMask cs).testBit k = true → ∃ ch ∈ cs, k ∈ ch := by
  induction cs with
  | nil =>
    rw [unionMask, show (1 : ℕ) = 2^0 by rfl, Nat.testBit_two_pow, decide_eq_true_eq]
    intro h
    omega
  | cons ch cs ih =>
    rw [unionMask, Nat.testBit_or, Bool.or_eq_true]
    rintro (h | h)
    · exact ⟨ch, List.mem_cons_self, mem_of_chainMask ch k h⟩
    · obtain ⟨c, hc, hkc⟩ := ih h
      exact ⟨c, List.mem_cons_of_mem _ hc, hkc⟩

lemma cover_spec (n : ℕ) (cs : List (List ℕ)) (h : unionMask cs = (1 <<< n) - 1)
    (k : ℕ) (lo : 1 ≤ k) (hi : k < n) :
    ∃ i, ∃ hi : i < cs.length, k ∈ cs[i]'hi := by
  have ht : (unionMask cs).testBit k = true := by
    rw [h, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    exact hi
  obtain ⟨ch, hch, hk⟩ := mem_of_unionMask cs k lo ht
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hch
  exact ⟨i, hi, hk⟩

-- Verify extraPrimes
def checkExtraPrimesAux (prev : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => Nat.blt prev p && Nat.ble p 32957 && isPrimeFast p && checkExtraPrimesAux p ps

lemma checkExtraPrimes_true : checkExtraPrimesAux 31957 extraPrimes = true := by
  decide +kernel

lemma checkExtraPrimesAux_spec : ∀ (ps : List ℕ) (prev : ℕ), checkExtraPrimesAux prev ps = true →
    (∀ p ∈ ps, prev < p ∧ p ≤ 32957 ∧ p.Prime) ∧ ps.Pairwise (· < ·)
  | [], _, _ => ⟨fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil⟩
  | p :: ps, prev, h => by
    unfold checkExtraPrimesAux at h
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have hp : p.Prime := (isPrimeFast_iff h2).mp h3
    obtain ⟨ih_mem, ih_pw⟩ := checkExtraPrimesAux_spec ps p h4
    constructor
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hqm
      · exact ⟨h1, h2, hp⟩
      · obtain ⟨ha, hb, hc⟩ := ih_mem q hqm
        exact ⟨lt_trans h1 ha, hb, hc⟩
    · rw [List.pairwise_cons]
      exact ⟨fun q hq => (ih_mem q hq).1, ih_pw⟩

lemma extraPrimes_count_le_of (ep : List ℕ) (hep : checkExtraPrimesAux 31957 ep = true)
    {j n : ℕ} (hj : j < ep.length) (hle : ep[j] ≤ n) (hn : 31957 ≤ n) :
    3428 + j + 1 ≤ Nat.primeCounting n := by
  obtain ⟨hmem, hpw⟩ := checkExtraPrimesAux_spec ep 31957 hep
  rw [primeCounting_split hn]
  have hsub : (ep.take (j + 1)).toFinset ⊆ (Finset.Ioc 31957 n).filter Nat.Prime := by
    intro p hp
    rw [List.mem_toFinset] at hp
    have hidx : ∃ i, ∃ hi : i < j + 1, ∃ hi' : i < ep.length, ep[i] = p := by
      rw [List.mem_iff_getElem] at hp
      obtain ⟨i, hi, heq⟩ := hp
      rw [List.length_take] at hi
      have hi1 : i < j + 1 := lt_of_lt_of_le hi (Nat.min_le_left _ _)
      have hi2 : i < ep.length := lt_of_lt_of_le hi (Nat.min_le_right _ _)
      refine ⟨i, hi1, hi2, ?_⟩
      rw [← heq, List.getElem_take]
    obtain ⟨i, hi1, hi2, rfl⟩ := hidx
    have hpmem : ep[i] ∈ ep := List.getElem_mem hi2
    obtain ⟨hgt, _, hprime⟩ := hmem _ hpmem
    have hpi_le : ep[i] ≤ ep[j] := by
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi1) with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (List.pairwise_iff_getElem.mp hpw i j hi2 hj hlt)
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨hgt, le_trans hpi_le hle⟩, hprime⟩
  have hnodup : (ep.take (j + 1)).Nodup :=
    (hpw.take).imp (fun {a b} h => Nat.ne_of_lt h)
  have hcard : (ep.take (j + 1)).toFinset.card = j + 1 := by
    rw [List.toFinset_card_of_nodup hnodup, List.length_take, Nat.min_eq_left (by omega)]
  have hle_card := Finset.card_le_card hsub
  rw [hcard] at hle_card
  omega

-- Eight 16-bit indices per word, with 65535 separating chains.
def block0Words0 : List ℕ :=
  [8894541110425724339217203422012178431, 8920515905613063183458754592946456239, 12586324391327022872503608244531955371, 14834392047609061113001500358751684406,
   8759538618763901536671221885385967980, 8717999926974522958802508794470270565, 8738769035702755598435214675203262043, 12274787530479191520613060713854338699,
   340277302896483095841069927853959284634, 8614152405226056245708978605159090918, 8572613238054403586474212319052105293, 11423237535137821533500787016105395825,
   8344150433236313556417772714215213068, 8520689556618684545566703347097731071, 8525882012168083131320123953562846815, 10384771190931846021656406342137087581,
   12056712088976438318503929640846100114, 12684781148081345043355404405882095860, 8364918352994468129587352841178056942, 8333764492772259514970957055904384547,
   10021310252327304743612384147838273091, 340277298142691793703705948059058046670, 8167608537038717203888792548813047992, 8146839508059697648679796840513603089,
   8115685251534677764915504376179394077, 8172800121019086856848441591783163417, 8053375708620082458879947431874856469, 8001451868382281861026660142158120459,
   7970297611859686561939830934637839873, 7752220668424994275559507961233475035, 9403249533378528850551715736602738687, 14335931548984197172228355774771365618,
   340277292121266816520950352268832671432, 340277291962808073456313318210674625134, 7637987602193708788061038668170267516, 7762602409884687771331612300469796863,
   7747034631314247078334850796176475589, 10997453029940097419043736588252284371, 340277289585914840331505685355806197318, 7513369466875175389295274662120261936,
   7565292277005409352368389244956639231, 7440676677029180238462064079658747295, 340277287842871086058569071066633797631, 340277287684409925216079785380679780338,
   10504016467308121691046705287094601710, 10177099200079902398001438228609762844, 340277286258271567445283395107230320322, 7264134463908051762304563656969947518,
   7295288561973122459583444804995579903, 7965112050161431020529630209460471157, 13245549208554063502473412309901968762, 7108363656644674077066234349734463546,
   7181056525938869062166715744319898967, 10312059385965374163044326487639655775, 6890285445549710820013333526733915620, 7004515817966644686585289378667757567,
   7014900253221344868822092062348215593, 8795904900285135465156695695785657663, 340277278176899857597350516713440151174, 6911053048384331498829096266197240280,
   6937021584490020024183826108878095639, 9907080672207667986456202179454764343, 6734513053686814521487640943602698094, 6796820932910350654064037413071421439,
   6843552476393572073496268710558500107, 7300487910701491980534716487422903583, 7310887875024175085803079450836403482, 8203991139793540706052081410575762712,
   8152053910089334354122240834526905714, 10067863531007436457253395170611693018, 9564359207768356155423188658481268542, 7020129391759334598880377116169012578,
   6563206792824787572146603443616679156, 9283971057543024389687712250319144174, 6500894952143565430982312726288860392, 6459355943420972476166928031479956701,
   6428169203108777879611400038204507351, 6371046014718074989354026231054927057, 6339891758164040646054179805576889545, 6308737818496060176477849180476081347,
   6303554712220441905929056511875024059, 7560118757506704276928233832034141369, 7087618792628750157112249287834076508, 6739708916239427103126937981361783986,
   9252832329742691695276619640137909422, 6038734499453465036118136655311668934, 6121811883018950405807250501163352063, 6095852855331251458132060379914765463,
   8598605225725156780982767249332962453, 5862194029386972917885608308963804750, 5831040089769767443242140171889344511, 340277263123319280568825971140559044607,
   340277262489489144511493969559479781188, 5882962266058983042844511511006545720, 5877781140897254570808346286386775119, 7217414805083218455368268417555956843,
   8037812047134736483206078210028995696, 340277261063348368852164862017706132992, 340277260746428465203294928767099864756, 5550652414855381659660518256868984368,
   5519497207589993900672700325317378047, 5633728372301851075440720267281760255, 5623343382678507485744841254270731319, 6469705676271454921872361951564858411,
   6646254622074547930127975519186388026, 7430176726591269210355486729983755436, 6594328008993723702534110130662802682, 6755178134972069990724735536518136974,
   6443640323447890964135169118558487778, 6402101948577194306996877405514236992, 5805079952442877271445235296561792180, 5722002648774091630325304312308106240,
   9034746354304724013373129524707460130, 5940123165548714068506596515237069948, 7445883550096112906171929283105981422, 8416713129637931841456487501168116778,
   8292098005025842349665402665228436878, 8074021536962543775306509941861254536, 7855945068887155721389979135259313646, 340277249654309207306464991965615162718,
   4886027007940687268223148728488035786, 4896411126274274598817884048606429183, 4875642493624660503925281724299150249, 4823717544126100666228262647191503783,
   5368939136757526052503589131019026431, 6023160223559526188629097114154894238, 5867386564099223394076425135867888538, 4745837448988009568116229460844544916]

def block0Words1 : List ℕ :=
  [4574485234953980313049243962374816653, 4678331013663518126208861599620464639, 4657561430219129974628844700150072195, 5130091027006494983784443326723064703,
   6635869552988499684356226374075941832, 340277242523668193890316221415263962050, 4429098070658841299876749435525924244, 6890177853061858505024868307450265599,
   4304481519937408552151278486552315098, 4294096609302853062750040759709270015, 4408327774009876305139418769954242559, 4382380154940624416710284162018771789,
   4335634588210454648662561588232389451, 4346018864819025220698437560856281921, 4278524076627994404893301173654586175, 4247364194869585771818597581585187635,
   4179862988609839370344456641635484455, 4164291327131651306245955061672772387, 4133143725989888511901563516685452065, 4122754695473956175603425078410674971,
   4065630873093542302989586655966462741, 4034476299597843719913673681514726157, 340277233491531937134238415891053085423, 7637868600569979183081982230054831030,
   6703255166026456507453163650435777892, 3774859158958878013394146660044637264, 3733320467170695761964387583932956671, 3826781493710463565714314596990910463,
   4185064159143468451318792577888879323, 4621225969047898975884719783289619166, 5888159712897967088240500711296795348, 5825849851453184476258947277939147754,
   3515241463772346144088236639664735234, 3691779477868561191570423644673081343, 5046990508233637766461455769295323843, 5675180387949516908062138191050834732,
   5612872825644680977305464457107866554, 3390624120745109534365905876629324724, 3593126629728011806248437397018705919, 3572365206897986579900088835432186537,
   3499671466293488043059720773712020131, 3442545742525443472372091606649602713, 4101985349321132982256697330604376721, 4615951828757636080599947108410720960,
   340277223508623879619948678938738295526, 3281600146953388282095971033675989868, 3234850461226777101453348413233889909, 340277222082487939811473110185633841753,
   3561973402284166665143942258329780954, 5457103919801591644736992815576646314, 340277220814820414308180084603761329148, 3016771299372102639501048861039789022,
   2985616567472063096457920512872350273, 2975232449273879571168547176707981883, 2944078588807465100094579523501097529, 2923307895951191006087166602036051967,
   2902538391599567595439135629730447359, 2860999382897524497989304125350674989, 340277217804092209404437409405186540067, 3343897251138353002554868217465930466,
   2788306038507585294847334178820391454, 2783121822985687428337999104506659351, 2642920062590153574129643976058143251, 340277214476468279681817089992576008191,
   2980447404527341262264625892349837922, 2632534755875235383077191459505373696, 2580611232608119424024872086487368185, 2424841693019524301870189744312222175,
   340277211307305510783244663042806317055, 3458136338667669275174584586391126700, 3063506962660541401327592948027687394, 3364665487834540444776780737061650910,
   2419661201421945775302357559891395032, 2378117914312098563116157746459378129, 2409267892489745294002357345351565767, 2689657785728595864865719988447936966,
   2565040838133749615668245352077853178, 2263887144969754416941357036157665764, 2751960911191048854981842229000995251, 2596189707138882365000096866860335532,
   2139264097548666758482917617238933928, 2097723425746721890424657366563881365, 2050988792464293096223266710321693071, 1967911488071357863811867457110344063,
   1936756597718620032775020149833269247, 1978295606410991354727986635644272639, 1915987806482115168298127182653227379, 2170418909269244736454091357785882989,
   2523495254157912095584049775307587960, 2232725203929515162121012738293105100, 2284647775762340821828253855068324208, 2035412852644762359974367947913429398,
   2076953999945047079191085867687543130, 1734256782614131179244752899836936536, 1697907376916393246233806611348521293, 1692714763128282440842629090910601541,
   1583675023737366737122111794542739777, 1562905281706082964654399657452830719, 2653263615837355147828703123637993771, 1516184434470894045006270996853227816,
   1438288810340967648601843980998476067, 340277196095249265544042517952119111679, 1765410484005255250730239155144491404, 1391560911543014126460056875121639746,
   1355210238185003046044977686861381899, 1251363587941500295765192313101025539, 1240978518854246592207034285551845375, 1209824579239458046847856761947750399,
   1749803962374922891870806847649284095, 1225405035159742220147629957051580734, 340277192133783110432226702362194936043, 340277191816855953136183969492522107168,
   1111171335082611299121990884847649048, 340277190390734520529786502431426805973, 1048860524108795370455825501549101280, 340277189756894714597134406990503674057,
   1407112369660848387824599829362114860, 1313651026199967861804697778118590728, 1017707614752676902559326449364893942, 893090905577337199268466007315906738,
   846357540028929329206333844230832299, 851551817377545925932004888045748223, 784048947738637291226125047781064863, 763279364205994437296766586287095807,
   732125424570658838452365389770719377, 690586178158741918196815528462319753, 659431921628886017557454358226862211, 815190527712923512093368254013702143]

def block0Words2 : List ℕ :=
  [617892992176765453473499824229384316, 340277183101632346289588153076592607341, 524430381033852701700066467292381314, 540009410632029334068187545506086911,
   472506382459424197001041933772980323, 430967532219752417379014932850212953, 340277180883207527543740750906097467391, 394622246379203204223440967510917222,
   347889356354508921767459882873061451, 327119772785600174836135052195463167, 301158842993350677778475410492686397, 340277178347862805185918028784971612217,
   259619121321261608262606816827146306, 192118073717320318518016508970205230, 171348490141158588535521327557705727, 140194312795944868781084480234258463,
   114232511590620562898646810075529215, 340277175970957482766020761619791020053, 57116295408787103342504625098915858, 36345998790043925893093512048214015,
   340277174861763207326506169928232402949, 1]

def block0 : List (List ℕ) :=
  splitTokens (unpackList16Rev block0Words2 (unpackList16Rev block0Words1 (unpackList16Rev block0Words0 [])))

def block1Words0 : List ℕ :=
  [20411236581453002749894408690797314047, 20753927381827422380666204474014367743, 20369695671264180416755196351402151769, 20660465404533988038133412101601034239,
   20702003859405368444133128042366046085, 25494568020373038326840460937939324817, 25338937834546254819252132396703945206, 20525463150872195865152775254322057990,
   20546233130603679877543061122887651139, 20582633005594834901543875081537392499, 29845780130631806437066545221465345903, 31595126309643341597036326860227482324,
   20380076778881652194068645066824488552, 20416437514849797830555670500066922263, 20395683144462663167171760919727902545, 29503081479210296348816713696722358091,
   29316155940089191966885923207906594988, 340277478310333265877876916208716877992, 20182766170617687247102560488579932158, 21257597371571454352512118588168933163,
   36606294203818580574316405891780775736, 20099687994757277942111399007467476866, 20603477460767433455328136418398244637, 37696662352874102913691170885775068956,
   19943917821328870099303905659155258160, 30811624356839282773476251847109971699, 19788147489440511132144723483191940550, 20021876196125644961052876885786037955,
   34585889300028835813765044853172014863, 19777761152684523017908852428786898362, 19866049928241800861869585147293535951, 34025121239297402801957460987911802609,
   19632374305325004261140455728334247306, 19767376163277581061433974563434073755, 22825771485029457581991479354249383629, 31870827317086110987075469571515813594,
   33152815367012776580786425434497488218, 19549297001347972567776391963889899634, 21195386467562006776162740774484381363, 28163499241510033704498811768564289204,
   20364615167826013080790337538841513916, 30500021490807983725413754791057231530, 19403909915884438054695896136784286964, 22607629731768234093338819365854580361,
   24040756114276281574123254533978918562, 19061215470983110106152869088142299052, 19398720234477702848314642183372079103, 29165131379585492158500388913292578454,
   19185830912490924453715368271777895602, 19175446715118992214442149714937712187, 19206599545834494712635615962817957481, 23781136992492001358501782234700516967,
   340277461672145916662575595961392697546, 19030058679116998719000317802933261512, 24663800679236949574989665896528940621, 27202443167003715583496315232700862908,
   18843133298412320146269648002132218400, 18822365378629995985237878366841802263, 18926210919986299308919025828326477321, 20478829536676375222899194862665666103,
   18593900196928350730151420953702829822, 18837952648319769924975905678656995327, 33183969147985061167895992639097736747, 18676978214336060363664168948574196726,
   23158008444585107174431676519759941131, 24975420485540775170261339804070448672, 18417359726857022834846984163482800482, 20447595573898655098304917821375578111,
   26855009130619578368508306593892601338, 18438127646623636734293075945552220424, 18516013288512857812148887556173270483, 20333371699298441786988656327023726051,
   26574582244341240140546022871922445794, 340277454066082734465534962055973834800, 18261587176552308968191565612584408056, 18230433236937521197606616833427308543,
   18188893911319202907332696111954722815, 18157739813252926014519806622764567979, 18105815893915120346536195618265566627, 18095430983292654115337858732204690829,
   18085046864943354272565693315648523673, 18053893004747739498590542911123164567, 18079869701635847224237533063757761939, 17960429442700055419372171935124360591,
   17825428535913384730813120961159171455, 20867840999349437134042946570214899711, 340277444558577502660764053466445647224, 17607350166359678390462536713544273800,
   17763118913649726673550707379465158655, 17731964974040990192044927676049067355, 17742349171936433612953806461958163787, 26138425505233828308789114900352929107,
   340277440914040922788857167632265514587, 17628117056161391611347635238347217352, 17586578285116031574491357366842232095, 25889272266828125245860700564187712825,
   31154258976255942041999383938599620038, 17472345694265813843023012954529732218, 17487987790672171229839608507612990723, 30099744813722809080913753009576283427,
   17254266849328625289017902769738748752, 25577645084540419553446839889833558015, 340277437586383142682117348515716402982, 17275036116308879456285555224356461120,
   17612553952163768404283713575727336689, 27135437845664112788927999031344696582, 340277436160247202873641779921598026498, 17181573030423238067507676270582831890,
   25141485493163555364581987025969941737, 32716662430354243475121480767645028302, 17088110180689121234889218509438981790, 24829944355026117674551390819998698713,
   16911570502903039006099172336211201514, 17051780345905842435464776005925142527, 24736528171843823784197607397603871951, 340277432198781047688050810866286727472,
   17768340446692781325444440587308766938, 29285005961889772285531582725311630536, 16896000505546310710587807313749349842, 24352245912461762612535751109006658737,
   24238018868404890475366883537957162952, 28791286005226959390996938642917298450, 16786952050662183977946992942979617328, 16802571012290341134329891953330556035,
   24019987877166639804337307450097732767, 28043595257571347475517640187101843330, 16516950712515875861793584871935186092, 16683104449694034756158331284237123583]

def block1Words1 : List ℕ :=
  [18090326393449883831571717995006069895, 24113434556843374949888650160027798664, 26610521324586720350748681831201903080, 26049753263833526821770150872459121116,
   16205410365663899512583484996273050052, 16496179386797833388657153688064032767, 20198364374318554894547730929157475431, 25021678485809780511856594109228781190,
   16392331467986142006817740498415522490, 18048729706385605653764975082141977683, 23272251091408375675846194764876680278, 16267715075706527048476808288244076906,
   18682235400135657592155098744270294075, 23630142927671671158895375618751335758, 340277417145260917854284301013773979956, 16132712980503477774205682593762775408,
   16158691499715497628131676703259429919, 19834919598158739870003379613000862759, 15769249348163174701187923885558992115, 16018480865031912290773344677120245759,
   16054827815308251133480819539050433537, 16023672766387967172264513240651336719, 15971786877362352667319160775810419721, 21708993089933994504054745931246799875,
   340277412233018126391669822450715593958, 340277410014619904438136092807770935270, 340277409856156325707112118029715902398, 19523337334335514334756409836263968676,
   15353860053414714839603918427303579282, 15603090461083129538259733790462377983, 15260397125376076752620197564964735921, 15198089246153754969111048747447812095,
   17996500835980041652622535344805445631, 15447319099739979182070847463139511208, 17368232916073148845601005561570069335, 16911310792509994350261582094439025870,
   22399994109626427421429441210524961686, 14855394642771923217386449102576553143, 15281163777461867573377351006014996479, 15275991843868344130008863297573030781,
   30535897749261860201502199352823057273, 14761931397820634851866247405754127550, 16278187693274637840166666441173827583, 23895359039522856273156373049447484276,
   15052699388057571594919608628508627114, 15094237366925293921743960964891347729, 15089052598144564202762772323284880217, 15068277230906492900422876910368525141,
   15037221614073566172554566880650136399, 21558759778507005422865826817000016718, 340277395753359638621283544748307648562, 14896927313123038732931611308626415906,
   14907311828440082602449638516720995123, 14881387898260172229640126816268651311, 21091432218760582485792457016679795505, 340277392742633851771904846879322147896,
   14273848045567115451600051095423029212, 14232309512237676080343265041611292671, 14647693102449629967767191418206355455, 14663321254965359352729207069330049707,
   19575353719128619558725262525111143169, 14574999995678897088017154956603952666, 14512691482621608820070545245769501343, 15930233766398062640699268933640063711,
   14076535377338279266691434198625487598, 14439998772312049758554801410408251391, 16864898223631621606216576394466101965, 14242689035258047188305912700751449194,
   14315381429446824427502791049592375947, 14372526168743985431885257882628721347, 23557450771195202196573405881063901898, 14107687098518576608161896014459244414,
   14159610146664546998397266346744154751, 15255236600490379915460950519926819489, 15182540640468612840552253999867824812, 340277386245743184072914727253252442786,
   13858452254002942822956133949777647082, 16210600048925167915587708933392763495, 20468438359200115898876300855557163656, 340277385136524729840307807673681841028,
   13764989167500725728101770313147355960, 13744219663152729906872756465109499903, 340277383868854786448815056820579270655, 13671526714838316004875013769077461636,
   13692296140702872926196173867787419647, 15847195679257688123443781131921721931, 340277381967352289387597473341656927042, 13578063786812976562761825747282432038,
   13567678797194481645010098465556463615, 14601017653923556159045856932238789171, 28355133068365323759221974434403256884, 13484601017216158810976595056190821206,
   13510563056920804887805329134514539039, 13469071585700197457829192264960379427, 15535646142659383062523320353724893725, 17550259066754203168217818806412053020,
   23058990272609024361649749971682987106, 13370368584818642909637124256363057382, 16304105442939761751616077298025171469, 13204214293053018633800616264269564894,
   13323641637270029734918635722577608703, 19097586823497146894781061662458972677, 13141904353888800091490336983443180440, 13282110392697019530176769282805661695,
   18879514232393716463647760584113588729, 20940533154268785253732084075872258704, 12861518897384725814792970613775273512, 13100364949030249582701535586163556351,
   340277370558349396133002757635398896085, 12809594185762877060301201159242256164, 12768055335506280300760920951168630783, 12705747614745119378367934281937911807,
   12903054736919173700062469137259626495, 12882285629815745294123567175843776947, 12830361710299018272803760853227997615, 12845953812464211062350368837841389943,
   12788822701363654059118119566291569061, 12456515147109427654530673443921135979, 340277364220043201351949817480469479423, 340277363903120879796039059186765008262,
   12373436971252639002606136539348340096, 12363051743695761994210991888184311807, 12342282080882975970189620719667052543, 12560358232023952878048773128266514431,
   12851155457970284350192790010461096259, 14320586161300593319450907354963708282, 12482499053517265655082098572055349616, 12435740889000348800465466585295948131]

def block1Words2 : List ℕ :=
  [12300740378383514034790681206977399077, 12352663188506495420457474355116312867, 12378635528314750160859026974842751303, 340277357723179130740367230888237664582,
   12082661691900232657651939847089557668, 12264401828264205961413454965487503635, 17695678154551373001588870336261982515, 11906120271095790202191197661571321138,
   12103429532435057413199039627129716735, 12129458204148691707082689757158508815, 15057951344918050575229723755016423702, 340277354712463015021035414729764571396,
   11864580628541861598549453619661901490, 11952860529840102455271636980885031133, 18007165576952103033767846195462473975, 11688039524639179275346640303864417532,
   11739962651686901101806831874235891711, 12534464647307454570462067550090102993, 16916821741546770647727233995256301784, 16885655600802209419824772368508782922,
   340277350592526027660186063013511432924, 11563422023145946119861915110853185178, 11553037112515024602446950561273022629, 12690228799402774495240557782466758815,
   20094554955867593050896408067875735732, 11428420878695354163493393249443516160, 11506346927215843383105747981776652419, 14071378338268163443758613383051806883,
   18162943915649209320142070108963408030, 11334957475278069362820038903779822706, 12451376488541415822271035019894917215, 18318718124902418020326878318542129292,
   11303803060295517849044226419247156278, 13915602301317403210251382290992662651, 19164767628200147158947124303612610830, 11262264130960669195414275731432541418,
   12939447164170457470905884314430277749, 16075627267751692921991569195469179000, 10961108773829960515267871404626742254, 11085723264613126786450254985224847359,
   15670621457417225631062634109862348875, 340277340134258666835805196589423266058, 10909182477627936255794949308761247014, 11018223802170858600785911348216137767,
   15545987868499111122844129966948157507, 16423234886833310515021273936755690044, 15997466544428618909310108649928788908, 10743026601266424387005190772187335686,
   10753411036519915311375356271119106047, 10732642245641258909059998419404130319, 10722256701338570302945177458469832715, 10701487196542053594491158232032544777,
   10675541875075009261481677335929227267, 10634001123909445630330584202775431175, 10597639674843169479192980461782632443, 10576870170444386229373916836821665755,
   10987070179318813402256641761232357363, 10550943781612795580786196456519174132, 10478250357942707728862190996747257834, 10447077327175693478722505489551787997,
   10426316221102337161613230221856933847, 10286097188616817626422025394285774801, 11849002708686823297976726027006576565, 19632074345272432120906704020375734382,
   10213404081842452103878399584682642990, 10208224700238285895779762041062885289, 14767160853279708342648679142242584493, 14673694831227584625022678566102108244,
   17015156728524939224677160249228134460, 10057632640735637207245194174598875920, 10047248284755054566682676078566770567, 16106761633648570287078418196832782217,
   16579003792371745191416204202858253018, 9808399063911707257254774300564916942, 9756475936850691121004349996329664511, 9829169360536500432030250267131445247,
   9896691959161756311943838318227425123, 15078664988685819852475587103966562161, 340277322862246017229728267278147783392, 340277322545326113396381041116491287366,
   340277322069949884608277478101074971384, 14211316424829088207390727329193528002, 9600703703458626868483726434963950196, 9611088693465216065343679169245939511,
   9579934437053840576627937163910514483, 9528010438231580138329567626881992497, 9351471552746458081570694172799600403, 9289163039689164906695577068649250815,
   9476086518888929378321597472782221311, 9460521117112582347437322564994533141, 9637079651023621855043414211236267805, 11324399371384590911215966700145346328,
   11054399934719019099096601272270194726, 16667529219001353744539069541070931944, 15488621451893254451980372605103638552, 9039928987469662967998892967735331354,
   8998390454146270328805877452692193279, 8946467168639807301065962827408015359, 340277310977871730834946259859703922687, 17139771852861390013979383325326707820,
   9029542492250096251872724670785522706, 9055536540242406467269558615731537571, 12991364428604881181351777517397673679, 8790694618342346952351987052574410854,
   8925694970488350687406936125388947455, 109381299]

def block1 : List (List ℕ) :=
  splitTokens (unpackList16Rev block1Words2 (unpackList16Rev block1Words1 (unpackList16Rev block1Words0 [])))

def block2Words0 : List ℕ :=
  [34934308697912873532849541017493110783, 59816308078138349444375683288210020710, 33579097111247245965644646222517119230, 41539049111387919443749598713371105515,
   59504630508147584329218240807957240148, 33527172716540465101390884940286273658, 48943339381609121586027932996576680159, 71970426684613179458916598643199319832,
   33506403292704535549134651888264424554, 38963740541032092310937058926026234071, 340277677968380773963767606801706785298, 33449330493173726711410282642929758940,
   48569535841860252546231451252840274217, 56264743751072270396193142788403239803, 33381786265741263719795756781502080678, 55392421240924291211508416685846763801,
   33309093237759848319531349923705267776, 49431504659284748684479529299873044745, 32800245927214326653978698822123529294, 33314312713193046457645137828391354367,
   48102223896999581692696924068033140998, 33142936727566985583102251856387253290, 34446229466075086134770720090993137821, 50906219710873189316722545040686913780,
   32644474644562630737995458029702751244, 40915925158879940407239800854733455359, 340277671946938871635070809916644728510, 33065168347330881457628606024129719432,
   340277671471552971292855237385777387738, 32914472496622657994585417860083755928, 38091413752244154081127181476379302063, 57577379792636159922834141337350184090,
   32748317412563304634336566769261224888, 32852163905079514820142176123075106929, 47167694667381849627021291485283817637, 32613315158894258795677276917932104444,
   34778549934425491265022139451591039061, 340277667510045712334248059054355847340, 32634084584326006937046845783758744172, 46918422994901884388804940542808496251,
   32457543717817670457436267991649230976, 32576983739829415680671057684627134531, 46824951734869240948578956729851123841, 32364080631300946381835453657457894178,
   32332926533235904905028990989645060151, 32384849741166828191073819848662259765, 32379733346503128411269661823308077143, 46388780259362286352048627872424466513,
   32146001469441436032166242096770587648, 34134715579802169327461549994791606279, 51061840459965329593523292318685796420, 32083692322554006837120022248587666132,
   34560533203030639281134412219082020853, 50225087440791262988695128672599218216, 32073307174731858474582359842180310388, 46046003508075798238093257648029243423,
   31927921039916818344433381751461649820, 32010998661222426416304084613901260769, 38454740636333494499265063848327059459, 31720226313334977767439948978064332832,
   31943545389483173437421992980512708555, 45672140545427873609204914355356768247, 31689072215256611450306630014675065842, 31798189442956699698307969687993915327,
   45433291086519243338867785788438157291, 340277655308710418056445647217845344727, 31429454995446308442974574901333861260, 31605993643256605233015729758046060543,
   31574839545497438387616576206085756867, 31580048480219326104950991838468839357, 32597853706637187650184017331690608571, 45074328957001401665993888824110159802,
   31211374249013876382906018262359743870, 31273682603600337327454992552857763839, 31086758173654165221427256601016735607, 31242527554776767154825779753752526847,
   31263296900673280089152303287377008477, 31232142723652091267082453899990341501, 31169834054293839194758879957304547193, 41487086438045749904756741986956547949,
   36274014212280106779303437338482775922, 32950906915773113586445381819870943086, 340277641839763210025202988545372592286, 30941369583218277481331027083943091632,
   30930984672582486170761818063960479481, 30920599684384485526617824230534485823, 30884273413403280635277993185910527805, 30847906417483059881467480013997283127,
   30411752768301766810021878773554550501, 30723289629068652630961815148604620799, 30733674539694757095297578068145542875, 30702519966259500560439689309907916567,
   30707730248991715362298187313400059669, 33189696230622325757958577549594400531, 31237341676192339901880502546001106712, 33817429367446435365715991852218783506,
   30520831646999646342306624102828021500, 30484440092008903325520452870804281077, 30349438392285492942980497784634414813, 30328669759853491378214194354338731725,
   30245591504349049780445915343618512583, 30292346975010610429239110951032002195, 44768834438100436969712295290689492677, 55458922673725299526890398156028385368,
   340277629479976426827985768089463039798, 29788666370097576447220095410658617694, 30110589409145995968267061748624982015, 31388112871757738249965943346341156515,
   55298943259556524918418803639760000684, 29975588106237865518937383248454492974, 44176738608214868348117617982700983947, 63247367961467093867035160990082406242,
   29902894048713463001125733752089356518, 29897915116578879060156929115548489273, 54052668352021745024592578391526020733, 340277623775481024774446537354073876026,
   29830201180780555770701810142121044168, 34747515628782435377267058698264974955, 43553791879029962159715672247184463472, 340277622507801409846922869804186081350,
   29664045065587259487507873767360178046, 29679788417691293285606019547732579859, 43242140862000822716967831821265606227, 340277621557034445087140119480458812608,
   29529044079599044420210652696566965524, 29606930514815629201891154452216223239, 46985094200451387193084783388677576257, 32327735901387390617571303037194478418]

def block2Words1 : List ℕ :=
  [46081634547027641411918293345582650940, 29414810696469615026025891343174082612, 33345485824874674423628070005778748941, 340277616169432350056180093842451207936,
   29238272127894743067368513463258849860, 30977732856427954917162435244668818933, 340277615377136217619235590366600238656, 29274617176148727139286520730869309578,
   42338642771429758347989197179461637635, 42249719465356402039854167242890419012, 28698268659292692358937403328650289084, 29061729122472644459069586971226079231,
   34093171024989710850087422987158492627, 340277611891053545034895237113483892787, 29020190352110344813456919471872683714, 53741171012425432889108590934631060943,
   28573649256306633788954346915817201548, 28963074294029405624706160040578580479, 28563263870293431401594460627879269833, 28838473272342178409997101118016389119,
   39150705061411154782154563180598465963, 51716068279577455340609230581246465732, 28708647786422524200160911363017155806, 35567780324752320385989255558830036373,
   28542492305980566223685693510214359726, 28745091791826588484104212975294813535, 45236065162211861911279258154667546004, 28511337257159413995204157044998545262,
   33220848516144962479274875983266780529, 41622122692129556646773964331277030778, 340277605394216070809850592653863164424, 28428259636247957246731081518762042476,
   47763938728999493669227805887394682205, 340277603968087384556291305525137252210, 28127103645076749713609280411958518724, 28303642530554614065805350938843611135,
   30645408424669849462879850411770320187, 44893284675550221508427636661349717316, 340277602383485447943789066423001947338, 28095947803960679471245179374003167542,
   28085562734869797496391784869671146769, 28121925531658768454811759350468121885, 41092496754440122411899276838865409318, 27919406700058001095677402064814086700,
   27909022264791211747961195491567796223, 27929791374476960049126340565005178107, 32421222757025026265600154067992253689, 40687462897539223981896289268658541826,
   27794789515484671644402842455143749780, 27774021041632305193774435447420687573, 40531689238093427854449816636143506657, 27701326587446033446609753521160853064,
   27737683678495612779881613767785387209, 28651710631723330423302470982207214803, 52966620181089392163027784017174664398, 340277593034419615837136222268259966560,
   27410554477275738757975408894020560496, 27493632415451690570581700529369317375, 35910539737208717074940575154820289707, 340277591925201161788995054442850949616,
   33906217438837942205781827471095374746, 46451169585128402365157956488647611560, 27296322520254450611997681993800622336, 31694391359110166941336198744840148099,
   44207971369462958632823233565870986396, 27275553015901623256054670065159773888, 42276342270568301715246982405306389629, 27202858483007030122832069299680648716,
   27182089375310055517182852374571455595, 29202084587894766930223689282547684453, 39503602032048612383485059964508902514, 42935102650269539277698390641102034348,
   340277584953023727251445900131497811372, 26849779127456639040095445342993653680, 26995163756409474082651685499050852351, 27021126114421894500597811507666818123,
   36190906651958137646789573660469826633, 26932956419652452790450501278687237188, 33386988546206626438839947112885457983, 38974119430888248789016556388546057282,
   340277579248559757822624320634881187142, 26839392473765046681601715396586907158, 31071292919397942856443239584089314349, 340277578614695771381296382904587981868,
   28308850436768379535731262858812203966, 41715633224693107258920517844578145318, 26662851528330772686767685097608846572, 26709616824165791030614790573704287193,
   38288583175663640745687000583617844237, 26600542856805064893023896077097245418, 26590158501801308684947986949477438403, 30676590571111114650574647026903356413,
   32608207083777441148061659534778766332, 26081310318699045344751853570381584134, 28890382455415812485536985742321188863, 340277572434804797689670470437501342708,
   26372079973215812558634251974133295784, 39981501081459248956574701129910260687, 26174768334533578462543320065068113012, 27685764354348911126702149262412551057,
   340277571008656768512319134915803026398, 26133229008922514022448709271019857370, 27239217794539049901346535878048682915, 340277570216358218371302599397606822864,
   340277569740986825323396600022405620802, 25946304103590441389772584446046512092, 26091690713276392542295650866198156141, 45640990566495856281120213777495561097,
   340277568156382470600995650386796747758, 25832071671195342104115156926149829176, 25941133595914046903957287471983563613, 45333943798624900759041786233956144003,
   25748993495316822597944561664663101774, 25723127483056293963109883886024201051, 25712676812797812214492680456898155353, 25691896691441997259465351194483168085,
   26803122059888482288228516626194043731, 40843246064364513483004908429135123282, 25572452549861989927988516181809436628, 25567323399186100769376981060197225261,
   30022336606314142302207026638326666043, 39290110255215407113158954929039480044, 25323220557604937225234495883571371076, 25447835523754670636750226902900080639,
   28900769110148327588005258398102131489, 37135897144366211670952211676613776168, 340277557381236309937661303758485724114, 25333603091360766847259382874060364976]

def block2Words2 : List ℕ :=
  [36793177434527871427086401249051087625, 24990908804898838762731831351848342710, 25177832759482087367302411943727398911, 26657808737288927693757955602387636971,
   36357017913650805135179438864444494596, 36232400887570068819067888379517998075, 36081270796519989433430774411968123868, 35956655671912735608021845096753140618,
   35925501890756690791397688088218178315, 35894348109576467532165399938180977376, 31102372381608150294342166015971433164, 24913035049352076375434712805242245828,
   24881928012625737410177106060789879485, 28859255770222323427372051034354291383, 30479264346054565583514140686658180234, 340277547239879181318697995491644937270,
   24741672217338247091666886119998101280, 24746884084452377567391207272626197147, 24726110460207287239977065201063498393, 29960311099194523674616347465350189715,
   24492438798957338138314799844246033734, 24627440181110563682280271420569096759, 28059844880922166970857791272549814913, 24149745780158099448102082342686299161,
   26958829564672086151550636362119708671, 340277542961488286670276481600286102530, 25899582860180624139785410359405584742, 41217110859199873270774707449969316458,
   24087436474814345205941670916159445724, 24383414113302986533656740998198132735, 42218565683124395940461895590888936022, 24274358369427884396904015784468684264,
   35422440062106453174015410117191340605, 340277540743017528466580873548473701220, 24128972314363289354135290677241192068, 25157214979798730748188097468072923685,
   340277538841534374015911694694472094438, 23838201154932154076116535229676527110, 23796662463135509731874345031673511935, 23962815804147462912324368051420332031,
   23931661547624899028239978834752377349, 23947402680783014143894927450006163967, 34550071915689259466863308917131383293, 23775890581908784740390927349264291406,
   23817429670743302781696565355441492449, 25318038641699367854690707258184896997, 34300862582424349309763014460390183402, 340277532503201582590054856679148099820,
   23640889120537100888477777731628964578, 23661658230063224495494343829372211617, 29233078960597543356461408109517935051, 34492427957450484823748901189546677434,
   23547425875579747251619609007415761328, 23563038815645121709205889159430082995, 23505887105086903741419008403505746357, 23511102696400975124123310440746783149,
   24845619806321916831326462354197909929, 28921560235143234604032260825371054500, 23090499790560109512129651896987292308, 23318961090079386444979359950305034239,
   23292999923903455042708886404355395975, 29295704299130420453321905779748049279, 46580095044032519555768677624602039656, 23121651194825339129374073692147946826,
   23199571063265053986791521669133308217, 28142886046912415131934629000503955809, 28090960701482191317038168855863104280, 22934726447954427228472422050500318282,
   23007418841674130034481192395551478037, 22981457040889556460597129252378972479, 36668569035494189035715815807396286793, 340277519192662341779785718530012222069,
   22529723489995805957481174650558356350, 22820493778083989307795743734096658431, 24071999741447660936270907019357917471, 340277517449621005469168516363369452048,
   340277515072773712115811902388003674592, 340277514438941158336097923256149743912, 22550489983616808309848318609577351456, 22628377051100357793086090397509161147,
   22789494337393607722556473688377069825, 46891632855363267684169448178610540796, 22425872799048314561851097208846950158, 40812099820553796194817747717148971225,
   22405102977781621453640123372219669062, 28423131673377928767502206612250235087, 39877453178752368636745096680398001412, 22301255614483460781028018216772442964,
   26024200046057164003242153919535845571, 25878902886622843735264727197372715216, 32431661859073400810785954331778420926, 340277509685137766829854798743681766222,
   22145484331845049988595157325045177400, 22192243448843284707205974935553904763, 22129930182076897753119588379656786087, 33895845365403292885075355772344930463,
   22000097642932184816780622097115912546, 32026600905298454038564940566976073855, 41128183342275967997180877190081548654, 21844327627952850125827430532616558886,
   30271576044655986068457847492070805567, 40505107719227610017787031726151832716, 21885865765348221614196308734639611212, 38787063707925426706257375982915358833,
   21771633095052218801734569788725532720, 21849540446093884706465109078014890075, 31559263289990957848737890392682205286, 38324343038609132048123022653929689656,
   38012805227094624354302833977337452466, 21345862217317312021632190218638859386, 21667785494084098615450973365633744895, 31278948663245489156705489721230823495,
   35769732984166474898184963675143018372, 21543169339476860561731800595007543998, 31091991273946073956378187252319981617, 21470475757341972287654893795377026438,
   26584967947116086745586107588827615215, 340277497325363072853939390606805176722, 21366627918666360730416815409851668738, 26242270809288974460377659589993107417,
   31964281530005117577438292003686060738, 21023935058321029345953910931105781514, 21319896692827199745592918069162082303, 23443686660772451060854877091621048325,
   30437709103036985218909583096006905856, 30909743124488414509720746386971562360, 20837009677619981738335625827017299668, 21096624362085562369575833337304383487]

def block2Words3 : List ℕ :=
  [21143373020707620838795886400641634269, 22285773878739604283493508643271938017, 21984583422799089032284296435463557082, 340277490670095870448019410740126814344,
   20961622425338838142213690863327647340, 20920083733551882415246889894866259903, 20857776092514554788725560487888490425, 258412463]

def block2 : List (List ℕ) :=
  splitTokens (unpackList16Rev block2Words3 (unpackList16Rev block2Words2 (unpackList16Rev block2Words1 (unpackList16Rev block2Words0 []))))

def block3Words0 : List ℕ :=
  [47245430499256088346790012284606414847, 49088930800330056206301785338908058505, 68819755109158563952746275431913038730, 47214275846573326373581059592857727840,
   68418895636528284155974975673580594041, 47068889553809730959180433603739792116, 47058505517353104322630191327316484965, 58466157921072739810625371748217856865,
   58362447369096566618516224550254683242, 340277882380180897933596866193280740318, 46362734170315953720981119183326425784, 46850809599646834506891438572882558975,
   46871579342779515092272063228117852987, 51290476552046096981648609601628480317, 64130058431279383104947668554474464578, 46643115189958301081604703507633942340,
   46684654436352093670638971583366898339, 57894996233131567683923308962032984859, 340277876675678242509607667292147559300, 46518498480770871880382651815764700600,
   46586007453710513339616502622512423569, 46554846066595256175278457043090744071, 46534233592910034236862326706873639685, 56804621722183941709063438795417920257,
   46300417892794764775089564220101765324, 46310804229547139818346894298129048181, 54447289251099264933869472627555115731, 56632381767458376357334575046132441832,
   56601227986302331614496268380989696162, 45604646944571403828346656363199474294, 46186185856544121643682634346936991743, 47967210548635260446303785896974951093,
   53356899846249408253779260745130255038, 54950077585227809584230946625985717484, 45417722356149563696207560782686595220, 45968105664705183859066746295589535743,
   45962923113216515887669068340178264723, 45931762836182887006109233242952114831, 45910991113273458047295546158294835853, 49545656604031817799745917614664000137,
   45241179033825698812603161802431996540, 45666949277725633942710526187749441535, 45786409898039440449690283528824627797, 83804983394350468201053597707735212651,
   45521561479603986369247482663484466372, 45661784632099081315379422996874600949, 83337638647564326683132426664338858579, 45075022206718983143979193290335462456,
   45469638907552359212221899630527709183, 67075114781502931412704477935328240175, 340277861463573639407474104672720004056, 45303481525448343527404157700494342760,
   47001693700047411900416852887258079763, 73337137991761423247028878156789850648, 340277859245151238605501623807134807690, 45147710718193429208312522348487522044,
   45158094916040560570994928378057138667, 46243611702135739769323168710228124147, 44856937974191789038568039391268708996, 45002324425596745322528529178103325113,
   68792741009907570149014850442959725013, 340277855917466862130735066660355912166, 44846552746625240383867139199352844880, 52193978671985949931194229966145790395,
   340277855442080961272005875012497057034, 44753089977063486811987076367536370192, 52412051400766893346643241078456525221, 81935706611535544091481216287122924474,
   44545394775072768554384288444782358918, 44535009785540158689928530701217374589, 62100973777442373704146118326686785919, 44358470028199439004756184920464961018,
   52048500395105892703162422468546592767, 71686236151328613934773168425701548406, 340277851005243413333653154910309331274, 44405364942493080737482095304426407144,
   68009949739533875260334774893888741735, 44244238546556797277474169225575805264, 44374185335243377200171134960308256767, 65330712675718888655454178318979768669,
   44181928924295557255955296663795279798, 44259924852942791632158534031358361599, 79754903840921178355644429365632246091, 340277847836056465586643384696712999986,
   44228730664945124271041286784604847032, 65018937654274905376591641408712155461, 340277845459194664828295601957707524790, 44067697364325444108163621013848734354,
   64863323718145592714198756293806858533, 43995002909752284665061649591819448518, 47313041678030527136175345043559620887, 73933114899656364937460145689786196264,
   43776925015565135577366083454453036214, 43911924972073257425686425083629469695, 48206266163376682306385302741351473415, 70475045191847990777739055179386986880,
   43714615710221381113948046117621608538, 43844452210892690010917472330844798975, 67791672186657016498917130062789812471, 340277839279303691431820692226234396750,
   43792519891846393589320545332263400294, 63803917844367546242170657545405407467, 43621151831423031858584054294377541004, 46565358060674982165962075399486644431,
   340277837694704172634063633582885708526, 43569228229003927720629938080893776460, 45339961740962484532748832429226795191, 65922407351305535433893528243645718752,
   43403072194187292868416759730210353080, 43413457026242949162797461476722942117, 43387525414915898296546685581291888799, 63149681373223004601845863186456715427,
   340277831990218442097764031441460666868, 43060377590810296598607154785088712608, 43049992521714580229841718507466981375, 43143453389794396320423331000996790271,
   43112298816360378964540509434534633567, 43164222498850317661642918669930405969, 58829677334223862468895978454717767789, 42904605357420650732812792338519304282,
   53533442627418297075066480318472585215, 87391548356736849555540950509939728810, 42769604846802612427590621876590492372, 53169935894261164948138372690901794815,
   77729950909812078148675321787982292440, 82251174466772862761414771204929235260, 42909948586280205295524231411195984782, 72184494614704796826374053770375012419]

def block3Words1 : List ℕ :=
  [42676141443385327663250056347867164432, 52754688261329084313012348911823421439, 42717679025964727439141868371340699538, 62277440563828248549558182688026861589,
   79447334163135040958247725363500427114, 42826808136288543534758873680370088210, 77266569482531070098418528895644278827, 42665754711053104577644546447775774964,
   62121674986503697362157947430430384151, 42551522357316754687576478385164395810, 48995460583017590270032994017533173739, 76020418236453697026536714934782272360,
   42499598437977754722392316672710948262, 44104093280065206324915606802879553527, 75553111519161383470168725880640446458, 42395751074679566121312284851652146472,
   61747820103663104406500096856133672921, 74774266990344891366830457030538699376, 42281519593033306599650811139511170554, 44789436930473407811769639922817769417,
   65610950827888180762745007874319785948, 42208825693971264940259760695855165104, 43501743189612525179650519472451559325, 67972358105630416697093278811601051602,
   42167286685283734947926637237307453464, 43538340421129561264350077892243955633, 61405116214914856663273118355256778926, 340277813925895153037093935270442184140,
   42042669659159476823440662766836003266, 60698876784592763979270008245731532703, 41907667722413957425949138295234046712, 41918054138438042101976924694454935413,
   52443122403657717669912524171715354499, 64618134334929874135652587262437762892, 340277809330618205068587956749660860410, 41772665944129638607068883121793282080,
   41762280956600153375128022903510998857, 51767990549131790033658350398875967337, 60158887008354581819578725165217029994, 41648049234933710952879387356062820062,
   41668818185639657595662629554052079375, 48559121934558182910271205813892620115, 48123121498666972045651783041197941078, 59612760163200749426080026797286367322,
   59405068288852102692236394669751149606, 41429969280785322016333520045934914706, 41367661401563000380850371461814099695, 41419584925592957276578178063637880547,
   55406999707748852793543224868529839911, 55355076739141743815614183221096358430, 340277798872370187131107047783778492830, 41180735545492977558253407629839051052,
   41170350476400894626931834652463537905, 41139196616294778988216431461026832117, 41165308319209739291814957561752919781, 50989141173411247267345488699275812589,
   340277795861639564412624824228763149322, 40869193297131250353898080986473834112, 40838039199060137739094834711086702229, 40827653654603922637725234354332835471,
   50417972928398035057242779233096507061, 78980027445366404246275101484589261276, 40744575478725367011938593685425633284, 40791408436177709404945221713491992227,
   73839653555375821084115989801629720230, 40557650731849619702914832758141101480, 40609574334268753079347333798121381453, 46741781432972847430233872017351712395,
   69353509069579968794904062884183941433, 40526495683032094067399360484855395330, 40521341020450214784013489968293813879, 44322490924687622810060457770596245115,
   68263126729258640404299707628188344194, 40349954896039653505091713417511711038, 40360339728305661231956137904879640087, 42515194743425752630882701245267779161,
   340277783977243517150219480016279248472, 40214954068505344526189262159280615382, 40261708588554702990628607251695738427, 59722755939210505033674755616886693445,
   39841105525529271079487921251874122900, 40059182785868154853884627527879032831, 40079951497926064767576841906179481077, 58850399677865294329658105061403729441,
   59072761289562533367812686771227729664, 39664562837040378196180056569861450780, 39851486633161250317246497214360518655, 39924180136080118056856150823588404717,
   49743094825450052984516235141724970499, 43751050764835211235407516697395076834, 49483465404541408683301999023833685488, 57068534702102806802119192033836146628,
   340277775420456892297672509187772260286, 39560713889139058888230076831303870494, 39539944067878410778126375928792554905, 39519175355808444459914783101170294205,
   39493275750224267981521434035746315705, 39456866289633737170140402766683381169, 43294072296472411822593121068415262123, 73528115743607434282635053350991306802,
   39228402136445049721000854163635582650, 39301095084740123134234771571704012149, 43070991872690025609642257251347537291, 62495556550222120723998721011582573958,
   39145323802115023032736602762710101260, 39140180551889639562416705433908485475, 61623296253224575990979159156257922415, 340277769398978721862336875341207710640,
   39072630219954764952528170826036820482, 40729259332158769300794690128898104663, 71187519011055406792187405601716903266, 38875320879367983005569990975285637810,
   39488297532130836960637892792210489343, 70564578868189126721203700652837510484, 38823397118492585752540484547692342750, 38901428066593275656933318754724806655,
   57386273156474848227262476345702817085, 38719549596733212161742948975400986274, 42608724062055705883923305573632770047, 72277922681641997263485344216584887606,
   38750702902505774432626454854823587828, 57043444178427629311851956966638820637, 340277762268364305146267209930563396408, 41134062315113706413898531606003988184,
   340277761792985658285183474788378484232, 38646855301646445358665342632304195018, 56763096750795992727147588027376803083, 38563777363341148222945607150870210660]

def block3Words2 : List ℕ :=
  [58912853115355378805185527225369042175, 38470314910678738923956256980520020822, 56513822291539025120873695255553580251, 38314545054167818501184026287452595204,
   38465263247975897674049394123509931213, 340277755613101938591202174492259982570, 38231466878304992949689746702049882928, 38335313053602665810480937807078431907,
   40022856597843532267063431765061344469, 65642043761810564163465747710606384342, 38210696106285842356969449782607622372, 59847391916361472925599959656149490875,
   37888770690345403452106052351761459410, 38148387516180120098540521634983378943, 58040469281500778467524268240247004333, 38003000904331413383432339294252837472,
   48777290464877323234301352998742596743, 37629152836724307717089434616651195286, 47146788348976299791906246933211971583, 37857614849230536490741628006249931630,
   38049868407176271492110178229993282671, 61970062936134135627808223122002877590, 37868000314804377336068087667332492772, 43906907931300069832175680014900468853,
   340277746580970517206357773634710019430, 37743382258380321268795544459206995308, 37769398334936619162753618700211657825, 51196889391838015034776418500505967711,
   58756928351663182481452724880257457859, 37597995886366807730145672097223944548, 37623988032472201271717962281677429785, 39275197856184629574506706759993990211,
   340277743253334498096415788921332178016, 37514917393590126017815798981741652786, 54769216726999529100843162654166031409, 37130684890722286239826894331735842308,
   37327992329807770292446723787328651263, 38397869078929962266983508398259903503, 340277739291863507207546080544411556900, 37224144491132158661298383178771216958,
   36912606204249945793572636044023503825, 37192990076132693125821758774690381823, 52546871838408526550370197362864888821, 67764666230067990472950292702041875190,
   37099527465015154128353914569222924470, 43325291928791135448723908094374779875, 66985821701261169813061866044108053898, 37083978225939923779618924038158692904,
   47769952551560642959163026355204594657, 36850294680460760043867168787945759446, 36959369757654065378223273886588279679, 59286646261670300236856874968763800523,
   36798369651935932638878344267908786292, 43761359456329852758231401918095104875, 61938909154712123736613894077940964292, 36808754483316958648367057811033960046,
   47177961144371529276899500500644862891, 53554259734373608634620373006035853216, 36746445653354255394050986733995305004, 45537141144975087913853677589059279775,
   340277727882875121247256432925190004310, 36227214462136675400014698850833017668, 36611444112748345343185214137910493183, 36627040257525268593256522536216894333,
   55116231082541748648879228422875323277, 36476443285218857291417453583211309088, 36533650694516079239548107216767621937, 36523219672960376090880889304598387565,
   52619540609468544747396803684876622709, 340277725030591152003171451949856857998, 35915671104569780118940438553832728464, 36268747132505912867343403097291816959,
   36336298253085960450104348093540277059, 39420705357158884145385751179421883217, 35822206116569901869371606771891444884, 36040283218480261610046037596083650559,
   36019513080271904021779017731919518435, 36009128407796974728723060727184562903, 35998743497023392659503011067835259667, 35967589557371127856458763863371750161,
   35962400748234569040486025886958295821, 35972908462504096161605703117419518729, 42234811412240987958465813780394875658, 43724331774749502449299435085656562434,
   340277715523071412830308218830734499422, 35728740653184123333000619819267661926, 35806651331847285151811085994350287581, 340277713621561662011604703350731643628,
   35572968736714381171353652524639068004, 35562585252204903512878715378332146367, 35510660382136401082419276051959454397, 36149345776272380962380288434846374565,
   64960825926096499830826534465633196744, 61502756218292961780213398070759791903, 60630450346056692776298329109720341750, 340277708392430399414157759469166927064,
   35240657300918514766900356489008786802, 35282195596615457360841304295088265805, 56139972705443613507642839991542946437, 35084886176742486784664708505542207304,
   35074500790752260334479029645233560117, 35193948737733383475258298038471301727, 51934157518423526115578470529715214963, 340277704747852715584761311788174416780,
   34731806662743024560447733287009923144, 34918729508101767606466576860710633471, 34970653035161380561318438666130364993, 63025061970297362752262423191081523779,
   59753880722854214962731752341131896534, 34576035380093746754757828570180102860, 34851360456739488260610249375168004095, 58601308174687796940312945372441287211,
   34721419375206773429017893182806173962, 54021508868182738867197245330786949661, 34617571695000785194780097371192960870, 40417619315103218492948972756564646363,
   62931632951934040457299992561803532820, 34622806538188963442633499745048078698, 50999521263266790520889300501641239047, 62308517873284928558616361871276514364,
   34482570075171546727507757579080574618, 34534493440488929578923749425318664625, 36118389912321265567768399625018874355, 340277695081874233347264422379282307574,
   34441030987500082878054711433785126216, 43096823735683054843287997209000483301, 58231609197162141856882692363349663782, 34378722553404974480456396700496308808]

def block3Words3 : List ℕ :=
  [37810953821963685464176797407099296201, 54462001677858603259179356837760801250, 34254105527307296969381921918868530668, 39836068280543438294792972367472695727,
   340277691278854731857434721764646591978, 34160642757727405507237716895083145188, 50189509643128352439403064850057730465, 34004872425834208180733804473505686954,
   36367492918337311903496463835292440975, 33610254695410702773664299924429740682, 33911409577068491253513198658063499263, 39399889357465885598363410841943218555,
   68855048569601087349278638797688281488, 33843933962912449800616455414733352522, 45692969156768285031090069391343294835, 340277683831334918934369923712857283588,
   33776406610290353253838928063803830224, 48704619700824389050018195825556789607, 33215636964996869142225646438657433608]

def block3 : List (List ℕ) :=
  splitTokens (unpackList16Rev block3Words3 (unpackList16Rev block3Words2 (unpackList16Rev block3Words1 (unpackList16Rev block3Words0 []))))

def block4Words0 : List ℕ :=
  [61025996319623742241993499600591585279, 60994842221565978798187277598414024165, 60942918777606819364079526134877203933, 60953304244231179576014012581221969349,
   60901379451976374571616849337538391511, 60870225036986553582642711789213527475, 60818301751482510510054069304802880937, 60823642444986430040535769992081911231,
   60766377755126494564257329439751876029, 60683299973204222576418123719178268077, 60662530468851366554101180056362495345, 60620991143231852306240652861105319311,
   60610606470741185981108782615535234455, 60579452215230216715801136256816328085, 60548298116440030312781010909406375313, 60454835266875169204711924075428261245,
   60423680931941651753572117845294656889, 60392526674935476645037752758873959795, 60350987428194716004209813538746477931, 60184832819514027896336009882327002375,
   60247140223357702855610169424519048447, 60293895377109093577258597618918829365, 62454314752408674097654525631318011221, 59665599330653133492151124404297281202,
   60205601294285194131492577378293972991, 89537557692392369523562974423583632709, 59624058895835703764000425045171383998, 59987522845092289502296990870674800639,
   61447003452339596223772935145760042265, 59540980878419531741997887425988472120, 59842135680818906005735410644308000767, 59831752434125722286443681191397108985,
   60148706130976267235417363864461061371, 340278080770478672472075813730753916188, 340278079661277143496096201446018931620, 59603285588462159481601147137117673024,
   59701940736429388872440129697598352597, 64665928819216905469416098533737573599, 340278077284391163963096636052148727306, 59499437908250126396461857394621436718,
   59577324343465504762445110916444793975, 89226006570548975255801614361914453185, 340278074115240484617875017772567380708, 58938667629096292582624105162193390918,
   59364435892682751383984042938403586047, 59291743340098014149298650494623755329, 59333281639170374218278777423533124665, 65226981780611020794047752499619245217,
   88353550430818174720451105025488137374, 58668665498653851937300050599508850672, 59213917760474944831413686022894845951, 91064189892663952799441131943131032715,
   59135971423630689745551846344751727296, 87823851528003778319330092197803404405, 108887657354734138209293667447521029902, 58969815388815270829030825390319880504,
   59052893649057594525896113065834785789, 101843281281622953128860626576000494695, 58419430337225567892108975215282111654, 64998222499260426033488206931187531775,
   340278065400012041920421439640082000998, 58923305846368181330615805237128615122, 94366410355086711682651486433411542095, 58793274601837337488103982990264517036,
   87169650171664168089429343118571809741, 340278061755499641247964154612388347470, 58767455178816772099655426006496727290, 87107382541937777859862861685977852979,
   58710196901333836293744508145278140778, 73731941215518314657618335745622486045, 58627118883930941629048713982853132506, 72953095736645721906271967582854917137,
   340278058903222925724302165607626977000, 58642737370054748377306132790966378910, 86484281730400130254808697273295514649, 58409039088258220774095452491436015752,
   84687677129453480146559353821258132453, 58315576952503625828650796492199309388, 60325033158154872730920184061158435803, 58253267488684203412805918001713654816,
   72641345592809472575962957785566489455, 58232497984342249969878899597328395715, 69858267979910968920624125034638420937, 58159804719101890040572151340766997884,
   67895520821484402300381526964974857065, 57599035549166510348721636605891980240, 58118266424592153462961584822336815103, 75653100564857118114452443227671702449,
   105145622965382957651225152025397834446, 57983263932130001475842511129916885796, 72070181687964253512515803999029373759, 57474417096932909151980292147033812820,
   61612891533256364896539089361885396991, 99008300507194235987580068829610060700, 57827493917143413192866191014088820166, 85643117273274876230006780602343697273,
   57360183396896881450566290238354503154, 57988542193693167041876998249930883071, 340278048286448464138406760042426084234, 57765184136429491431092423725060213162,
   95612445140886198336414434210344545121, 57609413329176977697183819200558548644, 63285013316854569071843465620037380937, 118233791699751069732815516222544817430,
   57676946544212807607043363083974755668, 85020065422428627823444128832420260697, 91095381754741732599896078793912102280, 56892873193504969979443395515707573054,
   57391333533464367733147111150211497983, 84708425875419600007674475831957203755, 107485737202525947401426663713079700272, 57266716190438333923451557960082931988,
   84677285408668920702343326212259916559, 56643639299758718658156033302024175498, 60574267211406789809562984209583505407, 103124207841313170421225743976281025508,
   57162868510221465154085176034766899542, 57152484001974384394198737778888354443, 83898413306718263225084755154674723575, 340278036877460077919858754707252723358,
   57121329425584438556545940599384857358, 83773924154420402202279105085877594857, 56986327723244740959547359901546724882, 57033202516839606532197689568033450605,
   115429951395987518168641159621678672615, 56939699813685925058562113523985040664, 83586896410251519352149935711647640275, 56820172480715782815438163044208622312]

def block4Words1 : List ℕ :=
  [75029853486953657139945239506608663135, 56269786319919715106759359673422983634, 71135625297037638426345030207400640511, 56695555137705471277614191800259589468,
   58497494720233493961474215028727949903, 104899973366806351192668433214399654590, 56778632600825575729942613500071133740, 103747283464199530016464320532307978917,
   56742427551679742062170935765805714896, 85954843862495845178647103346582432428, 56560553200946657755547488443873771084, 58331318880981482490313288093615991315,
   82527641866652248733514785211350985362, 55760937424766218434753401905540379328, 56503580469151701856004780573392961535, 65714965940689631599835924851928803969,
   82340971022389398027756901227868924540, 82309807258489712153995902245561577756, 340278023250044455306741117598278889728, 56311319229245272397550729056882149592,
   61799673036907870887727890541611395675, 61607770071770248588015723247864064604, 61021002497085481565837163068466080342, 340278019763966618573259368008340614002,
   56145163272372897595240033816109663968, 58268880273008584493782659407055104571, 90129270847285261953046361911614646864, 56082854283947844753852991484362110346,
   58424782756868752741165673772847147561, 69578147838523711699095757385490049582, 55200160648825686092025850353103287254, 55947852664114972886934906848134496255,
   55942675106638513458611816375542557189, 55994775946864599916870717224730569237, 340278015010184987916242659288648985108, 55812851519658336486359090264234279376,
   82122620682696704715210455809759062521, 55023618911098922228323731766615094116, 55807789396706679407543225614691663871, 85802705520861376878934325845960894961,
   55657080237021168156071810913241022016, 64043035415099198456409152889893759449, 84151555119811033586427855110040398292, 55459769153407546402127825857340456278,
   59805809494057600256522785769516771761, 54670538287859244756182054016451357756, 55324768484327144950512887765487124479, 56866934923450853399551370341471299953,
   340278006611881284866089884687528438186, 55231305080896555527875189251544995752, 55278070059115379347995212960753461507, 57563038007593424847311230406314502545,
   340278004710378787712985647329078684096, 55137841994400391161424570369419793954, 56690371482293579214322736700571199711, 80752124324957994096237330196850092410,
   100476136442921219814953664269437774572, 54992455463937798455742712675083242300, 55008040283295861278166691171015666003, 98918447385331756531952631742163790177,
   54940531940746920271523251313993730636, 73576075812566789046529460853715708241, 54732836818018152229151876484528748318, 54873237444232790632344411560084449467,
   93213537431904090753347486339795986755, 54743221570174621823060611552664240100, 67864415843694089829364990132708911387, 53839758906078282296987543860871573508,
   63752055564911565470341665841561796607, 87730452040983995077101371111193782584, 54545912546524694146855122984377924680, 57812063997085758647048072976364677223,
   53673603980471645487098561346416486704, 54686114941491475523407485830267863039, 63788585773739274625745988611913492755, 340277993142897808396168119238468316468,
   54390139837741887484631022887771586940, 59743481011216490895468183281430767847, 79661508574937417806881581864877369578, 79568039684909623138893447974015610247,
   340277990766004575271361049217586048181, 53424369452880751035579812437167849270, 54255138138682074057540647997054713855, 79225276251360240622755710331359799499,
   54016289076331320361896622395841588208, 54078597747850995850211238707109767199, 55776531988467674851734348160011413673, 78886566104894035349365923734059428024,
   340277986962987491743852731110440184652, 340277986487616098585265141689579879254, 340277986170696194825709112315020917574, 53860517318313067156636786555887048436,
   53850132806922705182489253222130067439, 70772110640701735487643921151573043327, 78145579473517069591968727610878603886, 53746285202840289740979308229575064196,
   62661657378829612477578433168234850413, 340277980941574603966868923077243250806, 53694361204280381830889365320239040920, 72225956142317482151729893314489428053,
   53528206199444358195749779524491162882, 56617755540432105947617260221449054131, 69214629638850135780077487543942981720, 85865013082634277922679766634813337280,
   53434742637565912700054691676627022780, 53512650147005885542611354054964488093, 52645512088937514610851248693736450113, 53299741810043702867292404029981392895,
   53351665333470418839777902391169722389, 78446489720017664262433371537286309917, 53154354328826226802360335884816429354, 53253170947333271884884200868445366233,
   78321807566341838844927705163749074949, 340277974286290476046062445934359752568, 52396277719806583199876930537019948518, 53102430330839365540755289221185208319,
   77948474173407411240429793913692956653, 53029737144258946942638358448981949068, 59058118428638304226995376281909274591, 110133808599324510792453386059989396414,
   52977813305254274532881053522546282026, 96110883767001324987030518077183567831, 106239585955389539742273993873411881510, 52832427962123658693757060523456612340,
   71395173586893467672351182853026162619, 102812670028720285253233888956110875330, 52827280271423016256229872784263103384, 89630973400424360866145340514033280951]

def block4Words2 : List ℕ :=
  [51783580352160626047430138696136277226, 55371655161298894894552070858001547263, 340277964303413851230281277955302041522, 54561652887299686650101617366195783848,
   340277962877304508084989357991605774252, 52572810188118834343443091489099499538, 76701845650995548106950428073988007815, 51565500081087497371209842538386305256,
   52671484429261988093804914359241342975, 340277961292697735732319398018039359366, 52453404157429641107937262068784973512, 59671043026283190744168996346592962421,
   52250881364897090133872228433860242212, 56565755405942513185564191825411123017, 88108085325219087428434442960516884324, 51337033948629773684143745673734404472,
   52167803505962643219927310387867484159, 76203354726735829133667394201827878713, 340277956697384519583385624868980402612, 52105494597339984392975128702646370156,
   78228409922367141190662465314952652583, 51181261715235291893709431527509539102, 51897800741670716067464629707597873151, 51980877095380179381715104744896931583,
   64915249539895007198605192116457252617, 340277953686663568492823499057462126400, 51773182764827846266616886967077583912, 51762799043084801892822442628786103909,
   77920798888672203897027523538657552109, 51690104113573075724951817163280103626, 53409114471263143612102882977534519003, 75112914926235757674833290032658196214,
   50838564259600923153681212429323088024, 51472024634793661652703110618165870591, 51674655654758853183893994815860188731, 66369080361297456344348451232428140238,
   63918311331922941597930508405165404212, 63814389273777945684731453807436703412, 63762525788252768404625439645607274160, 63658668759139319744363724446531790504,
   59899417311421599332358009242199010562, 340277945763724004677405464781122448614, 50475099676488819414825146196302902380, 51222790265655473236906574047914033151,
   67501335206500488430879451619870451335, 50350482808849900980405597388441528895, 51259156864779676776505086960527933439, 340277942277626824909445574505804015238,
   51108558230358690489034183466054995648, 63035466313480204881150327783764731487, 100631905347734288078937874834396162246, 50963171619732191913294550459293909996,
   62724283762210247717944619963645371985, 340277939108459220196913379416226670490, 50890478512959037898768229033315944736, 61135055555060439244712919269464811065,
   50007785353203442853012644268608464464, 50823117860329697857913916020280066047, 91437792879709705934830674492940822065, 340277937048483472869337020620474301812,
   50771091418937123584265348493774964064, 52225018050882927423407539602258077215, 58300322765745998944649203018630768164, 90662695379255539267891290308677479292,
   50558166284869474599004869157013568428, 74645651408932145066380218114192123395, 50371240587249714614483536936689084912, 55288426689079841926571858194778236239,
   50277779560703901886478061341782845306, 55065444809963142989541554638443980107, 340277930393213852242838701131904787962, 50360856151987777277919789875983434480,
   74863827287718606643775158301689849309, 340277928967092419728668481597280368620, 50173930612821925889920197181532815188, 74178285268837516565046511276578383287,
   49312007115882743424700491389610108956, 50080468715367246124789918206515544063, 52100304127214369736415157003421427109, 79786051917632597036462446688715875756,
   49187390089777828370831498841295042456, 49976619925373398785130063469062455295, 73555203148444848964940292702996211093, 77542954065344733692500066291334194576,
   340277924213322878624994998366590875496, 49010849778165243338133197590865787520, 62204685818068112801756230477174079487, 72963319238609535023767070865809548670,
   48979695046254323332640563431373418402, 49717001358627429496117775329700937727, 58995988811708037168279474754104534371, 73777345995082669925703548619851574166,
   49665077439290832827363848143552526004, 49701498706691046921609989912888288603, 72246725227854718097976492839191127385, 72157349375198042524332254952194713708,
   48792768080963428592086678297203848746, 49467767306407927870668401185211744255, 49457382792512682704878499527692068141, 71602870379285359154580067502824695083,
   49353534874022500286698891066948333200, 61581727769339802097450537716056532255, 48543534979496384358800325668227655222, 49369294230623994537118073199351103487,
   70512748539269179171255166283495056657, 93559997026003647501496757739452640654, 49208149611217769869880833233928995502, 67085749896751685041276394236907693315,
   340277913279664781496867917185583950658, 49145839753138651718804882019630073094, 90347356347354226657442612889338717427, 49109613310527169824916022811672854146,
   91130002096173079400620607357894206701, 71561327720503739530801229140370539452, 48938145896192735148242049059111448698, 75954098807005813942725900957047006285,
   48886221501479909765579688729286030782, 63139416985254943852075763886435804227, 48190452454763881509051284005012647506, 61270041008722521415080061155021881343,
   340277909635094351296174444720381242824, 50272589405352316208831316594556158308, 340277908050519011531326114017752589500, 48740834416775652296873569005242958090,
   70907092613721305691555964030671463589, 47972372817528142518879484647179693332, 56555410900362714017666148935541391359, 56191897354294584404501692051021440152]

def block4Words3 : List ℕ :=
  [84650015616612809831366525599970698388, 48574678460823270025619736572424893742, 54031894096755130244450284088791213187, 47785447119904773263183713488722733068,
   48527986374212598502350270024263204863, 84276170242771705136201474778802234491, 48377368327953666794789505506171042372, 75206468906504047235803169370852893787,
   47671211993752148677089002640976131278, 52256345656192690788343738470972850175, 80475408942292778318462648969318245846, 48231981955940138867627179765127198016,
   69878999770252370115650751734217385031, 48045057209074062909817006583341065945, 48216435251933985626854654967155729349, 78948873665856942406272662018339710021,
   48013902794101188484283404545141520766, 48154114854550829775395978242150048689, 69422068613770501183640879871601746983, 74676772606692596595258558875474601216,
   47920439232207018725654493355751912504, 48517733778410375557720605260655174657, 70284075520215529468273106928209437716, 47203900047314065524120569803607651462,
   47868515550881374082648393865764339711, 69037910013097917605757167690849526775, 340277892363115552184861449538544219102, 47691974684342776936858184866697197488,
   47681590013213417905211202287382897627, 55319777985532435623746254862673716177, 340277890936950597640202917406157186790, 47624519431703624600306054480887428806,
   72219656937048314636059398843101029331, 47556973144063283645445299383108253232, 71000557819261199178386202093806101441, 47359662456273740104086289548988396396,
   47437663775504278165365943237078098847, 70319276286797971023937566455338967982, 46736585090188881314223339775528022844]

def block4 : List (List ℕ) :=
  splitTokens (unpackList16Rev block4Words3 (unpackList16Rev block4Words2 (unpackList16Rev block4Words1 (unpackList16Rev block4Words0 []))))

def block5Words0 : List ℕ :=
  [89958308146989006628614765298981076991, 75699651144049324687391094212340499030, 88987348159850144504098177465819543677, 340278319409413206335629445087589712442,
   75725661356475244037663999175305356968, 111906197360943193695020478873876510961, 75523110990895482663108280884407976380, 111625795266539499086054982497364818123,
   75419263944523257374367129982088135086, 129975601492411303403155949242931034297, 75408878400060983661161897617722857438, 131284092198083921997171978490975828149,
   74868876991428639359305556350001766730, 75351868199527702150701202288049979391, 133467990686831678979426905771964184746, 75211568267158757955508393063784145016,
   120691703878619374139579329027504945299, 74775413588006518633597037408305697726, 75227219871260222416701857045718695935, 111407871390319003161948397474941712534,
   75045412073893036353948273225024164726, 77252202652330443922025809321652074547, 340278313070990953144729016543263799428, 75066181182494346080234881033695420284,
   110722462534407677795815581958082345075, 74463871181193302417198257854098197258, 74967552578470192571206839859596165119, 122000123755069072921806002977461844065,
   74785794695620372986693995752902514618, 116548141173258848654499242548275394623, 74754640439097769238754614033202565886, 114741216636819932601476077042784614459,
   74661178620270329781620469578647884560, 79796897626273739017655083208976316455, 118915811953207968935434693792332921121, 74588482661261558574522060598063683910,
   77398054577794046974967618209758787611, 340278303721973478624269553691280947622, 74505406466536808605883180851753539754, 75102799179237072264515695554846734345,
   109725408642539641292234445677798701092, 340278301345102006422475593741768869326, 73768095796125139590215970763698362304, 74349633601751858938316061097026846719,
   109538456324299606314185290172990961643, 74204247147654635958429318962735895126, 102237977869488423591865955507723384775, 340278297542077669340044521309974575854,
   74256170513000988351633080607003137552, 113962274708381250414851868101456377797, 74162708138948967651582271282159309356, 112124192588449394697535433393244420031,
   74017321925420799670999199495699452430, 86286911379176848886789825855540377413, 108759538546283003627381860458504075192, 340278292312982674923025369891923053692,
   73965398085801999677402464504413975676, 100524522441422509683191667186621560733, 340278290411482595695346487274961517704, 73882319910853160930837341640800628774,
   95539910326578373181650047681329182609, 73061934866589867640893285702531827116, 73825207500333541135365238265228230655, 140041438509308805482896958369562834825,
   73705778884767833268842931779430147422, 107856439218163643549327178480679860077, 73664240034517217846431717384151912734, 107762970743333977997766397655441946473,
   73550007602124536743888577408743785268, 78207679086969922098385150553346619197, 133340227492994453570328271444906293076, 73498083682773439164142481418412385270,
   107586324265255113684327493464677758787, 73415006457665482602156963972052308138, 80648374259499210154248215793022744375, 340278283597730053450925078209728493964,
   73311158460533553874779201824768287434, 99901679277301523655386485660222568225, 340278280903958020708525457113923730160, 76250273013908363877025852620049637682,
   125181084900032220126812168612309317412, 73285234296849690139948757290900151516, 122778941663186684968268545382994229017, 73254044783773006547825078768366933292,
   107357568945485213391276871269534611211, 73103463417010040720298390459537311400, 107232953345076177415415616379840444153, 72999615736794380876081140388652270838,
   73010001047657192454660816143978018387, 106952585477826215959613505288366143205, 72906152967221739482912013520988161056, 90087727030540348967161524592090887895,
   72812690197637008239938960103898891186, 72916537482763681002772330547796457019, 106485372884072918544274246047604487887, 72054613905533630440334090924865503872,
   75590788407524371003017526646346285055, 106298331354406890953983236968362424016, 71961151611325127838518059736931123392, 72698457686411526441751597836881428479,
   106672254900150515253411590497542551209, 72594610401940108517958067686882693028, 72604995711330500542130666113742616209, 76753811088458326801417664440123864731,
   105799922724166708848864583900349413022, 109853424573475410435663736769469304686, 72397300269055994598640700227873427298, 72480378208807171405746831186909410781,
   78841441321111985891933276654032991867, 105408818462526076324085667590693337384, 340278264741204929347843020336767061774, 72272683242948661674813238783944838944,
   72251913421688028267865145770493556157, 72158451444388534352733958127820420535, 72199990533121478589906280051703363139, 72163693345547707840757271579243001419,
   74542183235060047216885409748541716037, 74157942230778270285849004257903720006, 98810962169130255830714118175001359924, 73534807186632205013916043624279979931,
   97879988017565949721324710719211517480, 71846908720655414099853351203914924948, 71883260824092949690690877143224628603, 94449331871281957044140526465400387087,
   71784600049140587174186466213736629890, 78934503033762244041080425188179654139, 92760383315033683943343963339300746756, 71628828924965768043477078374462669556]

def block5Words1 : List ℕ :=
  [75569920339247521686116945822050104801, 70870750889823471508191939858097649522, 71639212964084499677214163030341779455, 88218480033687901638336789055385056723,
   71379594555838452064725346647477467244, 71483442949114839086731575660526908731, 71488668525595290828779312983829460405, 73015345145008661581677937196420642246,
   82475780751577647246286430772979905966, 340278251430619748692334196797714609584, 87443471331770708431685534203015741906, 70444977159821520611692413362271828148,
   70372284686884547375236236621872824319, 71078438089880994842630409302601170943, 71042261245836191617002155663951082869, 83455787344350677822571602514528646509,
   81852627801866852459321385332683324862, 340278244141534499764110129180969088354, 70777278929634069093937577888662044024, 70829203165883341257866001385591354677,
   76816019767715574821749851149153416505, 340278241764646102195008128178806077410, 70766895048976513355644757626190197254, 76879141492705473520038100325704348977,
   69873815948612990124213402899446905212, 70642276756442027542846512900190699519, 75559461597593530059034271393051391257, 70538429234401202674197409110798054680,
   74537018198793814505281361282333357327, 147206808173313143648557585975267440000, 70486505473159265374756784853200825086, 121470469497593191504918174547838842113,
   69572658610893072129783359163844939402, 73326737497462756956004201898155376639, 133187606655244929981723312630527243514, 70398278266268334908239947732927931022,
   128355567841368872582926149494801118447, 70195732807798236875038973657478881394, 112279945282209369788079524471165629639, 70185347897154009628482316272834072124,
   112186710214519201625628669004239156419, 70008807744005003307481055444258344484, 70211330384718327706133479500193674265, 69219575769252755000042119268931286207,
   69915345132885065036485275366149521407, 70014000761723165331389372345948779661, 105426318787942442778498311962505589923, 340278229087949086718585527368193756660,
   69801113175858935929662700385738578828, 69769958055624237294509349011027211391, 103307758513039595233856305408780088443, 118420714389414717672883101041406981246,
   68845726433962420707956477417736654252, 69614186685941852125545302485168357375, 103089592675259175739949336834428580957, 117205716924486135272404064668860955926,
   69588285498321192776252733787879135246, 100680205306467453237060227437477573709, 340278221957327416484487161221629757378, 69448030730383695221768559274085733634,
   92735986832782248715719428774862861369, 340278219422006872919763241235053166898, 80980382559681987176170949269897630732, 109102235885788199934907765665022555196,
   69333798299318389360503003132762541982, 69328861281898056084527128280825410597, 102154851206097345217352768452475040803, 108326889296297282817548720904922874042,
   69188411688277220558959153070061931840, 74853380523636245530047337160022897511, 101905573577713052651906459632782750732, 340278216252834432393267339035421456853,
   69152080348227847911243163872898740532, 104305003242345634869919406248469672965, 68129179959967293173995265054750559330, 69084563930150024396484864195438772223,
   74189084389284239244310570479648977903, 68035716398098519103413616539839181816, 71104415423222695518159469823252430847, 340278212449802841682133571810516612076,
   71260392540348042448400587445102994362, 130414920132419813155503045479193326556, 69552039880323108603487750710117949104, 101064772314142904431957304974444016602,
   67755329990841987545708260921374950802, 68830256743195076649637816644767645695, 124149721819540140563243402162867745731, 68679559940873620098271206179568241178,
   87335853750380038954895861743836672937, 68544557528756687841010598268635463858, 85570382179907250999255939903384007567, 67547634788879082477359268145551130610,
   68612082981349989521235115733677047807, 84635978066075564434796461709509997465, 68378401177033454404700676845150551950, 79526504264957279466781424592142152549,
   340278204685307513415685448733748310926, 72412920656687108561426659229493777432, 340278203259190916494114912110488138636, 75466124790124360203690037101968380538,
   68170706133509949255826163064376407423, 79308357913599863388770217513568907955, 67360706397444994188941036050560333710, 68212245063510954276876680483016212479,
   79017586916598822094429208117205742399, 340278201357688419304117469338044086321, 68207078120462317785974634262004781402, 67256857608016925055465435098307048262,
   68051352473425658475644288763770109951, 106052663271990641877390244664263652141, 67890317507855195578787625698524285888, 73602330599828159392859766809006781201,
   340278198188496635927609176033747022720, 67931856437312160497602920709775707972, 103338688446805668729593652214287512323, 67703392285588711984231069427023629020,
   67719006335029776461127598657688777443, 99350973560467540363319750985638818545, 340278196603882609909336560148784624844, 67485313282192780531711543801168808800,
   67474928530018183158711223614361776733, 67563223167731783239829030882500358745, 97097461581062314248425926113699640013, 340278192008603244199871526905668449266,
   67236078913063046608981287439689075312, 67339925959434122187252305913949663773, 67334987593906727885914263333282984613, 142845278811423356846006422071066440355]

def block5Words2 : List ℕ :=
  [67132230915935945726418132954824328264, 67153001454043729440591018933109076489, 81925333050070669766551513464672563837, 340278188047117746053590801487573889682,
   67007613731383168217355996257107992486, 87180539614240558228677235909594395237, 66831073419742777557517355545569541770, 83078055278461841562151909112988774875,
   66239150627117349853071883375802464984, 66971302436988513836385931719341834239, 340278184244090990898157881955680465493, 66841458252475385160272049384125520894,
   115800372040120282565463808110097019453, 66633762811484852775549944215681128012, 72823221607144097639513685935984292379, 340278181867205011475845830192526537894,
   66742802393310437958158089247446553978, 98541067418264226185743230806667768357, 66529916240485236654977671604010891786, 67127121736669955906575809928624681483,
   340278179965704932026802928749995700772, 66426067926433389263021473851994820852, 68092859796321085299341127067801432563, 104771785197472080503863577538369106440,
   66322220246208057754335149895765347534, 68965158696433091951680689242533474669, 97855566395284850588433195819390808554, 148297190512667315887969336362933957818,
   66197603220098306868253040475856718790, 66218372646030652218017558643009859933, 68892457508287161215958441470499828169, 129601942510835507271881413374327337420,
   66083370946161950794699896440852072742, 67781278329731250266941019256908624195, 340278172993517825713757753763515937214, 66062601045992400830355852475367450670,
   67470158452301271914646253607774400939, 90243951978366239867657850658323509682, 121972245439818367452040598727915614685, 65854906081376588388004927181522623006,
   82195315057570604177017958651200614791, 118635438380964508028575095205990904224, 340278168715155945857738499473146533158, 65808417456211376207900091991892187750,
   106578789068401581468281494677130785149, 65107213749161361949112152125235022094, 96858584971201964324480740803862134783, 340278167130556427520281957175529455032,
   65719904227500576064784595440330758356, 96547149843001584029533492269618245999, 340278165862881648554295956459498650914, 72423322363832349740469783837469726536,
   340278165229049094590111159101142937958, 65600578373835594208450769251937441188, 101220186590915208185787317218345824595, 65418746806926871386140782328152082552,
   65538199822981156317852163603995504843, 111002622715808610120419334204025811271, 64795669282392941122759169012600686784, 65408361659888103487959511483865956351,
   96079876875066517005715419114227314991, 65231820950827834048863652959747590186, 65289002056331630532753494755260706985, 95706010163283563176993560764510974237,
   102999592718562855100061102576208459195, 65138358339707891422906429071538932438, 68861314184796300332210894667457179793, 95394419530293184580039061772370391300,
   100286101298012544042646086371753472856, 65086434420365254847649783595995777774, 98883614029497616946098799063690064113, 340278157147645951969885270071125493670,
   65034510580681154985886547602392376550, 97793758445775242885361775428528845031, 340278155404607033584694836420493854582, 64826815774433516597406079046170207252,
   80949355070228778577885916688283152577, 130227997444642118418964156626254377156, 64733353004851238292359049783979039442, 94677791296649653403797203906410131631,
   64639890393726421038655032613518591488, 80793539894744553738855193141980377143, 64016812869206998198831515245201732230, 66535322377428231211103856287167479807,
   124461259155683241853492230559939244186, 64572451623143092234337194657033115620, 109476271882561700573867599782971519123, 64463349289822539455878228615744210680,
   67594543013620130857183849404258267137, 122346090813275027685946067867706732680, 64380271589327503362713223252588252636, 101656641914624869159473642106493022317,
   64317963473324984624592276331032626900, 97419398830212640870208071824155029601, 63674115730497369216783155422972888770, 64344021617049450486230264754555256831,
   117140010723253426813757821545865883729, 64219403006536091514607823517618296714, 116239949707601801624066385439722123339, 64157055036927793787660765453054269262,
   115738065428555805618466323548196909119, 64099882885133668893437424085090324958, 93431687583132122319332556235658309679, 64037574767530506101316047690681302566,
   115114978396676223990720255675036413995, 64811249738877846965679752022702966388, 114336131015682149037776059788895399980, 63861033822098660398976145011039815212,
   64136451917261695523903373433125941253, 63331417957923753645829810812561862684, 63887153053063660678676862459687010303, 113245729660630830926891473124280446990,
   340278138132599219737194942844835350000, 63694877551048302354766232900533900504, 66317164624048327409956446072569933795, 111874939521528881895395845604408635370,
   63663723293415896477280860409511432628, 108385693690251648595792930746999844825, 63497567654384620287827171447373186472, 92497134522370602478745992439554191293,
   63424874230707278825081727581663147920, 92403653688687444204504762234165079985, 340278134012638053564800603081156867886, 63476797755730990491341478731113189488,
   95674879145395327556564064788168912815, 62832949695040514459815488575135892844, 63321026472623596816639154756687036415, 92092177254171017644314840796637900701]

def block5Words3 : List ℕ :=
  [63186024930651500126843099072735757404, 63471672489882631463816385681403359017, 95114080081681684333977449537389801362, 63030255391071375288616617721986958976,
   66161261186945301950672025140166864657, 100444982663687395496830170298578841476, 63071792973636264560429082697994095114, 80481998439172219883729159827029831537,
   99728445697202335544702203741928173924, 62957560858170740220279993498246072356, 63632794367866032712552608239423532889, 91687085877624132825375521916319772518,
   62781020229637035121804629861385127090, 62858905397919981327824938865728106195, 98513448232237485148270421832594829129, 340278123079013807023710321705331737724,
   62614863877918637499453061240178624878, 62755057558090973133094952524291452609, 96017432460134697961361229364896804657, 62469477981280143823252654498038433804,
   62666787401612507060028924443592961713, 64292402572735254197211687678181060377, 340278120543640069800570391561891950362, 62407168359011650044476969174816016152,
   62422769103803361940765220527710744301, 61929474037310330552260575529601150703, 62282551808284172576213768087733207039, 62329384765935968234373755424549842633,
   72475458618239550351828140340470558429, 61804856060445704330421414425563771770, 62261781750053529514328497747012943871, 77470444868161029855978405726372048587,
   340278116423669232110944586455523668372, 61950239580200636362162867793908351952, 77210813070341339623352496834541858449, 88689622575746935003064005863343141258,
   340278112620681163061355244022386406962, 340278112145304934310169377338164396518, 340278111986846191356214217502573871440, 61410236270058541020033768370832424856,
   340278111194550058771687880008834416639, 61649081450172496395886802699757567736, 61628311945824552189442030973214469669, 68082593249050530401316927997819825749,
   82355020408259490677936443826013154904, 61493310167542561477034098942632016628, 65507182632127444306135430608980880939, 340278108183795257573707694170358689722,
   61451771871896406274980853227930270560, 78772335575843862286974676713428037173, 77967529562768546116026770552486114740, 61223306610990777796905792578560866648,
   61327154054005572224846254181197753853, 62474683512379033826107685968164761099, 76851185738164214809359949169837288990, 60974073667958297706037499140691474686]

def block5 : List (List ℕ) :=
  splitTokens (unpackList16Rev block5Words3 (unpackList16Rev block5Words2 (unpackList16Rev block5Words1 (unpackList16Rev block5Words0 []))))

def block6Words0 : List ℕ :=
  [90513584264468807345623318267996733439, 134306169126478476451361242296343282705, 340278541885524530255509984690736220156, 90373306602315941437299798506302502306,
   91053529420853098920431542877292544855, 166519562502208811994066254555491943430, 90248689893112778065085700954304571342, 95098955852804891626596476267656069945,
   340278537924072882511798881458643551586, 90186380587777486524980735349118893352, 90233163947100534252441065130579674067, 133434027257302653203276006199473292247,
   158359861830006091242197087311881193096, 340278536022558295989818317496001522964, 90009840593072725347388477551638901968, 90077378887929216919278429655578395569,
   149044881265758342001036841074464211903, 89854068359706039698975160937409703512, 89963112783574693471894005216778339223, 340278531268776665554165631239323730855,
   89687912800245088462974680609616194680, 132997582915920248799566728488872133491, 340278530001101886293028910594230469536, 89500989162582959203652496369079577322,
   89734676830487209762678107723782636369, 141412204883632354770350854260271039345, 340278527624235249794511157245638239186, 94106692514317203527147781690374252692,
   138296826768463101012867263203552871270, 89386754511787220353121250937028895668, 111740249696373388685030749459140657981, 133756165997271220553998411014511021662,
   89334831623599097550293299697479213944, 167456765925970513388378696641847968559, 89168675508382853112265919889335018624, 91292412632494288531556677857683915397,
   340278523662754587462185977052419146538, 89179060340214778606674259579396193186, 131689398875667939281052853996366807825, 89044058006883548081376834226663611110,
   91988425074571632096797620684941771515, 129394370429475916532396186611709068036, 88202902588184229985421427727165444986, 88992134168840011210898319796900003839,
   142156910134976124941660814366921278189, 88161363579466472586308585743097027952, 88898671397192827968576746371983015935, 118282657674557425930720675077701845711,
   163404106426575996068090212925301609278, 88701361660456830276630475605242963756, 111116887583094943950470211729155375657, 340278516056737345405532367235783611148,
   88680591764954841185681830619376155284, 109985233867654499129620676588893717171, 131035129581607269536622751653533795004, 88566359089878684049693549454307775114,
   88654670686285256523888818528041517575, 97440253744737508878665487484618228383, 103515599024499390644849384400545727134, 87662894682741008121499716007210012044,
   88462511885036885246024513622543761407, 122799909032368920926884268646082232953, 340278511302950879045233822230954265870, 88275588645694041558312645224598496852,
   114284449010463426121342549975085171289, 88099045558884603945005249528491821136, 88405500652002341285276978888855994815, 340278507975326949193491924690927305345,
   88057510274736755941862135081040902864, 109559454598144751429530028005423268411, 87984813443443259079800509778820351416, 88125007281806011826920946923772789163,
   130162614980922052450823264718560248371, 87039813830568641265764228441602150940, 87901735188821395661737069367735287807, 130037875309536331272239034921725149725,
   86956735179329586483053271303847038292, 89059842722406341716091630054779322367, 167145228114105412521322960306157470234, 87834247295860957016956173737822157820,
   140536918702228574292436374639043625487, 87579807950113318437307154252224291194, 129508247715260550191127556352181748031, 340278497675547346206829609860120469358,
   108987978048289908915585927121356617968, 340278497200171117418750255049804892103, 91479330091520244536219217938849888238, 340278497041707538540151483235673260524,
   87559038367405241207864085743080863600, 90949929257329640668624369080296882633, 340278494664826394562866850657004831614, 87533104929657211755324759318688331536,
   157453613007606431505507311965806084563, 87434421419631400038853431557605192072, 128916484649948028798892745046345859513, 87257881900318564700714450089662498969,
   129352782096520885664614796457577103777, 87205957030228301604158185804820406494, 151786414006428826046389849589086634393, 87185187367433669297993376387693047822,
   115634413872110200522690202650331791733, 340278491337166196899632892741812372854, 87122879409904383469198947402288623462, 134960432755036750864333373236500578693,
   86967108047102098256508106296106442932, 108364896089822278225682821123816505705, 86852875297791931080672054023883342682, 108157194708065105709570053374455267517,
   86800951378449289672521844646132466508, 87310120444144867917605723096764858551, 140944898165721062229079000830134927714, 86780182507931427215839045152907094386,
   96869439712560536209416482739409469765, 128106457385140980827715776082778210632, 85824796241411140672481403300174389266, 86717873441488391248085758257990270975,
   127514445175903110819575139467161452843, 86520563069704767997764313032559320802, 107897624708075259042557188132432724077, 136645676366764763408970836347960968218,
   86416715389492735116130318763483357112, 100898269101146269033427533985990394109, 340278480086597867750553179278585381498, 86240175870173864650174030906740073780,
   86323252778365587765696247698156372037, 126984803324097844621922311567261384943, 340278477709733649066780604155488388926, 86307675493259554055410914554591339400]

def block6Words1 : List ℕ :=
  [90960592100621747763114264884315111651, 86084403953694450749226440100313056132, 86115557576392973327372172596762066987, 89174435326070081248733662488586961095,
   88343667353299265967993192713730474186, 126299366896256454782809368902897975494, 126738773960552164349049246301315554972, 85897478097617174373141720519270358776,
   85887093662352878675406613283610771441, 85913083274628277887568674424837849241, 94319993480540720125663405671618134177, 107119003810722144751868132853625995418,
   125741852963662701748278452236680709704, 85679398301922692630770087071216065994, 85700167647817992581805663084445908941, 85648244203855258206791427569894768755,
   85695190304393338619971263038501372009, 99735409679678041816347392876546310257, 340278463448497562042827287743221350512, 85539240755851696871571762634192093086,
   159665654114537832703875026492721414233, 85409395220729072437899155687123211418, 106963025858332072295831890386480611385, 84277472762523447879494214689804800000,
   85378240093833077465227050011423604735, 158328708047694296186288143455317344309, 85232854750664946077668224891784033644, 105872609439037449084366318054863224851,
   85139390871875042515620022612170525378, 90742095083772868087217164695323492185, 340278457585531327629561383777458143272, 85160161565071038545366300632240518298,
   85404335001840385874305447057587781635, 154372177841439982095511072394911105036, 85025158597931432463443530216746405792, 93037180298365471422791909098441359349,
   340278453465618519375406327573180465926, 84973235233943936563263463624887791258, 88208337094001875255824322002932940773, 138449603047447615977362352707566256108,
   84796695000811177689580122740464049726, 98717858411563805051928401650281037767, 83612848464819953888932036646366757194, 84812271181487455948846295185704681471,
   129009821917979139164851027055742631875, 83550539951757824936993737724492144106, 84692846768629049834122768304614735871, 125115497544399248191189780098592227239,
   84547459997853725782752242106080452050, 97274391328177031022212068861784571797, 84453998971305495184661916317329278530, 92881706762128806387233673617283956613,
   84412459962604662857846844546284144006, 124430107227994008041601158372815748991, 84360534617145424509541992380804646112, 90991706424762600496572489991351910253,
   164029849998162434174934109711987261804, 83373996787881830035513566605864362662, 83249381585303830842405959669554282495, 84256686858830879913480257951760187391,
   127327844793426055343729666357074411361, 84215147928212017781703547923243359524, 123588938028066774259423869001393979219, 340278441581217636151462761917835531980,
   84132069831588238324662972051535196972, 87938423223352903433805309407239028553, 340278439996613281871794365318774275920, 83997069083277246084224578170197537436,
   104470613230868638272616514616533925673, 82750915143431457287863715658795339406, 83934760094846139906763096816339189759, 119373180923595644286302152398957264671,
   82657452849237462220163527719681674834, 84407562322215918192529349316587487231, 82626297325032827427323170484666449698, 83789373009780435827910916484908253183,
   142624520137650344220027689728447430403, 83695910636351024469618490160682658594, 107845886819908591457302701588609187571, 340278433499795150976377735133172747768,
   83602447866756621838893036638796020408, 135022601037522582651597834744591892189, 83540139353713775711061484378544825640, 123090601596655758101241936872355741387,
   340278432549025768328060313270990167164, 83342828745480088808165182189510752136, 122467382886953595705483748274216844977, 82158983952492654647092924450186612076,
   83576728745685489718491319080564359167, 340278427795307002403965833475244113612, 83348157555646934848203727320571736912, 99496656355178259752319437065797975715,
   152004490473483866651921539756177770768, 83197442453926610318810859642921312532, 122031223294894876978606409136341335699, 340278425735353016073186739363761440874,
   85165365431381210908176825348261048748, 340278425418421022870970502382623997586, 83135133622759800567892928449546187030, 121750876348312423850608940506211368575,
   82958592914942312849065532430959401874, 95498579215876332074041845177545866829, 82782052286424331405584474567437993087, 90181230685270997304684374443230707089,
   82719744248743266760532607555467034226, 91043132790543434691167126580560346501, 82709359179662057870544746887781171782, 82823591374354563638030770562660253051,
   90700893594961212285793853831638367805, 133309103818545031790798013126603783760, 81681282024769257358052105472945445682, 82574357876739431103786453331364872191,
   82532818472782850068058745478356876827, 121003232182679426536752937846110633493, 81411278468205384290929494858304995560, 82480895028461012481615999844944510975,
   120847438557519070609889682793584344583, 81348970430541244644246567186116139742, 82377046793093190085036670950163415039, 82356277526516849091982129205074542053,
   120473623972876664376442274533928418787, 82148582720607578700325463950760103246, 82200506402762649428523457839582100767, 95810098013425590607069148190471568851,
   123903779874897529042468318392685247960, 82003196031682624067517129373120354948, 82049975433479388753806252987623751075, 83940380786769467416035753567666650541]

def block6Words2 : List ℕ :=
  [119975082344818905542638696512625393068, 81006271707229678939016633533113980070, 81805886532634742744989576159935135743, 85746958140609634738055797761483160799,
   119822634544016618423849511359658409366, 81743576910369824017771450042337745398, 83607735793491876606757854275501505745, 102549503798969947742443987554904391050,
   80746652902827111039230321678626475092, 81670883883516351479140061049964789759, 114754952810038268740163061140745829739, 81525497748517567370479305216294538468,
   81603417302591890431984764394540580177, 83317044023248569804855954477337754963, 110237654543059775709019001983222758746, 80445497308146111429990149322384230246,
   81380111059591418090341157533302456319, 81338571733977924195545633472003390577, 81328187063787919341201396304836246827, 88867761960062318555094441613062389031,
   103020361909640753721523900009564226130, 86027536176971743794029162942929584696, 80165108999391918311777142958848753286, 81089337681765679482357954669664534527,
   82859976912162488517307370835311017213, 340278395786607082717984886940555296016, 80964720497183881001491284631640362044, 80959553478622179250592018620599712985,
   340278394043531895931012775233116781799, 80725873257106267648491479380807011272, 80860873213118752028417660346217479191, 100112675668771787783508942014626217167,
   80601254804865412564787393739072620536, 80642793972040732898782668321126824973, 93483562868092758719105628664489655457, 94097075971317268799454673551518678192,
   79697792774604044615452677035601053226, 80575360111904883255157359968366428159, 148138535425419630342031235322871889043, 80383174692258280748073904536389567152,
   80523420663648944613091282807708138465, 140007258784553223060270324886380821633, 340278387863640922239384047960467456600, 80388412863948187219814705514350538520,
   131252986384297007807853174161585159285, 80258557666146111936718410444357131430, 119351957234463649390120626085401934787, 132623878297261829739381075445700641050,
   80154710619766632742534865649255867004, 86064137794523793759199718175567461303, 138701825921281732328975371815347502172, 80201441213395767154173920195131105718,
   126081455430515698401568196379275246673, 80040477553541397842165373141178931616, 80024941632931260770499437906081692721, 118479721240207013510679700051673955379,
   122654401646879937125423534624203488804, 340278382159109251968524382593970362652, 79926245517767062667818020047368773704, 118168097387513202311484259678403902489,
   79064319881185123424190114161225383168, 79780859382982267229375330268175335423, 79827593945755467830947115471848946681, 125523776494226041859819132701315906569,
   340278378356092168477909845057281087634, 79573164656383545131994000582303833704, 99330156146626440153731103026826918739, 340278376771499903345752055004801941174,
   82101888260061969859037808670174239724, 120539171509986667343613687169948793828, 79490086005149348686874954349754865762, 101552731275727155382133210006176480199,
   117171173588077677665632648150643132994, 78597005874814814826561079285022214662, 79261621615747428612140165409830666239, 96900428536354985676043296475461270425,
   340278372651555662466883570236333244794, 79334314643767508995977440755826710488, 82517313364235361354064004873563093899, 340278371066973068888854127501659487494,
   79085081621036584433086223266378700748, 114855826518757923290299414346105961335, 78970848079430284967884401832688763172, 78996910422913608740979243778633054955,
   135645778387657773778192583283645430637, 78908539724836570358132758856114526132, 106651554908665054442081764944524688215, 78815076796793096383094368545622474404,
   83067982216722283966363587514118126293, 340278367263941477845675308664430542380, 81769886610477436794139363282369669544, 135864097297375236547941084350614944590,
   78809927049936983432160238766889788814, 134555415064590672071639156299513674569, 78711230067325066493111988171166210176, 143621134480355226125841543304285993777,
   78742383452811838247379237454670224844, 123246547346213971070956470219238357803, 77724690019670488400685149140039128856, 78674908316674784944297431502493515775,
   134773610415783889077616735467041930026, 151879875347849009277519726782231239090, 78472379974988863553430242058757235900, 91884646005317204802606751992816810757,
   125146996966265301205069060116310672602, 340278357439569535718406561916344227524, 78347763265797816779542619765407903254, 90794258909289595931104246345764911691,
   77350838624447928645398136868491641054, 78311530248306756276740410085697060863, 115520385847550582583878863795360578281, 78098530164336808006643869144018409090,
   114865744292118974023714730769519688231, 77257376330205576102185030621247717424, 77205453203188081553926549124059824127, 78150452974454966620541255539928006655,
   114554201732727937967194435618717645497, 77984296939643158690740161658305527536, 78114146907429028951912047036499704323, 80357732243701270608992257557548710573,
   114367449701309772960329306254941960890, 131069149538691511127093920151908138029, 77849294844440109508702757140207392566, 78431384877216670069776625168384604813,
   113993427013641707666393275557833816726, 113900122066341516614593936077676427920, 113744260938685148765666859533664991880, 117233569727465779903790444440546858250]

def block6Words3 : List ℕ :=
  [77735062570505030135536197213242545524, 98032131848617181666655024152606620275, 76675832426782472780503076708800678106, 79931692298924262676926006976338788351,
   113370424595836655894393354318144158322, 76603138686177973837832087191365634292, 77548137031353634133756577523162873855, 77553525738554286153896242641079319113,
   90576151066357297268404036720221174355, 340278342227542305160017300967077069748, 77459868541124381745789537088961271702, 112840721896171519463901677283801250369,
   77381980996528543569991040030987666300, 77408033040046003189417411805657905539, 112560330629671777940773576370937870901, 77267748881055766061517193606194282154,
   77304112311163570582229518137259801103, 78119353472548309165136166715364555299, 76893899704241100016908902621943380508, 77189866568130084660379001080908560851,
   76166975291781598455822256486642039313, 77091209124442902695981690864641310719, 110860730165068440733643375464481372665, 76925052534630179944753439265849887858,
   78623124472380068705111692773632588217, 108524196578706007340901994727614134770, 76821204537512750653087116232189691852, 76867936558989627653694383813823117741,
   89122179806593667292513575095817681353, 75948893594603962171708552020779745440, 76478507715747204094886705860020076543, 76717356779130386287762601731239655709,
   340278330818440278549346192527312763295, 76561586842308096647301941963353914544, 99154444416948353728280313716446280065, 76353890689586677899578424206340016786,
   95124383817102868046944628389760416109, 157020249237326999627897305784856102790, 75585428536101122424202975462945614320, 76348977359826210796496467245314670591,
   150945261912829161822956735097769376106, 76281197189598376250712701415675031920, 94189721418329033262141694747400419667, 76135810735431034873148870894487486228,
   94293556897309731857566091532670286147, 340278326381585805243691339349009254078, 76042348124312300434914077145534983600, 138013370203482491302274336862032705841,
   75388115709428050487316797633392952922, 76000809195955526969091359348098400255, 137234565605406727375486561885311416615, 75876192247971346909178472368789807686,
   122872579321182732422743284002004089105, 75741190786592382385087210845091677222, 14479]

def block6 : List (List ℕ) :=
  splitTokens (unpackList16Rev block6Words3 (unpackList16Rev block6Words2 (unpackList16Rev block6Words1 (unpackList16Rev block6Words0 []))))

def block7Words0 : List ℕ :=
  [111677628701732239413969970328769069055, 104590043898490359121369798313131724646, 105503890127608257242247343764088487935, 158512985603547051322371627764818202459,
   105306579755749711654907760203092751700, 105316966489883422150352633775637089947, 155802447828580649255189284230798855991, 105233886648975348271375791722203599653,
   155740132660273079752258873373092826919, 340278767689230769143378884239113736733, 104371963627412395092505282156479150218, 105109269305948112104581119353902268415,
   105228750695017559475797548031679221519, 154109741462690433553426673103367130897, 340278764203150514410671567794880606866, 104963883250876263617589797682551616732,
   142790347173939132058470716946011344629, 104839266066304142077378403107042382172, 104911958935612843620649238095969865295, 139467455767033424142116031501327093469,
   155026407250252879698086619683689877756, 104704265397220107576320704328973317226, 105068121928110189526675123175857409727, 103904647877998332111254661645483724506,
   104725033792366577098040516580081598463, 130328641396601851771502657267038637751, 340278758657024394173236298820855816646, 104465415146459081686468257360875516944,
   104569263385243227362425531846509416055, 166239180373323882336877352045333401245, 104340798595702528440460147202289857516, 153995611237535470558426801434578996851,
   104382337445955498292973016651326446466, 119342097929013101277498569033682472555, 340278756121694178427185455176953386568, 104195412857521586316435423457747696954,
   153684009250603046881627047973195828833, 340278754220198935050361523267748910208, 104252586040050661427600420915586956062, 153466006980763658244669196651352378961,
   103426948327156078209205757457953018728, 103987716229432404950759778828832538623, 106776430220722012545347983690173074993, 340278750575643012143972556021118029898,
   103873484747782507769101339465370203854, 129549787677078479195348925066895379999, 152998563832599673088092271604384550656, 103686559050155504263536746454806847258,
   103909836930222240176788891604639632895, 103084249286943952000268715444584664615, 103821559956959120703928652241935990783, 152749320232689881496991168514822983159,
   103021939347772479903036807795010591390, 103572327726972822126627823296747208703, 159914878659319869185072653942905982439, 103406169949141446575427424904641280054,
   108437595540381782081014186253574557119, 102814246522656868224937354978063438052, 103504859797486881880373959157043101695, 152063993181271160452614688189892873689,
   153936024909663164831719901942211301394, 102616937657449951233922027670154801742, 103177705401254226765346983953807638527, 103146551303183114079434432981782973743,
   103115397046654639692352395958714715527, 103105012379768543519601845899955621257, 151503431430684585216925730553942723983, 102938856101215373581879413247002828994,
   111646494414548540980287155610326093167, 167238689461156856523122571510941109696, 102845393490082131812577512833311734984, 102881739964739318524081549049539284221,
   138532787664881263601913290642119544161, 163624850847592437571437928332406837814, 102720776463969962853106484424342925752, 128096008414048522184540554308883008837,
   150755595695518167864753186749867969872, 102648083040280532096749176195828052136, 117752933581211416866904628197549100237, 159927935484209254126812845423789495190,
   102533851717109960597822883281812222332, 108925951750328713099017928200675085459, 155836405559669302624330006230585462550, 101682313447711910290607268466388267268,
   107243580063979675378225829090508079103, 151038723262358943084023126174010527006, 102409234215616715138062330080115716422, 102456023757799774767125521072541092979,
   104439674791490893953341539072472599821, 118926652901141217784653220630084668684, 101474617770370358822054891480603055226, 102315770970660590349238278658887057407,
   102295001387736056055650908735268015339, 102201539570284512136393794982324292841, 102170384362883722711795137161650064607, 102159999610236427262046058948693544149,
   107928733809057680475519355181142199503, 101163075522003795932475466189081365720, 101993843653211593742339991631231909887, 102102931890096911798288466567536528561,
   141651050541999826565589153258946907338, 340278717140886942897325908626379132533, 101059226732580562612962728948592175320, 101827687935312457988828277608239792127,
   102020186629397224541898162695725075595, 131730659042338140128903777695111793820, 101630377643968385861142239836821806938, 101578454358471684575589052472607460463,
   101635569708429183956369956127893179497, 133291452599707977871045399877371382897, 340278713813212237644643199535118834684, 101433067194174039828750547450837492556,
   118562834910697660880873472074855697481, 129864536673065319676247025718706460922, 101360374087402094555545412552002658008, 105384655074071958145082779154903419961,
   126697235589337313936725490055598591636, 100685372801993937428573989892915486374, 101235756665791081947800317835240996863, 125188191449820826208175021818348784679,
   125136847204822005770978118066032365684, 162814852537276560147703793686234681422, 100591908764741681014995577145279143400, 101007292671883210197841509337201442815,
   103255811143394059887842032040091667451, 340278705256452209418385826802270096400, 100913829902294887504315851589756942252, 100950302036104834399700778204035763053]

def block7Words1 : List ℕ :=
  [149260186153490600448295126260816235483, 100768443213395285356244865154465814814, 117472800705651397239713518151421873101, 340278701611869690143968715435052914658,
   100654211256372840747603003657952458254, 111833465593873780990501601842995219363, 99999978841480075523888031542257274526, 100581518149586370913334618847485951999,
   148979709382916602627251228319300406171, 100436131143752357822304775492484289557, 100514168113405105730896181878252194697, 148668136912732305870290943959391882131,
   100228435941794288604809601232343290584, 100394591739383433377671088719894891283, 148795651019031840581046565603535833985, 100166127428736995466828822657558146972,
   100207667943484995214163496421516331787, 148110267833697989410218400552190430045, 340278694481219004915428465720133046226, 100031125650439342565568460229209779412,
   99501510895491371195870712966707890925, 100010355908929126003330617618767740927, 99994818637577649672596998473493990197, 124357496091170660993237837746760272697,
   128722231363846735314780599946736262522, 99283431733633051065053672171847179602, 99813045696283699852765382814859853823, 99802661181800922049606424899834825359,
   99719583085166258882987392850985569041, 99034199107539817620632104713989343879, 99636505067753628874356895853196279807, 99574197030077400136391641344660949629,
   99563811802527776738303390226078190187, 99558758871759256196446517235420318435, 115437402316174224110518109379298806501, 99314577908781525268476876464648507278,
   99465217506395471046727529750543157829, 340278680695322878536026680117508786899, 99366501669644872076494060829245206464, 147733485409259440008046712277475084991,
   99138038072528243747907078563339588209, 99304193237735547587724564905060157987, 163219851691751445736306694714495683241, 340278676733885738197304487127388024558,
   99003036135802099928395275026576472628, 105758947616573015761607710676640287235, 159169860142028997675278690977244596886, 98971881403883897866306195164916117986,
   101760211934300293127870977747620022897, 153562179534804129912607556115602426490, 98857649129946332756281389271873908432, 98904422506392772859110770781603187167,
   146643161578769645650961362130691246695, 97974956445573011091328247520973057588, 98836878912968164514210653710523367423, 150132643628602713382876365699926411855,
   97819186113697951526151832974497312260, 115509716820365174809266310703565307903, 123163510528718932465043677765230086728, 98566875752103676879453903098972626078,
   98624033247697310689764401841403939355, 167487919709249465111998086801663937073, 98494182962248008791007382601983618492, 160039441927219934833571110538636773909,
   98359181025504911340985867437352185258, 132976913239703136188594448607219763541, 97393412542149907954115986213953227296, 129497945677941592527784462219466309631,
   98255333186829299709883406781310457434, 98307256558759617440266990988528929085, 122643992130138247127992764101922867693, 145428235894587730810287740954835439970,
   97196102409265794385541514799560289610, 98120332834671298140379204784094248959, 150880097639087472238025053086021405135, 98089178102774882017224581698971397414,
   144898447586280711044419490290335828423, 98016483886785610601887116387591150460, 106246533092984476860086442604565055747, 144773942315600705015739185441307314628,
   96946868673980703371754634623734274522, 101054220704743312303139490696806858751, 340278653123598326361001424296785168826, 97954174980542175859214079131947790784,
   144493488406000485967860819409949116845, 97767250626862241451267928151274843310, 97907572816052446907894570864462088587, 340278647736054260691731926549593278887,
   97694557361640036290776880146657078560, 101490209001496191699118133165824887163, 143870360492389046241861427044287859094, 97611478551928920373681148410651757910,
   96271864853225405961990587163600701561, 97538785128257623430033646548743946239, 97528400931406885362839089296166308189, 97523253794579214837005002618751895895,
   141027974917827151893981982606937508185, 140301053357627440138239562058649062220, 97299935986654543204110370691221710184, 97372628856219652977442438243336800561,
   97315543070986305316898591842782497077, 97279166093920645411226961410364098857, 97243188743694015942178644141674940707, 167049160143865259032740753875106744605,
   97081856824801134835796834241625088244, 97159837388058000967044161954780235795, 126279070234382112660531892274078632209, 97040317023804113587935200019718626468,
   122955846225269726955032146872032643317, 95711086968068837219625634828287499012, 96998778099720920119784596691048267775, 120961932922524983864084253670716950761,
   340278633474793994930024825702341696070, 98894217447832438985182325037809695752, 154712068857444672635222123509967571186, 96822237069654514765180466687749548966,
   118708119399115637787270305862991562963, 95430700085443330502545878074639930930, 109777258351379843431655439426676785151, 340278630147162811670937503916562468612,
   96775519790041681456057582362729280378, 142717801791631434145518258985273215177, 96614542343058166985971848612958852208, 106121812117284150949837505985520945309,
   96479541515517807345703311085841566636, 105779109439789003107015189650600839077, 95171080330293140951241928585901787312, 96448387100535284260789563777891368959]

def block7Words2 : List ℕ :=
  [96505627953255445961254428408660576387, 146365656088147076326329355395954198675, 96354923697114341911230791416213957356, 99205614079928385741845164563183782001,
   144683351905969702547548254215240763526, 96116074397089996206433868448836250270, 96349798508067922720360913984884262769, 141692588915436716539994749527537961083,
   96053765725557034415156368741771668108, 96308225430468846699963081945457182785, 96131691615911483169245744193385220165, 95996691114675416384751254929812310079,
   98365026569457209784364276789336295477, 141035673020617954103213571371521230900, 94651842246123865437314159577011546626, 95908379274576622275941383110082887679,
   140723781966875758989297704225515587607, 94589532148500903977941361786235608012, 95783762248225035036030397999400812543, 159014091235417021486249473644681578509,
   95648760073794947721694404170299633078, 105322691999263265793158907492733241321, 140381285793942836632676976742477416434, 95492988949606830592071693309240043706,
   119269177434266624808128871718526600965, 340278614142795926497533603669661993802, 95472220000893284018175527857667080244, 148169981086348772538501271363024537553,
   95477440821053338215535995591358050060, 144338061251024652376480492012817696717, 95378756754899857784418186623883700654, 139913791266257098059911276968130725821,
   340278611132077393221716093017920792868, 95342654229658465976279315579217805244, 169294839015214428909236132181395326901, 95202215888686496253196880290134255878,
   125292252411963463809783388512323848091, 95108752960645440203270555431707759504, 110639264722582538794933128664774035143, 163341846401171107983033654066763876252,
   95067214824887006332906571496366565608, 162905688711364431458797817528724047743, 94994520686724810477799877160392489446, 115655343737739680130764127851536795493,
   162254084474961412397141444171452534359, 94911442986228560773128922315004606908, 138979204925416127162932694758708954977, 94745287426783296868880347847990072058,
   104377233021117895425284353064035108481, 159637166858242933683685222681862228950, 94843982188662536599890347345164793670, 157892555113770395306919640395768088399,
   94682978121444378459135179337551475452, 102331900487341318841211607893434648365, 340278601782970457231358130057663498514, 96713254058896270110072649028928435798,
   156272558493842246686720995683128657732, 94527206838806000873381157520256299742, 152160259381880244910556437041811506953, 94298743241708696005542656788946906820,
   117711478552268976342015647195485521645, 94246818688509321913794490721356761452, 97346857528523542232907766426182305337, 150104109825881110024499192495149434656,
   94381820546021845307002654971902978496, 138574298984778250185006480282581944029, 93997585270132045364409552534463997866, 94168972988318006650312863312391390757,
   340278595919970372304834821011165365974, 94070277664320925943919017599190593442, 117867108332871156266927349328438314675, 148047960269843288626754801248639076018,
   93052583755776691190987462984336041832, 93909355763848451679024397513292185599, 123474913805362969221950617664330352293, 92990275718114969488469946742173228170,
   93821044007756143858846865859936321535, 116880402381365661757675370538299508367, 340278592116941199371551900392884553408, 93795241854867095357154199470326836786,
   143652299190814814428310438460933752458, 93732810060990047371230892285515818790, 144434121656230512125768857411051275901, 93608239149210614864414656452265405536,
   136362266864048419699757540259264022123, 93467963226073418419232791073033704636, 93577045593087117124476258644748354991, 142593033122847635861200646387646809695,
   93488731779676220383992643795350873744, 93504383384515168667286643451906704969, 135926021705779714588401529641214101075, 340278584194042739550520293870580681584,
   93353731110597014391766192043570522644, 340278584035559817711227542855945635381, 93260267390267085861447160909575907788, 93197959908006581665838311227990165017,
   93172043117460885320116567677291546135, 94377256379627491853274453700506895894, 135489901774957952538114326360296080914, 137954135176626720526026744625030252217,
   93021417931765856065777815873246488460, 93011033737788653126435125748142392641, 135337217559896152628164730868384613873, 92782568631722166994665410968636646834,
   92948724429366946741503949501712254251, 134846010695252724401191502978010007009, 340278575478809461444939824135257215342, 92595644043309998379762012223154316656,
   92730645029295802330666985338720699653, 134485680875031157648427676000914195893, 92554105509982976639584608149152359514, 92694531808191968210404465419830773141,
   131577994634212968255071646975165810097, 92574873746670730230419966942235878100, 125655540991384209620001592266896655775, 340278569774306805725805535143940215038,
   92315254942271762045900117318356721138, 92356793555650332109221453969559078257, 94948207049903972283903590041184454005, 122179937320209318737377898045356590458,
   92117944334018673040994194785625593700, 92258487889978322439387521449231074475, 120047739957359573177040858644208895331, 92066020573162659664051845116818643416,
   101324120312042936179987269005837681979, 340278565178971828543177340698321372496, 91993327466359229893078303620911749384, 95467114380002393385279634719077778725]

def block7Words3 : List ℕ :=
  [340278562643656120718624241471717000878, 91868710281794335510159748126143567914, 93234374759229904788624657970104321125, 116748794806080338051582557586104337698,
   91661016505945609640535144301913855352, 91822015028551247147732921280259638355, 113816885880337073356797188606297589007, 90778324138504281270140610689559057724,
   91619477814161054978472621330981519359, 91707784815961558891664981404577907945, 93639525240555022908300861821843883261, 90695245011869655052421544975277311224,
   91401396909254163006294010041205850111, 91422168235888617055369750828129273017, 98525461214056711060775679813832099013, 112020324625849579648842809149255927012,
   91214471370094372850557089826351109134, 91453320116528667741003919214577140747, 105696071716393677977135799396579624099, 340278553294558856024149486605438700172,
   91121008283613916513064998034921116046, 100181728802027390718124603571873596551, 105263434154870732471022111241180890270, 90279854132550691166168196471864053538,
   90934083061342597030579019399215120383, 90954852407265714117517107942446285799, 90923698547684256916192630869386544235, 90897771289887669029096881384138294371,
   90835455806052522745147815527016252513, 90887484204090569935202194796460196949, 98928831987390541627021883044470408276, 340278547431558771318984291646419125328,
   90560231824557019361664094345534786109, 340278546639250549586946500559923790761, 90529077409570838819880783471689877896, 94823194468922784751442891515738669971,
   4867621630384882718]

def block7 : List (List ℕ) :=
  splitTokens (unpackList16Rev block7Words3 (unpackList16Rev block7Words2 (unpackList16Rev block7Words1 (unpackList16Rev block7Words0 []))))

def block8Words0 : List ℕ :=
  [120374855479771239776348472602809401343, 120385240231949470034471236651435645427, 120432020739683554401149014427701041803, 340278998246658191622497991662395808403,
   340278997771277127647649012425126207270, 120063313389887598430907697742075158224, 120208699761872116362753090238505769545, 120146391724193467219790389198331533933,
   120115236992297053218210638003502799455, 120110108049978251435998121134396889687, 119222156545030579474345976379507825233, 119782924447312941049433809176091230207,
   119762155101415223137173794143160195487, 119772540170494014249285194827568208281, 119710233955628456687382369393149958677, 119705047369537229884841320314339809797,
   119616768023268921702594579531473050121, 119554459985573350169067139996962216439, 119460998004137457084927880532949293541, 122509322795833889987237669338388847069,
   155099099409700932929918438885086026206, 126933153423854429040181777277172084674, 119466272226712055968459807073937873362, 139280414912584319685860443675339086278,
   118422532845915412318438308335625329594, 119190993414820791976355439451255930879, 119242916938729911002644143983451920805, 119237878505477544333814988604639893923,
   340278979231654981309611566572876159401, 118920990016698736550154223877643067911, 118993683281947573441299111909294823665, 119081956529040071019953741999484524931,
   124440549706283830479413250110899837311, 118796372832127824802944376105526647582, 118765218892529962344446585764174584019, 118640602658709090469213076640526981319,
   118609448719094302698824903347111155905, 118578294779485567232590652104792561853, 118536755136950964580001109286854809781, 118547138779913158991928789963210971307,
   118557523690547714315926491886990743847, 118495215177506152757138495218225731881, 118500407871059312623207735037384546589, 118380982903555381328052899800773384473,
   118287520767813976992205435958961330437, 118277135857177003613889640975069829235, 125098008160820730895350596228747581687, 118240842676018725543520860327776704770,
   118220467411008606860141407562413988079, 147726037870291330630685128977136834798, 117415207606477952078928699681191254734, 117830592622850024421018186098523963391,
   117892899709776213601259843818371373101, 117996747152819992789596350269948123295, 161638679542340000147137868447891019963, 166729844372444174168955833520627543722,
   117726743199560387342855184978350601780, 117716360269901911302480379004749568015, 117742321128278201348125818158890571915, 146944257549942138756798201593587914889,
   146632741649292161264468846578585786504, 148369882680606994571037576319725628958, 340278955938219772575291923079642246676, 117508663562325924554821805537233239196,
   117498278893783621398572278527248390243, 117394432080690535479273390063453821025, 117425585386465515545830453210911168585, 117410189695001410387711778361413294159,
   129934071836074250681165036702795520083, 147466423027139726574907170116105691398, 116355969539805018258240021241003139508, 117238659847303270606805861597680697343,
   117212747882324015441568181653568575537, 122768597113579344945715950477463869481, 124700420614631811322258122566294263844, 136009127816316044906959389619788864512,
   116137888317998775464759523404157050168, 116979041359836292765501251897372114943, 117067314923443727149209657579234220003, 116013270816512795771958481930699888657,
   116927117282034908477340486614730211327, 120120430636969616896943676193353848821, 340278941676940163779105272419463288826, 116636345013415542425634591571680976154,
   116646728973315784980866795335463425977, 116786957038261168388884800658016262067, 340278939775420741332482785040082622427, 116418265376167714509315921828122680026,
   116594806876255939920134743498363852689, 169377915769963267752596412619787950001, 115639418312040349620608966447961107788, 115577110432820446131648659398451593215,
   116283263439415013796235386464714817535, 116278219859257720339483622460223608697, 144815371514061104467437427595521644405, 116085952514240743612148498843393091014,
   115213646166647588910707396613316236977, 116065183168351507365710825356118654975, 116070476644063689352200612698667046735, 120079118072452989893919995353683810123,
   158785630178411982519556295875325417290, 340278929792556205811787873723313709024, 158214477523961062111539932310369892182, 114922874690295340780586072246554620442,
   115867872560093597083790893368359583743, 115883483124342920799589983188941887273, 118864214884717099252782797238632273703, 144351044911629550349765858779883198248,
   115618639775547631758356312281855847536, 115748451242041835183620076680739903221, 133516911366003813044950132829448656655, 115462867383699242791031705827521943300,
   115592776299169814738160029006769641167, 115540897225973287493403624354772899563, 114611327529729508495782968914283026149, 115327866397707393954980205441839333375,
   115379790080718401679204432605340980927, 115410943386157279578884047216656996029, 127029542591484827765743257424130954939, 114434786901192184017826305847992016718,
   115099402642130814300209918692384374783, 115089017652767408209301571491067156115, 115005939872542480457866037120656168593, 114974785536835234003632854646760625793,
   114969670251028674471932930933181339261, 114912475676831471415059014222410372727, 114938500398177645345309664774818715247, 170852528077446235630452693374502917741]

def block8Words1 : List ℕ :=
  [114684012079717246768515801553970036830, 114756705266436762396632191003384174133, 117628215614948240755376138330372396627, 340278913154315663159437664648823920226,
   113905163589499882248622232020507328552, 114507471768122795770154258364043689983, 117783907513285308431923559018701346337, 340278910618985447893001041017059104324,
   114569779251654033300534663423869091850, 116589697781274484842374648534906000939, 169606376831264894015728240034447185446, 340278907449839604232640424133436014482,
   114268620725019636261150794191961751436, 113500160156126345733887619601230943591, 114175158272352391000362260494470283263, 114154388926468072473638771010794640731,
   166104158272951401759479059145681491423, 169045608770492356788178929193383581160, 114019386989715202415579838129681757258, 118656539490086774751067593960316556737,
   340278903171426948605835997155050281186, 113977847981008325368324692665729187586, 113952058980818779756560779042857113007, 133319987826933444987469375310968739251,
   113126308285496124897256963906629952434, 113858458511449626014353024862592237567, 168515994490842014011577078389497746849, 113624766248587671340635038832484712122,
   113759768108385097001643811110805525877, 123391643902828812994065597672572016017, 112939380686401691113176294967064418242, 113468997184371696639468555050898489343,
   113583227239873552251138936833902073067, 141856111026944788232138482138184373609, 340278896040776263635556919927283013540, 113417072314281420188485703592369225288,
   115758906037002973180763618673240921407, 112679762040450612427956079902830056816, 113333993187668546039802804563920879615, 142271271982968735318479128498746512691,
   340278891762392623095459919647656663578, 113147068440779500120495308927952124614, 113198991491246669845800179101620720797, 125198816100428681294652488227908834589,
   140869191155931540068301969274473501988, 151825314855657822155374780309168348306, 112222836747707763998778993606138423922, 113048467335101759101928638327609294847,
   140453817393401565763350728916993266955, 340278886057918981854249388973969400628, 112949757913946447545863794346736778662, 112944938785780842865353240528958739551,
   166706437176849662536635375151442121973, 112835525558592472802645920407713769768, 124170601402631317229499999541994148947, 166581817773924050681913232443708954658,
   340278883522574259367296362400126757130, 111963217151018735198711576791746903408, 112762831582849523237461984801006747647, 122581630214463312570283164452262728911,
   165930230655030538038550253337156605130, 111786677473241121832399388972962898656, 112596675624713811970399811669304999935, 112565521368187604393636772432920400915,
   112550004932810513395047203717340288173, 165553788155986786835311711603386700971, 112316288108272676637644687742402846272, 112508450708908868564079039493766599679,
   170779835920831948202346193041665643679, 112337056820313662290995922403330654206, 114658149087770637184022240816885224563, 167197151088433245326269797241064608920,
   112420134758502887402221046346444864556, 118812653358764064645949611164948583547, 340278876550355720650897282068282759402, 111464746669703423655318513521844059120,
   340278872747377323266127156800039223295, 111900898655060638045038677860962368472, 111973590969540087088316141907730977835, 112009973662617547858722576834211697713,
   161015593619654672468124156545505776703, 111807434459347220899652853061363848704, 111797050499468756425423480483804566421, 111854165844165110941550249900403282967,
   111703587650665661497181974004067161103, 111672432927062474799682555758564955143, 147134116026916851354287652875550938113, 111412814193608007723410734726721728150,
   139311455985386819663762983959637742537, 111381660253981130657737558814212249330, 111485507544439214652323658075584943043, 130048383335868205911447707563350512591,
   142336433729560552153212752541414675418, 340278863556724294341976764532215277574, 111246658000324174447010963554912201184, 114533666267852662180432083062859322285,
   137938558290338031416506733300327076806, 137442195886387611132704595056836634540, 340278859753726553553795867168436019586, 110976655711422990792131438128638486344,
   111111656301783023326358447046799610623, 164463322150754852620541835234359595915, 110872807080446411075919375163844945700, 111023450005524739450109597672043139813,
   164372541597051795107521703632929641343, 110893577456874824826167289545488753518, 130682233994865571119664730769377416039, 110779344152405355137264636302404903228,
   114502489191793868240056360908016276307, 164058315865254509043842236241296053078, 340278852623092794061501354734401904732, 110644343007953561744419698847050005332,
   163840260313430949717182620085867860793, 163313313037852660725138447002505469618, 110530110100185853069412037154852985899, 119611599805489583833548731738383405857,
   163157544132079690233826022900605146764, 110280876840257648048981407348191812530, 110415877667791989384110000935725388439, 110992345355755462640177611944188531467,
   340278848027757816694411633077445808910, 110270491454255326344653393711853109402, 162843299345330460654564081233712730867, 340278846443177641189391918660703901642,
   110208182545047571293779315864680955548, 116439737566603655672427211729252733667, 162376005978661521651525234111752393438, 340278843274017290363819367622899553948]

def block8Words2 : List ℕ :=
  [109907025128115184792712277793093089988, 110000487739218217272816958411842212419, 110016116525077015308124281354135753385, 162347545821995930367540094364648952511,
   109730484816492928426145980461643758030, 109720099905855955177362638662262542875, 109803177533421539030937571813993566855, 109746474893988644590811308156835680911,
   161568701293201198486225149655307735694, 109543559277318630312013625902952511498, 109512404386968310462683933417158955529, 109522789297604096718820496145926541815,
   109580177357650797179864389839138542173, 340278835509502619136677828256952046175, 109517700554023758133137060681936828764, 340278835192570625713097003203759526483,
   109367019522376591638576628015821912400, 161036444253639868067411960835637989953, 109304709898040751769863332932087475892, 136092328595607423974458820806218568249,
   109065861311071059467547002451742841426, 110680710087282519060464306348846305789, 340278832181840003105295807032366551604, 110171853581945794986957396555178606536,
   340278830755720988479659430687400219170, 109050302090925413948945711119485009858, 160631411822845894635904751454730015235, 108962013234897144370525803428979173762,
   160571780296224691271055704837126443507, 108858164841422505782923455731571652806, 108874018323650047368733718243154809303, 135105630566868082318123745514332967393,
   160195194236548356995784923128021013988, 108707982246097998883072807721336333654, 132956008179263428408844984228153479623, 134638694795740782738481906091026502084,
   159543705518125991412748992946483650646, 340278821723630671384350784822931257338, 107861237981621200634131922978777102324, 108588161208149899795743248202648322047,
   119030106933688077506741038203017056681, 107788543924091962228632062472485622918, 110898835355885040763243985743767732223, 170509836483286264373808520258774520240,
   108349312618648695336597692664495243238, 116912181438422456792951587402068349309, 168048687772333501858877835050429665672, 108235079710879785372799593101992033870,
   158855668164199834646169637171681513835, 107643154382912053309286016517838886576, 108152003436506172403750044914880675839, 111553042902425462410500483516300480833,
   112389685644934329599372024592249475440, 107954691560601260298688938537562428324, 110794934908227515971230851530406187305, 107445844250032774834985375917918605648,
   107819690733058482862248398851280273407, 107933921818970316198927237883044516041, 107907966367294871462359551313677209883, 158201376011319733186033510355625398567,
   158170210821313122129299159184550678853, 158014408164359846002472248717672534288, 107020071470788117254820446386706085570, 107549687493392752336507011946054221823,
   107622379264677819846535703239864045789, 134378753532276733743685552045876662513, 106770839953896412823274786711852047972, 107425069041179734792885355256828461055,
   114222057464964492774092260434487234767, 125105440326266047942776298497202933966, 155563598728622447653063048836504375520, 107269298392352098280018784309685415424,
   107316167164954786872754831108945694773, 141232815031295315004454701450523136187, 340278799539426006140838414705090127028, 107196604651757270946943891497872814878,
   107186220533403223946294769279312023579, 107155065728066985196182952610504069273, 124887152316072871010612846077447983259, 106324296244173861807231103054732351642,
   107009679587962840057138675564471582719, 107040833767319786696013152501601619931, 133703781762323776950624827664752136325, 340278793359556793519795903611205346244,
   106864292582121597281395934592206530596, 109237442499659403001883114390796587107, 105960831502605432984363696980441124986, 106760445535742118179953320686300102655,
   106848816871762022856669089452539203661, 124232791073297330587521120123705053269, 105867367782270662368014865872888746080, 106656597620049507286027963838588583935,
   106661881187927810131415896872604094515, 115810986553965109182177916189718695991, 340278787496563962443343254201799431146, 106459287564184810480695608314010165844,
   106469671762434517620593495176962068501, 108998587969636508260379670344320897043, 127714925774744130427438976604887142414, 340278785595051793551637891677578876578,
   106199668601325917533931062990313250544, 106220438105676394941583345203820842855, 106168514503256074628195452781771050977, 106194575581273202849707954726018568149,
   122709551603051273492455980923474104291, 106012743062161291305979119217550709692, 106064666427587457632480021754235670449, 106090657863271981700841931193605902277,
   122418782978927383373804158901093879750, 121369939013484005305943565954907983800, 118311676163804573944201882585831594732, 340278776562925208239015558717172242652,
   105732354436496866314391082002508699695, 105721971427366025279305526170502516457, 105727193278626164417318082653005500119, 105685769001884367224914136353533284227,
   115037724717406033117198375665968697213, 156425525354394253394512756924709556092, 156114134947524459615217293797591897528, 1596234335370808828342809446733188]

def block8 : List (List ℕ) :=
  splitTokens (unpackList16Rev block8Words2 (unpackList16Rev block8Words1 (unpackList16Rev block8Words0 [])))

def block9Words0 : List ℕ :=
  [135266589941425307676222676436864532479, 134986205118799726785042855276786443663, 135235436794109070176120373323341692927, 135318513623623875234986156028304647607,
   140339541267395839376765406483830236609, 134747357561775612990485919172921944186, 134705818077693716245961246689587363839, 340279229754811474867012858757115805695,
   134653893366064613770526299896496941278, 134923892961191346369918853304077844479, 135006971057800632572132687707084907899, 135012210147060249088286145164655158655,
   340279227694835727170494011867978622347, 134814889397648297918313312488239556489, 134783727614452674753584548912090408295, 134695428492531810399507247694826005851,
   134659081670092620435833990219019937093, 134610296009537244989230889662144537929, 134415042164513113316026594784316974391, 134513732970645572877291050403645580573,
   134503758026609904887103191129932784939, 134441077893381963449798065599502181669, 137068431800667926596090054353896170759, 141866497879173326310620256879786419482,
   147819499217555549155462124054982714656, 340279215810456605127819941355818673398, 134134651563321246602173351270927990306, 134030804274047286460670179438497850595,
   133999650017519848659475860052642849933, 133906188198689992973611767017106269317, 133843878893360745989787722942204175547, 133952919109543569585036088156216058983,
   133942608204266072437038797847797261509, 156438712002612140367654468903151559875, 133303877484711476706629767931323902024, 137151567057161487472549682488937611263,
   340279208204424855924438593767346103474, 133760800875931285523088881759146376768, 340279207412126305488274153061206156431, 133501181913080845279673649514972085584,
   133511568171124998070389123421882246243, 133485703349799016384066878983884203113, 155418364950092343477043731990158074987, 133033872502014081055476456064830959236,
   133314256215459893747199234122317627391, 133251948019317668554691702005950276617, 133298800626248934749487413887396701245, 170987527800132428955225038084149830721,
   132867715041086901012908046744737053892, 133065023430904299610010414722942042111, 133137715349493279887958070333047530479, 165169485773914746484986668541426885667,
   132805405577267478560166862144335799451, 132878096941002923208037155885657686015, 132898866286886133955427544641174463449, 132888481614493458695291061059912557541,
   155013254992688803503812809499747509235, 132660016986849698365285403489765454958, 132763865224747751313836658665444303819, 137930527496296783459436083443934651355,
   153769871417071360375441820746614399962, 132462706537043262982348705926283423628, 132535399802295711820072515722870219639, 132514630535605667098870063842355012525,
   132410782776172701690848854693630534561, 132390014064105106775328794885940011931, 132379628442926835898922843616167158673, 132364178475440314275794022276975518613,
   132327704681429497950583472600162198419, 132291360028887656780214001017636348807, 140176438241332883954258121951081620353, 139491055055984525636707848713332876796,
   132114926880931508398137722420733502312, 132078470945549616318929118350555571043, 132073333315883849021407578920065786715, 132021402899582842872318403619817218903,
   340279182217181345972143635980605940561, 340279180791064749235040540042901874060, 340279179840314709473626445650688107908, 132263377828824255256195145800761894150,
   131740969003126229372913945537633411874, 131642311432071671736827162781037585179, 131528079158140035142727922491021157127, 131611156784474864625120509997868868261,
   136726062942695885269490087828672307965, 131554056574795500602421921548782887678, 131460578592537976306359422022413148919, 131424231562416942610703186857530974949,
   340279170332845745868934109865173017297, 130759614944688403910489047263839023860, 131226921345039052562934299377026400255, 131216536592860822268300856968263721555,
   131237306177007633585399128775509107281, 131185382177875875538868290768366953139, 131143843724855467702094913527334658731, 131180255885506863237699545409328472743,
   162978317484854037464271056167101489839, 130437687310330399925503358812737010314, 130977686975902065048634975941655330815, 152583169267438974126818559856675218055,
   162056777202860143702744223913658180710, 130873839454139103566685357939363050172, 130868837945167393009260872542800011889, 157965247278305684905954627714867225203,
   340279161142214477885039815267561138904, 130105375557624301370846634960346576492, 130593452096144621709121548228421025791, 130645375143978759280744439246123524661,
   130609350103513324108662732929444831801, 151336994725804155665257748368746046013, 139114325746379207404726350401670439484, 136123463799888165931811020559262769714,
   136383073889125156272908160150360384048, 129689986738249652335020038725811070394, 129658832798644536247730889503734300671, 129638063135826914520400658876063875071,
   340279151634738260410619569690322731007, 340279150842437292196607089151590558616, 129409600172548885043876205309313837910, 130074213695077203616649409146515423231,
   130115752862228353505982486927109874137, 130084598211038119816704454938351329749, 136225100331402751878670454141922402775, 133734850927797502734444113156384777790,
   129954858260187010399660930802089550282, 134298758196828302167779831124670243265, 129835364158223827463236309418553598398, 129741901863933118477541183852686434727]

def block9Words1 : List ℕ :=
  [129669208677127128844210539244453061017, 128817670407736350989488131712177103093, 129544591809472483866631779945868099583, 340279138958072677595814036401161199839,
   340279138007315384242585643174445609380, 136936445000852772173267662081982228870, 133332990981024766022001499816472961394, 128506127842469227337941551143831233354,
   129363347216336673854239019263226871807, 151641029704153285471166329614017978701, 134319527384066593355658041295183634758, 129149970514634707234978929542651928884,
   129098046832079989386721819959344455973, 129066892734011294585459172392568840293, 129025353883772843131806951111286284565, 128994199231148250726836373589122834701,
   150402534838239457979605717406269399299, 128828043592431184134306619881815695632, 128848812938319230566709159308329705519, 128864591786436583822970301873039171811,
   128833290163036481943219023178513211629, 128781430106487197420019723664911327463, 169583014954986969842155705797212201185, 128609963638270705644416984040393046156,
   149893668353729652890440303004999835833, 127384579202782596270647497977721283242, 128677464370052494250588633099323637759, 152385965341786466051834140515757547703,
   127301500710002284903226940859000187470, 128402269703970490376662126521189728255, 136466112644091931702505994838273384597, 127208033662091942279587669673511642410,
   128256881905841589007896416184988401663, 128225727807770476338576819883283013537, 340279113287836115242690504145518944153, 128080341435767843224058970188753299560,
   128189428238412465131194310726594027597, 126896492998257197382627746317758718062, 128018032922708131921177019110860324863, 159250177035079755365500862977747935303,
   127675338794709782788822698005398054536, 127997263022707737934356841649970044771, 340279108850935702276268465340762251327, 127831107066638109430560375737753042646,
   158938634429300472079744949795179290631, 126647259896807078184599034095197511839, 127716875109608360207208669453468106751, 127774454421600579753708097106693677055,
   163507932556706201115989231189191778330, 162991390636501795763266281921432418024, 126481104495812123365328038682200798922, 127498795394827358189605548391047692287,
   127493674406499426988012742968786116577, 140277494207291738093284237184738484197, 157227941123462854437245884063190508142, 156947557093058452378907311309428913724,
   132634412473749891647978103887875041202, 156002559064764010088174230325812879310, 127244421341035146887357603066445325070, 130495066331638185373320576989853605817,
   340279093797463929991802410992200409014, 127041866693562814706450257231194911056, 127083405385347444226846078321140916109, 127093790063029250498113521768836194191,
   127120060062041309963327391162144350103, 147276562057476456266661923305965445003, 126834171016211591591822104273089881532, 126844557352968789610239033432617213545,
   126875711057358111031733008041109839721, 144859890006215286054230388897078140775, 340279086666803573541178314544880770918, 125245323899133218721977869170115898498,
   126616091537432177723060385370377945087, 126662986610365908818747998228613521199, 137164906061832820663446580171310718787, 126460320254814332282931023905484728034,
   128802165854007997094727061432469774113, 135752601316304093772208231425793351472, 340279083814512350705276528061665533824, 125089549447301828761476203597342467244,
   125048010597062157240115911432384217087, 125016856657447369617110268657638637567, 126138392461975824365494122544967909375, 126221470718122225491547529198646025953,
   131305388252798958958000532432564739811, 125951467239726265898661141671039361190, 125961851991897243118435881454254644721, 125972238725798789477369438797168336573,
   126102081166107554436609993690245324469, 156913667217187829870057943655345381085, 340279077634611705201256884570008871274, 124653389697458957696334246656565212964,
   124622235599385427174863436042947067903, 124580696590682176830095399165427384319, 125608771051754586903314014483231866879, 125619155170095427899632463106961005997,
   125577616478315708370030793994000752251, 125567231409220064718132743601163034019, 125536077553492639027728919327498526317, 125572722683913890235167604897135156847,
   340279069553215816726250686170450058859, 124154921751490786695433368266349766608, 124144536523926656113729523975187136511, 136848175953208317513177463088313991167,
   125027224613003686609571440657912325676, 125193380806275430554761049776989363541, 129799063209137317601034075447624031775, 123988762864408323920592272888396275858,
   124892222200907330331295924439893344255, 124975301010574903834073978786413633007, 124944146754049899346291559116262956531, 124788376422177256876443214551051492839,
   124746835670416939619607382672035896799, 124674142405181415743871711187713350935, 124611834209051279865119854076585008403, 124689720805890444502084141593550347531,
   157819862964726516212418225946456972745, 124456062926406837817554348501068313854, 124445678174247950152479585522698640633, 124534154407233158752535073413964455325,
   340279058144130715113947107766723763622, 124341830335557831374209433814577741242, 134732075167864831108482065529930210697, 154268331913425828865064124421252080248,
   150986800298822146360381882606148543810, 124082211848087256731308823248859587368, 124165289865485309015757764070622584003, 124134136005659681502250148532900289889]

def block9Words2 : List ℕ :=
  [140685283331474540239403185414928948573, 340279053865713223654768273520328138082, 340279051488846587340718524000675194634, 123832977637416265559718648845530588326,
   123822593519060917232575644720911834399, 123708361562052950690663214787183074597, 123687590948481639501915102068378393719, 123656436691948156860999352998805462273,
   123640927867083694574038095311306185983, 123609769172202716900174373039669206275, 127182471616324505914663991583633267965, 340279046576620721024048624811872705778,
   170208683268960915117595793477204337326, 340279045150492034844279690015478276344, 123313740187065036752564661932059817064, 143860124328867091393979209304950004921,
   340279044358147544673561941608244206816, 123261816426190809576464463998559222580, 165950999844926087396322810707389013173, 123054121382686647664322774380271663094,
   123204803922503910141424854715158453277, 158526015337189851484167197685855378606, 340279041505902261682897867995391554424, 122950274336301135444276228298056038018,
   123038737816515256395742754442056522875, 152762565824204102967996256881956183180, 122275272258590789593260830768101614224, 340279039604378003385423257264134488063,
   340279039445919260579040915450540617182, 122181809964379869305829367754051579064, 122067578324290574324936836764562292735, 169066377959930925545207113267697745919,
   121880654845082352150268682852031430338, 122566038188864101268727714099460112383, 122576422704723929811423295344979434403, 127089202797305785322328203617696046129,
   166324845218544746641578476842374224946, 164704848598664955386214254975876620140, 340279028512331282181482398943899443048, 122244110871415084831448941610425023194,
   122322035969081685191231267478709165037, 160029058008814716665096967155386768379, 121278341120392556070409019513309917902, 122171417447724551993532025163851431935,
   121184877400065038824505086478523259875, 121932568306143125734883692409834766335, 124939366053803888679220723457181703095, 151513604802120458031403340045982587868,
   121849489971826392803336928170109066674, 121859875674743806657137982179419052825, 134108810663019471430866939738421812137, 154984868879342684827395320283695111092,
   340279020114017907540303014759713370520, 120935643347833447646185953221373359130, 121693718530724443624650614183225786367, 121683333857832479306331312730132142831,
   121678142991706219478635392581635496837, 133766244567700971188380522153578158985, 121537947406542343968950031156135616238, 121527562654372584162277568137316489915,
   121465254458229141706084028622097570473, 121444484795424889994322301865642908323, 121454869547593448716429517846577503061, 141170325515443661183751921270122830683,
   143707200102474473790841272123173135544, 140588800989481914831423290164262955530, 340279010131165461536064296364818457324, 121247174187165684730233795456085158592,
   121267943613209207591546290742423411507, 123568419245201793434776838486253984565, 139999900145410488096609307871685991226, 340279006169679963537359775366237870896,
   120997940134948601067582335637485152407, 121018710036982454566921079413664340727, 132852205938811831983801112657067858693, 120790245725262485512383266267528977974,
   120852554079855010344554418252418079273, 127659764044694047429925884476602014439, 123848700595864054164375608692198562536, 131827224889989625385205658785721506978,
   340279001415915257989390498127580256992, 340279001098995354266733306664763548448, 131396264250709473621450565041025868566, 130546727811472687429231703245758880444,
   27840780800029555143988501788]

def block9 : List (List ℕ) :=
  splitTokens (unpackList16Rev block9Words2 (unpackList16Rev block9Words1 (unpackList16Rev block9Words0 [])))

def block10Words0 : List ℕ :=
  [150760640504672076666947132405267234815, 150729486089710074604875701753990836473, 150064870348747266008797530118311342317, 149950638391728395363723468097902411775,
   150542560708963087133365506851965435903, 150532175798328531810173279731313504455, 150480251878990725939113628365517451459, 149763713327925490740224881664477589691,
   150355634852890646551629604569115918335, 150428328118110506707277972302052290831, 150397173940816066977537372735562019099, 160299077094042931664935505208326844703,
   162274853675386865136738100839576401514, 340279455875524661206469114902317658496, 149483324543807158055235165065031743994, 150075246702597614294585134619722579967,
   150033707852359163874112431796538011873, 150002553120449440454435986603710574811, 149940244765848472104736671617821667409, 340279450804866648894182650623198982223,
   153424356260361096656855453445611353587, 149836397166094755682634158265465794762, 149005628637515991430078401977417429023, 340279447477245137041651395731299565567,
   153136411204198734865817624370226295786, 152230092250996791262260718083942871212, 152669104486920928640648191554806182054, 149654701045710976993907958258918453404,
   149613124799781016406947325409247850645, 164382926199753738552448598408989339785, 164266020733014691807993600795567681666, 161734854801881632910909381630428409969,
   148611004885662673339936313819043363142, 149254851914543392767843203774337318911, 149275620626614615328352627907548114999, 153008983719762036069608307219451965503,
   340279440821919905200250533876206760012, 149016001822208407350457938057407657076, 149057541781670170821066000536410877971, 148995232872719353326518865193034149917,
   148932923804798281628120686219642761229, 149208242069180307151861643666591412227, 340279438286534078755809071466948161546, 148289074874416271896524022164102740950,
   148237151588913437749221039817094004735, 148631765833255479240142239629481017343, 148548687974289587838719147592437166021, 148174841332846240575286757144687112121,
   148465609639982526405512813057646591999, 148527918074569668747076225007991877549, 148522775533150183134168791864943669163, 151399306293469349992765403683603574693,
   148205991469405258472265559975211462576, 148164452936083072766718264550076804979, 148112528541369038458230096136522002289, 148039835434597092973513532410589310827,
   147987911198339383554018326727396126555, 147894449062596877840436268403763146569, 147832139915716702393512594978242654017, 147821755163550561190303199039559003917,
   147904832944291742005358288458420547371, 147873679006474057827318140072388292403, 153289345882903441957332971813731921709, 147551751606952837591195800658994360120,
   147541368122446968392266200710761115369, 147209058112791877813041953198777003747, 147364826543171693669349663179767087103, 147271363773594216332440815004473585341,
   147302518030111982864196809835105185439, 147333671652821374013957327176682008271, 147229824289514737642958915772697767621, 147177900845553160393629167537636339377,
   147224856807881773005991674506011438775, 147183277667632971749152246489253506747, 168347256542384651120515463760562450095, 164105149850505371882581633116678944682,
   168152533718549519303764756790475912620, 146523666529147070037145857102401664326, 146804050084143811550049757458260230143, 150807404375740290919683376855389007471,
   340279408971635206400839008239424466578, 146679432899563228525057224813219969368, 146720973017478900574999305677801221713, 146783280184215991417885370966489263711,
   160213511821769977095414199676478123599, 340279405010183558804705798263862226974, 340279402791785336777387062753981658592, 145962890228573094780789178925486470402,
   146305581979690300618060475918611054591, 146315966256509227639686836249939635661, 146264042178693335651517478248990862863, 146201733665645713956922502059581730241,
   146243272595141365988056776908269776377, 148678832714671894812028142304971419123, 145744808214463465774073738961361137154, 146097886460802656197552402799885877247,
   146035578819266116338679745127413673443, 145942115653555013788574334663173303761, 145526729844902505952978208928208743879, 145485191311573066489426197187142942719,
   145796728647701673711769323321405865983, 145775958826434980603762858806351064489, 145703265561206710485891886627954716067, 145672111463135597723668654614450761099,
   145630572612889882099772685279463566737, 145537111190216036860187721647486627213, 145599418438966618513199154449230425465, 145500849456270174254618556760675282295,
   145480046042269828708120240361222925681, 145308645612355968639014496067244092773, 145246336782381189694556435402774768969, 144872490616299563997585303729720880451,
   340279384569017811872595772440009441279, 145152873695886226393083511235181051868, 145059411877064848297601181755128900909, 145028256828232800443100154537158077643,
   145038641345501079096106422975844674841, 151952567519434861286197637265042402581, 340279379022959391997571697473303833884, 144841331605988077864016161150814024213,
   144851716596831252666635784825109572841, 148055433840744652280522343202033200371, 144701196244419754220559303943817096428, 144685559769429623652399012189320998107,
   147598791669830365197457794315653967063, 144633636013246640938688340166593309910, 144571327500172422913021335719962307785, 144519403813156823576669506255720377535]

def block10Words1 : List ℕ :=
  [144425942152789407323855355286156831925, 144405171539227721094694070857758633075, 144083248658623566748728918972653595751, 155794867194649082080865969281179910143,
   340279372367665592559528964707315249854, 146850903604538073320214782845769774362, 144000167947414784991029702938606398604, 153115642015630603398188764390424117247,
   146539276300799860552373215539294531938, 152326412893097041196868761985753902186, 151734491051219235033250606942746341170, 143782087517890167081933660431516331634,
   143875549178275787218358625525723365375, 143854780545437589845317462447352278071, 143750932627527757752243979159527713839, 143730162964711356269095061733794212899,
   143667854451663732268726459433254874135, 143636700116183841944372859475170520081, 143615930453248951424201248454364195841, 143605545542518860431731101185138191349,
   143574391606139806417693699372843756551, 143491313823127649662480518828835433453, 143449774655970450238020053130725387217, 168941762840227148226424177006428384233,
   143190156168495039818464252485817757412, 143179772842451548634809456292579863475, 143294002979287600326702298171326557105, 143392882422706937952037005447452257197,
   340279355571012246724668981891217976268, 143023999658332406536462597407085721976, 143013616966090036580586365352375446389, 143143487692704934302511550267713088397,
   143226619946192760529372933929271651242, 142977375119001186141665672219165682572, 340279350024980423549727955291256220550, 142525534564575668123647724395161350268,
   142463225576156653602579877852236808191, 142432071478080704878829677656821006335, 142411301815267918854804928715566022655, 340279346221985100686972419103276597247,
   165816000131215094130334785295071345896, 164954078852686223264438270002668402174, 340279342894353917464781118748065820478, 340279342418975270714382633217303147516,
   142286682887660506647833104663083905954, 141902451810917729131464088880949455561, 147445653845588308959042078446173224959, 340279336239149579865571204833342024480,
   146781039847674090136472241906276003502, 145067581884352761094415538882245651194, 144797582447701696281452210496476703944, 142078987018754985164748419128195902190,
   142047833079147451059765844626571356891, 142056049706359038744227411144090151639, 141983357550337133195102097985256516305, 141289751907923434004363223271886777034,
   141684366786091984663682513855216943103, 141798599060010256897024183744744745599, 153632210710891940771552875719100951209, 164943694258705603980426963246704061100,
   149564110963681923141425967353322565962, 141341669964297423258285386236803837892, 141466287782698470988910503546742335991, 141575374901390133904940623205411940951,
   141513018058820039923943216853959010935, 340279321977843374295519316347544365681, 141258591629978272659566296639771802618, 155470263793067643432240913010197228099,
   340279319917901477554984235860609362982, 141092436070522157459110854089877781924, 141144360074302302208071593401652439585, 163269102588389826565674926591187577385,
   340279318650209773037218249673655872048, 140500511693306882307994407926158228208, 140417434626648003491640928982260973567, 140905510055974048537535802649279135743,
   140874355957923506054193940461834955261, 140863971285633550869630816474461334001, 154291461236299566376934692589280258537, 153987947886972254640932293274032761336,
   152822027323972870576816287067971348980, 140448582544837813784318435252824207070, 140531660562258821676250360770960779621, 140614737787358349293591633968571050407,
   151606999118548664749981110477202221487, 149377188276542551789338278171276175824, 139918964145332691967682607265565469122, 139815117257409537912741952884844331007,
   140220116570870265583895226602466115583, 140137039028801308278027963741405538681, 140168192651510698993047405229064022295, 140147423544734903255949699694003841383,
   140085114873028545582832382634882722143, 140059230443857138688765067062494587229, 139482806138544471622709978423920257361, 139472420435605305063885990160258760703,
   139410110337987179381578905881463291903, 139794341890084424726121250561801912319, 139835880503307647801408900338886338853, 139773572385726763688560303946601687331,
   139711263952014393362326388509039487265, 139617801578465795775293773571763300603, 139586646814052902664486879326388185349, 139036260368842530755708822572513585383,
   340279294722937175004374736448823427071, 138828567385294772602368279748432919126, 340279292504524445350701373666791718911, 148120652436508737802254490210353244372,
   139407978307880043375981039244119206098, 340279291395272141268928280055328630982, 150799877615493365602736030794878057004, 147196423595667777339999208244006316212,
   144257583573724975312007215210710657198, 340279289969128947389023655728998149074, 340279289493752718490258206891097286808, 340279289018374071887435362795541786444,
   138930286996846480983865147142540257472, 146604501753758538035146968503620692089, 138813017516780917577600560828501026936, 138610479825140063365408695354752198765,
   138288555359931488634222989272606140481, 340279284264599695006695018892649365503, 340279281887747565802482896697063274870, 340279281412376172828365842562698474918,
   340279279986261993869111058912993373188, 161672547237081535165241381700931316294, 138205475282566165726459330719204014426, 138345715867805468969029444464732497853]

def block10Words2 : List ℕ :=
  [140900480576884138610857674571740178445, 138283554366833699455743317658890364940, 150124879023627542527479000207231117319, 137582396331903549449459795939406540962,
   340279273331011716609136502463521161215, 137956241071880667777081640887126224800, 137987394694590058842871703777157539695, 137966626854993382891736927643952703431,
   141554573071328711918416680607196604347, 137821238659757714448107142678320802226, 137810854621727104708954828582859138979, 140739653271085223138884138082995890089,
   160270627085110298134617758055464724842, 340279267626509061000677890292752742522, 137613543774700205918787641336976667960, 137572005716748259649511099584635692923,
   137592774352748475578971762277168539501, 137587754297862054025948427594660931453, 137499311265053585492951214738116798327, 137468157008130293014915634732803647327,
   143551431200548362517104284958052673381, 340279262080428880091968685242272344462, 136761999642344412862866667524549274201, 136668538140436879028478385488544595967,
   137104690918104732983421794832480796671, 137094306799757855550174780745893898017, 136990459277986423341911503302853748501, 169842622667379117148251737132360099597,
   136523149233101612722759185206020436314, 136896996191498713724434514465855832063, 136813918966379910183238586674913699567, 136782764709850041886384956300894627561,
   136741224433491446497362656641963878117, 165668000900131727618264890824122263261, 340279254315945641341970855374681307458, 340279253365202855375900249285929631576,
   136616607565824616846593966298568621764, 136595838219932943803970704458083427955, 136601372710539491187745224825216394945, 158907597629494609812892395926212798141,
   164507541321391824336634584922970812960, 340279249086828886075724426683339665804, 136398527770130134883676017863226588014, 136346604643089687974348971796535928385,
   158616754372487570438377664782586046097, 135837756381786861684160333984503458344, 136310258645188265234746042952178794495, 159034860432452593542941167872530015879,
   136076600611148359686771368429190149769, 139768525000961461149565912252690687517, 157601786499455877233765854329629664874, 135588522012649874151276328764539039568,
   135900060299533356930679454474364846079, 136035061524922770564608723563191428663, 138714598116434560122693910107918788165, 135515826528989531640573742313578588202,
   135702749374406303956228141049230786559, 135998728441588999050845727136267986451, 340279238786979163878869494242096408138, 135630056742974319493052544710108672623,
   135598902407256240917665693099120748037, 135604170766002117962133824565335909885, 146746948332503075427772015156330063351, 340279235934700030485639176018350269938,
   2060201418572984592531688949968439]

def block10 : List (List ℕ) :=
  splitTokens (unpackList16Rev block10Words2 (unpackList16Rev block10Words1 (unpackList16Rev block10Words0 [])))

def block11Words0 : List ℕ :=
  [166265075820060807532263782684607971327, 166213151266904955286827680319984205035, 166223536177526216613637142741550857471, 166823305727261874959050783792664771845,
   166192381525511400230670549947353496846, 168661378815132428612391396388289084661, 165745837894352693635600092481913060610, 165870454762008537031387280631236885651,
   165880839514189185187301313675061591223, 165756223677603823016432054832774610101, 165906845604663329466627203484876635305, 165579681542643967013975385918570593478,
   165527757781750397116331624501765700713, 165538142533938298928404689175022369925, 165475835922373242477057109897722428543, 165403140914104224859865630228622441593,
   165382371251299914994850036843648482401, 165299293075429834845950870114008923235, 165216215533388669911777429647533898839, 165185061276858814103176865730174876679,
   340279688492901234091728773355698879485, 165133136843691265590394597632278691386, 165018905558963298845029485398201302073, 164593135790439592475058050802944801769,
   170494259605929255690700370907864563711, 170182721794392987405912406342508182562, 340279683263760300198407065687660788766, 340279682788384071336541297571276160952,
   340279682154529756486243633903254011772, 164561975670948338380946270879473762090, 164613899273383165675277684395791317951, 164728131944020690123709852812291701707,
   164691813873829469536600799255582833639, 164084280715407211554095115726466284513, 164281588312956274577492254941788569599, 164271203560768372341143940925268917087,
   164188125067980807345018997625304611669, 163803893674325379808487804083021773647, 340279673756223635510661275989094629375, 164175234328915864419374531125216508812,
   164032353151522571137112665813869886331, 163928506105131585712582301517627620197, 163616966867502899280872058355395296025, 167882534285846866502538373756725690367,
   340279668844009858673550140976894737240, 163798770584654645006382421743099411280, 163710426150985032595978635909409241913, 340279661871890453350118969446842202789,
   163676773830315180323178956032380992300, 163575424372697051783791774844513778465, 162817347763676769444093758053983419143, 162713499132731622057478601744404905983,
   340279657118125747986622762541373521919, 163419652735081135386951417863968554894, 163211960264958759811332381366071425775, 163284651153318556208635473442150775493,
   163222343115639909581571732252069165763, 166602647174761879769467848739776199359, 162370803103201760796358739147334712030, 163035417259562633425368618908433842175,
   163045802487112256657587045100062472739, 165564137413943554839590950449471650461, 166636383039513197873327147051677350580, 163167928738007097203507600719217130136,
   162806952553225763430497791589237226118, 162755028633888536345128025465968491125, 162682335844029241423395753651666385519, 162651181270589153575545821480429255159,
   162599257826633621177257307727417539153, 162526564086023077660647207451705834061, 340279645233707939690518777383895398869, 162474640325136183713433956993281784386,
   162381178189389419577040854864477387311, 162422716801945834682498988012150159901, 162360408368126367966612040274016303625, 162329254033261154421701522497900608033,
   165971769041492590885366055483743894041, 340279641747559984152682349771934104090, 161602327163803153980012875397773950124, 161591942411627341333910541823799132159,
   161934633687370736234731296384505806847, 161841170759346605368393477232495917427, 161851555194592842553233412341816195485, 161778862563195933236781878633265854907,
   161820400859481611783616765172853995917, 165042347903713304904944042889099704745, 340279634775348699507708945204975860154, 161446551444335670864222298427989719955,
   161508858848167256436038279395360602431, 161062319099930203621629209928019835247, 161311548398363239015424369689075056639, 161363472159254391190712197336977996117,
   161270009389678137694126991799298914655, 161197316282886834776195699201410693455, 161176546620076498590471158781859166531, 161093468444217267626625522301647681847,
   161010390585271927927458979876630919469, 161020775337444145487611884485289015577, 161046852417722207632924606198132472091, 161026072177972659472075531101842667799,
   167446381349009410125038413105162975505, 340279621306386983665646191850535221522, 160667693605011370169499387331264019844, 160646924734492298786328303197427824849,
   160584616696807615895748733325749352663, 160620962737404722101844641517063076045, 160558653907451703831390720798061328597, 160486097548502765656771878026280270019,
   160465233287273609044580699374189377719, 160397689852623273403128949509817727158, 160273073656163046071963396244845197467, 160304227399975370900277860232154019985,
   160106917304456168496611590868314192013, 160086147641629444768182044984628181105, 160003069465756947523908095861136914533, 340279611957277629639179306994505840693,
   159966878479223058071315723238202179062, 159935652758900285600122557193946232919, 159899221707260942350135693401198262353, 159805759254889296800998186678872930373,
   159753835413536254691280169287904491575, 159348834515532810884666894685107615721, 340279605143587952533514986679527931903, 159255371745938408309355689390773533306,
   159514987064243796293604495322802880511, 159504601519774269172872285877193111493, 159522936342583027207919605740975650745, 159400753998027666097662246845100161015]

def block11Words1 : List ℕ :=
  [159338445484963119478553848255957137383, 159307291626658264704976468355329783773, 159284090687066245366219987509750495181, 166719459788483282716315046401427339219,
   164206388108950008181786029536114538440, 162119084771806917811087187471519545282, 169128685530812009926761631313387812782, 159180244749839937340488189265347508610,
   158928335917945448915544654228046837654, 161620624273327127588139797343593920390, 158777668830486347513759332829475993476, 158754476407382052519089907870401001291,
   158725744869904265072657469611694061421, 158601128872774707772565015445403563877, 158486896123459705068094059155759920973, 158507665152454444514704592791987517213,
   158424587135031019048547164449522022201, 158393432720076270559506754598701332229, 158299970742753821997537539269417203495, 158268816169335494851146693478935656177,
   158429814889209942204030845429857482511, 158847937750712366547797643479745918751, 158349477252285769835695688721785648916, 157946889327237354993265092754590365458,
   157915734912265681690448584541013737471, 157863810517551647271289809578043078345, 340279582483915178590084105257418424319, 340279582325456435673021023754571774747,
   157874195507401714497823748438590257756, 157837898712188715879158435300286494387, 165044898973433148192720639023217604269, 340279577096356605737188314903947147602,
   157427653778412802150759761390313569608, 157604191554680664715832257919439405055, 157521113854196485674683619697007490665, 157479574528573331699644975903420675683,
   157386112075913340233753526726813513301, 157375727799111338468995271873269823069, 157261496000558464738614554021855065691, 157240726020820939269977579787726583347,
   157209571764293501571685846594406413897, 157199186378287553108107170179694163489, 157188801705365302787575233368896402999, 157053800957032541738016659396584764971,
   157043415095650364504733876497485362683, 340279566321164505302403231835588883957, 340279565845788276477429262971446326818, 156887643813022289644520974012594484764,
   156846104962762623900895789402488403457, 156814950310682563043881322300069869053, 156461872301438461676277804176837801455, 165546000697849940129249066081477001215,
   160530241932498042974489328484467767784, 156596870874073455728281019161664386518, 156513792893140248262716162643084146123, 156243791713450265368205514034833749393,
   170239837057929155645400598900295925759, 161929557184369708548524713931372852674, 169024839592995737763005158782409995704, 156015325897926952734998532493234830436,
   156171096229794758597680495997379870719, 159333356265788836509391000421878035821, 155838785903248778699933023475181647258, 156108787399847785307120721192971075583,
   156160711874713620013520643269557187929, 156124438490831458696749593859952571759, 156093210114171697896453658936155010403, 155807630062100061335996442079726630237,
   155880323485788294088095827430772012335, 158377864428452192549662842673765119285, 158339092657971482007866282974955926860, 155361089204634882937752363564215727440,
   155340319541822096803050527901938810879, 340279542077020360874840362754571829247, 155545636948021715824752146387622065424, 155475317639346825525929110822318863619,
   155402624251867142227474750501372523763, 155379483448514750901174934269797037223, 155309161323824893310861260634956985567, 155288392100225720479902585642049041621,
   155184545248475494680649958974999327953, 340279534787942365538430285868229948523, 155132620500712148837883486096708761818, 155101466244191964749627722714438792371,
   155039158008546330537279817025777267885, 154976849571121231497324896961989670047, 154971702040162010977616227825700926613, 159115340368316401898587832929449112721,
   154738000429535041321715011791616767168, 154706846806858300256135414699456164965, 154623768472516171156269261532933616615, 154613383244966547721295968539162670053,
   154634152590865492130880541236688811085, 158814183664482229866529956866883548235, 340279522428162836043711741300327806038, 154312225748787886994278718225935007072,
   154343381272985267697625244540644324285, 154416072953629766339034807988711552017, 154410926691888523408087594615343903769, 169409069559956694494269633089768092685,
   154156454149235630537690378537034350012, 154197995455692247129296379054423634929, 154223956625805059185053602791743255547, 154135684249576178231505971198034670575,
   154068310206062905917093141054458786793, 154047526323355007991237065482591106017, 340279514346757275534943564685241054179, 340279514029839789995974877111188879644,
   340279511969905146921035697106205178094, 340279510543790967555950292013635368856, 340279509751502088710811897987980752534, 153647600975698492513932651614017058380,
   152879139931426555604688788453783991053, 152847984882615074782765008226101559295, 153551794953800318128442347778266955775, 153512599121745716443153532656312087427,
   153419137143850237263718444386623779703, 153393175183211775977738331177833952105, 153325673896551215417612742205237982053, 153263365462112786254599470006498456405,
   153232211328349889891497863440331535179, 153117978614732051325658177458464584505, 153107594179470150586965715010716922663, 165917207816668024306323211429364462381,
   165784846352399566889685813310526157610, 162770647477485575884278739831334597412, 152276822562183254174925015412525986594, 340279496916331823096815166666767925247]

def block11Words2 : List ℕ :=
  [152723358190507498790532917408670185998, 152121050962643087087216952794373124727, 340279495014824490351109555962145996799, 340279493588705475614791303470678439482,
   151882202296422280186356444121280574844, 152432585921880879276338689276474228735, 152474124455217572276328726526426837673, 152453354792407204114118652879423632047,
   152422200932014555174711744871715402401, 152333982001341368275074709997249065637, 152297583117192574759846381624728449689, 152214505333896363343701244223703839371,
   152172966563561812950622564256673788545, 152100273376879865392650154106508505721, 151934118609735590234511125214620381803, 151913347679269786065080238397349392879,
   151871809621309321724042514099213398497, 151788731920829978515599177935310516789, 151960116619088323149047375601611272747, 164299849450607144895017277232647991889,
   340279482496523352726784705023588988936, 151560266105309083862866882097145870760, 151705654061864095378742874450700759545, 151736807367639068298118416200761569791,
   151762769885358469003583093651538014735, 160831395149023672271746416257253601819, 157809478377351566851775350332142680162, 156778605542442930616571773291535233538,
   156314096882054850573374549749772284414, 151300647222424931366188547320151896560, 151227953718735380788076803350589305293, 151165645681056725841208914577009897917,
   151041029288787991012476698001836175795, 151092952098909760548179857857446113691, 150947567153037067504198464829317018015, 151051413248659238689092373783652954509,
   151077603825619338283619710663940731283, 34971132867169663011909104011]

def block11 : List (List ℕ) :=
  splitTokens (unpackList16Rev block11Words2 (unpackList16Rev block11Words1 (unpackList16Rev block11Words0 [])))

def block12Words0 : List ℕ :=
  [171003104699579867092690518134769975295, 170764259044050997247181232179080724479, 170483875013605491747848421036653936639, 171073215483013857136176718901827076095,
   171010906653060838865717591636633944097, 170938213982278322340686987780614226081, 340279771683811384316724509115427029007, 170823981549885033649171268813478264996,
   169889366055383296353918511383222124525, 340279766771614533031388855873659404287, 170769451340671979922130393989037785214, 170699364048386965325353809306419429491,
   340279764394747896569766138355350077529, 170585131734723491659884968605262774370, 340279761225577873747335371567135555663, 170499451903931453897528612022460776528,
   340279759165594873233779296033649557565, 340279758373308412092705615735304978498, 170107433491295830656531629888065863734, 170097048739103093048951314143047024481,
   170003586444894590686943100733214130151, 169162433086151676754970675940306157387, 170021760592873712693868581405280894975, 169930893140081250174464996654020657123,
   169899738289300284249789120309721137095, 169764736827954572887404912721814192069, 169671274533732167251332217439434407857, 169598580793130085975827527438488796949,
   169536272121606796328977271831413096211, 169484348202295587102822433506750857087, 169411655253989638559417892913978769269, 169525887844810839165422772425513860975,
   169297422504686725169133229974998056807, 169266268248152033869553896983736844113, 169183192924515148246363617865543024463, 169048189720096063301297850311627210551,
   169037803858742900195599177596102344487, 169027421324956847234472625583467233061, 169190993095326797489591527408641474337, 340279742685813072723717658216853897019,
   169149454720444011426684825668328849186, 340279741735050943704107980457075900182, 340279740150473186087617605673340337914, 168622414841602491561202468621352271602,
   340279739199718310687572536093022715605, 168534143576618848833858202781329817787, 168487411834936477428098986689404829385, 167926642189625467941742592424802614975,
   340279735872082291549878245074099044351, 170925220245956535453963206845350969502, 168258947406339401395965293219488431792, 168207023526190136738382814578610634383,
   168144715330047911370851470463029444233, 168121379942316295356430291897740656171, 168092791213108760320043305986171960951, 167895481436320405769021710217193815663,
   168030483016981042089908665299581369933, 167999328443548207723234622796062621277, 167963025069518059044524206994168053323, 167615092810625145347642433766569246277,
   167573553960380637975435360924568878549, 167147784667225906608302500764012477899, 167654073224917595147321513434891288575, 167355474323147316763109340917156249108,
   167334705611086988315249494112421772727, 340279722561516453928850097713681759661, 167282780860496622865061404287032065516, 340279719392360938880344531903997378001,
   167220472030543604225668098408311913940, 167116624547729816654267214246696943047, 167085470291196345929662546738345115057, 166992007680076390879371842560873168295,
   340279715430889947954581473752810224973, 166947920852004531796712706682388250558, 166857005901793245263367267029879455127, 166805082457831075329673292142337949059,
   166742774103233117931811126034130238827, 166607772958797033463604692322346696037, 166202771902323984061243223989704162587, 340279710201741760284980023551094620159,
   166511767915800562214928823763671220394, 166431231379501824054353143972008918339, 166410461716686016666014672770255912239, 589622292949847580835117]

def block12 : List (List ℕ) :=
  splitTokens (unpackList16Rev block12Words0 [])

def chainsList : List (List ℕ) :=
  block0 ++ (block1 ++ (block2 ++ (block3 ++ (block4 ++ (block5 ++ (block6 ++ (block7 ++ (block8 ++ (block9 ++ (block10 ++ (block11 ++ (block12))))))))))))

def checkChainAux (prevK prevPhi minK : ℕ) : List ℕ → Bool
  | [] => true
  | k :: ks =>
    let ph := phiFast k
    if Nat.ble minK k && Nat.blt prevK k && Nat.ble k 32957 && Nat.blt ph prevPhi then
      checkChainAux k ph minK ks
    else false

def checkAllChainsAux (idx : ℕ) : List (List ℕ) → List ℕ → Bool
  | [], _ => true
  | ch :: cs, ep =>
    if Nat.blt idx 3492 then
      if checkChainAux 0 65536 1 ch then checkAllChainsAux (idx + 1) cs ep else false
    else
      match ep with
      | [] => false
      | p :: ep' =>
        if checkChainAux 0 65536 p ch then checkAllChainsAux (idx + 1) cs ep' else false

-- Check disjoint consecutive blocks of the first 3492 chains. Their
-- indices do not consume any entries of the list of additional primes.
lemma check_append (pre suf : List (List ℕ)) (i j : ℕ) (ep : List ℕ)
    (hlen : i + pre.length = j) (hle : j ≤ 3492)
    (hp : checkAllChainsAux i pre ep = true)
    (hs : checkAllChainsAux j suf ep = true) :
    checkAllChainsAux i (pre ++ suf) ep = true := by
  induction pre generalizing i with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at hlen
    subst i
    exact hs
  | cons ch pre ih =>
    rw [List.length_cons] at hlen
    have hlt : Nat.blt i 3492 = true := Nat.blt_eq.mpr (by omega)
    unfold checkAllChainsAux at hp
    rw [if_pos hlt] at hp
    rw [List.cons_append]
    unfold checkAllChainsAux
    rw [if_pos hlt]
    split at hp
    · rename_i h
      rw [if_pos h]
      exact ih (i + 1) (by omega) hp
    · contradiction

lemma block0_ok : checkAllChainsAux 0 block0 extraPrimes = true := by
  decide +kernel

lemma block0_end : 0 + block0.length = 291 := by
  decide +kernel

lemma block1_ok : checkAllChainsAux 291 block1 extraPrimes = true := by
  decide +kernel

lemma block1_end : 291 + block1.length = 582 := by
  decide +kernel

lemma block2_ok : checkAllChainsAux 582 block2 extraPrimes = true := by
  decide +kernel

lemma block2_end : 582 + block2.length = 873 := by
  decide +kernel

lemma block3_ok : checkAllChainsAux 873 block3 extraPrimes = true := by
  decide +kernel

lemma block3_end : 873 + block3.length = 1164 := by
  decide +kernel

lemma block4_ok : checkAllChainsAux 1164 block4 extraPrimes = true := by
  decide +kernel

lemma block4_end : 1164 + block4.length = 1455 := by
  decide +kernel

lemma block5_ok : checkAllChainsAux 1455 block5 extraPrimes = true := by
  decide +kernel

lemma block5_end : 1455 + block5.length = 1746 := by
  decide +kernel

lemma block6_ok : checkAllChainsAux 1746 block6 extraPrimes = true := by
  decide +kernel

lemma block6_end : 1746 + block6.length = 2037 := by
  decide +kernel

lemma block7_ok : checkAllChainsAux 2037 block7 extraPrimes = true := by
  decide +kernel

lemma block7_end : 2037 + block7.length = 2328 := by
  decide +kernel

lemma block8_ok : checkAllChainsAux 2328 block8 extraPrimes = true := by
  decide +kernel

lemma block8_end : 2328 + block8.length = 2619 := by
  decide +kernel

lemma block9_ok : checkAllChainsAux 2619 block9 extraPrimes = true := by
  decide +kernel

lemma block9_end : 2619 + block9.length = 2910 := by
  decide +kernel

lemma block10_ok : checkAllChainsAux 2910 block10 extraPrimes = true := by
  decide +kernel

lemma block10_end : 2910 + block10.length = 3201 := by
  decide +kernel

lemma block11_ok : checkAllChainsAux 3201 block11 extraPrimes = true := by
  decide +kernel

lemma block11_end : 3201 + block11.length = 3492 := by
  decide +kernel

lemma block12_ok : checkAllChainsAux 3492 block12 extraPrimes = true := by
  decide +kernel

lemma checkAllChains_true : checkAllChainsAux 0 chainsList extraPrimes = true := by
  unfold chainsList
  refine check_append block0 _ 0 291 extraPrimes block0_end (by decide) block0_ok ?_
  refine check_append block1 _ 291 582 extraPrimes block1_end (by decide) block1_ok ?_
  refine check_append block2 _ 582 873 extraPrimes block2_end (by decide) block2_ok ?_
  refine check_append block3 _ 873 1164 extraPrimes block3_end (by decide) block3_ok ?_
  refine check_append block4 _ 1164 1455 extraPrimes block4_end (by decide) block4_ok ?_
  refine check_append block5 _ 1455 1746 extraPrimes block5_end (by decide) block5_ok ?_
  refine check_append block6 _ 1746 2037 extraPrimes block6_end (by decide) block6_ok ?_
  refine check_append block7 _ 2037 2328 extraPrimes block7_end (by decide) block7_ok ?_
  refine check_append block8 _ 2328 2619 extraPrimes block8_end (by decide) block8_ok ?_
  refine check_append block9 _ 2619 2910 extraPrimes block9_end (by decide) block9_ok ?_
  refine check_append block10 _ 2910 3201 extraPrimes block10_end (by decide) block10_ok ?_
  refine check_append block11 _ 3201 3492 extraPrimes block11_end (by decide) block11_ok ?_
  exact block12_ok

lemma coverage_true : unionMask chainsList = (1 <<< 32958) - 1 := by
  decide +kernel

lemma checkChainAux_spec : ∀ (ch : List ℕ) (pk pp minK : ℕ), checkChainAux pk pp minK ch = true →
    (∀ x ∈ ch, minK ≤ x ∧ pk < x ∧ x ≤ 32957 ∧ phiFast x < pp) ∧
    ch.Pairwise (fun a b => a < b ∧ phiFast b < phiFast a)
  | [], _, _, _, _ => ⟨fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil⟩
  | k :: ks, pk, pp, minK, h => by
    unfold checkChainAux at h
    dsimp only at h
    split_ifs at h with hc
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hc
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
    obtain ⟨ih_mem, ih_pw⟩ := checkChainAux_spec ks k (phiFast k) minK h
    constructor
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hxm
      · exact ⟨h1, h2, h3, h4⟩
      · obtain ⟨ha, hb, hc', hd⟩ := ih_mem x hxm
        exact ⟨ha, lt_trans h2 hb, hc', lt_trans hd h4⟩
    · rw [List.pairwise_cons]
      exact ⟨fun b hb => ⟨(ih_mem b hb).2.1, (ih_mem b hb).2.2.2⟩, ih_pw⟩

lemma checkAllChainsAux_spec : ∀ (cs : List (List ℕ)) (idx : ℕ) (ep : List ℕ),
    checkAllChainsAux idx cs ep = true →
    ∀ j (hj : j < cs.length),
      (∀ x ∈ cs[j], 1 ≤ x ∧ x ≤ 32957) ∧
      cs[j].Pairwise (fun a b => a < b ∧ phiFast b < phiFast a) ∧
      (3492 ≤ idx + j →
        ∃ (k : ℕ) (hk : k < ep.length),
          (if idx < 3492 then k = idx + j - 3492 else k = j) ∧
          ∀ x ∈ cs[j], ep[k] ≤ x)
  | [], _, _, _, j, hj => by simp at hj
  | ch :: cs, idx, ep, h, j, hj => by
    unfold checkAllChainsAux at h
    by_cases hlt : Nat.blt idx 3492 = true
    · rw [if_pos hlt] at h
      have hlt' : idx < 3492 := Nat.blt_eq.mp hlt
      split_ifs at h with hch
      cases j with
      | zero =>
        obtain ⟨hm, hpw⟩ := checkChainAux_spec ch 0 65536 1 hch
        refine ⟨fun x hx => ⟨(hm x hx).1, (hm x hx).2.2.1⟩, hpw, ?_⟩
        intro hge; omega
      | succ j' =>
        have ih := checkAllChainsAux_spec cs (idx + 1) ep h j' (Nat.lt_of_succ_lt_succ hj)
        refine ⟨ih.1, ih.2.1, ?_⟩
        intro hge
        obtain ⟨k, hk, hkeq, hbd⟩ := ih.2.2 (by omega)
        refine ⟨k, hk, ?_, hbd⟩
        rw [if_pos hlt']
        by_cases hlt1 : idx + 1 < 3492
        · rw [if_pos hlt1] at hkeq
          rw [hkeq, Nat.add_right_comm, Nat.add_assoc]
        · rw [if_neg hlt1] at hkeq
          have heq1 : idx + 1 = 3492 := by omega
          rw [hkeq]
          have : idx + (j' + 1) = 3492 + j' := by omega
          rw [this, Nat.add_sub_cancel_left]
    · rw [if_neg hlt] at h
      have hge_idx : ¬ idx < 3492 := fun hc => hlt (Nat.blt_eq.mpr hc)
      cases ep with
      | nil =>
        dsimp only at h
        exact absurd h (by decide)
      | cons p ep' =>
        dsimp only at h
        split_ifs at h with hch
        cases j with
        | zero =>
          obtain ⟨hm, hpw⟩ := checkChainAux_spec ch 0 65536 p hch
          refine ⟨fun x hx => ⟨?_, (hm x hx).2.2.1⟩, hpw, ?_⟩
          · have h2 := (hm x hx).2.1; omega
          · intro _
            refine ⟨0, Nat.zero_lt_succ _, ?_, fun x hx => (hm x hx).1⟩
            rw [if_neg hge_idx]
        | succ j' =>
          have ih := checkAllChainsAux_spec cs (idx + 1) ep' h j' (Nat.lt_of_succ_lt_succ hj)
          refine ⟨ih.1, ih.2.1, ?_⟩
          intro _
          obtain ⟨k, hk, hkeq, hbd⟩ := ih.2.2 (by omega)
          rw [if_neg (by omega : ¬ idx + 1 < 3492)] at hkeq
          refine ⟨k + 1, Nat.succ_lt_succ hk, ?_, hbd⟩
          rw [if_neg hge_idx]; omega

lemma chains_spec_of (cs : List (List ℕ)) (ep : List ℕ)
    (hc1 : checkAllChainsAux 0 cs ep = true)
    (hc2 : unionMask cs = (1 <<< 32958) - 1) :
    (∀ i (hi : i < cs.length),
      (∀ x ∈ cs[i]'hi, 1 ≤ x ∧ x ≤ 32957) ∧
      (cs[i]'hi).Pairwise (fun a b => a < b ∧ phiFast b < phiFast a) ∧
      (3492 ≤ i → ∃ (k : ℕ) (hk : k < ep.length), k + 3492 = i ∧ ∀ x ∈ cs[i]'hi, ep[k]'hk ≤ x)) ∧
    (∀ k, 1 ≤ k → k ≤ 32957 → ∃ i, ∃ hi : i < cs.length, k ∈ cs[i]'hi) := by
  have h1 := checkAllChainsAux_spec cs 0 ep hc1
  have hchains : ∀ i (hi : i < cs.length),
      (∀ x ∈ cs[i]'hi, 1 ≤ x ∧ x ≤ 32957) ∧
      (cs[i]'hi).Pairwise (fun a b => a < b ∧ phiFast b < phiFast a) ∧
      (3492 ≤ i → ∃ (k : ℕ) (hk : k < ep.length), k + 3492 = i ∧ ∀ x ∈ cs[i]'hi, ep[k]'hk ≤ x) := by
    intro i hi
    obtain ⟨ha, hb, hc⟩ := h1 i hi
    refine ⟨ha, hb, ?_⟩
    intro hge
    obtain ⟨k, hk, hkeq, hbd⟩ := hc (by rw [Nat.zero_add]; exact hge)
    rw [if_pos (by decide : 0 < 3492), Nat.zero_add] at hkeq
    refine ⟨k, hk, ?_, hbd⟩
    rw [hkeq]
    exact Nat.sub_add_cancel hge
  have hcov : ∀ k, 1 ≤ k → k ≤ 32957 → ∃ i, ∃ hi : i < cs.length, k ∈ cs[i]'hi := by
    intro k hk1 hk2
    exact cover_spec 32958 cs hc2 k hk1 (Nat.lt_succ_of_le hk2)
  exact ⟨hchains, hcov⟩

lemma upper_bound_of (cs : List (List ℕ)) (ep : List ℕ)
    (hep : checkExtraPrimesAux 31957 ep = true)
    (hc1 : checkAllChainsAux 0 cs ep = true)
    (hc2 : unionMask cs = (1 <<< 32958) - 1)
    {n : ℕ} (hn1 : 31957 ≤ n) (hn2 : n ≤ 32957)
    (A : Finset ℕ) (hAsub : A ⊆ Finset.Icc 1 n) (hAmono : MonotoneOn Nat.totient (A : Set ℕ)) :
    A.card ≤ Nat.primeCounting n + 64 := by
  obtain ⟨hchains, hcov⟩ := chains_spec_of cs ep hc1 hc2
  classical
  let col : ℕ → ℕ := fun k =>
    if h : 1 ≤ k ∧ k ≤ 32957 then (hcov k h.1 h.2).choose else 0
  have hcol_spec : ∀ k, 1 ≤ k → k ≤ 32957 →
      ∃ hi : col k < cs.length, k ∈ cs[col k]'hi := by
    intro k hk1 hk2
    have hdef : col k = (hcov k hk1 hk2).choose := dif_pos ⟨hk1, hk2⟩
    rw [hdef]
    exact (hcov k hk1 hk2).choose_spec
  have hmaps : Set.MapsTo col (A : Set ℕ) (Finset.range (Nat.primeCounting n + 64) : Set ℕ) := by
    intro k hk
    have hkIcc := hAsub (Finset.mem_coe.mp hk)
    simp only [Finset.mem_Icc] at hkIcc
    obtain ⟨hi, hmem⟩ := hcol_spec k hkIcc.1 (by omega)
    simp only [Finset.mem_coe, Finset.mem_range]
    by_cases hlt : col k < 3492
    · have hpi : 3428 ≤ Nat.primeCounting n := by
        rw [primeCounting_split hn1]
        omega
      omega
    · obtain ⟨j, hj, hjeq, hbd⟩ := (hchains (col k) hi).2.2 (by omega)
      have hp_le : ep[j]'hj ≤ n := le_trans (hbd k hmem) hkIcc.2
      have hpi := extraPrimes_count_le_of ep hep hj hp_le hn1
      omega
  have hinj : Set.InjOn col (A : Set ℕ) := by
    intro a ha b hb heq
    by_contra hne
    have haIcc := hAsub (Finset.mem_coe.mp ha)
    have hbIcc := hAsub (Finset.mem_coe.mp hb)
    simp only [Finset.mem_Icc] at haIcc hbIcc
    have aux : ∀ l : List ℕ, l.Pairwise (fun x y => x < y ∧ phiFast y < phiFast x) →
        ∀ x ∈ l, ∀ y ∈ l, x < y → phiFast y < phiFast x := by
      intro l hl
      induction hl with
      | nil => intro x hx; exact absurd hx List.not_mem_nil
      | @cons u us hu hus ih =>
        intro x hx y hy hxy
        rcases List.mem_cons.mp hx with rfl | hxu
        · rcases List.mem_cons.mp hy with rfl | hyu
          · omega
          · exact (hu y hyu).2
        · rcases List.mem_cons.mp hy with rfl | hyu
          · exfalso; have := (hu x hxu).1; omega
          · exact ih x hxu y hyu hxy
    rcases lt_or_gt_of_ne hne with hab | hba
    · obtain ⟨hi, hma⟩ := hcol_spec a haIcc.1 (by omega)
      obtain ⟨_, hmb⟩ := hcol_spec b hbIcc.1 (by omega)
      have hmb' : b ∈ cs[col a] := by simp only [heq]; exact hmb
      have hgt : phiFast b < phiFast a := aux _ (hchains (col a) hi).2.1 a hma b hmb' hab
      rw [phiFast_eq (by omega), phiFast_eq (by omega)] at hgt
      have hle := hAmono ha hb (le_of_lt hab)
      omega
    · obtain ⟨hi, hmb⟩ := hcol_spec b hbIcc.1 (by omega)
      obtain ⟨_, hma⟩ := hcol_spec a haIcc.1 (by omega)
      have hma' : a ∈ cs[col b] := by simp only [← heq]; exact hma
      have hgt : phiFast a < phiFast b := aux _ (hchains (col b) hi).2.1 b hmb a hma' hba
      rw [phiFast_eq (by omega), phiFast_eq (by omega)] at hgt
      have hle := hAmono hb ha (le_of_lt hba)
      omega
  have hle := Finset.card_le_card_of_injOn col hmaps hinj
  simpa only [Finset.card_range] using hle

theorem interval_eq {n : ℕ} (hn1 : 31957 ≤ n) (hn2 : n ≤ 32957) :
    g n = Nat.primeCounting n + 64 := by
  unfold g
  let S : Set ℕ := {k | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 n ∧
    MonotoneOn Nat.totient (A : Set ℕ) ∧ A.card = k}
  have hmem : Nat.primeCounting n + 64 ∈ S := lower_bound_witness hn1
  have hne : S.Nonempty := ⟨Nat.primeCounting n + 64, hmem⟩
  have hub : ∀ k ∈ S, k ≤ Nat.primeCounting n + 64 := by
    rintro k ⟨A, hsub, hmono, rfl⟩
    exact upper_bound_of chainsList extraPrimes checkExtraPrimes_true checkAllChains_true coverage_true hn1 hn2 A hsub hmono
  have hbdd : BddAbove S := ⟨Nat.primeCounting n + 64, hub⟩
  exact le_antisymm (csSup_le hne hub) (le_csSup hbdd hmem)

end A365339Proof

theorem OMA.solution : OMA.R_oeis_a365339_R2_H1_R1.H1 := by
  intro n lo hi _
  exact A365339Proof.interval_eq lo hi
