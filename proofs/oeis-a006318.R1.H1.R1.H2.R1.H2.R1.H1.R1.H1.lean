-- Source: https://oeis.org/A006318
-- Credit: @caa1982

import OMAReductions.R_oeis_a006318_R1_H1_R1_H2_R1_H2_R1_H1_R1

open Finset Polynomial OMA.S_oeis_a006318

namespace OeisA006318A

private def isPrimeB (n : ℕ) : Bool :=
  2 ≤ n && (List.range n).all (fun d => d < 2 || n % d != 0)

private lemma isPrimeB_of_prime {n : ℕ} (hp : n.Prime) : isPrimeB n = true := by
  unfold isPrimeB
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hp.two_le, fun d hd => ?_⟩
  have hdn : d < n := List.mem_range.mp hd
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne]
  by_cases hd2 : d < 2
  · left; exact hd2
  · right
    intro hmod
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl <;> omega

private lemma term_mul_fac (n k : ℕ) (hk : k ≤ n) :
    (n + k).choose (2 * k) * catalan k * ((n - k).factorial * k.factorial * (k + 1).factorial) =
      (n + k).factorial := by
  have hcat : (k + 1) * catalan k = (2 * k).choose k := by
    rw [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]
    exact Nat.mul_div_cancel' (Nat.centralBinom_eq_two_mul_choose k ▸ Nat.succ_dvd_centralBinom k)
  have h2k : catalan k * k.factorial * (k + 1).factorial = (2 * k).factorial := by
    have hcb := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
    rw [show 2 * k - k = k by omega, ← hcat] at hcb
    have hfac : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
    calc catalan k * k.factorial * (k + 1).factorial
        = (k + 1) * catalan k * k.factorial * k.factorial := by rw [hfac]; ring
      _ = (2 * k).factorial := hcb
  have hnk := Nat.choose_mul_factorial_mul_factorial (show 2 * k ≤ n + k by omega)
  rw [show n + k - 2 * k = n - k by omega] at hnk
  calc (n + k).choose (2 * k) * catalan k * ((n - k).factorial * k.factorial * (k + 1).factorial)
      = (n + k).choose (2 * k) * (catalan k * k.factorial * (k + 1).factorial) * (n - k).factorial := by ring
    _ = (n + k).choose (2 * k) * (2 * k).factorial * (n - k).factorial := by rw [h2k]
    _ = (n + k).factorial := hnk

private lemma term_succ_mul (m j : ℕ) (hj : j < m) :
    ((m + (j + 1)).choose (2 * (j + 1)) * catalan (j + 1)) * ((j + 1) * (j + 2)) =
      ((m + j).choose (2 * j) * catalan j) * ((m + j + 1) * (m - j)) := by
  have h1 := term_mul_fac m j (by omega)
  have h2 := term_mul_fac m (j + 1) (by omega)
  have hpos : 0 < (m - j).factorial * j.factorial * (j + 1).factorial :=
    Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  have hsub : (m - j).factorial = (m - j) * (m - (j + 1)).factorial := by
    have heq : m - j = (m - (j + 1)) + 1 := by omega
    conv_lhs => rw [heq, Nat.factorial_succ, ← heq]
  have hfk1 : (j + 1).factorial = (j + 1) * j.factorial := Nat.factorial_succ j
  have hfk2 : (j + 2).factorial = (j + 2) * (j + 1).factorial := Nat.factorial_succ (j + 1)
  have hfnk : (m + (j + 1)).factorial = (m + j + 1) * (m + j).factorial := by
    rw [show m + (j + 1) = (m + j) + 1 by omega, Nat.factorial_succ]
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc ((m + (j + 1)).choose (2 * (j + 1)) * catalan (j + 1)) * ((j + 1) * (j + 2)) *
        ((m - j).factorial * j.factorial * (j + 1).factorial)
      = (m - j) * ((m + (j + 1)).choose (2 * (j + 1)) * catalan (j + 1) *
          ((m - (j + 1)).factorial * (j + 1).factorial * (j + 2).factorial)) := by
        rw [hsub, hfk2, hfk1]; ring
    _ = (m - j) * (m + (j + 1)).factorial := by rw [h2]
    _ = (m + j + 1) * (m - j) * (m + j).factorial := by rw [hfnk]; ring
    _ = ((m + j).choose (2 * j) * catalan j) * ((m + j + 1) * (m - j)) *
        ((m - j).factorial * j.factorial * (j + 1).factorial) := by rw [← h1]; ring

private def powMod (b m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, e =>
    if e = 0 then 1 % m
    else
      let h := powMod b m fuel (e / 2)
      let s := (h * h) % m
      if e % 2 = 0 then s else (s * b) % m

private lemma powMod_eq (b m : ℕ) :
    ∀ fuel e, e < 2 ^ fuel → powMod b m fuel e = b ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro e he
    have he0 : e = 0 := by simp at he; omega
    subst he0; simp [powMod]
  | succ fuel ih =>
    intro e he
    unfold powMod
    by_cases he0 : e = 0
    · subst he0; simp
    · simp only [he0, ↓reduceIte]
      have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
      rw [ih (e / 2) hlt]
      have hsq : b ^ (e / 2) % m * (b ^ (e / 2) % m) % m = b ^ (2 * (e / 2)) % m := by
        rw [← Nat.mul_mod, ← pow_add, show e / 2 + e / 2 = 2 * (e / 2) by omega]
      rw [hsq]
      by_cases hev : e % 2 = 0
      · simp only [hev, ↓reduceIte, show 2 * (e / 2) = e by omega]
      · simp only [hev, ↓reduceIte]
        rw [Nat.mod_mul_mod, ← pow_succ, show 2 * (e / 2) + 1 = e by omega]

private def invMod (p x : ℕ) : ℕ :=
  powMod x p 12 (p - 2)

private lemma invMod_mul_eq_one {p x : ℕ} [Fact p.Prime] (hp : p < 2 ^ 12)
    (hx : (x : ZMod p) ≠ 0) :
    ((invMod p x : ℕ) : ZMod p) * (x : ZMod p) = 1 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  unfold invMod
  rw [powMod_eq x p 12 (p - 2) (by omega), ZMod.natCast_mod, Nat.cast_pow]
  rw [← pow_succ, show p - 2 + 1 = p - 1 by omega]
  exact ZMod.pow_card_sub_one_eq_one hx

private def invPairsFrom (p : ℕ) : ℕ → ℕ → List ℕ
  | _, 0 => []
  | j, steps + 1 => invMod p ((j + 1) * (j + 2) % p) :: invPairsFrom p (j + 1) steps

private def schroderModLoop (p m : ℕ) : ℕ → List ℕ → ℕ → ℕ → ℕ
  | _, [], _, acc => acc % p
  | j, invj :: rest, t, acc =>
    if m ≤ j then acc % p
    else
      let t' := (t * ((m + j + 1) * (m - j)) * invj) % p
      schroderModLoop p m (j + 1) rest t' (acc + t')

private lemma schroderModLoop_eq {p m : ℕ} [Fact p.Prime] (hp : p < 2 ^ 12) (hmp : m + 1 < p) :
    ∀ steps j (t : ℕ) acc,
      m ≤ j + steps →
      (t : ZMod p) = (((m + j).choose (2 * j) * catalan j : ℕ) : ZMod p) →
      ((schroderModLoop p m j (invPairsFrom p j steps) t acc : ℕ) : ZMod p) =
        (acc : ZMod p) + ∑ r ∈ Finset.Ico (j + 1) (m + 1),
          (((m + r).choose (2 * r) * catalan r : ℕ) : ZMod p) := by
  intro steps
  induction steps with
  | zero =>
    intro j t acc hle _
    simp only [invPairsFrom, schroderModLoop, ZMod.natCast_mod]
    rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, add_zero]
  | succ steps ih =>
    intro j t acc hle ht
    simp only [invPairsFrom, schroderModLoop]
    by_cases hmj : m ≤ j
    · simp only [hmj, ↓reduceIte, ZMod.natCast_mod]
      rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, add_zero]
    · simp only [hmj, ↓reduceIte]
      have hjlt : j < m := by omega
      have hden_ne : (((j + 1) * (j + 2) : ℕ) : ZMod p) ≠ 0 := by
        have h1 : ((j + 1 : ℕ) : ZMod p) ≠ 0 := by
          intro h0
          have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (j + 1) p).mp h0)
          omega
        have h2 : ((j + 2 : ℕ) : ZMod p) ≠ 0 := by
          intro h0
          have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (j + 2) p).mp h0)
          omega
        rw [Nat.cast_mul]
        exact mul_ne_zero h1 h2
      have hinv : ((invMod p ((j + 1) * (j + 2) % p) : ℕ) : ZMod p) *
          (((j + 1) * (j + 2) : ℕ) : ZMod p) = 1 := by
        have hne' : (((j + 1) * (j + 2) % p : ℕ) : ZMod p) ≠ 0 := by
          rwa [ZMod.natCast_mod]
        have h := invMod_mul_eq_one hp hne'
        rwa [ZMod.natCast_mod] at h
      set t' := (t * ((m + j + 1) * (m - j)) * invMod p ((j + 1) * (j + 2) % p)) % p
      have ht' : (t' : ZMod p) =
          (((m + (j + 1)).choose (2 * (j + 1)) * catalan (j + 1) : ℕ) : ZMod p) := by
        apply mul_right_cancel₀ hden_ne
        have htm : (((m + (j + 1)).choose (2 * (j + 1)) * catalan (j + 1) : ℕ) : ZMod p) *
            (((j + 1) * (j + 2) : ℕ) : ZMod p) =
            (((m + j).choose (2 * j) * catalan j : ℕ) : ZMod p) *
            (((m + j + 1) * (m - j) : ℕ) : ZMod p) := by
          rw [← Nat.cast_mul, ← Nat.cast_mul, term_succ_mul m j hjlt]
        rw [htm]
        have ht'_cast : (t' : ZMod p) =
            (t : ZMod p) * (((m + j + 1) * (m - j) : ℕ) : ZMod p) *
              ((invMod p ((j + 1) * (j + 2) % p) : ℕ) : ZMod p) := by
          simp only [t', ZMod.natCast_mod]
          rw [Nat.cast_mul, Nat.cast_mul]
        rw [ht'_cast, ht, mul_assoc, hinv, mul_one]
      rw [ih (j + 1) t' (acc + t') (by omega) ht']
      rw [Nat.cast_add, ht']
      have hico : Finset.Ico (j + 1) (m + 1) = insert (j + 1) (Finset.Ico (j + 1 + 1) (m + 1)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hico, Finset.sum_insert (by simp)]
      ring

private lemma schroderMod_eq {p n m : ℕ} [Fact p.Prime] (hp : p < 2 ^ 12)
    (hmn : m ≤ n) (hmp : m + 1 < p) :
    ((schroderModLoop p m 0 (invPairsFrom p 0 n) 1 1 : ℕ) : ZMod p) =
      (schroder m : ZMod p) := by
  have h0 : ((1 : ℕ) : ZMod p) = (((m + 0).choose (2 * 0) * catalan 0 : ℕ) : ZMod p) := by
    simp [catalan_zero]
  rw [schroderModLoop_eq hp hmp n 0 1 1 (by omega) h0]
  unfold schroder
  have hrange : Finset.range (m + 1) = insert 0 (Finset.Ico 1 (m + 1)) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hrange, Finset.sum_insert (by simp), Nat.cast_add, Nat.cast_sum]
  simp [catalan_zero]

private def evalMod (p x : ℕ) (cs : List ℕ) : ℕ :=
  cs.foldl (fun acc c => (acc * x + c) % p) 0

private lemma evalMod_aux (p x : ℕ) (cs : List ℕ) :
    ∀ acc : ℕ,
      ((cs.foldl (fun a c => (a * x + c) % p) acc : ℕ) : ZMod p) =
        (acc : ZMod p) * (x : ZMod p) ^ cs.length +
          ∑ k ∈ Finset.range cs.length,
            ((cs.getD k 0 : ℕ) : ZMod p) * (x : ZMod p) ^ (cs.length - 1 - k) := by
  induction cs with
  | nil => intro acc; simp
  | cons c cs ih =>
    intro acc
    simp only [List.foldl_cons, List.length_cons]
    rw [ih ((acc * x + c) % p)]
    rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
    have hsplit : Finset.range (cs.length + 1) =
        insert 0 ((Finset.range cs.length).image (· + 1)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro hk
        cases k with
        | zero => left; rfl
        | succ k => right; exact ⟨k, by omega, rfl⟩
      · rintro (rfl | ⟨k, hk, rfl⟩) <;> omega
    rw [hsplit, Finset.sum_insert (by simp),
      Finset.sum_image (by intro a _ b _ h; exact Nat.succ.inj h)]
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_sub_cancel, Nat.sub_zero]
    have hsum : ∑ k ∈ Finset.range cs.length,
        ((cs.getD k 0 : ℕ) : ZMod p) * (x : ZMod p) ^ (cs.length - (k + 1)) =
        ∑ k ∈ Finset.range cs.length,
          ((cs.getD k 0 : ℕ) : ZMod p) * (x : ZMod p) ^ (cs.length - 1 - k) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [show cs.length - (k + 1) = cs.length - 1 - k by omega]
    rw [hsum]
    ring

private def schroderCoeffs (n : ℕ) : List ℕ :=
  let p := 2 * n + 1
  let invs := invPairsFrom p 0 n
  (List.range (n + 1)).map (fun m => schroderModLoop p m 0 invs 1 1)

private lemma evalMod_schroder {n : ℕ} (hn : 13 < n) (hn313 : n ≤ 313)
    [Fact (2 * n + 1).Prime] (x : ℕ) :
    ((evalMod (2 * n + 1) x (schroderCoeffs n) : ℕ) : ZMod (2 * n + 1)) =
      (schroderPoly (2 * n + 1) n).eval (x : ZMod (2 * n + 1)) := by
  unfold evalMod schroderCoeffs schroderPoly
  rw [evalMod_aux]
  simp only [Nat.cast_zero, zero_mul, zero_add, List.length_map, List.length_range,
    Nat.add_sub_cancel, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k < n + 1 := Finset.mem_range.mp hk
  have hget : (((List.range (n + 1)).map
      (fun m => schroderModLoop (2 * n + 1) m 0 (invPairsFrom (2 * n + 1) 0 n) 1 1)).getD k 0 : ℕ) =
      schroderModLoop (2 * n + 1) k 0 (invPairsFrom (2 * n + 1) 0 n) 1 1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hkn]
    rfl
  rw [hget, schroderMod_eq (by omega) (by omega) (by omega)]

private lemma schroderPoly_natDegree {p n : ℕ} [Fact p.Prime] :
    (schroderPoly p n).natDegree = n := by
  have hle : (schroderPoly p n).natDegree ≤ n := by
    refine natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
    refine le_trans (natDegree_C_mul_le _ _) ?_
    rw [natDegree_X_pow]
    omega
  have hcoeff : (schroderPoly p n).coeff n = 1 := by
    unfold schroderPoly
    rw [finsetSum_coeff]
    have h0 : (0 : ℕ) ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
    rw [Finset.sum_eq_single 0]
    · simp [schroder, catalan_zero]
    · intro k hk hne
      have hkn : k < n + 1 := Finset.mem_range.mp hk
      rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]
    · intro h; exact absurd h0 h
  have hge : n ≤ (schroderPoly p n).natDegree :=
    le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero)
  omega

private def nonRootCount (n : ℕ) : ℕ :=
  let p := 2 * n + 1
  let cs := schroderCoeffs n
  ((List.range (n + 6)).filter (fun i => evalMod p (i + 1) cs % p != 0)).length

private lemma all_sg_many_nonroots :
    (List.range 314).all (fun n =>
      n ≤ 13 || !isPrimeB n || !isPrimeB (2 * n + 1) || n + 1 ≤ nonRootCount n) = true := by
  decide +kernel

end OeisA006318A

open OeisA006318A

theorem OMA.solution : OMA.R_oeis_a006318_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n hlo hhi hpn hp2 _ hdvd
  set p := 2 * n + 1
  have : Fact p.Prime := ⟨hp2⟩
  rcases hdvd with ⟨g, hfg⟩
  have hfdeg : (schroderPoly p n).natDegree = n := schroderPoly_natDegree
  have hxn_ne : (X ^ (2 * n) - 1 : (ZMod p)[X]) ≠ 0 := by
    intro h0
    have hc := congrArg (fun q : (ZMod p)[X] => q.coeff (2 * n)) h0
    simp only [coeff_sub, coeff_X_pow, ↓reduceIte, coeff_one,
      if_neg (show 2 * n ≠ 0 by omega), sub_zero, coeff_zero] at hc
    exact one_ne_zero hc
  have hf_ne : schroderPoly p n ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hfg; exact hxn_ne hfg
  have hg_ne : g ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hfg; exact hxn_ne hfg
  have hxn_deg : (X ^ (2 * n) - 1 : (ZMod p)[X]).natDegree = 2 * n := by
    rw [natDegree_sub_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow (2 * n)
    · rw [natDegree_one, natDegree_X_pow]; omega
  have hgdeg : g.natDegree = n := by
    have hdeg := congrArg Polynomial.natDegree hfg
    rw [hxn_deg, natDegree_mul hf_ne hg_ne, hfdeg] at hdeg
    omega
  let S : Finset ℕ := ((List.range (n + 6)).filter
    (fun i => evalMod p (i + 1) (schroderCoeffs n) % p != 0)).toFinset
  have hScard : S.card = nonRootCount n := by
    unfold nonRootCount
    exact List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)
  have hSle : S.card ≤ g.roots.toFinset.card := by
    refine Finset.card_le_card_of_injOn (fun i : ℕ => ((i + 1 : ℕ) : ZMod p)) ?_ ?_
    · intro i hi
      simp only [Finset.mem_coe, S, List.mem_toFinset, List.mem_filter, List.mem_range,
        bne_iff_ne] at hi
      obtain ⟨hilt, hne0⟩ := hi
      have hi1_lt : i + 1 < p := by omega
      have ha0 : ((i + 1 : ℕ) : ZMod p) ≠ 0 := by
        intro h0
        have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (i + 1) p).mp h0)
        omega
      have hpow : ((i + 1 : ℕ) : ZMod p) ^ (2 * n) = 1 := by
        have := ZMod.pow_card_sub_one_eq_one ha0
        simpa [p] using this
      have hprod : (schroderPoly p n).eval ((i + 1 : ℕ) : ZMod p) *
          g.eval ((i + 1 : ℕ) : ZMod p) = 0 := by
        rw [← eval_mul, ← hfg, eval_sub, eval_pow, eval_X, eval_one, hpow, sub_self]
      have hfne : (schroderPoly p n).eval ((i + 1 : ℕ) : ZMod p) ≠ 0 := by
        rw [← evalMod_schroder hlo hhi]
        intro h0
        exact hne0 (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ p).mp h0))
      have hg0 : g.eval ((i + 1 : ℕ) : ZMod p) = 0 := (mul_eq_zero.mp hprod).resolve_left hfne
      simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hg_ne]
      exact hg0
    · intro i hi j hj hij
      simp only [Finset.mem_coe, S, List.mem_toFinset, List.mem_filter, List.mem_range] at hi hj
      have hv := congrArg ZMod.val hij
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
      omega
  have hg_bound : g.roots.toFinset.card ≤ n := by
    calc g.roots.toFinset.card ≤ g.roots.card := Multiset.toFinset_card_le _
      _ ≤ g.natDegree := Polynomial.card_roots' g
      _ = n := hgdeg
  have hrow := List.all_eq_true.mp all_sg_many_nonroots n (List.mem_range.mpr (by omega))
  have hp2' : (2 * n + 1).Prime := hp2
  simp only [show ¬ n ≤ 13 by omega, decide_false, isPrimeB_of_prime hpn,
    isPrimeB_of_prime hp2', Bool.not_true, Bool.false_or, decide_eq_true_eq] at hrow
  omega
