import OMAReductions.R_oeis_a087717_R8_H4_R1

open OMA.S_oeis_a087717
open OMA.R_oeis_a087717_R8

/- Four six-step returns force an initial set of residue classes.
   Each row of the certificate tracks these classes under the two orbit rules.
   D*x < A*B bounds the remaining branches until x drops below B. -/
namespace FourOrbits

private def allowed (x : ℕ) : Prop :=
    x % 7 = 5 ∧ x % 11 ∈ ([5,8] : List ℕ) ∧ x % 13 = 6 ∧
    x % 17 ∈ ([2,3,9] : List ℕ) ∧
    x % 19 ∈ ([3,4,5,7,10,11,13,18] : List ℕ)


private def passes (q t j : ℕ) : Prop :=
  let z := 14 * 15^(4-j) * 16^j * t
  (19+z)%q ≠ 0 ∧ (37+2*z)%q ≠ 0 ∧ (73+4*z)%q ≠ 0 ∧ (145+8*z)%q ≠ 0

private instance (q t j : ℕ) : Decidable (passes q t j) := by
  unfold passes
  infer_instance

private def admissible (q t : ℕ) : Prop := ∀ j : Fin 4, passes q t j.val

private instance (q t : ℕ) : Decidable (admissible q t) := by
  unfold admissible
  infer_instance

private lemma prime_avoids {q w : ℕ} (hq : q.Prime) (h : w.Prime) (hw : q < w) :
    w % q ≠ 0 := by
  exact fun he => hw.ne' (prime_dvd_prime_eq hq h (Nat.dvd_of_mod_eq_zero he))

private lemma sift_one (q z : ℕ) (hq : q.Prime) (hql : 5 < q) (hqu : q ≤ 19) (hz : 0 < z)
    (h : (19+z).Prime ∧ (2*(19+z)-1).Prime ∧ (4*(19+z)-3).Prime ∧
         (19+z)%5=4 ∧ ((8*(19+z)-7)/5).Prime) :
    (19+z)%q ≠ 0 ∧ (37+2*z)%q ≠ 0 ∧ (73+4*z)%q ≠ 0 ∧ (145+8*z)%q ≠ 0 := by
  rcases h with ⟨h1,h2,h3,hmod,h4⟩
  rw [show 2*(19+z)-1=37+2*z by omega] at h2
  rw [show 4*(19+z)-3=73+4*z by omega] at h3
  rw [show 8*(19+z)-7=145+8*z by omega] at h4
  refine ⟨prime_avoids hq h1 (by omega),prime_avoids hq h2 (by omega),
    prime_avoids hq h3 (by omega), ?_⟩
  intro he
  have hd := Nat.dvd_of_mod_eq_zero he
  rw [show 145+8*z = 5*((145+8*z)/5) by omega] at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  · exact (not_le.mpr hql) (Nat.le_of_dvd (by decide) hd)
  · have heq := prime_dvd_prime_eq hq h4 hd
    omega

private lemma sift_mod (q t j : ℕ) : passes q t j → passes q (t%q) j := by
  unfold passes
  dsimp only
  have hh : t % q ≡ t [MOD q] := Nat.mod_mod _ _
  have zz := hh.mul_left (14 * 15^(4-j) * 16^j)
  rw [show (19 + 14 * 15^(4-j) * 16^j * (t%q)) % q = _ from zz.add_left 19,
    show (37 + 2 * (14 * 15^(4-j) * 16^j * (t%q))) % q = _ from (zz.mul_left 2).add_left 37,
    show (73 + 4 * (14 * 15^(4-j) * 16^j * (t%q))) % q = _ from (zz.mul_left 4).add_left 73,
    show (145 + 8 * (14 * 15^(4-j) * 16^j * (t%q))) % q = _ from (zz.mul_left 8).add_left 145]
  exact fun h => h

private theorem seeds (t : ℕ) (ht : 0 < t)
    (h : ∀ j : ℕ, j < 4 →
      let y := 19 + 14 * 15^(4-j) * 16^j * t
      y.Prime ∧ (2*y-1).Prime ∧ (4*y-3).Prime ∧ y % 5 = 4 ∧ ((8*y-7)/5).Prime) :
    allowed (19 + 917504*t) := by
  have hs : ∀ q : ℕ, q.Prime → 5 < q → q ≤ 19 → admissible q (t%q) := by
    intro q hq hql hqu j
    apply sift_mod
    apply sift_one _ _ hq hql hqu (by positivity)
    exact h j j.isLt
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · have hc : ∀ u : Fin 11, admissible 11 u.val → (19 + 917504*u.val)%11 ∈ ([5,8] : List ℕ) := by
      decide +kernel
    have hq := hc ⟨t%11, Nat.mod_lt _ (by decide)⟩ (hs 11 (by decide) (by decide) (by decide))
    have hh : t % 11 ≡ t [MOD 11] := Nat.mod_mod _ _
    change (19 + 917504*(t%11))%11 ∈ ([5,8] : List ℕ) at hq
    rwa [show (19 + 917504*t)%11 = _ from ((hh.mul_left 917504).add_left 19).symm]
  · have hc : ∀ u : Fin 13, admissible 13 u.val → (19 + 917504*u.val)%13 = 6 := by
      decide +kernel
    have hq := hc ⟨t%13, Nat.mod_lt _ (by decide)⟩ (hs 13 (by decide) (by decide) (by decide))
    have hh : t % 13 ≡ t [MOD 13] := Nat.mod_mod _ _
    change (19 + 917504*(t%13))%13 = 6 at hq
    rwa [show (19 + 917504*t)%13 = _ from ((hh.mul_left 917504).add_left 19).symm]
  · have hc : ∀ u : Fin 17, admissible 17 u.val → (19 + 917504*u.val)%17 ∈ ([2,3,9] : List ℕ) := by
      decide +kernel
    have hq := hc ⟨t%17, Nat.mod_lt _ (by decide)⟩ (hs 17 (by decide) (by decide) (by decide))
    have hh : t % 17 ≡ t [MOD 17] := Nat.mod_mod _ _
    change (19 + 917504*(t%17))%17 ∈ ([2,3,9] : List ℕ) at hq
    rwa [show (19 + 917504*t)%17 = _ from ((hh.mul_left 917504).add_left 19).symm]
  · have hc : ∀ u : Fin 19, admissible 19 u.val → (19 + 917504*u.val)%19 ∈ ([3,4,5,7,10,11,13,18] : List ℕ) := by
      decide +kernel
    have hq := hc ⟨t%19, Nat.mod_lt _ (by decide)⟩ (hs 19 (by decide) (by decide) (by decide))
    have hh : t % 19 ≡ t [MOD 19] := Nat.mod_mod _ _
    change (19 + 917504*(t%19))%19 ∈ ([3,4,5,7,10,11,13,18] : List ℕ) at hq
    rwa [show (19 + 917504*t)%19 = _ from ((hh.mul_left 917504).add_left 19).symm]
-- The recurrence and the four-block reduction are due to the authors of
-- A087717, @MBimrose (R8), and @William7743 (R8.H4.R1).
-- Each row gives a modulus and the residues still possible at that modulus.
private abbrev Rows := List (ℕ × List ℕ)

private def initialRows : Rows :=
  [(2, List.range 2), (3, List.range 3), (5, List.range 5),
   (7, [5]), (11, [5,8]), (13, [6]), (17, [2,3,9]), (19, [3,4,5,7,10,11,13,18])]

private def advancePrime (S : Rows) : Rows :=
  S.map fun (q, rs) => (q, (rs.filter (· != 0)).map fun r => (2*r - 1) % q)

private def advanceDiv (d : ℕ) (S : Rows) : Rows :=
  S.map fun (q, rs) => (q, (List.range q).filter fun r => rs.contains (d*r % q))

private def emptyRow (S : Rows) : Bool := S.any fun row => row.2.isEmpty

-- Under D*x < A*B, division by d > A/D already takes us below B.
private def closes : ℕ → ℕ → ℕ → Rows → Bool
  | 0, _, _, S => emptyRow S
  | n+1, A, D, S =>
    emptyRow S ||
      (closes n (2*A) D (advancePrime S) &&
       (List.range (A/D-1)).all fun i => closes n A (D*(i+2)) (advanceDiv (i+2) S))

private def fits (x : ℕ) (S : Rows) : Prop :=
  ∀ row ∈ S, 2 ≤ row.1 ∧ row.1 ≤ 19 ∧ x % row.1 ∈ row.2

private theorem fitsInitial {x : ℕ} (ha : allowed x) : fits x initialRows := by
  obtain ⟨h7, h11, h13, h17, h19⟩ := ha
  have hr (q : ℕ) (hq : 0 < q) : x % q ∈ List.range q :=
    List.mem_range.mpr (Nat.mod_lt x hq)
  simp only [fits, initialRows, List.forall_mem_cons,
    hr 2 (by decide), hr 3 (by decide), hr 5 (by decide),
    List.mem_singleton.mpr h7, h11, List.mem_singleton.mpr h13, h17, h19]
  norm_num

private theorem noEmptyRow {x : ℕ} {S : Rows} (hf : fits x S) (he : emptyRow S = true) :
    False := by
  obtain ⟨row, hm, hrow⟩ := List.any_eq_true.mp he
  have h := (hf row hm).2.2
  rw [List.isEmpty_iff.mp hrow] at h
  exact List.not_mem_nil h

private theorem fitsPrime {x : ℕ} {S : Rows} (hf : fits x S) (hx : 19 < x) (hp : x.Prime) :
    fits (2*x - 1) (advancePrime S) := by
  intro row hm
  obtain ⟨⟨q, rs⟩, hq, rfl⟩ := List.mem_map.mp hm
  obtain ⟨lo, hi, mem⟩ := hf (q, rs) hq
  change 2 ≤ q at lo
  change q ≤ 19 at hi
  have nz : x % q ≠ 0 := by
    intro hz
    have h := Nat.minFac_le_of_dvd lo (Nat.dvd_of_mod_eq_zero hz)
    rw [hp.minFac_eq] at h
    omega
  refine ⟨lo, hi, List.mem_map.mpr ⟨x % q, List.mem_filter.mpr ⟨mem, ?_⟩, ?_⟩⟩
  · simpa using nz
  · change (2*(x%q)-1)%q = (2*x-1)%q
    have eq : 2*x-1 = 2*(x%q)-1 + q*(2*(x/q)) := by
      rw [Nat.mul_left_comm q 2]
      have := Nat.mod_add_div x q
      omega
    rw [eq, Nat.add_mul_mod_self_left]

private theorem fitsDiv {x d y : ℕ} {S : Rows} (hf : fits x S) (he : d*y = x) :
    fits y (advanceDiv d S) := by
  intro row hm
  obtain ⟨⟨q, rs⟩, hq, rfl⟩ := List.mem_map.mp hm
  obtain ⟨lo, hi, mem⟩ := hf (q, rs) hq
  change 2 ≤ q at lo
  refine ⟨lo, hi, List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt y (by omega : 0 < q)), ?_⟩⟩
  change rs.contains (d*(y%q)%q) = true
  rw [Nat.mul_mod_mod, he]
  exact List.contains_iff_mem.mpr mem

private theorem closesSound {B : ℕ} (hB : 19 < B) (n : ℕ) {A D x : ℕ} {S : Rows}
    (hc : closes n A D S = true) (hD : 0 < D) (hx : D*x < A*B) (hf : fits x S) :
    ∃ m : ℕ, step^[m] x < B := by
  induction n generalizing A D x S with
  | zero => exact (noEmptyRow hf hc).elim
  | succ n ih =>
    simp only [closes, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at hc
    rcases hc with he | ⟨hprime, hdiv⟩
    · exact (noEmptyRow hf he).elim
    rcases lt_or_ge x B with hlt | hge
    · exact ⟨0, hlt⟩
    have gt : 19 < x := hB.trans_le hge
    have next : ∃ m : ℕ, step^[m] (step x) < B := by
      by_cases hp : x.Prime
      · rw [step_prime x hp]
        refine ih hprime hD ?_ (fitsPrime hf gt hp)
        calc
          D * (2*x-1) ≤ D * (2*x) := Nat.mul_le_mul_left D (Nat.sub_le _ _)
          _ = 2*(D*x) := Nat.mul_left_comm D 2 x
          _ < 2*(A*B) := Nat.mul_lt_mul_of_pos_left hx (by decide)
          _ = (2*A)*B := (Nat.mul_assoc _ _ _).symm
      · rw [step_comp x (by omega) hp]
        let d := x.minFac
        let y := x / d
        have hd : 2 ≤ d := (Nat.minFac_prime (by omega : x ≠ 1)).two_le
        have he : d*y = x := Nat.mul_div_cancel' (Nat.minFac_dvd x)
        have bound : D*d*y < A*B := by rw [Nat.mul_assoc, he]; exact hx
        rcases lt_or_ge y B with hy | hy
        · exact ⟨0, hy⟩
        have small : d ≤ A/D := by
          apply (Nat.le_div_iff_mul_le hD).mpr
          rw [Nat.mul_comm]
          exact (Nat.lt_of_mul_lt_mul_right
            (lt_of_le_of_lt (Nat.mul_le_mul_left (D*d) hy) bound)).le
        have child := hdiv (d-2) (List.mem_range.mpr (by omega))
        rw [Nat.sub_add_cancel hd] at child
        exact ih child (Nat.mul_pos hD (by omega)) bound (fitsDiv hf he)
    obtain ⟨m, hm⟩ := next
    exact ⟨m+1, hm⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem closedTree : closes 46 13 10 initialRows = true := by
  decide +kernel

private theorem descent (B x : ℕ) (hB : 19 < B) (h : 10*x < 13*B) (ha : allowed x) :
    ∃ n : ℕ, step^[n] x < B
    := by
  exact closesSound hB 46 closedTree (by decide) h (fitsInitial ha)


end FourOrbits

theorem OMA.solution : OMA.R_oeis_a087717_R8_H4_R1.H2 := by
  intro t ht h
  exact FourOrbits.descent (19 + 708750*t) (19 + 917504*t)
    (by omega) (by omega) (FourOrbits.seeds t ht h)
